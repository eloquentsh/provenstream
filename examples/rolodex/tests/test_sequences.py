# Copyright 2026 the Provenstream authors. Licensed under the MIT License. See LICENSE.
# SPDX-License-Identifier: MIT
"""Random command sequences against the compiled rolodex engine (Hypothesis, stateful).

Three things are checked on every step of every generated sequence:

1. the engine's answer is the model's: a Python restatement of the core's admission and the layer's twelve rules,
   tried in the engine's order, predicts the reason of every refusal, the event of every acceptance, the position
   `at`, and the host-level `malformed` for an ill-formed `kind` or `preparation_url`;
2. the theorems hold of the accepted log as invariants: who files, asks and decides (the opener); who prepares (an
   asked preparer, never the opener); every completion names a preparation published on its request; each step once;
   nothing about a request after its decision; nothing after a close;
3. `the_opener_can_always_decide`, exercised rather than observed: a rule picks an undecided request on an open
   stream and asserts that the opener's decline is accepted, or, when the request has a preparation, that the
   opener's completion with it is accepted, whatever the sequence did before.

The read of the stream (`{"query": "stream"}`) is compared with the model's notes after every step.

Run from the repository root, with the engine built (`lake build` in examples/rolodex):

    PYTHONPATH=host python3 -m pytest examples/rolodex/tests -q
"""
from __future__ import annotations
import os, sys, uuid

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
sys.path.insert(0, os.path.join(REPO, "host"))

from hypothesis import HealthCheck, settings, strategies as st
from hypothesis.stateful import RuleBasedStateMachine, initialize, invariant, precondition, rule

from provenstream.engine import Engine

ENGINE = os.environ.get("ROLODEX_ENGINE") or os.path.join(REPO, "examples", "rolodex", ".lake", "build", "bin", "rolodex-engine")
NS = uuid.UUID("12345678-1234-5678-1234-567812345678")


def U(name: str) -> str:
    return str(uuid.uuid5(NS, name))


ANN, BEN, CY, DEE, EVE = (U(p) for p in ("ann", "ben", "cy", "dee", "eve"))
PRINCIPALS = [ANN, BEN, CY, DEE, EVE]
S, T = U("stream-s"), U("stream-t")
STREAMS = [S, T]
REQUESTS = [U("request-%d" % i) for i in range(4)]
PROOF_URL = "https://example.org/provenstream/tree/0123456789abcdef0123456789abcdef01234567/examples/rolodex"
KINDS = ["research", "create", "update", "delete", "merge", "lookup"]
BAD_KINDS = ["", "find", "Research", "lookup ", "merge\t"]
GOOD_URLS = ["https://blobs.example.org/b/%s#sha256=%s" % (x, x) for x in ("p0", "p1", "p2", "p3", "p4", "p5")]
BAD_URLS = ["", "no-scheme", "https://", "://host", "https://a b/c", "https://x/\x01y", "a://b://c"]

EVENT_OF = {"stream.open": "stream.opened", "stream.close": "stream.closed", "request.file": "request.filed",
            "request.ask": "request.asked", "request.prepare": "request.prepared",
            "request.complete": "request.completed", "request.decline": "request.declined"}

principals = st.sampled_from(PRINCIPALS)
requests = st.sampled_from(REQUESTS)
kinds = st.one_of(st.sampled_from(KINDS), st.sampled_from(KINDS), st.sampled_from(KINDS), st.sampled_from(BAD_KINDS))
urls = st.one_of(st.sampled_from(GOOD_URLS), st.sampled_from(GOOD_URLS), st.sampled_from(GOOD_URLS),
                 st.sampled_from(BAD_URLS))
metas = st.one_of(st.none(), st.text(alphabet=st.characters(min_codepoint=32, max_codepoint=0x7e), max_size=12))


def valid_url(s: str) -> bool:
    if len(s) > 2048 or any(not (32 < ord(c) and ord(c) != 127) for c in s):
        return False
    parts = s.split("://")
    return len(parts) == 2 and bool(parts[0]) and bool(parts[1])


def valid_meta(m) -> bool:
    return m is None or (len(m.encode()) <= 4096 and all(32 <= ord(c) and ord(c) != 127 for c in m))


class Stream:
    """The model of one stream: the core's view of it, the layer's notes, and the accepted events."""

    def __init__(self, sid: str):
        self.id = sid
        self.opened = False
        self.closed = False
        self.opener = None
        self.notes = []       # (what, request_id, value)
        self.events = []      # accepted events, core and layer, in order (dicts as the engine returns them)

    def noted(self, what, k):
        return any(n[0] == what and n[1] == k for n in self.notes)

    def decided(self, k):
        return self.noted("completed", k) or self.noted("declined", k)

    def pairs(self, what, field):
        return [{"request_id": n[1], field: n[2]} for n in self.notes if n[0] == what]

    def read(self):
        if not self.opened:
            return {"error": "stream_must_exist"}
        return {"stream_id": self.id, "proof_revision_url": PROOF_URL, "opener_id": self.opener,
                "closed": self.closed,
                "requests": self.pairs("request", "kind"),
                "preparers": self.pairs("preparer", "preparer_id"),
                "preparations": self.pairs("preparation", "preparation_url"),
                "completed": self.pairs("completed", "preparation_url"),
                "declined": [n[1] for n in self.notes if n[0] == "declined"]}


def judge(stream: Stream, actor: str, cmd: str, f: dict, fresh: list):
    """The reason the engine refuses, 'malformed' for a request the host would not even decode, or None."""
    if "kind" in f and f["kind"] not in KINDS:
        return "malformed"
    if "preparation_url" in f and not valid_url(f["preparation_url"]):
        return "malformed"
    if not valid_meta(f.get("meta")):
        return "malformed"
    if cmd == "stream.open":
        if len(fresh) != 1:
            return "fresh_ids_must_match_the_command"
        if stream.opened:
            return "stream_id_must_be_new"
        return None
    if fresh:
        return "fresh_ids_must_match_the_command"
    if not stream.opened:
        return "stream_must_exist"
    if stream.closed:
        return "stream_must_be_open"
    opener = actor == stream.opener
    if cmd == "stream.close":
        return None if opener else "only_opener_can_close"
    k = f["request_id"]
    if cmd == "request.file":
        if not opener:
            return "only_opener_can_file"
        if stream.noted("request", k):
            return "request_id_must_be_new"
        return None
    if not stream.noted("request", k):
        return "request_must_exist"
    if cmd == "request.ask":
        p = f["preparer_id"]
        if not opener:
            return "only_opener_can_ask"
        if stream.decided(k):
            return "request_must_be_undecided"
        if p == stream.opener:
            return "preparer_must_not_be_the_opener"
        if ("preparer", k, p) in stream.notes:
            return "preparer_is_asked_once"
        return None
    if cmd == "request.prepare":
        if ("preparer", k, actor) not in stream.notes:
            return "only_asked_preparers_can_prepare"
        if stream.decided(k):
            return "request_must_be_undecided"
        if ("preparation", k, f["preparation_url"]) in stream.notes:
            return "preparations_must_be_unique"
        return None
    if cmd in ("request.complete", "request.decline"):
        if not opener:
            return "only_opener_can_decide"
        if stream.decided(k):
            return "request_is_decided_once"
        if cmd == "request.complete" and ("preparation", k, f["preparation_url"]) not in stream.notes:
            return "completion_must_name_a_preparation"
        return None
    raise AssertionError(cmd)


def notes_of(cmd: str, actor: str, f: dict):
    k = f.get("request_id")
    if cmd == "request.file":
        return [("request", k, f["kind"])]
    if cmd == "request.ask":
        return [("preparer", k, f["preparer_id"])]
    if cmd == "request.prepare":
        return [("preparation", k, f["preparation_url"])]
    if cmd == "request.complete":
        return [("completed", k, f["preparation_url"])]
    if cmd == "request.decline":
        return [("declined", k, "")]
    return []


class Rolodex(RuleBasedStateMachine):
    def __init__(self):
        super().__init__()
        self.engine = Engine([ENGINE])
        self.engine.start()
        self.streams = {sid: Stream(sid) for sid in STREAMS}
        self.steps = 0

    def teardown(self):
        self.engine.stop()

    # ---- one request: the engine against the model ----

    def send(self, actor: str, cmd: str, f: dict, fresh=None):
        fresh = fresh if fresh is not None else []
        sid = f["stream_id"]
        stream = self.streams[sid]
        want = judge(stream, actor, cmd, f, fresh)
        req = {"actor_id": actor, "command": dict(command=cmd, **f), "fresh": fresh}
        got = self.engine.decide(req)
        self.steps += 1
        if want == "malformed":
            assert got.get("error") == "malformed", (req, got)
            return got
        assert "error" not in got, (req, got)
        assert got["stream_id"] == sid and got["at"] == len(stream.events), (req, got, len(stream.events))
        if want is not None:
            assert got["accept"] is False and got["reason"] == want, (req, got, want)
            return got
        assert got["accept"] is True, (req, got, "model accepts")
        expect = {"event": EVENT_OF[cmd], "stream_id": sid, "actor_id": actor, "meta": f.get("meta")}
        expect.update({k: v for k, v in f.items() if k not in ("stream_id", "meta")})
        assert got["event"] == expect, (got["event"], expect)
        if cmd == "stream.close":
            stream.closed = True
        stream.notes.extend(notes_of(cmd, actor, f))
        stream.events.append(got["event"])
        return got

    # ---- the core ----

    @initialize(actor=principals, opens=st.sampled_from([(S,), (S, T), (S, T), ()]))
    def start(self, actor, opens):
        """Most runs start with a stream or two open, by one opener, so the layer's rules are reached early."""
        for sid in opens:
            self.open_stream(actor, sid, None, False)

    @rule(actor=principals, sid=st.sampled_from(STREAMS), meta=metas, wrong_fresh=st.booleans())
    def open_stream(self, actor, sid, meta, wrong_fresh):
        fresh = [] if wrong_fresh else [sid]
        stream = self.streams[sid]
        want = judge(stream, actor, "stream.open", {"stream_id": sid, "meta": meta}, fresh)
        req = {"actor_id": actor, "command": {"command": "stream.open", "proof_revision_url": PROOF_URL,
                                              **({"meta": meta} if meta is not None else {})}, "fresh": fresh}
        got = self.engine.decide(req)
        self.steps += 1
        if want == "malformed":
            assert got.get("error") == "malformed", (req, got)
            return
        if want is not None:
            assert got["accept"] is False and got["reason"] == want, (req, got, want)
            return
        assert got["accept"] is True and got["at"] == 0 and got["stream_id"] == sid, (req, got)
        assert got["event"] == {"event": "stream.opened", "stream_id": sid, "actor_id": actor, "meta": meta,
                                "proof_revision_url": PROOF_URL}, got["event"]
        stream.opened, stream.opener = True, actor
        stream.events.append(got["event"])

    @precondition(lambda self: self.steps > 15)
    @rule(actor=principals, sid=st.sampled_from(STREAMS), meta=metas, now=st.integers(0, 4))
    def close_stream(self, actor, sid, meta, now):
        if now:
            return                                   # a close ends a stream: try one on one draw in five
        f = {"stream_id": sid}
        if meta is not None:
            f["meta"] = meta
        self.send(actor, "stream.close", f)

    # ---- the layer ----
    # Each rule draws its stream, request, actor and URL mostly from what the stream already holds (its opener, the
    # requests filed, the preparers asked, the preparations published), so the deeper rules are reached, and
    # sometimes from anything at all.

    def pick(self, data, sid):
        s = self.streams[sid]
        filed = [n[1] for n in s.notes if n[0] == "request"]
        free = [k for k in REQUESTS if k not in filed]
        if s.opened and not s.closed and free and len(filed) < 2 and data.draw(st.booleans()):
            # an open stream with little on it: the opener files a request first
            k = data.draw(st.sampled_from(free))
            self.send(s.opener, "request.file", {"stream_id": sid, "request_id": k,
                                                 "kind": data.draw(st.sampled_from(KINDS))})
            filed.append(k)
        k = data.draw(st.sampled_from(filed) if filed and data.draw(st.integers(0, 3)) else requests)
        asked = [n[2] for n in s.notes if n[0] == "preparer" and n[1] == k]
        who = ([s.opener] if s.opener else []) + asked
        actor = data.draw(st.sampled_from(who) if who and data.draw(st.integers(0, 3)) else principals)
        return s, k, actor, asked

    def url(self, data, s, k):
        preps = [n[2] for n in s.notes if n[0] == "preparation" and n[1] == k]
        if preps and data.draw(st.booleans()):
            return data.draw(st.sampled_from(preps))
        return data.draw(st.sampled_from(BAD_URLS) if not data.draw(st.integers(0, 7)) else st.sampled_from(GOOD_URLS))

    @rule(sid=st.sampled_from(STREAMS), data=st.data(), kind=kinds, meta=metas,
          wrong_fresh=st.sampled_from([False] * 9 + [True]))
    def file(self, sid, data, kind, meta, wrong_fresh):
        s, _, actor, _ = self.pick(data, sid)
        k = data.draw(requests)
        f = {"stream_id": sid, "request_id": k, "kind": kind}
        if meta is not None:
            f["meta"] = meta
        self.send(actor, "request.file", f, [U("extra")] if wrong_fresh else [])

    @rule(sid=st.sampled_from(STREAMS), data=st.data(), meta=metas)
    def ask(self, sid, data, meta):
        s, k, actor, _ = self.pick(data, sid)
        others = [x for x in PRINCIPALS if x != s.opener]
        p = data.draw(st.sampled_from(others) if data.draw(st.integers(0, 4)) else principals)
        f = {"stream_id": sid, "request_id": k, "preparer_id": p}
        if meta is not None:
            f["meta"] = meta
        self.send(actor, "request.ask", f)

    @rule(sid=st.sampled_from(STREAMS), data=st.data(), meta=metas)
    def prepare(self, sid, data, meta):
        s, k, actor, asked = self.pick(data, sid)
        if asked and data.draw(st.integers(0, 2)):
            actor = data.draw(st.sampled_from(asked))
        f = {"stream_id": sid, "request_id": k, "preparation_url": self.url(data, s, k)}
        if meta is not None:
            f["meta"] = meta
        self.send(actor, "request.prepare", f)

    @rule(sid=st.sampled_from(STREAMS), data=st.data(), meta=metas)
    def complete(self, sid, data, meta):
        s, k, actor, _ = self.pick(data, sid)
        f = {"stream_id": sid, "request_id": k, "preparation_url": self.url(data, s, k)}
        if meta is not None:
            f["meta"] = meta
        self.send(actor, "request.complete", f)

    @rule(sid=st.sampled_from(STREAMS), data=st.data(), meta=metas)
    def decline(self, sid, data, meta):
        if data.draw(st.integers(0, 2)):
            return                                   # a decline ends a request: try one on one draw in three
        s, k, actor, _ = self.pick(data, sid)
        f = {"stream_id": sid, "request_id": k}
        if meta is not None:
            f["meta"] = meta
        self.send(actor, "request.decline", f)

    # Asking and preparing are the long middle of a request's life: they get more draws than the rest.
    ask_more = rule(sid=st.sampled_from(STREAMS), data=st.data(), meta=metas)(lambda self, sid, data, meta:
                                                                             Rolodex.ask(self, sid, data, meta))
    prepare_more = rule(sid=st.sampled_from(STREAMS), data=st.data(), meta=metas)(lambda self, sid, data, meta:
                                                                                 Rolodex.prepare(self, sid, data, meta))
    prepare_most = rule(sid=st.sampled_from(STREAMS), data=st.data(), meta=metas)(lambda self, sid, data, meta:
                                                                                 Rolodex.prepare(self, sid, data, meta))

    # ---- an acceptance property, exercised ----

    def undecided(self):
        return [(s, k) for s in self.streams.values() if s.opened and not s.closed
                for k in REQUESTS if s.noted("request", k) and not s.decided(k)]

    @precondition(lambda self: bool(self.undecided()))
    @rule(data=st.data())
    def the_opener_can_always_decide(self, data):
        """Whatever happened before: an undecided request on an open stream is the opener's to decide. It completes
        with any preparation published on it, and declines with none."""
        if data.draw(st.integers(0, 3)):
            return                                   # a decision ends a request: exercise it on one draw in four
        stream, k = data.draw(st.sampled_from(self.undecided()))
        preps = [n[2] for n in stream.notes if n[0] == "preparation" and n[1] == k]
        if preps and data.draw(st.booleans()):
            got = self.send(stream.opener, "request.complete", {"stream_id": stream.id, "request_id": k,
                                                                 "preparation_url": data.draw(st.sampled_from(preps))})
        else:
            got = self.send(stream.opener, "request.decline", {"stream_id": stream.id, "request_id": k})
        assert got["accept"] is True, ("the_opener_can_always_decide", got)

    # ---- the theorems, as invariants of the accepted log ----

    @invariant()
    def theorems_hold(self):
        for s in self.streams.values():
            if not s.opened:
                assert not s.events
                continue
            opener = s.opener
            filed, preparers, preparations, decided = set(), {}, {}, set()
            for e in s.events:
                name = e["event"]
                if name in ("stream.opened", "stream.closed"):
                    if name == "stream.closed":
                        assert e["actor_id"] == opener, "rolodex_close_by_opener"
                        assert e is s.events[-1], "rolodex_close_final"
                    continue
                k = e["request_id"]
                if name != "request.filed":
                    assert k in filed, "request_filed"
                assert k not in decided, "decision_final"
                if name == "request.filed":
                    assert e["actor_id"] == opener, "filed_by_opener"
                    assert k not in filed, "filed_once"
                    assert e["kind"] in KINDS
                    filed.add(k)
                elif name == "request.asked":
                    p = e["preparer_id"]
                    assert e["actor_id"] == opener, "asked_by_opener"
                    assert p != opener, "preparer_ne_opener"
                    assert p not in preparers.setdefault(k, set()), "asked_once"
                    preparers[k].add(p)
                elif name == "request.prepared":
                    assert e["actor_id"] in preparers.get(k, set()), "prepared_by_asked_preparer"
                    assert e["actor_id"] != opener, "preparer_ne_opener"
                    u = e["preparation_url"]
                    assert u not in preparations.setdefault(k, {}), "prepared_once"
                    preparations[k][u] = e["actor_id"]
                elif name == "request.completed":
                    assert e["actor_id"] == opener, "completed_by_opener"
                    b = preparations.get(k, {}).get(e["preparation_url"])
                    assert b is not None, "completion_names_a_preparation"
                    assert b in preparers.get(k, set()) and b != opener, "completion_preparer_ne_opener"
                    decided.add(k)
                elif name == "request.declined":
                    assert e["actor_id"] == opener, "declined_by_opener"
                    decided.add(k)
                else:
                    raise AssertionError(name)

    @invariant()
    def read_is_the_notes(self):
        for s in self.streams.values():
            got = self.engine.query({"query": "stream", "stream_id": s.id})
            assert got == s.read(), (got, s.read())


TestRolodex = Rolodex.TestCase
TestRolodex.settings = settings(max_examples=400, stateful_step_count=50, deadline=None, database=None,
                                suppress_health_check=[HealthCheck.too_slow])
