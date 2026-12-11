#!/usr/bin/env python3
# Copyright 2026 the Provenstream authors. Licensed under the MIT License. See LICENSE.
# SPDX-License-Identifier: MIT
"""Write the corpus's input sessions (`sessions/*.in.jsonl`), deterministically. `corpus/record` then runs each through
a fresh engine and seals the outputs; `corpus/replay` checks them byte for byte.

Each session's prefix names its engine: `core-*` the core's (`.lake/build/bin/core-engine`), `log-*`, `principals-*`,
`tasks-*`, `work-*`, `meeting-*`, `post-*`, `action-*`, `email-triage-and-reply-*`, `solochangecontrol-*`, `email-*`, `emailtriage-*`, `rolodex-*` and `login-*` the examples' (`examples/<name>`), `tower-*` the three-level
tower's (`tests/tower`). The `core-*`
sessions are also the stream interface's (`host/provenstream/interface/`, byte-identical copies): every engine must
answer them as the core does.

    python3 corpus/make_sessions.py           write every session
"""
import json, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
C40 = "4f1c2a9e0b7d3c6a5f8e1d2c3b4a59687f6e5d4c"
C64 = "9e107d9d372bb6826bd81d3542a419d6c1f2e3d4b5a697887766554433221100"
REPO = "https://git.example.org/acme/notebook"
URL = REPO + "/commit/" + C40                                    # the root package of a commit
TREE = REPO + "/tree/" + C40 + "/examples/tasks"                 # another package of the same commit
ANN, BEN, CY, DEE, EVE = ("a0000000-0000-4000-8000-000000000001", "b0000000-0000-4000-8000-000000000002",
                          "c0000000-0000-4000-8000-000000000003", "d0000000-0000-4000-8000-000000000004",
                          "e0000000-0000-4000-8000-000000000005")
S1, S2, S3, S4, S5 = ("50000000-0000-7000-8000-000000000001", "50000000-0000-7000-8000-000000000002",
                      "50000000-0000-7000-8000-000000000003", "50000000-0000-7000-8000-000000000004",
                      "50000000-0000-7000-8000-000000000005")
W1, W2, W3, W4, W5, W9 = ("70000000-0000-7000-8000-000000000001", "70000000-0000-7000-8000-000000000002",
                          "70000000-0000-7000-8000-000000000003", "70000000-0000-7000-8000-000000000004",
                          "70000000-0000-7000-8000-000000000005", "70000000-0000-7000-8000-000000000009")


def line(x):
    return json.dumps(x, ensure_ascii=False, separators=(",", ":"))


def req(actor, command, fresh=()):
    return {"actor_id": actor, "command": command, "fresh": list(fresh)}


def open_(actor, stream, url=URL, meta=None):
    c = {"command": "stream.open", "proof_revision_url": url}
    if meta is not None:
        c["meta"] = meta
    return req(actor, c, [stream])


def close(actor, stream, meta=None):
    c = {"command": "stream.close", "stream_id": stream}
    if meta is not None:
        c["meta"] = meta
    return req(actor, c)


def cmd(actor, name, stream, **kv):
    return req(actor, dict({"command": name, "stream_id": stream}, **kv))


def read(stream):
    return {"query": "stream", "stream_id": stream}


SCHEMA = {"query": "schema"}


def core_rules():
    """Every core rule refusing, in the order the rules are tried, and both commands accepted; reads and the schema."""
    return [
        close(ANN, S1),                                                          # stream_must_exist
        open_(ANN, S1, url=REPO + "/commit/4f1c2a9"),                           # revision_url_must_name_a_commit: 7 hex
        open_(ANN, S1, url=REPO + "/commit/" + C40.upper()),                     # ...: not lowercase
        open_(ANN, S1, url=REPO + "/tree/" + C40),                               # ...: a tree with no package
        open_(ANN, S1, url=REPO + "/tree/" + C40 + "/"),                         # ...: an empty package
        open_(ANN, S1, url=REPO + "/tree/" + C40 + "/examples//tasks"),          # ...: an empty segment
        open_(ANN, S1, url=REPO + "/tree/" + C40 + "/examples/../tasks"),        # ...: a `..` segment
        open_(ANN, S1, url=REPO + "/tree/" + C40 + "/./tasks"),                  # ...: a `.` segment
        open_(ANN, S1, url=REPO + "/tree/" + C40 + "/examples/tasks~1"),        # ...: a character not in [A-Za-z0-9._-]
        open_(ANN, S1, url="https://git.example.org/tree/" + C40 + "/tasks"),    # ...: no repository path
        open_(ANN, S1, url="git.example.org/acme/notebook/commit/" + C40),       # ...: no scheme
        open_(ANN, S1, url=REPO + "/commit/" + C40 + " "),                       # ...: whitespace
        open_(ANN, S1, meta="the first stream"),                                 # accepted
        open_(DEE, S1),                                                          # stream_id_must_be_new
        open_(DEE, S1, url=REPO + "/commit/4f1c2a9"),                            # stream_id_must_be_new: tried first
        open_(ANN, S2) | {"fresh": []},                                          # fresh_ids_must_match_the_command
        open_(ANN, S2) | {"fresh": [S2, S3]},                                    # fresh_ids_must_match_the_command
        close(ANN, S1) | {"fresh": [S2]},                                        # fresh_ids_must_match_the_command
        open_(BEN, S2, url=TREE),                                                # accepted: a package of the commit
        open_(CY, S3, url="https://git.example.org/acme/notebook.git#" + C64),   # accepted: `#`, a SHA-256 commit
        open_(DEE, S4, url="ssh+git://git.example.org/acme/notebook@" + C40),    # accepted: `@`
        open_(EVE, S5, url=REPO + "/tree/" + C40 + "/proofs/v1.2_rc-3/Main"),    # accepted: every segment character
        read(S1),
        close(BEN, S1),                                                          # only_opener_can_close
        close(CY, S1, meta="closing someone else's stream"),                     # only_opener_can_close
        close(ANN, S2),                                                          # only_opener_can_close: S2 is BEN's
        close(ANN, S1, meta="done"),                                             # accepted
        close(ANN, S1),                                                          # stream_must_be_open
        close(BEN, S1),                                                          # stream_must_be_open: tried first
        open_(EVE, S1),                                                          # stream_id_must_be_new: never reopened
        close(BEN, S2),                                                          # accepted: by its opener
        read(S1),
        read(S2),
        read(S3),
        read("50000000-0000-7000-8000-000000000006"),                            # stream_must_exist
        SCHEMA,
    ]


def malformed(cmd_name):
    """Lines no engine decides: not JSON, not a request, not of its form; and the cache messages' malformed forms."""
    return [
        "not json",
        "[1,2]",
        line({"actor_id": ANN, "command": {"command": cmd_name, "stream_id": S1}}),                     # no fresh
        line({"actor_id": ANN, "command": {"command": "nope", "stream_id": S1}, "fresh": []}),
        line({"actor_id": "ANN", "command": {"command": "stream.close", "stream_id": S1}, "fresh": []}),
        line({"actor_id": ANN.upper(), "command": {"command": "stream.close", "stream_id": S1}, "fresh": []}),
        line({"actor_id": 1, "command": {"command": "stream.close", "stream_id": S1}, "fresh": []}),
        line({"command": {"command": "stream.close", "stream_id": S1}, "fresh": []}),                   # no actor_id
        line({"caller": {"principal": ANN}, "command": {"command": "stream.close", "stream_id": S1}, "fresh": []}),
        line({"actor_id": ANN, "command": {"command": "stream.close", "stream": S1}, "fresh": []}),     # `stream`
        line({"actor_id": ANN, "command": {"command": "stream.close"}, "fresh": []}),
        line({"actor_id": ANN, "command": {"command": "stream.close", "stream_id": S1, "actor_id": BEN},
              "fresh": []}),
        line({"actor_id": ANN, "command": {"command": "stream.close", "stream_id": S1, "meta": "a\u0001b"},
              "fresh": []}),
        line({"actor_id": ANN, "command": {"command": "stream.close", "stream_id": S1, "meta": 7}, "fresh": []}),
        line({"actor_id": ANN, "command": {"command": "stream.close", "stream_id": S1, "meta": "x" * 4097},
              "fresh": []}),
        line({"actor_id": ANN, "command": {"command": "stream.open", "proof_revision_url": URL, "stream_id": S1},
              "fresh": [S1]}),                                                                          # minted
        line({"actor_id": ANN, "command": {"command": "stream.open"}, "fresh": [S1]}),
        line({"actor_id": ANN, "command": {"command": "stream.open", "proof_revision_url": 7}, "fresh": [S1]}),
        line({"actor_id": ANN, "command": {"command": "stream.open", "proof_revision_url": URL}, "fresh": ["s1"]}),
        line({"actor_id": ANN, "command": {"command": "stream.open", "proof_revision_url": URL,
              "actor_kind": "person"}, "fresh": [S1]}),                                                 # no kinds
        line({"actor_id": ANN, "command": "stream.close", "fresh": []}),
        line({"sync": {"stream_id": S1}}),
        line({"load": {"stream_id": S1, "k": 0}}),
        line({"sync": {"stream": S1, "from": 0, "rows": []}}),                                      # `stream`
        line({"query": "stream"}),
        line({"query": "nothing"}),
        "",
        "   ",
        line({"actor_id": ANN, "command": {"command": "stream.close", "stream_id": S1}, "fresh": [], "extra": 1}),
    ]


def write(name, items):
    path = os.path.join(HERE, "sessions", name + ".in.jsonl")
    with open(path, "w", encoding="utf-8") as f:
        for it in items:
            f.write((it if isinstance(it, str) else line(it)) + "\n")
    print("wrote", os.path.relpath(path, HERE))


def engine_events(engine, requests):
    """The events a fresh engine accepts for these requests, in order (to build the cache session's stored rows)."""
    import subprocess
    out = subprocess.run([engine], input="".join(line(r) + "\n" for r in requests), capture_output=True, text=True,
                         check=True).stdout.splitlines()[1:]
    rows = []
    for r, o in zip(requests, out):
        a = json.loads(o)
        if a.get("accept"):
            rows.append({"request": r, "event": a["event"]})
    return rows


def core_cache(engine):
    """sync, snapshot, drop, check and every outcome of each, on the core's engine."""
    rows = engine_events(engine, [open_(ANN, S1), close(ANN, S1, meta="done")])
    rows2 = engine_events(engine, [open_(BEN, S2, url=TREE), close(BEN, S2)])
    assert len(rows) == 2 and len(rows2) == 2, (rows, rows2)
    # the close's event with another actor: not the translation of its request
    forged = dict(rows[1], event=dict(rows[1]["event"], actor_id=BEN))
    # a close by someone other than the opener, request and event agreeing: translated, but not Valid
    by_ben = {"request": dict(rows[1]["request"], actor_id=BEN), "event": dict(rows[1]["event"], actor_id=BEN)}
    return [
        read(S1),                                                     # stream_must_exist: nothing held
        {"sync": {"stream_id": S1, "from": 0, "rows": []}},              # an empty sync creates nothing
        read(S1),
        {"sync": {"stream_id": S1, "from": 1, "rows": rows[:1]}},        # out_of_sync
        {"sync": {"stream_id": S1, "from": 0, "rows": [rows[0], forged]}},  # refused: not the translation
        {"sync": {"stream_id": S1, "from": 0, "rows": [rows[1]]}},       # refused: stream_must_exist
        {"sync": {"stream_id": S1, "from": 0, "rows": [rows[0], by_ben]}},  # refused: only_opener_can_close
        {"sync": {"stream_id": S1, "from": 0, "rows": rows[:1]}},        # synced
        {"snapshot": S1},
        read(S1),
        open_(BEN, S1),                                               # decided at 1: stream_id_must_be_new
        close(BEN, S1),                                               # decided at 1: only_opener_can_close
        {"sync": {"stream_id": S2, "from": 0, "rows": rows2[:1]}},       # synced
        {"sync": {"stream_id": S2, "from": 1, "rows": rows2[1:]}},       # synced: from where the engine is
        {"sync": {"stream_id": S2, "from": 1, "rows": rows2[1:]}},       # out_of_sync: the engine is at 2
        close(BEN, S2),                                               # stream_must_be_open at 2
        {"drop": S1},
        read(S1),
        {"check": {"stream_id": S1, "rows": rows}},                      # the audit path
        {"check": {"stream_id": S1, "rows": [rows[1]]}},                 # refused: stream_must_exist
        {"check": {"stream_id": S1, "rows": [rows[0], by_ben]}},         # refused: only_opener_can_close
        {"check": {"stream_id": S1, "rows": [rows[0], forged]}},         # refused: not the translation
        {"check": {"stream_id": S2, "rows": rows}},                      # rows of another stream
        {"sync": {"stream_id": S1, "from": 0, "rows": rows}},
        close(ANN, S1),                                               # stream_must_be_open at 2
        read(S1),
    ]


def log_rules():
    """The log layer: its one rule refusing, the core's admission on its events, and log.append accepted."""
    def append(actor, stream, text, **kv):
        return cmd(actor, "log.append", stream, text=text, **kv)
    return [
        append(ANN, S1, "before the stream"),                        # stream_must_exist (admission)
        open_(ANN, S1, url=REPO + "/tree/" + C40 + "/examples/log", meta="a notebook"),
        append(ANN, S1, "first entry", meta="2026-10-30"),           # accepted
        append(BEN, S1, "an entry by someone else"),                 # only_opener_can_append
        append(ANN, S1, "Grüße, 世界: \"quoted\" and \\ backslash"),  # accepted: any text
        append(ANN, S1, ""),                                         # accepted: an empty text
        open_(BEN, S2, url=REPO + "/tree/" + C40 + "/examples/log"),
        append(ANN, S2, "in BEN's notebook"),                        # only_opener_can_append: S2 is BEN's
        append(BEN, S2, "BEN's own entry"),                          # accepted
        append(ANN, S1, "line\nbreak\ttab"),                         # accepted: a text may hold control characters
        append(ANN, S1, "a\u0000b"),                                  # malformed: only U+0000 is refused in a text
        read(S1),
        close(BEN, S1),                                              # only_opener_can_close
        close(ANN, S1),                                              # accepted
        append(ANN, S1, "after the close"),                          # stream_must_be_open (admission)
        read(S1),
        SCHEMA,
    ]


def principals_rules():
    """The principals layer: every rule refusing, in order where two fail, and every command accepted."""
    def invite(actor, stream, p):
        return cmd(actor, "principal.invite", stream, principal_id=p)

    def promote(actor, stream, p):
        return cmd(actor, "principal.promote", stream, principal_id=p)

    def summon(actor, stream, p, **kv):
        return cmd(actor, "principal.summon", stream, principal_id=p, **kv)
    purl = REPO + "/tree/" + C40 + "/examples/principals"
    return [
        invite(ANN, S1, BEN),                                        # stream_must_exist (admission)
        open_(ANN, S1, url=purl),                                    # ANN, the opener: the first admin
        invite(BEN, S1, CY),                                         # only_admins_can_invite: BEN is nobody here
        invite(ANN, S1, ANN),                                        # principal_must_be_new: the opener
        invite(ANN, S1, BEN),                                        # accepted: BEN, a person
        invite(ANN, S1, BEN),                                        # principal_must_be_new: invited
        invite(BEN, S1, DEE),                                        # only_admins_can_invite: invited, not promoted
        summon(BEN, S1, CY),                                         # only_admins_can_summon
        promote(BEN, S1, BEN),                                       # only_admins_can_promote
        summon(ANN, S1, CY, meta="the build agent"),                 # accepted: CY, an agent
        summon(ANN, S1, BEN),                                        # principal_must_be_new: invited
        invite(ANN, S1, CY),                                         # principal_must_be_new: summoned
        summon(ANN, S1, CY),                                         # principal_must_be_new: summoned
        summon(ANN, S1, ANN),                                        # principal_must_be_new: the opener
        promote(ANN, S1, CY),                                        # principal_must_be_invited: an agent
        promote(ANN, S1, DEE),                                       # principal_must_be_invited: never declared
        promote(ANN, S1, ANN),                                       # principal_must_be_invited: the opener
        promote(ANN, S1, BEN),                                       # accepted: BEN, an admin
        promote(ANN, S1, BEN),                                       # principal_is_promoted_once
        invite(BEN, S1, DEE),                                        # accepted: by a promoted admin
        promote(BEN, S1, DEE),                                       # accepted: by a promoted admin
        summon(DEE, S1, EVE),                                        # accepted
        promote(CY, S1, DEE),                                        # only_admins_can_promote: tried first
        invite(CY, S1, EVE),                                         # only_admins_can_invite: tried first
        promote(DEE, S1, EVE),                                       # principal_must_be_invited: an agent
        open_(BEN, S2, url=purl),
        invite(ANN, S2, CY),                                         # only_admins_can_invite: roles are per stream
        summon(BEN, S2, ANN),                                        # accepted: ANN, an agent in S2
        read(S1),
        close(BEN, S1),                                              # only_opener_can_close: an admin is not the opener
        close(ANN, S1),                                              # accepted
        invite(ANN, S1, EVE),                                        # stream_must_be_open (admission)
        promote(BEN, S1, DEE),                                       # stream_must_be_open: tried first
        read(S1),
        read(S2),
        SCHEMA,
    ]


def task(actor, name, stream, k, **kv):
    return cmd(actor, name, stream, task_id=k, **kv)


def tasks_commands(stream):
    """Task and review commands on `stream`: `t(actor, name, task_id, **params)`."""
    return lambda actor, name, k, **kv: task(actor, name, stream, k, **kv)


def tasks_rules():
    """The tasks layer: every layer rule refusing, in order where two fail, the core's admission on its events, and
    every command accepted. A parent is named by its own task_id, a task of the same stream (`parent_task_must_exist`:
    not an unknown id, not the stream's, not the task's own, not a task of another stream)."""
    t = tasks_commands(S1)
    t2 = tasks_commands(S2)
    return [
        t(ANN, "task.open", W1),                                     # stream_must_exist (admission)
        open_(ANN, S1, url=TREE),                                    # at 0
        t(BEN, "task.open", W1),                                     # only_opener_can_open_tasks
        t(ANN, "task.open", W1, meta="write the spec"),              # accepted, at 1
        t(ANN, "task.open", W1),                                     # task_id_must_be_new
        t(BEN, "task.open", W1),                                     # only_opener_can_open_tasks: tried first
        t(ANN, "task.open", W2, parent_task_id=W9),                  # parent_task_must_exist: no task W9
        t(BEN, "task.open", W2, parent_task_id=W9),                  # only_opener_can_open_tasks: tried first
        t(ANN, "task.open", W2, parent_task_id=S1),                  # parent_task_must_exist: the stream is no task
        t(ANN, "task.open", W2, parent_task_id=W2),                  # parent_task_must_exist: not its own parent
        t(ANN, "task.open", W1, parent_task_id=W9),                  # task_id_must_be_new: tried first
        t(ANN, "task.open", W2, parent_task_id=W1, meta="a child of W1"),  # accepted: a child task, at 2
        t(ANN, "task.open", W3, parent_task_id=None),                # accepted: no parent, at 3
        t(ANN, "task.open", W4),                                     # accepted, at 4
        t(BEN, "task.assign", W1, assignee_id=CY),                   # only_opener_can_assign
        t(ANN, "task.assign", W9, assignee_id=CY),                   # task_must_exist
        t(BEN, "task.assign", W9, assignee_id=CY),                   # only_opener_can_assign: tried first
        t(ANN, "task.assign", W1, assignee_id=CY, meta="CY writes it"),  # accepted, at 5
        t(ANN, "task.assign", W1, assignee_id=DEE),                  # task_is_assigned_once
        t(ANN, "task.assign", W1, assignee_id=CY),                   # task_is_assigned_once: even to the same one
        t(ANN, "task.assign", W2, assignee_id=ANN),                  # accepted: the opener to itself, at 6
        t(ANN, "task.assign", W4, assignee_id=BEN),                  # accepted, at 7
        t(CY, "task.complete", W9),                                  # task_must_exist
        t(CY, "task.complete", W3),                                  # only_assignee_can_finish: unassigned
        t(ANN, "task.complete", W3),                                 # only_assignee_can_finish: the opener, unassigned
        t(DEE, "task.complete", W1),                                 # only_assignee_can_finish
        t(ANN, "task.complete", W1),                                 # only_assignee_can_finish: the opener
        t(BEN, "task.complete", W1),                                 # only_assignee_can_finish: another's assignee
        t(CY, "task.complete", W1, meta="written"),                  # accepted, at 8
        t(CY, "task.complete", W1),                                  # task_is_completed_once
        t(ANN, "task.complete", W2),                                 # accepted: the opener, assigned to itself, at 9
        t(ANN, "task.open", W9, parent_task_id=W1),                  # accepted: a child of a completed task, at 10
        open_(ANN, S2, url=TREE),                                    # another stream, at 0 of S2
        t2(ANN, "task.open", W5),                                    # accepted, at 1 of S2
        t(ANN, "task.open", W5, parent_task_id=W5),                  # parent_task_must_exist: W5 is S2's, not S1's
        t2(ANN, "task.open", W3, parent_task_id=W1),                 # parent_task_must_exist: W1 is S1's, not S2's
        t2(ANN, "task.open", W4, parent_task_id=W5),                 # accepted: a child of W5, at 2 of S2
        read(S2),
        read(S1),
        close(BEN, S1),                                              # only_opener_can_close
        close(ANN, S1),                                              # accepted: W3 and W4 not completed
        t(ANN, "task.open", W9),                                     # stream_must_be_open (admission)
        t(BEN, "task.complete", W4),                                 # stream_must_be_open
        read(S1),
        SCHEMA,
    ]


def tasks_malformed():
    """The core's malformed lines on a task command, then the task commands' own."""
    t = tasks_commands(S1)
    return malformed("task.open") + [line(x) for x in [
        t(ANN, "task.open", W2, parent_task_id=1),                   # a parent is its task_id, not a seq
        t(ANN, "task.open", W2, parent_task_id="1"),                 # not a UUID
        t(ANN, "task.open", W2, parent_task_id="W1"),
        t(ANN, "task.open", W2, parent_task_id="A" + W1[1:]),            # not canonical: uppercase
        t(ANN, "task.open", W2, parent_task_id=[W1]),
        t(ANN, "task.open", "W2"),
        cmd(ANN, "task.open", S1),                                   # no task_id
        t(ANN, "task.assign", W1),                                   # no assignee_id
        t(ANN, "task.assign", W1, assignee_id="CY"),
        t(ANN, "task.assign", W1, principal=CY),                     # not the name of the field
        t(ANN, "task.complete", W1, assignee_id=CY),
        t(ANN, "task.done", W1),                                     # not a command (now task.complete)
        t(ANN, "task.open", W2, ref=1),                              # not the name of the field (now parent_task_id)
    ]]


def work_commands(stream):
    """Work commands on `stream`: `w(actor, name, work_id, **params)`."""
    return lambda actor, name, k, **kv: cmd(actor, name, stream, work_id=k, **kv)


def work_rules():
    """The work layer: every layer rule refusing, in order where two fail, the core's admission on its events, and
    every command accepted. The opener creates and assigns (to itself too); the assignee asks preparers other than
    itself, each once, and decides once; the asked reply once; nothing about a decided item is accepted."""
    wurl = REPO + "/tree/" + C40 + "/examples/work"
    w = work_commands(S1)
    return [
        w(ANN, "work.create", W1),                                   # stream_must_exist (admission)
        open_(ANN, S1, url=wurl),                                    # at 0
        w(BEN, "work.create", W1),                                   # only_opener_can_create
        w(ANN, "work.create", W1, meta="write the brief"),           # accepted, at 1
        w(ANN, "work.create", W1),                                   # work_id_must_be_new
        w(BEN, "work.create", W1),                                   # only_opener_can_create: tried first
        w(BEN, "work.assign", W1, assignee_id=BEN),                  # only_opener_can_assign
        w(ANN, "work.assign", W9, assignee_id=BEN),                  # work_must_exist
        w(BEN, "work.ask", W1, preparer_id=CY),                      # only_assignee_can_ask: unassigned
        w(BEN, "work.complete", W1),                                 # only_assignee_can_decide: unassigned
        w(ANN, "work.assign", W1, assignee_id=BEN, meta="BEN runs it"),  # accepted, at 2
        w(ANN, "work.assign", W1, assignee_id=CY),                   # work_is_assigned_once
        w(ANN, "work.assign", W1, assignee_id=BEN),                  # work_is_assigned_once: even to the same one
        w(ANN, "work.ask", W1, preparer_id=CY),                      # only_assignee_can_ask: the opener
        w(BEN, "work.ask", W9, preparer_id=CY),                      # work_must_exist
        w(BEN, "work.ask", W1, preparer_id=BEN),                     # preparer_must_not_be_the_assignee
        w(CY, "work.reply", W1),                                     # only_asked_preparers_can_reply: not asked
        w(BEN, "work.ask", W1, preparer_id=CY, meta="please prepare"),  # accepted, at 3
        w(BEN, "work.ask", W1, preparer_id=CY),                      # preparer_is_asked_once
        w(BEN, "work.ask", W1, preparer_id=DEE),                     # accepted: any number of preparers, at 4
        w(BEN, "work.ask", W1, preparer_id=ANN),                     # accepted: the opener may prepare, at 5
        w(DEE, "work.reply", W9),                                    # work_must_exist
        w(BEN, "work.reply", W1),                                    # only_asked_preparers_can_reply: the assignee
        w(CY, "work.reply", W1, meta="https://example.org/preparations/cy"),  # accepted, at 6
        w(CY, "work.reply", W1),                                     # preparer_replies_once
        w(CY, "work.complete", W1),                                  # only_assignee_can_decide: a preparer
        w(ANN, "work.cancel", W1),                                   # only_assignee_can_decide: the opener
        w(BEN, "work.complete", W9),                                 # work_must_exist
        w(BEN, "work.cancel", W9),                                   # work_must_exist
        w(BEN, "work.complete", W1, meta="done"),                    # accepted, at 7
        w(BEN, "work.complete", W1),                                 # work_is_decided_once
        w(BEN, "work.cancel", W1),                                   # work_is_decided_once
        w(BEN, "work.ask", W1, preparer_id=EVE),                     # work_must_be_undecided
        w(DEE, "work.reply", W1),                                    # work_must_be_undecided: asked, never replied
        w(ANN, "work.create", W2),                                   # accepted, at 8
        w(ANN, "work.assign", W2, assignee_id=ANN),                  # accepted: the opener to itself, at 9
        w(ANN, "work.cancel", W2, meta="won't be done"),             # accepted: cancelled, nobody asked, at 10
        w(ANN, "work.complete", W2),                                 # work_is_decided_once
        w(ANN, "work.create", W3),                                   # accepted, at 11
        w(ANN, "work.assign", W3, assignee_id=BEN),                  # accepted, at 12
        w(BEN, "work.complete", W3),                                 # accepted: completed, no preparer, at 13
        read(S1),
        close(BEN, S1),                                              # only_opener_can_close
        close(ANN, S1),                                              # accepted, at 14
        w(ANN, "work.create", W4),                                   # stream_must_be_open (admission)
        read(S1),
        SCHEMA,
    ]


def work_malformed():
    """The core's malformed lines on a work command, then the work commands' own."""
    w = work_commands(S1)
    return malformed("work.create") + [line(x) for x in [
        w(ANN, "work.create", "W1"),                                 # not a UUID
        w(ANN, "work.create", "A" + W1[1:]),                         # not canonical: uppercase
        cmd(ANN, "work.create", S1),                                 # no work_id
        w(ANN, "work.assign", W1),                                   # no assignee_id
        w(ANN, "work.assign", W1, assignee_id="BEN"),
        w(BEN, "work.ask", W1),                                      # no preparer_id
        w(BEN, "work.ask", W1, preparer_id=5),
        w(BEN, "work.ask", W1, principal=CY),                        # not the name of the field
        w(CY, "work.reply", W1, preparer_id=CY),                     # not a field of reply
        w(BEN, "work.complete", W1, assignee_id=BEN),                # not a field of complete
        w(BEN, "work.review", W1, preparer_id=CY),                   # not a command
        cmd(ANN, "task.open", S1, task_id=W1),                       # another layer's command
    ]]


def meeting_commands(stream):
    """Meeting commands on `stream`: `m(actor, name, meeting_id, **params)`."""
    return lambda actor, name, k, **kv: cmd(actor, name, stream, meeting_id=k, **kv)


def meeting_rules():
    """The meeting layer: every layer rule refusing, the core's admission on its events, and every command accepted."""
    murl = REPO + "/tree/" + C40 + "/examples/meeting"
    m = meeting_commands(S1)
    pin = "https://files.example.org/b/" + C64 + "#sha256=" + C64 + "&name=final.ics"
    pin2 = "https://files.example.org/b/" + C64[::-1] + "#sha256=" + C64[::-1] + "&name=final.ics"
    screen, screen2 = "https://files.example.org/screen-1.svg", "https://files.example.org/screen-2.svg"
    draft, draft2 = "https://files.example.org/read-1.md", "https://files.example.org/read-2.txt"
    acct = "gcal:ann@example.org"
    return [
        m(ANN, "meeting.create", W1),                                # stream_must_exist (admission)
        open_(ANN, S1, url=murl),                                    # accepted, at 0
        m(BEN, "meeting.create", W1),                                # only_opener_can_create
        m(ANN, "meeting.create", W1, meta="lunch with Ben"),         # accepted, at 1
        m(ANN, "meeting.create", W1),                                # meeting_id_must_be_new
        m(ANN, "meeting.solicit", W9, drafter_id=BEN),               # meeting_must_exist
        m(CY, "meeting.solicit", W1, drafter_id=BEN),                # only_opener_can_solicit
        m(ANN, "meeting.solicit", W1, drafter_id=ANN),               # drafter_must_not_be_the_opener
        m(BEN, "meeting.draft", W1, draft_url=draft),                # only_solicited_drafters_can_draft
        m(ANN, "meeting.solicit", W1, drafter_id=BEN),               # accepted, at 2
        m(ANN, "meeting.solicit", W1, drafter_id=BEN),               # drafter_is_solicited_once
        m(BEN, "meeting.draft", W1, draft_url=draft),                # accepted: any text file, at 3
        m(BEN, "meeting.draft", W1, draft_url=draft),                # urls_must_be_unique
        m(BEN, "meeting.draft", W1, draft_url=draft2),               # accepted: as often as it likes, at 4
        m(BEN, "meeting.compose", W1, composed_url=pin, account=acct, screen_url=screen),  # composer_must_not_be_a_drafter
        m(ANN, "meeting.compose", W1, composed_url=pin, account=acct, screen_url=screen),  # composer_must_not_be_the_opener
        m(CY, "meeting.compose", W1, composed_url="https://files.example.org/final.ics", account=acct, screen_url=screen),  # composed_url_must_be_pinned
        m(ANN, "meeting.send", W1, sent_url=pin),                    # sent_must_be_the_latest_composed: none yet
        m(CY, "meeting.compose", W1, composed_url=pin, account=acct, screen_url=screen),  # accepted, at 5
        m(ANN, "meeting.solicit", W1, drafter_id=CY),                # drafter_must_not_be_a_composer
        m(ANN, "meeting.solicit", W1, drafter_id=DEE),               # meeting_must_not_be_composed
        m(BEN, "meeting.draft", W1, draft_url="https://files.example.org/read-3.md"),  # meeting_must_not_be_composed
        m(CY, "meeting.compose", W1, composed_url=pin2, account=acct, screen_url=screen2),  # accepted: a revision, at 6
        m(ANN, "meeting.send", W1, sent_url=pin),                    # sent_must_be_the_latest_composed: an older one
        m(BEN, "meeting.send", W1, sent_url=pin2),                   # only_opener_can_decide
        m(ANN, "meeting.send", W1, sent_url=pin2, meta="send it"),   # accepted, at 7
        m(ANN, "meeting.send", W1, sent_url=pin2),                   # meeting_is_decided_once
        m(ANN, "meeting.discard", W1),                               # meeting_is_decided_once
        m(ANN, "meeting.solicit", W1, drafter_id=EVE),               # meeting_must_not_be_composed: tried first
        m(CY, "meeting.compose", W1, composed_url=pin + "x.ics", account=acct, screen_url=screen),  # meeting_must_be_undecided
        m(ANN, "meeting.create", W2),                                # accepted, at 8
        m(BEN, "meeting.discard", W2),                               # only_opener_can_decide
        m(ANN, "meeting.discard", W2, meta="not needed"),            # accepted, at 9
        m(ANN, "meeting.solicit", W2, drafter_id=BEN),               # meeting_must_be_undecided
        read(S1),
        close(ANN, S1),                                              # accepted, at 10
        m(ANN, "meeting.create", W3),                                # stream_must_be_open (admission)
        SCHEMA,
    ]


def action_rules():
    """The action layer: every layer rule refusing, the core's admission on its events, and every command accepted."""
    murl = REPO + "/tree/" + C40 + "/examples/action"
    pin = "https://files.example.org/b/" + C64 + "#sha256=" + C64 + "&name=context.json"
    def a(actor, name, k, **kv):
        return cmd(actor, name, S1, action_id=k, **kv)
    def ev(actor, k, mode="readonly"):
        return a(actor, "action.evaluate", k, context_url=pin, mode=mode)
    return [
        ev(BEN, W1),                                                  # stream_must_exist (admission)
        open_(ANN, S1, url=murl),                                     # accepted, at 0
        cmd(BEN, "evaluator.name", S1, evaluator_id=CY),              # only_opener_can_name_evaluators
        cmd(ANN, "evaluator.name", S1, evaluator_id=ANN),             # evaluator_must_not_be_the_opener
        cmd(ANN, "evaluator.name", S1, evaluator_id=CY),              # accepted, at 1
        cmd(ANN, "evaluator.name", S1, evaluator_id=CY),              # evaluator_is_named_once
        a(CY, "action.approve", W1),                                  # action_must_exist
        a(BEN, "action.evaluate", W1, context_url="https://files.example.org/c.json", mode="readonly"),  # context_url_must_be_pinned
        ev(BEN, W1),                                                  # accepted, at 2
        ev(BEN, W1),                                                  # action_id_must_be_new
        a(BEN, "action.approve", W1),                                 # only_opener_or_evaluator_can_answer
        a(CY, "action.approve", W1, meta="score 120"),                # accepted, at 3
        a(ANN, "action.reject", W1),                                  # action_is_answered_once
        ev(BEN, W2, mode="action_allowed"),                           # accepted, at 4
        a(CY, "action.reject", W2, meta="completes the task"),        # accepted, at 5
        a(DEE, "action.override", W2),                                # only_overriders_can_override
        cmd(ANN, "overrider.name", S1, overrider_id=DEE),             # accepted
        a(DEE, "action.override", W2, meta="code typed"),             # accepted
        a(DEE, "action.override", W2),                                # action_is_overridden_once
        ev(CY, W9),                                                   # accepted, at 6
        a(CY, "action.approve", W9),                                  # asker_must_not_answer
        a(ANN, "action.reject", W9, meta="no"),                       # accepted, at 7
        a(CY, "action.record", W1, outcome="done", result_url=pin),   # only_the_asker_records
        a(BEN, "action.record", W1, outcome="done", result_url="https://files.example.org/r.json"),  # result_url_must_be_pinned
        a(BEN, "action.record", W1, outcome="done", result_url=pin),  # accepted, at 8
        a(BEN, "action.record", W1, outcome="done", result_url=pin),  # action_is_recorded_once
        a(CY, "action.record", W9, outcome="done", result_url=pin),   # an_attempt_must_be_allowed
        a(CY, "action.record", W9, outcome="not_run", result_url=pin),  # accepted, at 9
    ]


def post_commands(stream):
    """Post commands on `stream`: `m(actor, name, post_id, **params)`."""
    return lambda actor, name, k, **kv: cmd(actor, name, stream, post_id=k, **kv)


def post_rules():
    """The post layer: every layer rule refusing, the core's admission on its events, and every command accepted."""
    murl = REPO + "/tree/" + C40 + "/examples/post"
    m = post_commands(S1)
    pin = "https://files.example.org/b/" + C64 + "#sha256=" + C64 + "&name=final.activity.json"
    pin2 = "https://files.example.org/b/" + C64[::-1] + "#sha256=" + C64[::-1] + "&name=final.activity.json"
    screen, screen2 = "https://files.example.org/screen-1.svg", "https://files.example.org/screen-2.svg"
    draft, draft2 = "https://files.example.org/read-1.md", "https://files.example.org/read-2.txt"
    acct = "ann.example.org"
    return [
        m(ANN, "post.create", W1),                                # stream_must_exist (admission)
        open_(ANN, S1, url=murl),                                    # accepted, at 0
        m(BEN, "post.create", W1),                                # only_opener_can_create
        m(ANN, "post.create", W1, meta="a reply to Ben"),         # accepted, at 1
        m(ANN, "post.create", W1),                                # post_id_must_be_new
        m(ANN, "post.solicit", W9, drafter_id=BEN),               # post_must_exist
        m(CY, "post.solicit", W1, drafter_id=BEN),                # only_opener_can_solicit
        m(ANN, "post.solicit", W1, drafter_id=ANN),               # drafter_must_not_be_the_opener
        m(BEN, "post.draft", W1, draft_url=draft),                # only_solicited_drafters_can_draft
        m(ANN, "post.solicit", W1, drafter_id=BEN),               # accepted, at 2
        m(ANN, "post.solicit", W1, drafter_id=BEN),               # drafter_is_solicited_once
        m(BEN, "post.draft", W1, draft_url=draft),                # accepted: any text file, at 3
        m(BEN, "post.draft", W1, draft_url=draft),                # urls_must_be_unique
        m(BEN, "post.draft", W1, draft_url=draft2),               # accepted: as often as it likes, at 4
        m(BEN, "post.compose", W1, composed_url=pin, account=acct, screen_url=screen),  # composer_must_not_be_a_drafter
        m(ANN, "post.compose", W1, composed_url=pin, account=acct, screen_url=screen),  # composer_must_not_be_the_opener
        m(CY, "post.compose", W1, composed_url="https://files.example.org/final.activity.json", account=acct, screen_url=screen),  # composed_url_must_be_pinned
        m(ANN, "post.send", W1, sent_url=pin),                    # sent_must_be_the_latest_composed: none yet
        m(CY, "post.compose", W1, composed_url=pin, account=acct, screen_url=screen),  # accepted, at 5
        m(ANN, "post.solicit", W1, drafter_id=CY),                # drafter_must_not_be_a_composer
        m(ANN, "post.solicit", W1, drafter_id=DEE),               # post_must_not_be_composed
        m(BEN, "post.draft", W1, draft_url="https://files.example.org/read-3.md"),  # post_must_not_be_composed
        m(CY, "post.compose", W1, composed_url=pin2, account=acct, screen_url=screen2),  # accepted: a revision, at 6
        m(ANN, "post.send", W1, sent_url=pin),                    # sent_must_be_the_latest_composed: an older one
        m(BEN, "post.send", W1, sent_url=pin2),                   # only_opener_can_decide
        m(ANN, "post.send", W1, sent_url=pin2, meta="send it"),   # accepted, at 7
        m(ANN, "post.send", W1, sent_url=pin2),                   # post_is_decided_once
        m(ANN, "post.discard", W1),                               # post_is_decided_once
        m(ANN, "post.solicit", W1, drafter_id=EVE),               # post_must_not_be_composed: tried first
        m(CY, "post.compose", W1, composed_url=pin + "x.activity.json", account=acct, screen_url=screen),  # post_must_be_undecided
        m(ANN, "post.create", W2),                                # accepted, at 8
        m(BEN, "post.discard", W2),                               # only_opener_can_decide
        m(ANN, "post.discard", W2, meta="not needed"),            # accepted, at 9
        m(ANN, "post.solicit", W2, drafter_id=BEN),               # post_must_be_undecided
        read(S1),
        close(ANN, S1),                                              # accepted, at 10
        m(ANN, "post.create", W3),                                # stream_must_be_open (admission)
        SCHEMA,
    ]


def email_triage_and_reply_rules():
    """The email-triage-and-reply layer: every layer rule refusing, the field forms, the core's admission on its events,
    and every command accepted."""
    url = REPO + "/tree/" + C40 + "/examples/email-triage-and-reply"
    FAY = "f0000000-0000-4000-8000-000000000006"                   # never declared on the stream
    T1, T2, T3, T4, T5, T9 = ("71000000-0000-7000-8000-000000000001", "71000000-0000-7000-8000-000000000002",
                              "71000000-0000-7000-8000-000000000003", "71000000-0000-7000-8000-000000000004",
                              "71000000-0000-7000-8000-000000000005", "71000000-0000-7000-8000-000000000009")
    p = lambda actor, name, **kv: cmd(actor, name, S1, **kv)
    m = lambda actor, name, k, **kv: cmd(actor, name, S1, email_id=k, **kv)
    t = lambda actor, name, k, **kv: cmd(actor, name, S1, triage_id=k, **kv)
    files = "https://files.example.org/"
    inbound, d1, d2, d3 = files + "inbound.eml", files + "draft-1.eml", files + "draft-2.eml", files + "draft-3.eml"
    sent, sent2, screen, screen2 = files + "sent-1.eml", files + "sent-2.eml", files + "screen-1.svg", files + "screen-2.svg"
    notes1, notes2 = files + "notes-1.md", files + "notes-2.md"
    msg1, msg2, msg3, msg4, msg5 = (files + "inbound-" + n + ".eml" for n in "12345")
    return [
        m(ANN, "email.create", W1),                                  # stream_must_exist (admission)
        open_(ANN, S1, url=url),                                     # accepted, at 0
        # principals: BEN and DEE persons, CY and EVE agents; BEN and CY delegates of ANN, EVE of DEE
        p(BEN, "principal.invite", principal_id=DEE),                # only_opener_or_delegates_can_invite
        p(BEN, "principal.summon", principal_id=DEE),                # only_opener_or_delegates_can_summon
        p(ANN, "principal.invite", principal_id=ANN),                # principal_must_be_new: the opener
        p(ANN, "principal.invite", principal_id=BEN, meta="a person"),  # accepted, at 1
        p(ANN, "principal.summon", principal_id=BEN),                # principal_must_be_new
        p(ANN, "principal.summon", principal_id=CY, meta="an agent"),  # accepted, at 2
        p(CY, "principal.delegate", delegate_id=BEN),                # only_persons_can_delegate
        p(ANN, "principal.delegate", delegate_id=DEE),               # delegate_must_be_declared
        p(BEN, "principal.delegate", delegate_id=BEN),               # delegate_must_not_be_the_delegator
        p(ANN, "principal.delegate", delegate_id=BEN),               # accepted, at 3
        p(ANN, "principal.delegate", delegate_id=CY),                # accepted, at 4
        p(BEN, "principal.delegate", delegate_id=CY),                # delegate_must_be_new
        p(BEN, "principal.invite", principal_id=DEE),                # accepted: by a delegate, at 5
        p(CY, "principal.summon", principal_id=EVE),                 # accepted: by an agent delegate, at 6
        p(DEE, "principal.delegate", delegate_id=EVE),               # accepted: a person for itself, at 7
        # email
        m(DEE, "email.create", W1),                                  # only_opener_or_delegates_can_create
        m(EVE, "email.create", W1),                                  # only_opener_or_delegates_can_create: DEE's delegate
        m(ANN, "email.create", W1, in_reply_to_eml_url=files + "inbound.txt"),  # the form: not an .eml
        m(ANN, "email.create", W1, in_reply_to_eml_url=inbound, meta="answer Ben"),  # accepted: a reply, at 8
        m(CY, "email.create", W1),                                   # email_id_must_be_new
        m(CY, "email.create", W2),                                   # accepted: by an agent delegate, at 9
        m(ANN, "email.create", W3, in_reply_to_eml_url=None),        # accepted: null, at 10
        m(ANN, "email.solicit", W9, preparer_id=DEE),                # email_must_exist
        m(DEE, "email.solicit", W1, preparer_id=EVE),                # only_owner_or_delegates_can_solicit
        m(BEN, "email.solicit", W1, preparer_id=ANN),                # preparer_must_not_be_the_owner
        m(ANN, "email.solicit", W1, preparer_id=FAY),                # preparer_must_be_declared
        m(BEN, "email.solicit", W1, preparer_id=BEN),                # preparer_must_not_be_the_soliciter
        m(DEE, "email.prepare", W1, preparation_url=notes1),         # only_solicited_preparers_can_prepare
        m(ANN, "email.solicit", W1, preparer_id=DEE),                # accepted, at 11
        m(BEN, "email.solicit", W1, preparer_id=DEE),                # preparer_is_solicited_once
        m(DEE, "email.prepare", W1, preparation_url="not a url"),    # the form: not a URL
        m(DEE, "email.prepare", W1, preparation_url=notes1),         # accepted, at 12
        m(DEE, "email.prepare", W1, preparation_url=notes2),         # accepted: as often as it likes, at 13
        m(ANN, "email.solicit", W1, preparer_id=EVE),                # accepted: an agent preparer, at 14
        m(DEE, "email.draft", W1, draft_eml_url=d1, screen_url=screen),  # drafter_must_not_be_a_preparer
        m(EVE, "email.draft", W2, draft_eml_url=d1, screen_url=screen),  # only_owner_or_delegates_can_draft
        m(CY, "email.draft", W1, draft_eml_url=inbound, screen_url=screen),  # eml_urls_must_be_unique: its reply_to
        m(CY, "email.draft", W1, draft_eml_url=files + "draft.txt", screen_url=screen),  # the form: not an .eml
        m(CY, "email.draft", W1, draft_eml_url=d1, screen_url="not a url"),  # the form: not a URL
        m(CY, "email.draft", W1, draft_eml_url=d1, screen_url=screen),  # accepted: by an agent delegate, at 15
        m(ANN, "email.solicit", W1, preparer_id=CY),                 # preparer_must_not_be_a_drafter
        m(BEN, "email.draft", W1, draft_eml_url=d1, screen_url=screen2),  # eml_urls_must_be_unique
        m(BEN, "email.draft", W1, draft_eml_url=d2, screen_url=screen2),  # accepted, at 16
        m(CY, "email.send", W1, sent_eml_url=sent),                  # only_owner_or_person_delegates_can_decide: an agent
        m(DEE, "email.send", W1, sent_eml_url=sent),                 # only_owner_or_person_delegates_can_decide
        m(BEN, "email.send", W1, sent_eml_url=d2),                   # eml_urls_must_be_unique: a draft
        m(ANN, "email.send", W1, sent_eml_url=files + "sent.txt"),   # the form: not an .eml
        m(BEN, "email.send", W1, sent_eml_url=sent, meta="sent for Ann"),  # accepted: a person delegate, at 17
        m(ANN, "email.send", W1, sent_eml_url=sent2),                # email_is_decided_once
        m(ANN, "email.discard", W1),                                 # email_is_decided_once
        m(DEE, "email.prepare", W1, preparation_url=notes2),         # email_must_be_undecided
        m(CY, "email.draft", W1, draft_eml_url=d3, screen_url=screen),  # email_must_be_undecided
        m(CY, "email.discard", W2),                                  # only_owner_or_person_delegates_can_decide
        m(ANN, "email.discard", W3, meta="not needed"),              # accepted, at 18
        # triage
        t(DEE, "triage.request", T1, message_eml_url=msg1),          # only_opener_or_delegates_can_request
        t(ANN, "triage.request", T1, message_eml_url=files + "inbound.txt"),  # the form: not an .eml
        t(ANN, "triage.request", T1, message_eml_url=msg1, meta="from Ben"),  # accepted, at 19
        t(CY, "triage.request", T1, message_eml_url=msg2),           # triage_id_must_be_new
        t(ANN, "triage.ask", T9, adviser_id=DEE),                    # triage_must_exist
        t(DEE, "triage.ask", T1, adviser_id=EVE),                    # only_owner_or_delegates_can_ask
        t(BEN, "triage.ask", T1, adviser_id=ANN),                    # adviser_must_not_be_the_owner
        t(ANN, "triage.ask", T1, adviser_id=FAY),                    # adviser_must_be_declared
        t(CY, "triage.ask", T1, adviser_id=CY),                      # adviser_must_not_be_the_asker
        t(DEE, "triage.advise", T1, verdict="reply"),                # only_asked_advisers_can_advise
        t(ANN, "triage.ask", T1, adviser_id=DEE),                    # accepted, at 20
        t(BEN, "triage.ask", T1, adviser_id=DEE),                    # adviser_is_asked_once
        t(DEE, "triage.advise", T1, verdict="maybe"),                # the form: not a verdict
        t(DEE, "triage.advise", T1, verdict="reply", meta="a friend"),  # accepted, at 21
        t(DEE, "triage.advise", T1, verdict="ignore"),               # adviser_advises_once
        t(ANN, "triage.ask", T1, adviser_id=EVE),                    # accepted: an agent adviser, at 22
        t(EVE, "triage.advise", T1, verdict="defer"),                # accepted, at 23
        t(DEE, "triage.consider", T1, verdict="work"),               # considerer_must_not_be_an_adviser
        t(FAY, "triage.consider", T1, verdict="work"),               # only_owner_or_delegates_can_consider
        t(CY, "triage.consider", T1, verdict="soon"),                # the form: not a verdict
        t(CY, "triage.consider", T1, verdict="reply"),               # accepted: by an agent delegate, at 24
        t(ANN, "triage.ask", T1, adviser_id=CY),                     # adviser_must_not_be_a_considerer
        t(CY, "triage.consider", T1, verdict="work"),                # accepted: as often as it likes, at 25
        t(CY, "triage.reply", T1, email_id=W1),                      # only_owner_or_person_delegates_can_decide: an agent
        t(EVE, "triage.reply", T1, email_id=W1),                     # only_owner_or_person_delegates_can_decide
        t(ANN, "triage.reply", T1, email_id=W9),                     # reply_must_name_an_unclaimed_email: no such email
        t(BEN, "triage.reply", T1, email_id=W1, meta="answered"),    # accepted: a person delegate, at 26
        t(ANN, "triage.reply", T1, email_id=W2),                     # triage_is_decided_once
        t(ANN, "triage.work", T1, work_id=W4),                       # triage_is_decided_once
        t(ANN, "triage.ignore", T1),                                 # triage_is_decided_once
        t(ANN, "triage.defer", T1),                                  # triage_is_decided_once
        t(ANN, "triage.ask", T1, adviser_id=BEN),                    # triage_must_be_undecided
        t(CY, "triage.consider", T1, verdict="ignore"),              # triage_must_be_undecided
        t(ANN, "triage.request", T2, message_eml_url=msg2),          # accepted, at 27
        t(BEN, "triage.reply", T2, email_id=W1),                     # reply_must_name_an_unclaimed_email: claimed
        t(CY, "triage.work", T2, work_id=W4),                        # only_owner_or_person_delegates_can_decide
        t(ANN, "triage.work", T2, work_id=W4),                       # accepted, at 28
        t(CY, "triage.request", T3, message_eml_url=msg3),           # accepted: by an agent delegate, at 29
        t(BEN, "triage.ignore", T3, meta="a newsletter"),            # accepted, at 30
        t(ANN, "triage.request", T4, message_eml_url=msg4),          # accepted, at 31
        t(CY, "triage.defer", T4),                                   # only_owner_or_person_delegates_can_decide
        t(ANN, "triage.defer", T4, meta="next week"),                # accepted, at 32
        t(ANN, "triage.request", T5, message_eml_url=msg4),          # accepted: the message again, a new triage, at 33
        t(ANN, "triage.reply", T5, email_id=W2),                     # accepted, at 34
        read(S1),
        close(ANN, S1),                                              # accepted, at 35
        t(ANN, "triage.request", T9, message_eml_url=msg5),          # stream_must_be_open (admission)
        SCHEMA,
    ]


def solochangecontrol_rules():
    """The solo change control layer: every layer rule refusing, the field forms, the core's admission on its events,
    and every command accepted."""
    url = REPO + "/tree/" + C40 + "/examples/solochangecontrol"
    c = lambda actor, name, k, **kv: cmd(actor, name, S1, change_id=k, **kv)
    git = "https://git.example.org/acme/app/commit/"
    r0, r1 = git + "r0", git + "r1"
    b1, b2, b3 = git + "branch-1", git + "branch-2", git + "branch-3"
    p1, p2, p3 = git + "push-1", git + "push-2", git + "push-3"
    rv1, rv2, rv3, rv4 = git + "review-1", git + "review-2", git + "review-3", git + "review-4"
    m1, m2 = git + "merge-1", git + "merge-2"
    shots = "https://files.example.org/"
    screen, screen2, screen3 = shots + "screen-1.svg", shots + "screen-2.svg", shots + "screen-3.svg"
    return [
        c(ANN, "change.create", W1, from_revision_url=r0),           # stream_must_exist (admission)
        open_(ANN, S1, url=url),                                     # accepted, at 0
        c(BEN, "change.create", W1, from_revision_url=r0),           # only_opener_can_create
        c(ANN, "change.create", W1, from_revision_url="not a url"),  # the form: not a URL
        c(ANN, "change.create", W1, from_revision_url=r0, meta="fix the parser"),  # accepted, at 1
        c(ANN, "change.create", W1, from_revision_url=r1),           # change_id_must_be_new
        c(ANN, "change.branch", W9, developer_id=BEN, branch_revision_url=b1),  # change_must_exist
        c(ANN, "change.branch", W1, developer_id=BEN, branch_revision_url=r0),  # revisions_must_be_unique: its start
        c(BEN, "change.branch", W1, developer_id=CY, branch_revision_url=b1),   # only_opener_can_branch
        c(ANN, "change.branch", W1, developer_id=ANN, branch_revision_url=b1),  # developer_must_not_be_the_opener
        c(BEN, "change.push", W1, pushed_revision_url=p1),           # only_branched_developers_can_push
        c(ANN, "change.branch", W1, developer_id=BEN, branch_revision_url=b1),  # accepted, at 2
        c(ANN, "change.branch", W1, developer_id=BEN, branch_revision_url=b2),  # developer_is_branched_once
        c(BEN, "change.push", W1, pushed_revision_url="not a url"),  # the form: not a URL
        c(BEN, "change.push", W1, pushed_revision_url=b1),           # revisions_must_be_unique: its branch
        c(BEN, "change.push", W1, pushed_revision_url=p1),           # accepted, at 3
        c(BEN, "change.push", W1, pushed_revision_url=p2),           # accepted: as often as it likes, at 4
        c(BEN, "change.review", W1, reviewed_revision_url=rv1, screen_url=screen),  # reviewer_must_not_be_a_developer
        c(ANN, "change.review", W1, reviewed_revision_url=rv1, screen_url=screen),  # reviewer_must_not_be_the_opener
        c(DEE, "change.review", W1, reviewed_revision_url=rv1, screen_url="not a url"),  # the form: not a URL
        c(DEE, "change.review", W1, reviewed_revision_url=p1, screen_url=screen),  # revisions_must_be_unique: a push
        c(DEE, "change.review", W1, reviewed_revision_url=rv1, screen_url=screen),  # accepted, at 5
        c(DEE, "change.review", W1, reviewed_revision_url=rv2, screen_url=screen2),  # accepted: again, at 6
        c(ANN, "change.branch", W1, developer_id=DEE, branch_revision_url=b2),  # developer_must_not_be_a_reviewer
        c(ANN, "change.branch", W1, developer_id=CY, branch_revision_url=b2),   # accepted, at 7
        c(BEN, "change.pull", W1),                                   # only_opener_can_pull
        c(ANN, "change.pull", W1, meta="enough"),                    # accepted, at 8
        c(ANN, "change.pull", W1),                                   # change_is_pulled_once
        c(ANN, "change.branch", W1, developer_id=EVE, branch_revision_url=b3),  # change_must_not_be_pulled
        c(CY, "change.push", W1, pushed_revision_url=p3),            # change_must_not_be_pulled
        c(EVE, "change.review", W1, reviewed_revision_url=rv3, screen_url=screen3),  # accepted: after the pull, at 9
        c(BEN, "change.merge", W1, merged_revision_url=m1),          # only_opener_can_decide
        c(ANN, "change.merge", W1, merged_revision_url="not a url"),  # the form: not a URL
        c(ANN, "change.merge", W1, merged_revision_url=rv1),         # revisions_must_be_unique: a review
        c(ANN, "change.merge", W1, merged_revision_url=m1, meta="merged"),  # accepted, at 10
        c(ANN, "change.merge", W1, merged_revision_url=m2),          # change_is_decided_once
        c(ANN, "change.abandon", W1),                                # change_is_decided_once
        c(DEE, "change.review", W1, reviewed_revision_url=rv4, screen_url=screen),  # change_must_be_undecided
        c(ANN, "change.create", W2, from_revision_url=r0),           # accepted: a revision of another change, at 11
        c(ANN, "change.branch", W2, developer_id=BEN, branch_revision_url=b1),  # accepted: unique per change, at 12
        c(BEN, "change.abandon", W2),                                # only_opener_can_decide
        c(ANN, "change.abandon", W2, meta="superseded"),             # accepted, at 13
        c(BEN, "change.push", W2, pushed_revision_url=p1),           # change_must_be_undecided
        c(ANN, "change.branch", W2, developer_id=CY, branch_revision_url=b2),   # change_must_be_undecided
        c(ANN, "change.pull", W2),                                   # change_must_be_undecided
        read(S1),
        close(ANN, S1),                                              # accepted, at 14
        c(ANN, "change.create", W3, from_revision_url=r0),           # stream_must_be_open (admission)
        SCHEMA,
    ]


def email_commands(stream):
    """Email commands on `stream`: `m(actor, name, email_id, **params)`."""
    return lambda actor, name, k, **kv: cmd(actor, name, stream, email_id=k, **kv)


def email_rules():
    """The email layer: every layer rule refusing, the field forms, the core's admission on its events, and every
    command accepted."""
    eurl = REPO + "/tree/" + C40 + "/examples/email"
    m = email_commands(S1)
    files = "https://files.example.org/"
    inbound, d1, d2, d3 = files + "inbound.eml", files + "draft-1.eml", files + "draft-2.eml", files + "draft-3.eml"
    f1, f2, f3, sent, sent2 = (files + "final-1.eml", files + "final-2.eml", files + "final-3.eml",
                               files + "sent-1.eml", files + "sent-2.eml")
    screen, screen2 = files + "screen-1.svg", files + "screen-2.svg"
    return [
        m(ANN, "email.create", W1),                                  # stream_must_exist (admission)
        open_(ANN, S1, url=eurl),                                    # accepted, at 0
        m(BEN, "email.create", W1),                                  # only_opener_can_create
        m(ANN, "email.create", W1, in_reply_to_url=files + "inbound.txt"),  # the form: not an .eml
        m(ANN, "email.create", W1, in_reply_to_url=inbound, meta="answer Ben"),  # accepted: a reply, at 1
        m(ANN, "email.create", W1),                                  # email_id_must_be_new
        m(ANN, "email.solicit", W9, drafter_id=BEN),                 # email_must_exist
        m(CY, "email.solicit", W1, drafter_id=BEN),                  # only_opener_can_solicit
        m(ANN, "email.solicit", W1, drafter_id=ANN),                 # drafter_must_not_be_the_opener
        m(BEN, "email.draft", W1, draft_url=d1),                     # only_solicited_drafters_can_draft
        m(ANN, "email.solicit", W1, drafter_id=BEN),                 # accepted, at 2
        m(ANN, "email.solicit", W1, drafter_id=BEN),                 # drafter_is_solicited_once
        m(BEN, "email.draft", W1, draft_url=inbound),                # eml_urls_must_be_unique: the message it replies to
        m(BEN, "email.draft", W1, draft_url=files + "draft.txt"),    # the form: not an .eml
        m(BEN, "email.draft", W1, draft_url=d1),                     # accepted, at 3
        m(BEN, "email.draft", W1, draft_url=d1),                     # eml_urls_must_be_unique
        m(BEN, "email.draft", W1, draft_url=d2),                     # accepted: as often as it likes, at 4
        m(BEN, "email.compose", W1, composed_url=f1, screen_url=screen),  # composer_must_not_be_a_drafter
        m(ANN, "email.compose", W1, composed_url=f1, screen_url=screen),  # composer_must_not_be_the_opener
        m(CY, "email.compose", W1, composed_url=d1, screen_url=screen),   # eml_urls_must_be_unique: another's draft
        m(CY, "email.compose", W1, composed_url=f1, screen_url="not a url"),  # the form: not a URL
        m(ANN, "email.send", W1, sent_url=files + "sent.txt"),       # the form: not an .eml
        m(CY, "email.compose", W1, composed_url=f1, screen_url=screen),   # accepted, at 5
        m(ANN, "email.solicit", W1, drafter_id=CY),                  # drafter_must_not_be_a_composer
        m(ANN, "email.solicit", W1, drafter_id=DEE),                 # email_must_not_be_composed
        m(BEN, "email.draft", W1, draft_url=d3),                     # email_must_not_be_composed
        m(CY, "email.compose", W1, composed_url=f2, screen_url=screen2),  # accepted: a revision, at 6
        m(BEN, "email.send", W1, sent_url=sent),                     # only_opener_can_decide
        m(ANN, "email.send", W1, sent_url=f2),                       # eml_urls_must_be_unique: the sent message is its own
        m(ANN, "email.send", W1, sent_url=sent, meta="send it"),     # accepted, at 7
        m(ANN, "email.send", W1, sent_url=sent2),                    # email_is_decided_once
        m(ANN, "email.discard", W1),                                 # email_is_decided_once
        m(ANN, "email.solicit", W1, drafter_id=EVE),                 # email_must_not_be_composed: tried first
        m(CY, "email.compose", W1, composed_url=f3, screen_url=screen),   # email_must_be_undecided
        m(ANN, "email.create", W2),                                  # accepted: no reply, the field absent, at 8
        m(BEN, "email.discard", W2),                                 # only_opener_can_decide
        m(ANN, "email.discard", W2, meta="not needed"),              # accepted, at 9
        m(ANN, "email.solicit", W2, drafter_id=BEN),                 # email_must_be_undecided
        m(ANN, "email.create", W4, in_reply_to_url=None),            # accepted: no reply, the field null, at 10
        read(S1),
        close(ANN, S1),                                              # accepted, at 11
        m(ANN, "email.create", W3),                                  # stream_must_be_open (admission)
        SCHEMA,
    ]


def emailtriage_commands(stream):
    """Triage commands on `stream`: `t(actor, name, triage_id, **params)`."""
    return lambda actor, name, k, **kv: cmd(actor, name, stream, triage_id=k, **kv)


def emailtriage_rules():
    """The triage layer: every layer rule refusing, the field forms, the core's admission on its events, and every
    command accepted."""
    turl = REPO + "/tree/" + C40 + "/examples/emailtriage"
    t = emailtriage_commands(S1)
    msg, msg2, msg3 = ("https://files.example.org/inbound-" + n + ".eml" for n in "123")
    return [
        t(ANN, "triage.create", W1, message_url=msg),                # stream_must_exist (admission)
        open_(ANN, S1, url=turl),                                    # accepted, at 0
        t(BEN, "triage.create", W1, message_url=msg),                # only_opener_can_create
        t(ANN, "triage.create", W1, message_url="https://files.example.org/inbound.txt"),  # the form: not an .eml
        t(ANN, "triage.create", W1, message_url=msg, meta="from Ben"),  # accepted, at 1
        t(ANN, "triage.create", W1, message_url=msg2),               # triage_id_must_be_new
        t(ANN, "triage.ask", W9, adviser_id=BEN),                    # triage_must_exist
        t(CY, "triage.ask", W1, adviser_id=BEN),                     # only_opener_can_ask
        t(ANN, "triage.ask", W1, adviser_id=ANN),                    # adviser_must_not_be_the_opener
        t(BEN, "triage.advise", W1, verdict="reply"),                # only_asked_advisers_can_advise
        t(ANN, "triage.ask", W1, adviser_id=BEN),                    # accepted, at 2
        t(ANN, "triage.ask", W1, adviser_id=BEN),                    # adviser_is_asked_once
        t(BEN, "triage.advise", W1, verdict="maybe"),                # the form: not a verdict
        t(BEN, "triage.advise", W1, verdict="reply", meta="a friend"),  # accepted, at 3
        t(BEN, "triage.advise", W1, verdict="ignore"),               # adviser_advises_once
        t(ANN, "triage.ask", W1, adviser_id=DEE),                    # accepted, at 4
        t(BEN, "triage.review", W1, verdict="work"),                 # reviewer_must_not_be_an_adviser
        t(ANN, "triage.review", W1, verdict="work"),                 # reviewer_must_not_be_the_opener
        t(CY, "triage.review", W1, verdict="soon"),                  # the form: not a verdict
        t(CY, "triage.review", W1, verdict="work"),                  # accepted, at 5
        t(ANN, "triage.ask", W1, adviser_id=CY),                     # adviser_must_not_be_a_reviewer
        t(ANN, "triage.ask", W1, adviser_id=EVE),                    # triage_must_not_be_reviewed
        t(DEE, "triage.advise", W1, verdict="ignore"),               # triage_must_not_be_reviewed
        t(CY, "triage.review", W1, verdict="reply"),                 # accepted: as often as it likes, at 6
        t(BEN, "triage.reply", W1, email_id=W5),                     # only_opener_can_decide
        t(ANN, "triage.reply", W1, email_id=W5, meta="answer it"),   # accepted, at 7
        t(ANN, "triage.reply", W1, email_id=W5),                     # triage_is_decided_once
        t(ANN, "triage.work", W1, work_id=W4),                       # triage_is_decided_once
        t(ANN, "triage.ignore", W1),                                 # triage_is_decided_once
        t(ANN, "triage.ask", W1, adviser_id=EVE),                    # triage_must_not_be_reviewed: tried first
        t(CY, "triage.review", W1, verdict="ignore"),                # triage_must_be_undecided
        t(ANN, "triage.create", W2, message_url=msg2),               # accepted, at 8
        t(BEN, "triage.work", W2, work_id=W4),                       # only_opener_can_decide
        t(ANN, "triage.work", W2, work_id=W4),                       # accepted, at 9
        t(ANN, "triage.ask", W2, adviser_id=BEN),                    # triage_must_be_undecided
        t(ANN, "triage.create", W3, message_url=msg3),               # accepted, at 10
        t(BEN, "triage.ignore", W3),                                 # only_opener_can_decide
        t(ANN, "triage.ignore", W3, meta="a newsletter"),            # accepted, at 11
        read(S1),
        close(ANN, S1),                                              # accepted, at 12
        t(ANN, "triage.create", W4, message_url=msg),                # stream_must_be_open (admission)
        SCHEMA,
    ]


def rolodex_rules():
    """The rolodex layer: every layer rule refusing, the field forms, the core's admission on its events, and every
    command accepted."""
    url = REPO + "/tree/" + C40 + "/examples/rolodex"
    R1, R2, R3, R4, R5, R9 = ("72000000-0000-7000-8000-00000000000" + n for n in "123459")
    P1, P2, P3 = ("https://blobs.example.org/b/%s#sha256=%s" % (h, h) for h in ("a1" * 32, "b2" * 32, "c3" * 32))
    r = lambda actor, name, k, **kv: cmd(actor, name, S1, request_id=k, **kv)
    return [
        r(ANN, "request.file", R1, kind="research"),                       # stream_must_exist (admission)
        open_(ANN, S1, url=url),                                                    # accepted, at 0
        r(BEN, "request.file", R1, kind="research"),                       # only_opener_can_file
        r(ANN, "request.file", R1, kind="find"),                           # the form: not a kind
        r(ANN, "request.file", R1, kind="Research"),                       # the form: kinds are lowercase
        r(ANN, "request.file", R1, kind="research", meta="Dana Example at Acme"),  # accepted, at 1
        r(ANN, "request.file", R1, kind="update"),                         # request_id_must_be_new
        r(ANN, "request.ask", R9, preparer_id=BEN),                        # request_must_exist
        r(BEN, "request.ask", R1, preparer_id=CY),                         # only_opener_can_ask
        r(ANN, "request.ask", R1, preparer_id=ANN),                        # preparer_must_not_be_the_opener
        r(BEN, "request.prepare", R1, preparation_url=P1),                 # only_asked_preparers_can_prepare
        r(ANN, "request.ask", R1, preparer_id=BEN, meta="please research"),  # accepted, at 2
        r(ANN, "request.ask", R1, preparer_id=BEN),                        # preparer_is_asked_once
        r(ANN, "request.ask", R1, preparer_id=CY),                         # accepted, at 3
        r(BEN, "request.prepare", R9, preparation_url=P1),                 # request_must_exist
        r(ANN, "request.prepare", R1, preparation_url=P1),                 # only_asked_preparers_can_prepare: the opener
        r(BEN, "request.prepare", R1, preparation_url="not a url"),        # the form: not a URL
        r(BEN, "request.prepare", R1, preparation_url=P1, meta="two records"),  # accepted, at 4
        r(CY, "request.prepare", R1, preparation_url=P1),                  # preparations_must_be_unique
        r(BEN, "request.prepare", R1, preparation_url=P2),                 # accepted: again, at 5
        r(ANN, "request.complete", R9, preparation_url=P1),                # request_must_exist
        r(BEN, "request.complete", R1, preparation_url=P1),                # only_opener_can_decide
        r(CY, "request.decline", R1),                                      # only_opener_can_decide
        r(ANN, "request.complete", R1, preparation_url=P3),                # completion_must_name_a_preparation
        r(ANN, "request.complete", R1, preparation_url="https://"),        # the form: not a URL
        r(ANN, "request.complete", R1, preparation_url=P2, meta="apply it"),  # accepted, at 6
        r(ANN, "request.complete", R1, preparation_url=P1),                # request_is_decided_once
        r(ANN, "request.decline", R1),                                     # request_is_decided_once
        r(ANN, "request.ask", R1, preparer_id=DEE),                        # request_must_be_undecided
        r(CY, "request.prepare", R1, preparation_url=P3),                  # request_must_be_undecided
        r(ANN, "request.file", R2, kind="lookup", meta="what do we know about Acme?"),  # accepted, at 7
        r(ANN, "request.complete", R2, preparation_url=P1),                # completion_must_name_a_preparation: R1's
        r(ANN, "request.decline", R2, meta="not now"),                     # accepted: unprepared, at 8
        r(ANN, "request.file", R3, kind="create"),                         # accepted, at 9
        r(ANN, "request.file", R4, kind="update"),                         # accepted, at 10
        r(ANN, "request.file", R5, kind="delete"),                         # accepted, at 11
        r(ANN, "request.file", R9, kind="merge"),                          # accepted, at 12
        r(ANN, "request.ask", R9, preparer_id=DEE),                        # accepted, at 13
        r(DEE, "request.prepare", R9, preparation_url=P1),                 # accepted: the same URL, another request, at 14
        r(ANN, "request.complete", R9, preparation_url=P1),                # accepted, at 15
        read(S1),
        close(BEN, S1),                                                    # only_opener_can_close
        close(ANN, S1),                                                    # accepted, at 16
        r(ANN, "request.file", R4, kind="create"),                         # stream_must_be_open
        r(ANN, "request.decline", R3),                                     # stream_must_be_open
        read(S1),
        SCHEMA,
    ]


LOGIN_SHOT = "https://blobs.example.org/b/abc#sha256=" + "0123456789abcdef" * 4 + "&name=tab.png"
LOGIN_URL = REPO + "/tree/" + C40 + "/examples/login"


def login_need(actor, k, **kv):
    """A `login.need` of S1 with every field well formed; a keyword changes or adds one, and None leaves it out."""
    fields = dict({"site": "notes.example.org", "account": "me@example.org", "profile": "Work",
                   "tab_url": "https://notes.example.org/signin", "screenshot_url": LOGIN_SHOT,
                   "task": "Export last week's meeting notes."}, **kv)
    return cmd(actor, "login.need", S1, login_id=k, **{f: v for f, v in fields.items() if v is not None})


def login_rules():
    """The login layer: every layer rule refusing, the core's admission on its events, and every command accepted."""
    done = lambda actor, k: cmd(actor, "login.done", S1, login_id=k)
    return [
        login_need(BEN, W1),                                         # stream_must_exist (admission)
        open_(ANN, S1, url=LOGIN_URL),                               # accepted, at 0
        done(ANN, W1),                                               # login_must_exist
        login_need(BEN, W1),                                         # accepted, at 1
        login_need(CY, W1),                                          # login_id_must_be_new
        done(BEN, W1),                                               # only_opener_can_say_done: whoever asked
        done(ANN, W1),                                               # accepted, at 2
        done(ANN, W1),                                               # login_is_done_once
        login_need(CY, W2, site="app.example.org"),                  # accepted, at 3
        read(S1),
        close(ANN, S1),                                              # accepted, at 4
        done(ANN, W2),                                               # stream_must_be_open (admission)
        SCHEMA,
    ]


def login_malformed():
    """The login layer's field forms: a password or a code has no field to go in, and no command takes a `meta`."""
    return [
        open_(ANN, S1, url=LOGIN_URL),
        login_need(BEN, W1, screenshot_url="https://blobs.example.org/b/abc"),   # no pin
        login_need(BEN, W1, tab_url="notes.example.org/signin"),     # not a URL
        login_need(BEN, W1, account="me @example.org"),              # a space
        login_need(BEN, W1, task=""),                                # empty
        login_need(BEN, W1, task=None),                              # missing
        login_need(BEN, W1, meta="a note"),                          # no meta on this command
        login_need(BEN, W1, password="not-a-field"),                 # no such field
        cmd(ANN, "login.done", S1, login_id=W1, meta="000000"),      # no meta on this one either
        login_need(BEN, W1),                                         # accepted, at 1
    ]


def tower_rules():
    """The tower (reviews on tasks on the core): every rule of the review layer refusing, its guard on the core's
    stream.close, the tasks layer's and the core's rules still judging at the top, and every command accepted."""
    t = tasks_commands(S1)
    turl = REPO + "/tree/" + C40 + "/tests/tower"
    return [
        t(ANN, "review.approve", W1),                                # stream_must_exist (admission)
        open_(ANN, S1, url=turl),                                    # at 0
        t(ANN, "task.open", W1),                                     # at 1
        t(ANN, "task.open", W2, parent_task_id=W1),                  # at 2: a child of W1
        t(ANN, "task.open", W4, parent_task_id=W9),                  # parent_task_must_exist (tasks, below)
        t(BEN, "task.open", W4, parent_task_id=W9),                  # only_opener_can_open_tasks: tried first
        t(ANN, "task.open", W3),                                     # at 3
        t(ANN, "task.assign", W1, assignee_id=CY),                   # at 4
        t(ANN, "task.assign", W2, assignee_id=DEE),                  # at 5
        t(ANN, "review.approve", W1),                                # task_must_be_completed: open, not completed
        t(BEN, "review.approve", W1),                                # only_opener_can_approve
        t(ANN, "review.approve", W9),                                # task_must_be_completed: no such task
        t(CY, "task.complete", W1),                                  # accepted, at 6
        t(CY, "review.approve", W1),                                 # only_opener_can_approve: the assignee
        t(BEN, "review.approve", W1),                                # only_opener_can_approve
        close(ANN, S1),                                              # completed_tasks_must_be_approved_before_close
        close(BEN, S1),                                              # only_opener_can_close: the core's rule first
        t(ANN, "review.approve", W1, meta="looks right"),            # accepted, at 7
        t(ANN, "review.approve", W1),                                # task_is_approved_once
        t(BEN, "review.approve", W1),                                # only_opener_can_approve: tried first
        t(ANN, "review.approve", W3),                                # task_must_be_completed: open, unassigned
        t(BEN, "task.open", W4),                                     # only_opener_can_open_tasks (tasks, below)
        t(CY, "task.complete", W3),                                  # only_assignee_can_finish (tasks, below)
        open_(ANN, S2, url=turl),                                    # another stream, at 0 of S2
        cmd(ANN, "task.open", S2, task_id=W5),                       # accepted, at 1 of S2
        t(ANN, "task.open", W4, parent_task_id=W5),                  # parent_task_must_exist: W5 is S2's, not S1's
        t(DEE, "task.complete", W2),                                 # accepted, at 8
        close(ANN, S1),                                              # completed_tasks_must_be_approved_before_close
        read(S1),
        t(ANN, "review.approve", W2),                                # accepted, at 9
        close(ANN, S1),                                              # accepted: W3 is open, not completed
        t(ANN, "review.approve", W2),                                # stream_must_be_open (admission)
        close(ANN, S1),                                              # stream_must_be_open: before the guard
        t(DEE, "task.complete", W3),                                 # stream_must_be_open
        read(S1),
        SCHEMA,
    ]


def main():
    root = os.path.dirname(HERE)
    write("core-rules", core_rules())
    write("core-cache", core_cache(os.path.join(root, ".lake", "build", "bin", "core-engine")))
    write("core-malformed", malformed("stream.close"))
    write("log-rules", log_rules())
    write("principals-rules", principals_rules())
    write("tasks-rules", tasks_rules())
    write("tasks-malformed", tasks_malformed())
    write("work-rules", work_rules())
    write("work-malformed", work_malformed())
    write("meeting-rules", meeting_rules())
    write("post-rules", post_rules())
    write("action-rules", action_rules())
    write("email-triage-and-reply-rules", email_triage_and_reply_rules())
    write("solochangecontrol-rules", solochangecontrol_rules())
    write("email-rules", email_rules())
    write("emailtriage-rules", emailtriage_rules())
    write("rolodex-rules", rolodex_rules())
    write("login-rules", login_rules())
    write("login-malformed", login_malformed())
    write("tower-rules", tower_rules())


if __name__ == "__main__":
    main()
