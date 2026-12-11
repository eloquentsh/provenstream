# Copyright 2026 the Provenstream authors. Licensed under the MIT License. See LICENSE.
# SPDX-License-Identifier: MIT
"""What the login engine answers on its corpus sessions, by name, so that a re-recorded corpus cannot drift unseen.
`corpus/replay` checks that the engine still gives the recorded answers.

    python3 -m pytest examples/login/tests -q
"""
from __future__ import annotations
import json, os

REPO = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", ".."))
SESSIONS = os.path.join(REPO, "corpus", "sessions")


def answers(name):
    out = []
    for line in open(os.path.join(SESSIONS, name + ".out.jsonl")):
        d = json.loads(line)
        if d.get("ready") or not ("error" in d or "accept" in d):   # the ready line, a read
            continue
        if "error" in d:
            out.append(("malformed", d["detail"]))
        elif d["accept"]:
            out.append(("accept", d["event"]["event"]))
        else:
            out.append(("refuse", d["reason"]))
    return out


def test_every_rule_refuses_once():
    assert answers("login-rules") == [
        ("refuse", "stream_must_exist"),
        ("accept", "stream.opened"),
        ("refuse", "login_must_exist"),
        ("accept", "login.needed"),
        ("refuse", "login_id_must_be_new"),
        ("refuse", "only_opener_can_say_done"),
        ("accept", "login.done"),
        ("refuse", "login_is_done_once"),
        ("accept", "login.needed"),
        ("accept", "stream.closed"),
        ("refuse", "stream_must_be_open"),
    ]


def test_no_slot_for_a_secret():
    got = answers("login-malformed")
    assert got[0] == ("accept", "stream.opened")
    assert [k for k, _ in got[1:5]] == ["malformed"] * 4      # no pin, not a URL, a space, an empty task
    assert got[5] == ("malformed", "command.task: missing")
    assert got[6] == ("malformed", "command: unknown key meta")
    assert got[7] == ("malformed", "command: unknown key password")
    assert got[8] == ("malformed", "command: unknown key meta")  # not on a done either
    assert got[9] == ("accept", "login.needed")


def test_events_carry_only_the_named_fields():
    for line in open(os.path.join(SESSIONS, "login-rules.out.jsonl")):
        ev = json.loads(line).get("event") or {}
        if ev.get("event") == "login.needed":
            assert set(ev) == {"event", "actor_id", "stream_id", "login_id", "site", "account", "profile",
                               "tab_url", "screenshot_url", "task"}
        if ev.get("event") == "login.done":
            assert set(ev) == {"event", "actor_id", "stream_id", "login_id"}
