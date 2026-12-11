-- Copyright 2026 the Provenstream authors. Licensed under the MIT License. See LICENSE.
-- SPDX-License-Identifier: MIT
import Login.Examples
import Provenstream.Engine.Step
import LoginRevision

/-!
# login-engine

The layered engine serving the login layer (`Login.login`) on the core, stamped with the revision it is built from
(`LoginRevision.lean`, written before the build; not in git).

    login-engine                  serve JSON lines
    login-engine --self-test      the worked examples through the compiled code
    login-engine --revision       {"revision", "repo", "package"}
    login-engine --describe       {"revision", "repo", "package", "protocol", "schema"}
-/

def main (args : List String) : IO UInt32 :=
  Provenstream.Engine.Layered.mainAt Login.login "login-engine" (pure Login.Examples.allOk) Login.built args
