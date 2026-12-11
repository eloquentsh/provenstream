-- Copyright 2026 the Provenstream authors. Licensed under the MIT License. See LICENSE.
-- SPDX-License-Identifier: MIT
import Rolodex.Examples
import Provenstream.Engine.Step
import RolodexRevision

/-!
# rolodex-engine

The layered engine serving the rolodex layer (`Rolodex.rolodex`) on the core, stamped with the revision it is built
from (`RolodexRevision.lean`, written before the build; not in git).

    rolodex-engine                  serve JSON lines
    rolodex-engine --self-test      the worked examples through the compiled code
    rolodex-engine --revision       {"revision", "repo", "package"}
    rolodex-engine --describe       {"revision", "repo", "package", "protocol", "schema"}
-/

def main (args : List String) : IO UInt32 :=
  Provenstream.Engine.Layered.mainAt Rolodex.rolodex "rolodex-engine" (pure Rolodex.Examples.allOk) Rolodex.built args
