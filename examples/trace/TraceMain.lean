-- Copyright 2026 the Provenstream authors. Licensed under the MIT License. See LICENSE.
-- SPDX-License-Identifier: MIT
import Trace.Examples
import Provenstream.Engine.Step
import TraceRevision

/-!
# trace-engine

The layered engine serving the trace layer (`Trace.trace`) on the core, stamped with the revision it is built from
(`TraceRevision.lean`, written before the build; not in git).

    trace-engine                  serve JSON lines
    trace-engine --self-test      the worked examples through the compiled code
    trace-engine --revision       {"revision", "repo", "package"}
    trace-engine --describe       {"revision", "repo", "package", "protocol", "schema"}
-/

def main (args : List String) : IO UInt32 :=
  Provenstream.Engine.Layered.mainAt Trace.trace "trace-engine" (pure Trace.Examples.allOk) Trace.built args
