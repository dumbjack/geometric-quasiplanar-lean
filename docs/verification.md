# Verification scope and evidence

## Round 19/20 original proof
The project-commissioned independent Linux CI audit of the frozen Round 19 source
reported 63/63 modules rebuilt (44 warnings, zero errors), 63/63 module-level
kernel replays, and a fresh final-module kernel replay. Independent
`Round20Audit.paper_theorem_1_2` checked an explicit paper-facing affine-segment
statement. The original final declaration and paper-facing statement had exactly
the axioms propext, Classical.choice, Quot.sound. Four adversarial regressions
detected deleted/wrong proof bodies, sorryAx, and an injected custom axiom.
These are historical internal verification findings, not Palomar review.
An initial pair of CI attempts failed after compilation due to an unsupported
leanchecker invocation; a subsequent run used supported flags and passed.

## Round 21 source freeze
Added MathlibStatement and DeepMindCompatBridge, two separately verified modules.
The original 65 source files are available at the immutable Git tag
`v1.0-round21` (commit 8f1c574c29a987178fb48654a11cc5d73c81a81b).
The source hash list is `evidence/frozen-lean-sha256.txt`.
The saved Round 21 build/replay log is `evidence/round21_verify.log`.

## Module-system port
For Palomar's new module-system requirement, the 65 source modules were ported
by adding module headers, public imports, and exposed public sections; proof
bodies are unchanged. The main registry statement deliberately imports only
Mathlib; the duplicated crossing predicate is also named in comparator.json so
that Comparator checks its definition as well as the headline theorem.
Challenge deliberately leaves a sorry statement; Solution does not import Challenge.
The historical Round 20 audit and new port build should not be conflated.
`evidence/module-port-build.log` records the local fresh compilation of all 65
module-ported sources. The public Palomar preflight workflow is the authoritative
check of the submitted snapshot, and is separate from local Lean compilation.
