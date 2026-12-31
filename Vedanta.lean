/-!
# Vedānta-in-Lean — root module

Formalising Benyamin Ghojogh, *"An Epistemic Logic of Reality, Illusion, and
Self-Knowledge Inspired by Advaita Vedānta in Hindu Philosophy"*
(arXiv 2612.47808v1), in Lean 4 — **Mathlib-free**.

This file is the library root. As each phase lands, its section module is added
to the import list below, so `lake build` of `Vedanta` compiles the whole
development.

Scope (decided Phase 0): §3–§6, i.e. through **Ātman = Brahman**. See
`implementation-plan.md` for the phase table and the handover contract, and
`FAITHFULNESS.md` for the running log of paper↔Lean modeling choices.

Build status by phase:
  Phase 0  scaffold            ✓  (this file)
  Phase 1  §3 Ranks            ☐  Vedanta.Ontology.Ranks
  Phase 2  §4 Dependence       ☐  Vedanta.Ontology.Dependence
  Phase 3  §5.1–5.4 Language   ☐  Vedanta.Epistemic.Language
  Phase 4  §5.5–5.7 Cognition  ☐  Vedanta.Epistemic.Cognition
  Phase 5  §6 Identity         ☐  Vedanta.NonDuality.Identity
-/

namespace Vedanta

/-- Phase 0 scaffold check: the toolchain, lakefile, and library root are wired
and the build is green on Lean core alone (no Mathlib). Replaced in substance by
the §3 development in Phase 1. -/
theorem scaffold_ok : True := trivial

end Vedanta
