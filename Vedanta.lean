import Vedanta.Ontology.Ranks
import Vedanta.Ontology.Dependence
import Vedanta.Epistemic.Language
import Vedanta.Epistemic.Cognition
import Vedanta.NonDuality.Identity
import Vedanta.Maya.Liberation
import Vedanta.Revision.Stability
import Vedanta.Expressiveness.Inexpressible

/-!
# Vedānta-in-Lean — root module

Formalising Benyamin Ghojogh, *"An Epistemic Logic of Reality, Illusion, and
Self-Knowledge Inspired by Advaita Vedānta in Hindu Philosophy"*
(arXiv 2612.47808v1), in Lean 4 — **Mathlib-free**.

This file is the library root. As each phase lands, its section module is added
to the import list above, so `lake build` of `Vedanta` compiles the whole
development.

Scope: originally §3–§6 (through **Ātman = Brahman**, the summit); the chain was
reopened (Robin, 2027-01-01) to push on toward the paper's jewel — the formal
*neti-neti* of §9. See `implementation-plan.md` for the phase table and handover
contract, and `FAITHFULNESS.md` for the running log of paper↔Lean modeling choices.

Build status by phase:
  Phase 0  scaffold            ✓
  Phase 1  §3 Ranks            ✓  Vedanta.Ontology.Ranks
  Phase 2  §4 Dependence       ✓  Vedanta.Ontology.Dependence
  Phase 3  §5.1–5.4 Language   ✓  Vedanta.Epistemic.Language
  Phase 4  §5.5–5.7 Cognition  ✓  Vedanta.Epistemic.Cognition
  Phase 5  §6 Identity         ✓  Vedanta.NonDuality.Identity   ← SUMMIT (Ātman = Brahman)
  Phase 6  §7 Māyā/Liberation  ✓  Vedanta.Maya.Liberation
  Phase 7  §8 Revision         ✓  Vedanta.Revision.Stability
  Phase 8  §9 Inexpressibility ✓  Vedanta.Expressiveness.Inexpressible ← THE JEWEL (neti-neti)

**§3–§9 COMPLETE.** `lake build` green, zero warnings, sorry-free, Mathlib-free,
across all eight section modules. From the axioms: Brahman is unique, Ātman =
Brahman, Māyā is concealment, liberation is stable and attainable — and the
self-identity is *inexpressible in the language of structure alone* (Thm 16).
-/
