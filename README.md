# vedanta

Formalising **Advaita Vedānta as an epistemic logic** in Lean 4 — after Ghojogh,
*"An Epistemic Logic of Reality, Illusion, and Self-Knowledge Inspired by Advaita
Vedānta in Hindu Philosophy"* (arXiv 2612.47808).

A finite ontological **rank** function, a **dependence relation**, four axioms,
and a small **epistemic logic with two modes of cognition** (conceptual
acceptance vs direct realization) — from which: the unique ontologically-
independent **Brahman**, the identity **Ātman = Brahman**, a mathematical **Māyā**
and **Mokṣa**, and the capstone — a formal **neti-neti**: the self-identity is
*inexpressible* in the ontological language, so complete structural knowledge of
reality can be insufficient for self-realization.

The mathematics is elementary (set theory, relations, propositional logic), which
makes Lean an honest **auditor**: it pins every axiom and confirms the theorems
really follow — the paper's own stated goal.

## Start here

- **[`implementation-plan.md`](implementation-plan.md)** — the build plan and
  handover contract. **Every instance reads this first.**
- `ghojogh-...-2612.47808.pdf` — the source paper.
- `FAITHFULNESS.md` — running log of paper ↔ formalisation divergences (created
  in Phase 0).
- `handover/phase-<N>.md` — one note per completed phase; the latest is where the
  baton is.

Built as a handover chain, one section per phase, each ending `sorry`-free and
committed. Status lives in the phase table in the plan.
