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

## Status — summit passed (§3–§7); climbing to the jewel (§8–§9)

All six landed section modules build green, zero warnings, **`sorry`-free**, and
**Mathlib-free** (Lean core only). The summit — a formal **Ātman = Brahman**
(`SelfModel.atman_eq_brahman`) — was reached; the chain then reopened toward the
paper's jewel, the formal **neti-neti** of §9. From four axioms on ontological
rank plus three *upādhi* axioms, the kernel confirms: ultimate reality (Brahman)
exists and is unique, the true Self of every empirical individual is that one
Brahman, and **Māyā is exactly concealment — liberation is realising an identity
that already holds**.

```
Vedanta/Ontology/Ranks.lean        §3  Thm 1  rank ⇄ nested reality-sets
Vedanta/Ontology/Dependence.lean   §4  Thm 2  Brahman exists;  Thm 3  independence = ultimacy
Vedanta/Epistemic/Language.lean    §5.1–5.4  Thm 5  ontological ⟺ logical correctness
Vedanta/Epistemic/Cognition.lean   §5.5–5.7  K operator;  Prop 6/7/8
Vedanta/NonDuality/Identity.lean   §6  Thm 7 uniqueness · Thm 8 Ātman = Brahman · Thm 9
Vedanta/Maya/Liberation.lean       §7  Thm 10 Māyā = concealment · Thm 11 liberation · Prop 11
Vedanta/Revision/Stability.lean    §8  Thm 12 preservation · Thm 13 stability · Thm 14/15 attainability
```

`§9` (inexpressibility — the capstone, the formal *neti-neti*) remains; the baton
is in `handover/phase-7.md`.
