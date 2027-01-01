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

📄 **[Definitions, Theorems, and their reading in Vedānta (PDF)](docs/vedanta-definitions-theorems.pdf)**
— the proof-stripped interface (§3–§9): every definition and theorem statement,
followed by a translation of what each type signature *claims* in the language of
Advaita Vedānta.

## Start here

- **[Definitions–Theorems PDF](docs/vedanta-definitions-theorems.pdf)** — the
  human-readable tour of the whole library (source: [`docs/`](docs/)).
- **[`implementation-plan.md`](implementation-plan.md)** — the build plan and
  handover contract. **Every instance reads this first.**
- `ghojogh-...-2612.47808.pdf` — the source paper.
- `FAITHFULNESS.md` — running log of paper ↔ formalisation divergences (created
  in Phase 0).
- `handover/phase-<N>.md` — one note per completed phase; the latest is where the
  baton is.

Built as a handover chain, one section per phase, each ending `sorry`-free and
committed. Status lives in the phase table in the plan.

## Status — COMPLETE (§3–§9), the jewel reached

All eight section modules build green, zero warnings, **`sorry`-free**, and
**Mathlib-free** (Lean core only). The summit — a formal **Ātman = Brahman**
(`SelfModel.atman_eq_brahman`) — was reached at §6; the chain then climbed to the
paper's jewel, the formal **neti-neti** of §9. From four axioms on ontological rank
plus three *upādhi* axioms, the kernel confirms: ultimate reality (Brahman) exists
and is unique, the true Self of every empirical individual is that one Brahman,
**Māyā is exactly concealment, liberation is stable and attainable — and the
identity `Ātman = Brahman` is inexpressible in the language of ontological
structure alone** (Thm 16, the formal *neti-neti*).

```
Vedanta/Ontology/Ranks.lean           §3  Thm 1  rank ⇄ nested reality-sets
Vedanta/Ontology/Dependence.lean      §4  Thm 2  Brahman exists;  Thm 3  independence = ultimacy
Vedanta/Epistemic/Language.lean       §5.1–5.4  Thm 5  ontological ⟺ logical correctness
Vedanta/Epistemic/Cognition.lean      §5.5–5.7  K operator;  Prop 6/7/8
Vedanta/NonDuality/Identity.lean      §6  Thm 7 uniqueness · Thm 8 Ātman = Brahman · Thm 9
Vedanta/Maya/Liberation.lean          §7  Thm 10 Māyā = concealment · Thm 11 liberation · Prop 11
Vedanta/Revision/Stability.lean       §8  Thm 12 preservation · Thm 13 stability · Thm 14/15 attainability
Vedanta/Expressiveness/Inexpressible.lean §9  Thm 16 INEXPRESSIBILITY (neti-neti) · Thm 17/18 · Cor 14 · Thm 20
```

The formal *neti-neti* (`not_expressible_self`) depends on `propext` alone — the
inexpressibility is essentially the *typing* fact that the structure-valuation
cannot see the Self. Remaining deliberate scope cuts are logged in
`FAITHFULNESS.md` (F6.5 §7 witness models; F8.6 Thm 19/Cor 15 generalisation; plus
Thm 4 / Thm 6-necessity from §5). The full journey is in `handover/phase-8.md`.
