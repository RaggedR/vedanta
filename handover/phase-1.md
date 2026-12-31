# Handover — Phase 1 (§3 Hierarchical Ontology)

**Date:** 2027-01-01. **Status:** `lake build` green, zero warnings, `sorry`-free,
committed. Reviewed with the `lean-review` skill (one API-lemma finding, applied).

## 1. What was formalised — `Vedanta/Ontology/Ranks.lean`
Lean names, mapped to the paper:
- `RankFun` — Def 2, the rank function `ρ : 𝒳 → ℛ_n` (ℛ_n = bounded `Nat`, F1.1).
- `RankFun.E` — Def 3, existence predicate `Eᵢ(x) ⟺ ρ(x) ≥ i` (an `abbrev`, so
  `decide` sees through it in the examples).
- `RankFun.E_mono` — Prop 1, monotonicity.
- `RankFun.realitySet` + `mem_realitySet_zero` — Def 4, reality sets; `𝒳₀ = 𝒳`
  proved *forced*, not assumed.
- `RankFun.realitySet_nested` — Prop 2, nestedness.
- `NestedFam` — the nested-reality-set side (fields `mem`/`nested`/`top`/`bdd`).
- `maxIdx` (+ `maxIdx_le`, `maxIdx_sat`, `le_maxIdx`, `le_maxIdx_iff`) — a
  Mathlib-free finite `max` by downward recursion; `le_maxIdx_iff` **is** Eq 14,
  the cut both round-trips use.
- `RankFun.toFamily` / `NestedFam.toRank` (+ `@[simp]` projection lemmas
  `toFamily_mem`, `toRank_rank`) — Eq 10 / Eq 13.
- `RankFun.toRank_toFamily`, `NestedFam.toFamily_toRank` — the two round-trips.
- `Corr` + `rankFamilyCorr` — **Theorem 1**, bundled as a Mathlib-free `≃`.
- `Entity` + `exampleRank` + `example`s — Example 6–8 (rope/snake), verifying
  Table 2 and the nested reality sets by `decide`.

## 2. FAITHFULNESS entries added
F1.1–F1.5 (see `FAITHFULNESS.md`): bounded-`Nat` for ℛ_n; sets-as-predicates;
`Eᵢ`/Prop 1 widened to all `i`; backward map `noncomputable`; bare-core
substitutions (`Nat` for `ℕ`, classical `maxIdx`).

## 3. Snags the next instance should know (bare Lean core is spartan)
These cost real iterations; bank them:
- **No `ℕ` notation** without Mathlib — use `Nat` in code (keep `ℕ` only in prose
  inside docstrings).
- **No `Type*`** under `autoImplicit false` — declare `universe u` and write
  `Type u`.
- **No `Classical.decPred`** — `Classical.propDecidable : (a : Prop) → Decidable a`
  exists; the clean move is `open Classical in noncomputable def` so an internal
  `if P …` is classical and *no* `[DecidablePred]` is threaded through lemmas.
  Do **not** make `propDecidable` a `local instance` — it poisons `decide`.
- **`open X in` goes *before* the docstring**, not between docstring and `def`.
- **Can't pattern-match an implicit `{m}`** in equation syntax (`| 0, h =>`); use
  `intro m; induction m` instead.
- **`decide` won't see through a plain `def`** returning `Prop`; make such
  predicates `abbrev` (reducible) or `simp only [theDef]` first.
- Generic order lemmas (`le_trans`, `le_antisymm`) need the `Nat.`-prefix in bare
  core (no `Preorder` instances): `Nat.le_trans`, `Nat.le_antisymm`, etc.

## 4. Next phase + first concrete step
**Phase 2 — §4 Ontological Dependence** (PDF pp. 19–26). Create
`Vedanta/Ontology/Dependence.lean`, `import Vedanta.Ontology.Ranks`, add the line
to `Vedanta.lean`.
First step: **read §4 in full** (Def 5 dependence relation `D ⊆ 𝒳 × 𝒳`; Axioms
1–4; Thm 2 existence of ultimate reality; Thm 3 independence ≡ ultimate reality;
Example 9 existence-without-uniqueness). Then decide how `D` and the Axioms attach
to a `RankFun` — likely a new structure bundling a `RankFun` with `D` and the
four axioms as fields, mirroring how `NestedFam` bundled its laws. **Log in
FAITHFULNESS**: whether `𝒳` is globally finite (Axiom 1 `𝒳₁ ≠ ∅`, Thm 2 may need
finiteness — risk register §7) or finiteness is a per-theorem hypothesis.

Then: `lake build` green + zero warnings, no `sorry`, run `lean-review`, commit,
write `handover/phase-2.md`.
