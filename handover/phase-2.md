# Handover — Phase 2 (§4 Ontological Dependence)

**Date:** 2027-01-01. **Status:** `lake build` green, zero warnings, `sorry`-free,
committed. Self-reviewed against the `lean-review` rubric (the duplicate-climb
finding was acted on — folded two aux lemmas into one `climb` engine).

## 1. What was formalised — `Vedanta/Ontology/Dependence.lean`
- `OntoModel` — the bundle: `extends RankFun` + `D : 𝒳 → 𝒳 → Prop` + Axioms 1–4
  as fields (`ax_pos`, `ax_dep`, `ax_trans`, `ax_ground`). Def 5.
- `OntoModel.pos_dim` — `0 < n` (Axiom 1 forces it; F2.2).
- `OntoModel.irrefl`, `OntoModel.asymm` — Prop 3 (⇒ `D` a strict partial order).
- `OntoModel.climb` — the measure-induction engine (fuel `k = n − ρ(x)`).
- `OntoModel.exists_top_ground` — **Cor 2** (ultimate ground; uses Axiom 3).
- `OntoModel.exists_top` — **Theorem 2** (∃ b, ρ(b) = n; Brahman exists).
- `OntoModel.J` (`abbrev`) — Def 7 (independence).
- `OntoModel.J_iff_top` — **Theorem 3** (`J(x) ⟺ ρ(x) = n`).
- `OntoModel.exists_independent` — **Cor 3**.
- `Ent9`/`rho9`/`d9`/`D9`/`exampleModel9` + 3 `example`s — **Example 9**
  (existence without uniqueness; two distinct ultimate entities, both `J`).

## 2. FAITHFULNESS entries added
F2.1–F2.4 (see `FAITHFULNESS.md`): `D` as predicate; `n ≥ 1` derived not assumed;
Thm 2 by measure-induction internalising Chain/Prop 4/Cor 1 (Def 6/Prop 4/Cor 1
not separately formalised); non-emptiness as `∃`. **Finiteness resolved: `𝒳` is
NOT required finite** — only the rank hierarchy is bounded (the `RankFun` bound).
No `[Fintype 𝒳]` anywhere. This settles the §7 risk-register finiteness question
for the whole development.

## 3. New bare-core snags banked this phase (add to the Phase-1 list)
- **`variable (M : T)` only auto-includes `M` where the *statement* mentions it.**
  A theorem whose statement doesn't name `M` (e.g. `pos_dim : 0 < n`) silently
  drops it → "unknown identifier `M.foo`". Fix: bind `(M : OntoModel n 𝒳)`
  explicitly in every declaration (also required for `M.foo` dot-notation).
- **`by_contra` is NOT a bare-core tactic** ("unknown tactic"). Use
  `by_cases h : P` + `exact`/`exfalso`. (`by_cases` *is* core.)
- **`extends` field access:** `M.rank` (dot) works; the explicit constant is
  `RankFun.rank`, not `OntoModel.rank` (so `@OntoModel.rank` fails — use dot).
- **`rintro ⟨_,_⟩` / anonymous-constructor `refine ⟨_,_⟩` need the target
  reducible.** A `def … : Prop := _ ∧ _` won't destructure; make it `abbrev`
  (as with `J`). Same reducibility lesson as Phase 1's `E`.
- `omega` is in bare core and handles all the `n − ρ` truncated-subtraction
  arithmetic — lean on it for the glue, keep the axiom applications explicit.

## 4. Next phase + first concrete step
**Phase 3 — §5.1–5.4 the epistemic layer** (PDF pp. 26–34; I've read p. 26, the
start). Create `Vedanta/Epistemic/Language.lean`, `import Vedanta.Ontology.Dependence`,
add it to `Vedanta.lean`.
Read §5.1–5.4 in full first. Expected content:
- §5.1 Def 8 epistemic state space `𝒮`; **attributed rank** `ρ̂(s, x)` (the rank
  an individual in state `s` ascribes to `x`) — likely a field
  `rhoHat : 𝒮 → 𝒳 → Nat` (bounded by `n`), a *second* rank function per state.
- §5.2 ontological error / ignorance (where `ρ̂(s,x) ≠ ρ(x)`).
- §5.3 the object **Language**: `inductive Form` (syntax) + a two-valued
  recursive `eval` (semantics), with *actual* vs *attributed* truth — the design
  decision here (the signature of `Form`) is load-bearing for §6–§9, so choose it
  carefully and **log it in FAITHFULNESS**. Mathlib's modal support is thin and
  we're Mathlib-free anyway, so we build `Form`/`eval` by hand (expected, easy).
- §5.4 characterization of ontological ignorance.

**Design caution (plan §7):** the `Form` signature is the one expensive-to-unwind
choice in the whole build. Keep it minimal — just what §6 (identity) needs, since
scope stops at §6. Don't over-build for §7–§9.

Then: `lake build` green + zero warnings, no `sorry`, self-review vs the
`lean-review` rubric, commit, write `handover/phase-3.md`.
