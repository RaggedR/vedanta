# Handover — Phase 0 (scaffold)

**Date:** 2027-01-01. **Status:** `lake build` green, `sorry`-free, committed.

## 1. What was done
- Toolchain pinned: `lean-toolchain` → `leanprover/lean4:v4.37.1` (current stable).
- `lakefile.toml`: **Mathlib-free**, no `[[require]]`, one lib `Vedanta`,
  `autoImplicit = false`.
- `Vedanta.lean`: library root with the per-phase import/status table and one
  sanity theorem `Vedanta.scaffold_ok : True`. Phase 1 adds the first real
  import here.
- `FAITHFULNESS.md`: created; entries F0.1 (Mathlib-free) and F0.2 (scope §3–§6).
- `.gitignore`: Lean/Lake artifacts.
- `implementation-plan.md`: §9 open questions replaced by the four **decisions**;
  phase table Phase 0 marked done; scope note added (stops at Phase 5).

## 2. Decisions resolved with Robin (now the standing contract — plan §9)
1. Toolchain: **near-Mathlib-free** (Lean core only).
2. Repo: **public** `RaggedR/vedanta`.
3. Review loop: **solo + `lean-review` skill** at each phase boundary.
4. Scope: **stop at §6 (Ātman = Brahman)** — Phases 0–5. §7–§9 deferred.

## 3. FAITHFULNESS entries added
F0.1 (toolchain), F0.2 (scope). No modeling choices yet — those begin in Phase 1.

## 4. Snags
None. Build is trivially green. First build resolves the toolchain (~2s).

## 5. Next phase + first concrete step
**Phase 1 — §3 Hierarchical ontology.** Create `Vedanta/Ontology/Ranks.lean`.
First step: **read §3 of the PDF in full** (pp. ~? — find the section), then
formalise in paper order:
- Def 1 hierarchy `ℛ_n = {0,…,n}`, Def 2 rank `ρ : 𝒳 → ℛ_n`, Def 3 existence
  predicate `Eᵢ(x) ⟺ ρ(x) ≥ i`.
- Prop 1 monotonicity (`Eⱼ ⟹ Eᵢ` for `i ≤ j`).
- Def 4 reality sets `𝒳ᵢ = {x : ρ(x) ≥ i}`, `𝒳₀ = 𝒳`; Prop 2 nestedness.
- **Thm 1** rank ⇄ nested-set-sequence bijection (`ρ(x) = max{i : x ∈ 𝒳ᵢ}`).

**Decide in Phase 1 and log in FAITHFULNESS:** is `𝒳` globally `[Fintype]`, or is
finiteness a per-theorem hypothesis? (Risk register §7.) Mathlib-free means `ℛ_n`
is naturally `Fin (n+1)` or a bounded `Nat`; pick the representation that makes
Thm 1's `max` cleanest on Lean core, and record why.

Then: `lake build` green, no `sorry`, run `lean-review`, commit, write
`handover/phase-1.md`.
