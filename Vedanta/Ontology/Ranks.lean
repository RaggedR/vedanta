/-!
# §3 — Hierarchical Ontology

Formalises §3 of Ghojogh, *An Epistemic Logic … Inspired by Advaita Vedānta*
(arXiv 2612.47808): ontological ranks, rank-dependent existence, reality sets,
and the equivalence of the two representations (Theorem 1).

**Mathlib-free.** Everything here is on Lean core. Modeling choices that Lean
forces (where the paper is informal) are logged in `FAITHFULNESS.md`:

- **F1.1** `ℛ_n = {0,…,n}` (Def 1) is represented as `Nat` carrying an explicit
  `≤ n` bound (`RankFun.rank_le`). Reality-set families are indexed over all `Nat`
  with a boundedness field (`NestedFam.bdd`) saying `𝒳ᵢ = ∅` for `i > n`, so the
  paper's finite sequence `𝒳₀,…,𝒳_n` is the restriction to `{0,…,n}`. This is
  canonically `Fin (n+1)`; bounded-Nat is chosen because all of §3's arithmetic
  (`≥`, `max`, transitivity) is cleanest on `Nat` in Lean core.
- **F1.2** A "set" `𝒳ᵢ ⊆ 𝒳` is represented extensionally by its membership
  predicate `𝒳 → Prop`; set equality / `⊆` are pointwise `Iff` / implication.
  The paper uses sets only extensionally, so nothing is lost.
- **F1.3** The existence predicate `Eᵢ` (Def 3) and monotonicity (Prop 1) are
  stated for all `i : Nat` rather than only `i ∈ {1,…,n}`. For `i = 0` the content
  is the trivial `E₀ ≡ True`; generalising the index is a harmless widening of a
  true statement, not a smuggled hypothesis.
- **F1.4** The backward map of Theorem 1 is `noncomputable` (it takes the finite
  `max` of an abstract, not-necessarily-decidable membership predicate, via
  `Classical.propDecidable`). The correspondence is a metatheorem, so this is
  costless.
- **F1.5** Bare Lean core (no Mathlib) provides neither the `ℕ` notation nor a
  classical `DecidablePred`; we use `Nat` throughout and make `maxIdx` classical
  internally (`open Classical`, from the core primitive `Classical.propDecidable`),
  so no decidability instance is threaded through its lemmas.
-/

namespace Vedanta
namespace Ontology

universe u v

variable {𝒳 : Type u} {n : Nat}

/-! ## Def 1–2 — ontological hierarchy and rank function

The ontological hierarchy `ℛ_n := {0,…,n}` (Def 1, Eq 1) and the rank function
`ρ : 𝒳 → ℛ_n` (Def 2, Eq 2) are packaged as a single bundle: a map into `Nat`
together with the proof that it lands in `{0,…,n}`. Rank `0` is absolute
nonexistence (*asat*), rank `n` is ultimate reality (*pāramārthika*). -/

/-- **Paper Def 2** (Ontological rank function `ρ : 𝒳 → ℛ_n`), with `ℛ_n`
inlined as the bound `rank x ≤ n` (F1.1). -/
structure RankFun (n : Nat) (𝒳 : Type u) where
  /-- `ρ(x)`, the ontological rank of `x`. -/
  rank : 𝒳 → Nat
  /-- `ρ(x) ∈ ℛ_n`, i.e. `ρ(x) ≤ n`. -/
  rank_le : ∀ x, rank x ≤ n

/-- Two rank functions with equal underlying maps are equal (the bound is a
proof, hence irrelevant). -/
theorem RankFun.ext {R S : RankFun n 𝒳} (h : R.rank = S.rank) : R = S := by
  cases R; cases S; cases h; rfl

/-! ## Def 3 — rank-dependent existence, and Prop 1 — monotonicity -/

/-- **Paper Def 3** (Eq 7): the rank-dependent existence predicate
`Eᵢ(x) ⟺ ρ(x) ≥ i`. Stated for all `i : Nat` (F1.3); for `i = 0` it is `True`. -/
abbrev RankFun.E (R : RankFun n 𝒳) (i : Nat) (x : 𝒳) : Prop := i ≤ R.rank x

/-- **Paper Prop 1** (Eq 8, monotonicity of existence): for `i ≤ j`,
`Eⱼ(x) ⟹ Eᵢ(x)`. -/
theorem RankFun.E_mono (R : RankFun n 𝒳) {i j : Nat} {x : 𝒳} (h : i ≤ j) :
    R.E j x → R.E i x := fun hj => Nat.le_trans h hj

/-! ## Def 4 — reality sets, and Prop 2 — nestedness

**Paper Def 4** (Eq 10): `𝒳ᵢ := {x | Eᵢ(x)} = {x | ρ(x) ≥ i}`, with the
convention `𝒳₀ := 𝒳`. Represented by its membership predicate (F1.2). The
convention `𝒳₀ = 𝒳` is *forced*, not imposed: `realitySet 0 x = (0 ≤ ρ x)`,
which is always true. -/
abbrev RankFun.realitySet (R : RankFun n 𝒳) (i : Nat) (x : 𝒳) : Prop := R.E i x

/-- `𝒳₀ = 𝒳`: every entity is in the rank-0 reality set. -/
theorem RankFun.mem_realitySet_zero (R : RankFun n 𝒳) (x : 𝒳) :
    R.realitySet 0 x := Nat.zero_le _

/-- **Paper Prop 2** (Eq 12, nestedness): `𝒳_n ⊆ … ⊆ 𝒳₁ ⊆ 𝒳₀`. For `i ≤ j`,
membership in `𝒳ⱼ` implies membership in `𝒳ᵢ`. (Set-theoretic restatement of
Prop 1.) -/
theorem RankFun.realitySet_nested (R : RankFun n 𝒳) {i j : Nat} {x : 𝒳} (h : i ≤ j) :
    R.realitySet j x → R.realitySet i x := R.E_mono h

/-! ## The nested-set side of the correspondence

An abstract "sequence of nested reality sets satisfying Eq 12": a membership
predicate `mem i x` that is down-closed in the index (`nested`), contains every
entity at index `0` (`top`, i.e. `𝒳₀ = 𝒳`), and is empty above `n` (`bdd`, i.e.
`𝒳ᵢ = ∅` for `i > n`, encoding that the sequence has only the terms `𝒳₀,…,𝒳_n`). -/

/-- A nested family of reality sets (the right-hand side of Theorem 1). -/
structure NestedFam (n : Nat) (𝒳 : Type u) where
  /-- `x ∈ 𝒳ᵢ`. -/
  mem : Nat → 𝒳 → Prop
  /-- Nestedness (Eq 12): `i ≤ j → 𝒳ⱼ ⊆ 𝒳ᵢ`. -/
  nested : ∀ i j (x : 𝒳), i ≤ j → mem j x → mem i x
  /-- `𝒳₀ = 𝒳`. -/
  top : ∀ x, mem 0 x
  /-- `𝒳ᵢ = ∅` for `i > n` (the sequence stops at `𝒳_n`). -/
  bdd : ∀ i (x : 𝒳), mem i x → i ≤ n

/-- Two families with equal membership predicates are equal. -/
theorem NestedFam.ext {F G : NestedFam n 𝒳} (h : F.mem = G.mem) : F = G := by
  cases F; cases G; cases h; rfl

/-! ## A finite maximum on Lean core

`maxIdx P m` is the greatest `i ≤ m` with `P i`, defaulting to `0`. It is the
Lean-core realisation of Eq (13)'s `max{i ∈ ℛ_n | x ∈ 𝒳ᵢ}` — searched by
downward recursion so no `Finset`/`Fintype` is needed. -/

open Classical in
/-- Greatest `i ≤ m` satisfying `P`, or `0`. Classical over an arbitrary
predicate (F1.5), hence `noncomputable` — the examples below are unaffected, as
they never call `maxIdx`. -/
noncomputable def maxIdx (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | m + 1 => if P (m + 1) then m + 1 else maxIdx P m

theorem maxIdx_le (P : Nat → Prop) : ∀ m, maxIdx P m ≤ m
  | 0 => Nat.le_refl 0
  | m + 1 => by
    simp only [maxIdx]
    split
    · exact Nat.le_refl _
    · exact Nat.le_succ_of_le (maxIdx_le P m)

/-- If `P 0`, the maximum is itself a satisfied index. -/
theorem maxIdx_sat (P : Nat → Prop) (h0 : P 0) : ∀ m, P (maxIdx P m)
  | 0 => h0
  | m + 1 => by
    simp only [maxIdx]
    split
    · next h => exact h
    · exact maxIdx_sat P h0 m

/-- Any satisfied index `≤ m` is `≤` the maximum (search correctness). -/
theorem le_maxIdx (P : Nat → Prop) {i : Nat} (hi : P i) :
    ∀ {m}, i ≤ m → i ≤ maxIdx P m := by
  intro m
  induction m with
  | zero => intro h; exact h
  | succ m ih =>
    intro h
    simp only [maxIdx]
    split
    · exact h
    · next hP =>
      have hne : i ≠ m + 1 := fun he => hP (he ▸ hi)
      exact ih (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hne))

/-- **Eq (14)**, abstractly: for a down-closed `P` with `P 0`, below the bound
`m` the maximum characterises membership — `i ≤ maxIdx P m ↔ P i`. This single
bi-implication is the cut that drives Theorem 1. -/
theorem le_maxIdx_iff (P : Nat → Prop)
    (dc : ∀ i j, i ≤ j → P j → P i) (h0 : P 0) {i m : Nat} (hi : i ≤ m) :
    i ≤ maxIdx P m ↔ P i :=
  ⟨fun h => dc i (maxIdx P m) h (maxIdx_sat P h0 m), fun h => le_maxIdx P h hi⟩

/-! ## The two maps -/

/-- Forward map (Eq 10): a rank function gives its nested family of reality
sets, `𝒳ᵢ = {x | ρ(x) ≥ i}`. -/
def RankFun.toFamily (R : RankFun n 𝒳) : NestedFam n 𝒳 where
  mem i x := i ≤ R.rank x
  nested _ _ _ hij hj := Nat.le_trans hij hj
  top _x := Nat.zero_le _
  bdd _ x h := Nat.le_trans h (R.rank_le x)

/-- Membership in the generated family is `ρ(x) ≥ i` (projection lemma, Eq 10). -/
@[simp] theorem RankFun.toFamily_mem (R : RankFun n 𝒳) (i : Nat) (x : 𝒳) :
    R.toFamily.mem i x = (i ≤ R.rank x) := rfl

/-- Backward map (Eq 13): a nested family gives the rank
`ρ(x) = max{i | x ∈ 𝒳ᵢ}`. `noncomputable` (F1.4): the max is taken over an
abstract membership predicate via classical decidability. -/
noncomputable def NestedFam.toRank (F : NestedFam n 𝒳) : RankFun n 𝒳 where
  rank x := maxIdx (fun i => F.mem i x) n
  rank_le _x := maxIdx_le _ n

/-- The recovered rank is the max index whose set contains `x` (projection
lemma, Eq 13). -/
@[simp] theorem NestedFam.toRank_rank (F : NestedFam n 𝒳) (x : 𝒳) :
    F.toRank.rank x = maxIdx (fun i => F.mem i x) n := rfl

/-! ## Theorem 1 — the two representations are the same data -/

/-- Round-trip `ρ ↦ (𝒳ᵢ) ↦ ρ` is the identity: recovering the rank from the
reality sets it generates gives back `ρ`. -/
theorem RankFun.toRank_toFamily (R : RankFun n 𝒳) : R.toFamily.toRank = R := by
  apply RankFun.ext
  funext x
  simp only [NestedFam.toRank_rank, RankFun.toFamily_mem]
  apply Nat.le_antisymm
  · exact maxIdx_sat (fun i => i ≤ R.rank x) (Nat.zero_le _) n
  · exact le_maxIdx (fun i => i ≤ R.rank x) (Nat.le_refl _) (R.rank_le x)

/-- Round-trip `(𝒳ᵢ) ↦ ρ ↦ (𝒳ᵢ)` is the identity: the reality sets generated by
the recovered rank are the originals. This is Eq (14) in force. -/
theorem NestedFam.toFamily_toRank (F : NestedFam n 𝒳) : F.toRank.toFamily = F := by
  apply NestedFam.ext
  funext i x
  simp only [RankFun.toFamily_mem, NestedFam.toRank_rank]
  by_cases hi : i ≤ n
  · exact propext
      (le_maxIdx_iff (fun k => F.mem k x)
        (fun a b hab hb => F.nested a b x hab hb) (F.top x) hi)
  · refine propext ⟨fun h => absurd (Nat.le_trans h (maxIdx_le _ n)) hi,
      fun h => absurd (F.bdd i x h) hi⟩

/-- A one-to-one correspondence (the Mathlib-free stand-in for `≃`). -/
structure Corr (A : Type u) (B : Type v) where
  fwd : A → B
  bwd : B → A
  bwd_fwd : ∀ a, bwd (fwd a) = a
  fwd_bwd : ∀ b, fwd (bwd b) = b

/-- **Paper Theorem 1** (Equivalent representations of the ontological
hierarchy): rank functions `ρ : 𝒳 → ℛ_n` and nested reality-set sequences
(Eq 12) are in one-to-one correspondence, via Eq (10) and Eq (13). -/
noncomputable def rankFamilyCorr (n : Nat) (𝒳 : Type u) :
    Corr (RankFun n 𝒳) (NestedFam n 𝒳) where
  fwd := RankFun.toFamily
  bwd := NestedFam.toRank
  bwd_fwd := RankFun.toRank_toFamily
  fwd_bwd := NestedFam.toFamily_toRank

/-! ## Example 6–8 — the rope and the snake

A concrete model (paper Example 6): someone sees a rope in the dark as a snake.
`h` = horn of a tortoise, `s` = illusory snake, `r` = rope, `b` = Brahman, over
the four levels of reality `ℛ_3 = {0,1,2,3}`. We verify Table 2 and the nested
reality sets of Example 8 by `decide` — the abstraction, grounded. -/

/-- The four entities of Example 6. -/
inductive Entity | horn | snake | rope | brahman
  deriving DecidableEq

open Entity

/-- Ranks (Eq 6): `ρ(h)=0, ρ(s)=1, ρ(r)=2, ρ(b)=3`. -/
def Entity.rho : Entity → Nat
  | horn => 0 | snake => 1 | rope => 2 | brahman => 3

/-- The Example 6 rank function over `ℛ_3`. -/
def exampleRank : RankFun 3 Entity where
  rank := Entity.rho
  rank_le x := by cases x <;> decide

-- Table 2, row *illusory snake* (ρ = 1): E₁ true, E₂ and E₃ false.
example : exampleRank.E 1 snake := by decide
example : ¬ exampleRank.E 2 snake := by decide
example : ¬ exampleRank.E 3 snake := by decide

-- Table 2, row *rope* (ρ = 2): E₁, E₂ true, E₃ false.
example : exampleRank.E 1 rope ∧ exampleRank.E 2 rope ∧ ¬ exampleRank.E 3 rope := by
  decide

-- Table 2, rows *horn* (ρ = 0, no existence) and *Brahman* (ρ = 3, all).
example : ¬ exampleRank.E 1 horn := by decide
example : exampleRank.E 1 brahman ∧ exampleRank.E 2 brahman ∧ exampleRank.E 3 brahman := by
  decide

-- Example 8, reality sets: 𝒳₃ = {b}, 𝒳₂ = {r,b}.
example : exampleRank.realitySet 3 brahman := by decide
example : ¬ exampleRank.realitySet 3 rope := by decide
example : exampleRank.realitySet 2 rope ∧ exampleRank.realitySet 2 brahman := by decide

end Ontology
end Vedanta
