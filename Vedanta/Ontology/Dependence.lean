import Vedanta.Ontology.Ranks

/-!
# §4 — Ontological Dependence and Independence

Formalises §4 of Ghojogh (arXiv 2612.47808): the dependence relation `D`, the
four axioms, the existence of ultimate reality (Brahman), and the identification
of ontological independence with ultimate reality. Mathlib-free.

The whole section is organised around one bundle, `OntoModel`: a `RankFun`
(from §3) together with a dependence relation `D` and **Axioms 1–4** as fields.
Every theorem is then a statement *about this bundle* — exactly the audit the
paper asks for.

Faithfulness notes (logged in `FAITHFULNESS.md`):

- **F2.1** `D ⊆ 𝒳 × 𝒳` (Def 5) is a two-place predicate `D : 𝒳 → 𝒳 → Prop`
  (the extensional view of a relation; cf. F1.2).
- **F2.2** The paper's Def 1 assumes `n ≥ 1`. We do **not** carry it: Axiom 1
  (`ax_pos`) already forces `n ≥ 1`, since a positive-rank entity has
  `0 < ρ(x) ≤ n`. Recorded as the theorem `OntoModel.pos_dim`. The axiom set is
  thus leaner than the prose.
- **F2.3** Theorem 2 is proved by induction on the measure `n − ρ(x)` directly,
  which *internalises* the paper's Chain/Prop 4/Cor 1 machinery (the chain-length
  bound `k ≤ n − ρ(x₀)` is exactly this decreasing measure). The explicit `Chain`
  type is therefore not formalised; the mathematical content is identical.
- **F2.4** `𝒳_n ≠ ∅` etc. are rendered as `∃ b, ρ(b) = n` (existence of a
  witness), the extensional reading of non-emptiness.
-/

namespace Vedanta
namespace Ontology

universe u

variable {𝒳 : Type u} {n : Nat}

/-! ## Def 5 + Axioms 1–4 — the ontological model -/

/-- An **ontological model**: a rank function (§3) with a dependence relation `D`
and the four axioms of §4.1. `D x y` reads "`x` is ontologically dependent on
`y`" / "`y` is a ground of `x`" (Def 5). -/
structure OntoModel (n : Nat) (𝒳 : Type u) extends RankFun n 𝒳 where
  /-- **Def 5**: the ontological dependence relation `D ⊆ 𝒳 × 𝒳`. -/
  D : 𝒳 → 𝒳 → Prop
  /-- **Axiom 1** (Eq 16, existence of positive reality): `∃ x, ρ(x) > 0`. -/
  ax_pos : ∃ x, 0 < rank x
  /-- **Axiom 2** (Eq 17, dependence and rank): `D(x,y) ⟹ 0 < ρ(x) < ρ(y)`. -/
  ax_dep : ∀ x y, D x y → 0 < rank x ∧ rank x < rank y
  /-- **Axiom 3** (Eq 18, transitivity): `D(x,y) ∧ D(y,z) ⟹ D(x,z)`. -/
  ax_trans : ∀ x y z, D x y → D y z → D x z
  /-- **Axiom 4** (Eq 19, existence of a ground): `0 < ρ(x) < n ⟹ ∃ y, D(x,y)`. -/
  ax_ground : ∀ x, 0 < rank x → rank x < n → ∃ y, D x y

/-- **F2.2**: Axiom 1 forces `n ≥ 1` (the paper's Def 1 assumption is redundant). -/
theorem OntoModel.pos_dim (M : OntoModel n 𝒳) : 0 < n := by
  obtain ⟨x, hx⟩ := M.ax_pos
  have := M.rank_le x
  omega

/-! ## Prop 3 — `D` is a strict partial order -/

/-- **Paper Prop 3** (Eq 20, irreflexivity): `¬ D(x,x)`. -/
theorem OntoModel.irrefl (M : OntoModel n 𝒳) (x : 𝒳) : ¬ M.D x x := by
  intro h
  exact Nat.lt_irrefl _ (M.ax_dep x x h).2

/-- **Paper Prop 3** (Eq 21, asymmetry): `D(x,y) ⟹ ¬ D(y,x)`. With `ax_trans`,
`D` is thus a strict partial order on `𝒳`. -/
theorem OntoModel.asymm (M : OntoModel n 𝒳) {x y : 𝒳} (h : M.D x y) : ¬ M.D y x := by
  intro h'
  exact Nat.lt_irrefl _ (Nat.lt_trans (M.ax_dep x y h).2 (M.ax_dep y x h').2)

/-! ## The climb — Theorem 2 and Corollary 2

One engine, two consequences. From any positive-rank non-top entity, Axiom 4
produces a ground of strictly greater rank (Axiom 2); the measure `n − ρ` strictly
decreases, so after finitely many steps the rank reaches `n`, and transitivity
(Axiom 3) accumulates the dependence `D(x, b)` all the way up. This single
measure-induction *internalises* the paper's Chain / Prop 4 / Cor 1 machinery
(F2.3): the chain-length bound `k ≤ n − ρ(x₀)` **is** the induction fuel `k`.
Theorem 2 (existence) and Corollary 2 (an ultimate ground) both fall out. -/

/-- The climbing engine: from `x` with `0 < ρ(x) < n` and `n − ρ(x) ≤ k`, there
is an ultimate `b` (`ρ(b) = n`) on which `x` ontologically depends. Induction on
the fuel `k`. -/
theorem OntoModel.climb (M : OntoModel n 𝒳) :
    ∀ (k : Nat) (x : 𝒳), 0 < M.rank x → M.rank x < n → n - M.rank x ≤ k →
      ∃ b, M.rank b = n ∧ M.D x b := by
  intro k
  induction k with
  | zero =>
    -- `ρ(x) < n` forces `n − ρ(x) ≥ 1`, contradicting `≤ 0`.
    intro x _ hlt hk
    exfalso
    omega
  | succ k ih =>
    intro x hx hlt hk
    obtain ⟨y, hxy⟩ := M.ax_ground x hx hlt
    obtain ⟨hy0, hyr⟩ := M.ax_dep x y hxy
    have hle := M.rank_le y
    by_cases hyn : M.rank y = n
    · exact ⟨y, hyn, hxy⟩
    · -- `0 < ρ(y)` and `ρ(y) < n` from `0 < ρ(x) < ρ(y) ≤ n`; `n − ρ(y) ≤ k`.
      obtain ⟨b, hbn, hyb⟩ := ih y (by omega) (by omega) (by omega)
      exact ⟨b, hbn, M.ax_trans x y b hxy hyb⟩

/-- **Paper Corollary 2** (Eq 25, existence of an ultimate ground): every entity
with `0 < ρ(x) < n` ontologically depends on some `b` with `ρ(b) = n`. -/
theorem OntoModel.exists_top_ground (M : OntoModel n 𝒳) (x : 𝒳)
    (hx : 0 < M.rank x) (hlt : M.rank x < n) : ∃ b, M.rank b = n ∧ M.D x b :=
  M.climb n x hx hlt (by have := M.rank_le x; omega)

/-- **Paper Theorem 2** (Eq 24, existence of ultimate reality): `∃ b, ρ(b) = n`,
i.e. `𝒳_n ≠ ∅`. The existence of **Brahman** — the climb either starts at the top
already, or reaches it via `exists_top_ground`. -/
theorem OntoModel.exists_top (M : OntoModel n 𝒳) : ∃ b, M.rank b = n := by
  obtain ⟨x, hx⟩ := M.ax_pos
  by_cases hn : M.rank x = n
  · exact ⟨x, hn⟩
  · have hlt : M.rank x < n := by have := M.rank_le x; omega
    obtain ⟨b, hbn, _⟩ := M.exists_top_ground x hx hlt
    exact ⟨b, hbn⟩

/-! ## Def 7 + Theorem 3 — independence is ultimate reality -/

/-- **Paper Def 7** (Eq 27, ontological independence): `J(x)` holds iff `x` has
positive rank and is a ground-free entity (`E₁(x) ∧ ¬∃ y, D(x,y)`). The `E₁`
clause excludes the absolutely nonexistent (which vacuously depend on nothing). -/
abbrev OntoModel.J (M : OntoModel n 𝒳) (x : 𝒳) : Prop := 0 < M.rank x ∧ ¬ ∃ y, M.D x y

/-- **Paper Theorem 3** (Eq 28): an entity is ontologically independent iff it has
the highest ontological rank — `J(x) ⟺ ρ(x) = n`. So the independent entities are
exactly those of ultimate reality. -/
theorem OntoModel.J_iff_top (M : OntoModel n 𝒳) (x : 𝒳) : M.J x ↔ M.rank x = n := by
  constructor
  · rintro ⟨hpos, hnodep⟩
    by_cases hn : M.rank x = n
    · exact hn
    · exfalso
      have hlt : M.rank x < n := by have := M.rank_le x; omega
      exact hnodep (M.ax_ground x hpos hlt)
  · intro hn
    have hdim := M.pos_dim
    refine ⟨by omega, ?_⟩
    rintro ⟨y, hy⟩
    have := M.rank_le y
    exact absurd (M.ax_dep x y hy).2 (by omega)

/-- **Paper Corollary 3** (Eq 31, existence of an independent entity): `∃ b, J(b)`.
Combined with Theorem 3, the independent and the ultimate coincide and are
nonempty — the set-up for the uniqueness question answered in §6. -/
theorem OntoModel.exists_independent (M : OntoModel n 𝒳) : ∃ b, M.J b := by
  obtain ⟨b, hb⟩ := M.exists_top
  exact ⟨b, (M.J_iff_top b).mpr hb⟩

/-! ## Example 9 — existence does not force uniqueness

`n = 3`, four distinct entities with two of ultimate rank. All four axioms hold,
yet `𝒳₃ = {b₁, b₂}` has two elements: Theorem 2 gives existence, but uniqueness
fails. This is precisely what §6 must repair to reach `Ātman = Brahman`. -/

/-- The four entities of Example 9. -/
inductive Ent9 | x1 | x2 | b1 | b2
  deriving DecidableEq

open Ent9

/-- Ranks: `ρ(x₁)=ρ(x₂)=2`, `ρ(b₁)=ρ(b₂)=3`. -/
def rho9 : Ent9 → Nat
  | x1 => 2 | x2 => 2 | b1 => 3 | b2 => 3

/-- Dependence as a decidable `Bool` core. -/
def d9 : Ent9 → Ent9 → Bool
  | x1, b1 => true | x2, b2 => true | _, _ => false

/-- `D = {(x₁,b₁), (x₂,b₂)}` (an `abbrev`, so `decide` sees the `Bool` core). -/
abbrev D9 (x y : Ent9) : Prop := d9 x y = true

/-- Example 9 as an `OntoModel` over `ℛ_3`. All four axioms discharged by finite
case analysis (`decide`). -/
def exampleModel9 : OntoModel 3 Ent9 where
  rank := rho9
  rank_le x := by cases x <;> decide
  D := D9
  ax_pos := ⟨x1, by decide⟩
  ax_dep := by intro x y; cases x <;> cases y <;> decide
  ax_trans := by intro x y z; cases x <;> cases y <;> cases z <;> decide
  ax_ground := by
    intro x hx hlt
    cases x
    · exact ⟨b1, by decide⟩
    · exact ⟨b2, by decide⟩
    · exact absurd hlt (by decide)
    · exact absurd hlt (by decide)

-- Existence of ultimate reality holds (Theorem 2 applies to the model)…
example : ∃ b, exampleModel9.rank b = 3 := exampleModel9.exists_top

-- …yet there are two distinct entities of ultimate rank: uniqueness fails.
example : exampleModel9.rank b1 = 3 ∧ exampleModel9.rank b2 = 3 ∧ b1 ≠ b2 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

-- Both are ontologically independent (Theorem 3): `𝒳_J = 𝒳_n`, not a singleton.
example : exampleModel9.J b1 ∧ exampleModel9.J b2 :=
  ⟨(exampleModel9.J_iff_top b1).mpr (by decide),
   (exampleModel9.J_iff_top b2).mpr (by decide)⟩

end Ontology
end Vedanta
