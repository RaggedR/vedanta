-- ========================================
--  PART I.  TYPES
--
--  The whole development is MATHLIB-FREE: it builds its own ontology, language,
--  cognition and expressibility from scratch on Lean 4 core. The only core
--  (prelude) constructs it leans on are recalled here -- they are NOT ours.
-- ========================================

/-- Natural numbers. An ontological rank `ρ(x) ∈ {0,…,n}` is a `Nat` with a proof
    `ρ(x) ≤ n`; `0` = absolute nonexistence (asat), `n` = ultimate reality. -/
inductive Nat where
  | zero : Nat
  | succ (k : Nat) : Nat

/-- Lists. A finite enumeration of the universe `X` (the bare-core stand-in for
    "`X` is finite", §7.1.1) is a `List X` together with a completeness proof; big
    conjunctions/disjunctions over `X` are folds over it. -/
inductive List (α : Type u) where
  | nil : List α
  | cons (head : α) (tail : List α) : List α

/-- Equality. `a = b` is `Eq a b`; used for rank/dependence identities and the
    indiscernibility engine. -/
inductive Eq {α : Sort u} (a : α) : α → Prop where
  | refl : Eq a a

/-- Conjunction (a STRUCTURE: constructor `And.intro`, projections `.left`/`.right`)
    and disjunction -- truth-functional connectives of the object languages, and
    the shape of most theorem statements. -/
structure And (a b : Prop) : Prop where
  intro ::
  left  : a
  right : b

inductive Or (a b : Prop) : Prop where
  | inl (h : a) : Or a b
  | inr (h : b) : Or a b

/-- Classical reasoning. Two core primitives are used: `propext` (propositional
    extensionality -- equal truth values make equal propositions; it is the ONLY
    axiom several headline theorems, incl. the inexpressibility Thm 16, depend on)
    and `Classical.em` (excluded middle, standing in for the absent `by_contra`).
    `∃!`, `by_contra`, `Fintype`, `Finset`, `Set` are all ABSENT from bare core
    and hand-rolled (see `FAITHFULNESS.md`). -/
axiom propext {a b : Prop} : (a ↔ b) → a = b
-- `Classical.em (p : Prop) : p ∨ ¬p`  (from the core `Classical` namespace)

-- Everything from here on is OURS: the ontological models, the two object
-- languages, the knowledge operator, and the expressibility layer -- each an
-- `inductive`/`structure` with its auto-generated recursor.
