# FAITHFULNESS.md — paper ↔ formalisation divergences

The theorems we prove are theorems **about Ghojogh's axioms**, not about Brahman.
Every place Lean forces a modeling choice the paper left informal is logged here,
with its justification. These are the *findings*, not nuisances (see
`implementation-plan.md` §4).

Format: one entry per choice, newest at the bottom of its phase block. Each entry
names the paper location, the Lean choice, and *why* it is faithful (or where it
knowingly departs, flagged **DEPARTURE**).

---

## Phase 0 — scaffold

- **F0.1 Toolchain: Mathlib-free (Lean core only).** The paper's own framing is
  "relatively elementary mathematical tools — set theory, functions, relations,
  propositional logic." Nothing in §3–§6 (our scope) needs Mathlib's deep theory;
  the finite-set and order facts required are small and will be proved in-tree.
  *Faithfulness impact:* none — if anything it sharpens the audit, since we cannot
  silently lean on a large library to discharge a step the paper would have had to
  argue. Risk: we re-derive a few `Finset`/`max`-style lemmas by hand. Accepted.
- **F0.2 Scope: §3–§6 (through Ātman = Brahman).** Phases 7–8 (§7 Māyā/liberation
  is Phase 6 — *in* scope; §8 revision and §9 inexpressibility) are deferred. This
  is a scope decision, not a faithfulness claim: the §6 summit (uniqueness of
  Brahman, Ātman = Brahman) is self-contained and does not depend on §7–§9.

  *Correction to self:* the scope is Phases 0–5, i.e. §3, §4, §5.1–5.7, §6. §7
  (Māyā) is Phase 6 and is **out** of the current scope. If the §6 summit lands
  well and Robin wants to continue, §7–§9 resume from the plan's phase table.
