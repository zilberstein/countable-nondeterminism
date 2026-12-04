import CountableNondeterminism.ExecTree.Membership
import Mathlib.Basic.Countable.Defs

/-!
# Countable nondeterministic choice

* `ExecTree.branch g` makes one choice `n : ℕ` among the indices where the partial map
  `g : ℕ → Option α` is defined, and finishes in the value of `g n`. Its paths are the
  one-step paths `[n]` with `g n ≠ none`. Every other index maps to `⊥` (recall that
  `WithBot α` is `Option α`).
* `ExecTree.nondet f`, for `f : ι → α` with `ι` countable, chooses an `i : ι` and finishes in
  `f i`. Branches are numbered by a fixed injection `e : ι → ℕ`: branch `e i` finishes in
  `f i`, and indices outside the range of `e` map to `⊥`. The empty choice has no outcome,
  so it is `⊥`.
-/

open Trace

namespace ExecTree
variable {α ι : Type*}

/-! ### Branching over `ℕ` -/

/-- One choice `n : ℕ` with `g n ≠ none`, finishing in `g n`. -/
def branch (g : ℕ → Option α) (hg : ∃ n, g n ≠ none) : ExecTree α where
  traces := {h | ∃ n, g n ≠ none ∧ h = .fin [n]}
  out
    | [n] => g n
    | _ => ⊥
  nonempty := let ⟨n, hn⟩ := hg; ⟨_, n, hn, rfl⟩
  flat := by
    rintro _ ⟨n, -, rfl⟩ _ ⟨m, -, rfl⟩ h
    exact congrArg fin ((fin_le_fin.1 h).eq_of_length rfl)
  closed f hf := by
    obtain ⟨_, ⟨m, -, rfl⟩, h⟩ := hf 2
    have := (fin_le_fin.1 h).length_le
    simp only [length_take, List.length_cons, List.length_nil, Nat.reduceAdd] at this
    omega
  out_bot
    | [n], hl => by
      by_contra hn
      exact hl ⟨n, hn, rfl⟩
    | [], _ => rfl
    | _ :: _ :: _, _ => rfl

variable {g : ℕ → Option α} {hg : ∃ n, g n ≠ none}

@[simp]
theorem branch_out_singleton (n : ℕ) : (branch g hg).out [n] = g n := rfl

theorem branch_out_eq_coe_iff {l : List ℕ} {x : α} :
    (branch g hg).out l = x ↔ ∃ n, l = [n] ∧ g n = some x := by
  match l with
  | [n] =>
    simp only [branch_out_singleton, List.cons.injEq, and_true, exists_eq_left']
    rfl
  | [] =>
    simp only [branch, WithBot.bot_ne_coe, List.nil_eq, reduceCtorEq, false_and, exists_false]
  | _ :: _ :: _ =>
    simp only [branch, WithBot.bot_ne_coe, List.cons.injEq, reduceCtorEq, and_false,
      false_and, exists_false]

@[simp]
theorem mem_branch {x : α} : x ∈ branch g hg ↔ ∃ n, g n = some x := by
  simp only [mem_def, branch_out_eq_coe_iff]
  exact ⟨fun ⟨_, n, _, h⟩ => ⟨n, h⟩, fun ⟨n, h⟩ => ⟨[n], n, rfl, h⟩⟩

/-! ### Choice over a countable type -/

/-- The branch map of `nondet f` for an injection `e : ι → ℕ`: index `e i` goes to `f i`,
indices outside the range of `e` to `none`. -/
noncomputable def nondetBranch (e : ι → ℕ) (f : ι → α) (n : ℕ) : Option α :=
  (Function.partialInv e n).map f

theorem nondetBranch_eq_some_iff {e : ι → ℕ} (he : e.Injective) {f : ι → α} {n : ℕ} {x : α} :
    nondetBranch e f n = some x ↔ ∃ i, e i = n ∧ f i = x := by
  simp only [nondetBranch, Option.map_eq_some_iff]
  exact exists_congr fun i => and_congr_left' (he.isPartialInv i n)

theorem exists_nondetBranch_ne_none [Nonempty ι] {e : ι → ℕ} (he : e.Injective) (f : ι → α) :
    ∃ n, nondetBranch e f n ≠ none := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨e i, fun h => Option.some_ne_none (f i)
    (((nondetBranch_eq_some_iff he).2 ⟨i, rfl, rfl⟩).symm.trans h)⟩

/-- Nondeterministic choice of an `i : ι`, finishing in `f i`. A fixed injection
`ι → ℕ` numbers the branches. -/
noncomputable def nondet [Countable ι] (f : ι → α) : ExecTree α :=
  open scoped Classical in
  if _ : Nonempty ι then
    branch (nondetBranch (Countable.exists_injective_nat ι).choose f)
      (exists_nondetBranch_ne_none (Countable.exists_injective_nat ι).choose_spec f)
  else ⊥

theorem nondet_of_isEmpty [Countable ι] [IsEmpty ι] (f : ι → α) : nondet f = ⊥ := by
  have h : ¬ Nonempty ι := not_nonempty_iff.2 ‹_›
  simp only [nondet, h, dite_false]

@[simp]
theorem mem_nondet [Countable ι] {f : ι → α} {x : α} : x ∈ nondet f ↔ ∃ i, f i = x := by
  by_cases h : Nonempty ι
  · simp only [nondet, h, dite_true, mem_branch,
      nondetBranch_eq_some_iff (Countable.exists_injective_nat ι).choose_spec]
    exact ⟨fun ⟨_, i, _, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨_, i, rfl, hi⟩⟩
  · simp only [nondet, h, dite_false, not_mem_bot, false_iff, not_exists]
    exact fun i _ => h ⟨i⟩

end ExecTree
