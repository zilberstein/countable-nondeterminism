import CountableNondeterminism.ExecTree.BindContinuous
import CountableNondeterminism.ExecTree.MembershipMonad
import CountableNondeterminism.ExecTree.Nondet

/-!
# Choice between execution trees

`ExecTree.pick e he κ` chooses an `i : ι` and continues as `κ i`. The branch for `i` is
labelled `e i`, for an injective labelling `e : ι → ℕ`.

* A choice with exactly one option takes no step: `pick e he κ = κ default`.
* An empty choice is `⊥`.
* Otherwise `pick e he κ` is one step of `branch`, then `κ`.

Taking the labelling as an argument lets a client choose meaningful labels (for example,
the names of the nodes being chosen), so that renaming the options renames the branches.
`ExecTree.nondetTree` uses a fixed labelling of a countable type instead.

`pick` is ω-Scott continuous in `κ` and distributes over `bind` (`bind_pick`).
-/

open OmegaCompletePartialOrder

namespace ExecTree
variable {α β ι : Type*}

theorem bot_bind (f : α → ExecTree β) : (⊥ : ExecTree α).bind f = ⊥ := by
  ext1
  · ext h
    constructor
    · rintro (⟨hh, -⟩ | ⟨g, s, k, -, hg, -⟩)
      · exact hh
      · exact (WithBot.bot_ne_coe hg).elim
    · exact fun hh => Or.inl ⟨hh, fun _ _ => rfl⟩
  · funext l
    refine WithBot.eq_of_forall_coe_iff fun t => ?_
    rw [bind_out_eq_coe_iff]
    constructor
    · rintro ⟨g, s, l', -, hg, -⟩
      exact (WithBot.bot_ne_coe hg).elim
    · exact fun h => (WithBot.bot_ne_coe h).elim

/-! ### Labelled choice -/

section pick
variable (e : ι → ℕ) (he : e.Injective)

open scoped Classical in
/-- Choice of an `i : ι`, continuing as `κ i`; the branch for `i` is labelled `e i`.
A choice with one option takes no step, and an empty choice is `⊥`. -/
noncomputable def pick (κ : ι → ExecTree α) : ExecTree α :=
  if h : ∃ i : ι, ∀ j, j = i then κ h.choose
  else if _ : Nonempty ι then (branch (nondetBranch e id) (exists_nondetBranch_ne_none he id)).bind κ
  else ⊥

variable {e he}

theorem pick_of_exists_forall_eq (h : ∃ i : ι, ∀ j, j = i) :
    pick e he (α := α) = fun κ => κ h.choose := by
  funext κ
  simp only [pick, h, dite_true]

theorem pick_of_not_exists_forall_eq (h : ¬ ∃ i : ι, ∀ j, j = i) [hι : Nonempty ι] :
    pick e he (α := α) =
      fun κ => (branch (nondetBranch e id) (exists_nondetBranch_ne_none he id)).bind κ := by
  funext κ
  simp only [pick, h, hι, dite_false, dite_true]

theorem pick_of_isEmpty [IsEmpty ι] : pick e he (α := α) = fun _ => ⊥ := by
  funext κ
  have h : ¬ ∃ i : ι, ∀ j, j = i := fun ⟨i, _⟩ => IsEmpty.false i
  have h' : ¬ Nonempty ι := not_nonempty_iff.2 ‹_›
  simp only [pick, h, h', dite_false]

@[simp]
theorem pick_unique [Unique ι] (κ : ι → ExecTree α) : pick e he κ = κ default := by
  rw [pick_of_exists_forall_eq ⟨default, Unique.eq_default⟩]
  exact congrArg κ (Subsingleton.elim _ _)

theorem ωScottContinuous_pick : ωScottContinuous (pick e he (α := α)) := by
  by_cases h : ∃ i : ι, ∀ j, j = i
  · rw [pick_of_exists_forall_eq h]
    exact ωScottContinuous.apply _
  · cases isEmpty_or_nonempty ι
    · rw [pick_of_isEmpty]
      exact ωScottContinuous.const
    · rw [pick_of_not_exists_forall_eq h]
      exact ωScottContinuous_bind_right _

theorem monotone_pick : Monotone (pick e he (α := α)) := ωScottContinuous_pick.monotone

theorem bind_pick (κ : ι → ExecTree α) (f : α → ExecTree β) :
    (pick e he κ).bind f = pick e he fun i => (κ i).bind f := by
  by_cases h : ∃ i : ι, ∀ j, j = i
  · simp only [pick_of_exists_forall_eq h]
  · cases isEmpty_or_nonempty ι
    · simp only [pick_of_isEmpty, bot_bind]
    · simp only [pick_of_not_exists_forall_eq h, bind_assoc]

@[simp]
theorem mem_pick {κ : ι → ExecTree α} {x : α} : x ∈ pick e he κ ↔ ∃ i, x ∈ κ i := by
  by_cases h : ∃ i : ι, ∀ j, j = i
  · rw [pick_of_exists_forall_eq h]
    exact ⟨fun hx => ⟨_, hx⟩, fun ⟨i, hi⟩ => h.choose_spec i ▸ hi⟩
  · cases isEmpty_or_nonempty ι
    · simp only [pick_of_isEmpty, not_mem_bot, IsEmpty.exists_iff]
    · simp only [pick_of_not_exists_forall_eq h, mem_bind, mem_branch,
        nondetBranch_eq_some_iff he, id_eq]
      exact ⟨fun ⟨a, _, hx⟩ => ⟨a, hx⟩, fun ⟨i, hx⟩ => ⟨i, ⟨e i, i, rfl, rfl⟩, hx⟩⟩

end pick

/-! ### Choice over a countable type -/

section nondetTree
variable [Countable ι]

/-- Choice of an `i : ι`, continuing as `κ i`. A fixed injection `ι → ℕ` labels the
branches. -/
noncomputable def nondetTree (κ : ι → ExecTree α) : ExecTree α :=
  pick _ (Countable.exists_injective_nat ι).choose_spec κ

@[simp]
theorem nondetTree_unique [Unique ι] (κ : ι → ExecTree α) : nondetTree κ = κ default :=
  pick_unique κ

theorem ωScottContinuous_nondetTree : ωScottContinuous (nondetTree (ι := ι) (α := α)) :=
  ωScottContinuous_pick (he := (Countable.exists_injective_nat ι).choose_spec)

theorem monotone_nondetTree : Monotone (nondetTree (ι := ι) (α := α)) :=
  ωScottContinuous_nondetTree.monotone

theorem bind_nondetTree (κ : ι → ExecTree α) (f : α → ExecTree β) :
    (nondetTree κ).bind f = nondetTree fun i => (κ i).bind f :=
  bind_pick κ f

@[simp]
theorem mem_nondetTree {κ : ι → ExecTree α} {x : α} : x ∈ nondetTree κ ↔ ∃ i, x ∈ κ i :=
  mem_pick

end nondetTree

end ExecTree
