import CountableNondeterminism.Trace.Basic

/-!
# Maximal paths through a prefix-closed set

A prefix-closed set `P` of finite traces is (the set of nodes of) a tree. Its maximal
paths are its maximal finite elements together with the infinite sequences all of whose
prefixes lie in `P` (Back's `max`, §4). The main result is `Trace.exists_isMaxIn`: every
element of `P` extends to a maximal path.
-/

namespace Trace


/-- A prefix-closed set of finite traces. -/
def PrefixClosed (P : Set (List ℕ)) : Prop := ∀ l ∈ P, ∀ k, k <+: l → k ∈ P

/-- `h` is a maximal path through the prefix-closed set `P`: either a maximal finite
element of `P`, or an infinite sequence all of whose prefixes are in `P`. -/
def IsMaxIn (P : Set (List ℕ)) : Trace → Prop
  | fin l => l ∈ P ∧ ∀ l' ∈ P, l <+: l' → l' = l
  | inf f => ∀ n, take f n ∈ P

/-- Every finite prefix of a maximal path through `P` is in `P`. -/
theorem IsMaxIn.mem {P : Set (List ℕ)} (hP : PrefixClosed P) {h : Trace} (hh : IsMaxIn P h)
    {l : List ℕ} (hl : fin l ≤ h) : l ∈ P := by
  cases h with
  | fin l' => exact hP _ hh.1 _ hl
  | inf f => exact fin_le_inf.1 hl ▸ hh l.length

/-- A maximal path through `P` cannot be properly extended to a path through `P`. -/
theorem IsMaxIn.eq_of_le {P : Set (List ℕ)} {h g : Trace} (hh : IsMaxIn P h)
    (hg : ∀ l, fin l ≤ g → l ∈ P) (hle : h ≤ g) : g = h := by
  cases h with
  | inf f => exact inf_le_iff.1 hle
  | fin l =>
    cases g with
    | fin l' => rw [hh.2 l' (hg l' le_rfl) hle]
    | inf f =>
      have h₁ : l <+: take f (l.length + 1) :=
        prefix_of_eq_take (fin_le_inf.1 hle) (by simp only [length_take]) (by simp only [length_take, Nat.le_add_right])
      have h₂ := hh.2 _ (hg _ (take_le f _)) h₁
      have := congrArg List.length h₂
      simp only [length_take, Nat.succ_ne_self] at this

/-- In a prefix-closed set, every element extends to a maximal path (finite or infinite).
This is where dependent choice is used. -/
theorem exists_isMaxIn {P : Set (List ℕ)} (hP : PrefixClosed P) {l : List ℕ} (hl : l ∈ P) :
    ∃ h, IsMaxIn P h ∧ fin l ≤ h := by
  classical
  by_cases H : ∃ l' ∈ P, l <+: l' ∧ ∀ l'' ∈ P, l' <+: l'' → l'' = l'
  · obtain ⟨l', hl', hll', hmax⟩ := H
    exact ⟨fin l', ⟨hl', hmax⟩, hll'⟩
  push Not at H
  -- every element of `P` above `l` has a strictly longer extension in `P`
  have H' : ∀ x : {l' // l' ∈ P ∧ l <+: l'},
      ∃ y : {l' // l' ∈ P ∧ l <+: l'}, x.1 <+: y.1 ∧ x.1.length < y.1.length := by
    rintro ⟨l', hl', hll'⟩
    obtain ⟨l'', hl'', h, hne⟩ := H l' hl' hll'
    exact ⟨⟨l'', hl'', hll'.trans h⟩, h,
      lt_of_le_of_ne h.length_le fun e => hne (h.eq_of_length e).symm⟩
  choose next hnext using H'
  -- iterate `next`, starting from `l`
  let s : ℕ → {l' // l' ∈ P ∧ l <+: l'} := fun n =>
    Nat.rec ⟨l, hl, List.prefix_refl l⟩ (fun _ x => next x) n
  let seq : ℕ → List ℕ := fun n => (s n).1
  have hseq : ∀ n, seq n ∈ P ∧ l <+: seq n ∧ l.length + n ≤ (seq n).length ∧
      seq n <+: seq (n + 1) := by
    intro n
    refine ⟨(s n).2.1, (s n).2.2, ?_, (hnext (s n)).1⟩
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      have := (hnext (s n)).2
      change l.length + n ≤ (s n).1.length at ih
      change l.length + (n + 1) ≤ (next (s n)).1.length
      omega
  have hmono : ∀ m n, m ≤ n → seq m <+: seq n := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ n _ ih => exact ih.trans (hseq n).2.2.2
  let f : ℕ → ℕ := fun k => (seq (k + 1))[k]?.getD 0
  have hf : ∀ n k (hk : k < (seq n).length), k < n → f k = (seq n)[k] := by
    intro n k hk hkn
    have hk' : k < (seq (k + 1)).length := by have := (hseq (k + 1)).2.2.1; omega
    simp only [f, List.getElem?_eq_getElem hk', Option.getD_some]
    exact (hmono (k + 1) n hkn).getElem hk'
  refine ⟨inf f, fun n => ?_, ?_⟩
  · refine hP _ (hseq n).1 _ ?_
    rw [List.prefix_iff_eq_take]
    have hn : n ≤ (seq n).length := by have := (hseq n).2.2.1; omega
    refine List.ext_getElem (by simp only [length_take, List.length_take, hn, Nat.min_eq_left]) fun i h₁ h₂ => ?_
    simp only [getElem_take, List.getElem_take]
    simp only [length_take] at h₁
    exact hf n i (by omega) h₁
  · refine fin_le_inf.2 (eq_take_iff.2 fun i hi => ?_)
    have hi' : i < (seq (i + 1)).length := by have := (hseq (i + 1)).2.2.1; omega
    rw [hf (i + 1) i hi' (by omega)]
    exact ((hseq (i + 1)).2.1).getElem hi

end Trace
