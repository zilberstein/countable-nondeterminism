import CountableNondeterminism.Trace.MaxPath
import Mathlib.Order.OmegaCompletePartialOrder

/-!
# Traces form an ωCPO

Back's Lemma 2. The least upper bound of a chain of traces is its eventual value if the
chain stabilises, and otherwise the infinite trace through all of its prefixes.
-/

open OmegaCompletePartialOrder

namespace Trace

theorem exists_isLUB (c : Chain Trace) : ∃ x, IsLUB (Set.range c) x := by
  classical
  -- a chain containing an infinite trace is eventually constant
  by_cases hinf : ∃ i f, c i = inf f
  · obtain ⟨i, f, hi⟩ := hinf
    refine ⟨inf f, ?_, ?_⟩
    · rintro _ ⟨j, rfl⟩
      rcases le_total i j with hij | hij
      · have := (OrderHomClass.mono c) hij
        rw [hi, inf_le_iff] at this
        rw [this]
      · exact hi ▸ (OrderHomClass.mono c) hij
    · intro u hu
      exact hi ▸ hu ⟨i, rfl⟩
  push Not at hinf
  -- a chain with a greatest element
  by_cases hmax : ∃ i, ∀ j, c j ≤ c i
  · obtain ⟨i, hi⟩ := hmax
    exact ⟨c i, by rintro _ ⟨j, rfl⟩; exact hi j, fun u hu => hu ⟨i, rfl⟩⟩
  push Not at hmax
  -- otherwise, the lub is the infinite path through the prefixes of the chain
  let P : Set (List ℕ) := {l | ∃ i, fin l ≤ c i}
  have hP : PrefixClosed P := fun l ⟨i, hi⟩ k hk => ⟨i, le_trans (fin_le_fin.2 hk) hi⟩
  have hfin : ∀ i, ∃ l, c i = fin l := fun i => by
    cases h : c i with
    | fin l => exact ⟨l, rfl⟩
    | inf f => exact absurd h (hinf i f)
  obtain ⟨h, hh, -⟩ := exists_isMaxIn hP (l := []) ⟨0, nil_le _⟩
  cases h with
  | fin l =>
    exfalso
    obtain ⟨⟨i, hi⟩, hlmax⟩ := hh
    obtain ⟨li, hli⟩ := hfin i
    have : li = l := hlmax li ⟨i, hli ▸ le_rfl⟩ (fin_le_fin.1 (hli ▸ hi))
    obtain ⟨j, hj⟩ := hmax i
    rcases le_total i j with hij | hij
    · obtain ⟨lj, hlj⟩ := hfin j
      have h₁ := (OrderHomClass.mono c) hij
      rw [hli, hlj] at h₁
      have : lj = l := hlmax lj ⟨j, hlj ▸ le_rfl⟩ (this ▸ fin_le_fin.1 h₁)
      exact hj (by rw [hli, hlj]; subst_vars; exact le_rfl)
    · exact hj ((OrderHomClass.mono c) hij)
  | inf g =>
    refine ⟨inf g, ?_, ?_⟩
    · rintro _ ⟨j, rfl⟩
      obtain ⟨lj, hlj⟩ := hfin j
      rw [hlj, fin_le_inf]
      obtain ⟨k, hk⟩ := hh lj.length
      -- `c j` and `c k` are comparable, so both are prefixes of the larger one
      have hm : c j ≤ c (max j k) := (OrderHomClass.mono c) (le_max_left _ _)
      have hm' : fin (take g lj.length) ≤ c (max j k) := hk.trans ((OrderHomClass.mono c) (le_max_right _ _))
      rw [hlj] at hm
      have := fin_le_fin_of_le hm hm' (by simp only [length_take, Std.le_refl])
      have h₂ : lj = take g lj.length :=
        (fin_le_fin.1 this).eq_of_length (by simp only [length_take])
      exact h₂
    · intro u hu
      cases u with
      | fin lu =>
        exfalso
        obtain ⟨k, hk⟩ := hh (lu.length + 1)
        have := (fin_le_fin.1 (hk.trans (hu ⟨k, rfl⟩))).length_le
        simp only [length_take] at this; omega
      | inf h =>
        rw [inf_le_inf]
        funext n
        obtain ⟨k, hk⟩ := hh (n + 1)
        have h₁ := hk.trans (hu ⟨k, rfl⟩)
        have h₂ := eq_take_iff.1 (fin_le_inf.1 h₁) n (by simp only [length_take, Nat.lt_add_one])
        simpa only [getElem_take] using h₂

noncomputable instance : OmegaCompletePartialOrder Trace where
  ωSup c := Classical.choose (exists_isLUB c)
  le_ωSup c i := (Classical.choose_spec (exists_isLUB c)).1 ⟨i, rfl⟩
  ωSup_le c x hx := (Classical.choose_spec (exists_isLUB c)).2 (by rintro _ ⟨i, rfl⟩; exact hx i)

end Trace
