import Mathlib.Order.OmegaCompletePartialOrder

/-!
# Separate continuity implies joint continuity

A function of two arguments between ω-complete partial orders that is monotone and
ω-Scott continuous in each argument separately is monotone and ω-Scott continuous on the
product.
-/

namespace OmegaCompletePartialOrder
variable {α β γ : Type*} [OmegaCompletePartialOrder α] [OmegaCompletePartialOrder β]
  [OmegaCompletePartialOrder γ] {F : α → β → γ}

theorem monotone_uncurry_of_monotone (h₁ : ∀ b, Monotone (F · b))
    (h₂ : ∀ a, Monotone (F a)) :
    Monotone fun p : α × β => F p.1 p.2 :=
  fun _ p' hp => (h₁ _ hp.1).trans (h₂ p'.1 hp.2)

theorem ωScottContinuous_uncurry_of_ωScottContinuous (h₁ : ∀ b, ωScottContinuous (F · b))
    (h₂ : ∀ a, ωScottContinuous (F a)) : ωScottContinuous fun p : α × β => F p.1 p.2 := by
  have hmono :=
    monotone_uncurry_of_monotone (fun b => (h₁ b).monotone) fun a => (h₂ a).monotone
  refine ωScottContinuous.of_monotone_map_ωSup ⟨hmono, fun c => le_antisymm ?_ ?_⟩
  · -- `F (⨆ i, c i).1 (⨆ j, c j).2 = ⨆ i j, F (c i).1 (c j).2`; the diagonal is cofinal
    change F (ωSup (c.map OrderHom.fst)) (ωSup (c.map OrderHom.snd)) ≤ _
    rw [(h₁ _).map_ωSup]
    refine ωSup_le _ _ fun i => ?_
    change F (c i).1 (ωSup (c.map OrderHom.snd)) ≤ _
    rw [(h₂ _).map_ωSup]
    refine ωSup_le _ _ fun j => ?_
    change F (c i).1 (c j).2 ≤ _
    refine le_trans ?_ (le_ωSup (c.map ⟨_, hmono⟩) (max i j))
    exact @hmono ((c i).1, (c j).2) (c (max i j)) ⟨((OrderHomClass.mono c) (le_max_left i j)).1,
      ((OrderHomClass.mono c) (le_max_right i j)).2⟩
  · exact ωSup_le _ _ fun i => hmono (le_ωSup c i)

end OmegaCompletePartialOrder
