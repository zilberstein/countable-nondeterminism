import CountableNondeterminism.ExecTree.Basic
import CountableNondeterminism.Trace.MaxPath
import Mathlib.Order.OmegaCompletePartialOrder
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Lattice.Nat

/-!
# Execution trees form an ωCPO

Back's Lemmas 12, 13 and Theorem 3.

Unlike Back, the least upper bound `ExecTree.lim c` of a chain `c` is defined as the set
of maximal paths through all the prefixes occurring in the chain (Back's `max ∘ prefix`,
cf. his Theorem 1), rather than as the set of lubs of chains of paths. Finished outcomes
are frozen along a chain, so the outcome of a path in the limit is its outcome anywhere
in the chain where it is finished.
-/

open OmegaCompletePartialOrder Trace

namespace ExecTree
variable {σ : Type*}

/-! ### Least upper bounds (Back's Lemmas 12, 13 and Theorem 3) -/

section lim
variable (c : Chain (ExecTree σ))

/-- All finite prefixes of traces anywhere in the chain. -/
def pre : Set (List ℕ) := {l | ∃ i, ∃ h ∈ (c i).traces, .fin l ≤ h}

/-- The outcome of a finite trace in the limit: its (unique) finished outcome
somewhere in the chain, if there is one. -/
noncomputable def limOut (l : List ℕ) : WithBot σ :=
  open Classical in
  if h : ∃ i, .fin l ∈ (c i).traces ∧ (c i).out l ≠ ⊥ then (c (Classical.choose h)).out l else ⊥

variable {c}

theorem pre_prefixClosed : PrefixClosed (pre c) :=
  fun _ ⟨i, h, hh, hl⟩ _ hk => ⟨i, h, hh, (fin_le_fin.2 hk).trans hl⟩

theorem mem_pre {i : ℕ} {h : Trace} (hh : h ∈ (c i).traces) {l : List ℕ} (hl : .fin l ≤ h) :
    l ∈ pre c := ⟨i, h, hh, hl⟩

/-- An element of `pre c` is witnessed arbitrarily far along the chain. -/
theorem pre_lift {l : List ℕ} (hl : l ∈ pre c) (i : ℕ) :
    ∃ j, i ≤ j ∧ ∃ h ∈ (c j).traces, .fin l ≤ h := by
  obtain ⟨k, h, hh, hlh⟩ := hl
  obtain ⟨h', hh', hl'⟩ := exists_le_of_le ((OrderHomClass.mono c) (le_max_left k i)) hh hlh
  exact ⟨max k i, le_max_right _ _, h', hh', hl'⟩

theorem limOut_eq_coe {i : ℕ} {l : List ℕ} {s : σ} (hl : .fin l ∈ (c i).traces)
    (hs : (c i).out l = s) : limOut c l = s := by
  have hex : ∃ i, .fin l ∈ (c i).traces ∧ (c i).out l ≠ ⊥ := ⟨i, hl, hs ▸ WithBot.coe_ne_bot⟩
  rw [limOut, dite_eq_left hex]
  obtain ⟨hj, hj'⟩ := Classical.choose_spec hex
  set j := Classical.choose hex
  obtain ⟨t, ht⟩ := WithBot.ne_bot_iff_exists.1 hj'
  have e₁ := (fin_mem_of_le ((OrderHomClass.mono c) (le_max_left i j)) hl hs).2
  have e₂ := (fin_mem_of_le ((OrderHomClass.mono c) (le_max_right i j)) hj ht.symm).2
  rw [← ht, ← e₂, e₁]

theorem exists_of_limOut_eq_coe {l : List ℕ} {s : σ} (hs : limOut c l = s) :
    ∃ i, .fin l ∈ (c i).traces ∧ (c i).out l = s := by
  rw [limOut] at hs
  split_ifs at hs with hex
  · exact ⟨_, (Classical.choose_spec hex).1, hs⟩
  · exact absurd hs WithBot.bot_ne_coe

/-- Finished traces of the chain are maximal paths of the limit. -/
theorem isMaxIn_of_fin {i : ℕ} {l : List ℕ} {s : σ} (hl : .fin l ∈ (c i).traces)
    (hs : (c i).out l = s) : IsMaxIn (pre c) (.fin l) := by
  refine ⟨mem_pre hl le_rfl, fun l' hl' hll' => ?_⟩
  obtain ⟨j, hij, h, hh, hl'h⟩ := pre_lift hl' i
  have hl₂ := (fin_mem_of_le ((OrderHomClass.mono c) hij) hl hs).1
  have := (c j).flat _ hl₂ h hh ((fin_le_fin.2 hll').trans hl'h)
  subst this
  exact (fin_le_fin.1 hl'h).eq_of_length (le_antisymm (fin_le_fin.1 hl'h).length_le hll'.length_le)

/-- Infinite traces of the chain are maximal paths of the limit. -/
theorem isMaxIn_of_inf {i : ℕ} {f : ℕ → ℕ} (hf : .inf f ∈ (c i).traces) :
    IsMaxIn (pre c) (.inf f) :=
  fun n => mem_pre hf (take_le f n)

theorem limOut_eq_bot {l : List ℕ} (hl : ¬ IsMaxIn (pre c) (.fin l)) : limOut c l = ⊥ := by
  by_contra hne
  obtain ⟨s, hs⟩ := WithBot.ne_bot_iff_exists.1 hne
  obtain ⟨i, hi, his⟩ := exists_of_limOut_eq_coe hs.symm
  exact hl (isMaxIn_of_fin hi his)

variable (c) in
/-- The least upper bound of a chain: the maximal paths through all the prefixes
occurring in the chain, with the finished outcomes accumulated along the chain. -/
noncomputable def lim : ExecTree σ where
  traces := {h | IsMaxIn (pre c) h}
  out := limOut c
  nonempty := by
    obtain ⟨h, hh⟩ := (c 0).nonempty
    obtain ⟨h', hh', -⟩ := exists_isMaxIn pre_prefixClosed (mem_pre hh (nil_le h))
    exact ⟨h', hh'⟩
  flat h hh h' hh' hle :=
    (hh.eq_of_le (fun _ hl => hh'.mem pre_prefixClosed hl) hle).symm
  closed f hf n := by
    obtain ⟨h, hh, hle⟩ := hf n
    exact IsMaxIn.mem pre_prefixClosed hh hle
  out_bot _ hl := limOut_eq_bot hl

/-- Transfer an approximation step into the chain to an approximation step into the limit. -/
theorem approx_lim {i j : ℕ} {h h' : Trace} (hh' : h' ∈ (c j).traces)
    (a : approx (c i) (c j) h h') : approx (c i) (lim c) h h' := by
  cases h with
  | inf f => exact a
  | fin l =>
    cases hl : (c i).out l with
    | bot => exact (approx_fin_of_bot hl).2 ((approx_fin_of_bot hl).1 a)
    | coe s =>
      obtain ⟨rfl, e⟩ := (approx_fin_of_coe hl).1 a
      exact (approx_fin_of_coe hl).2 ⟨rfl, limOut_eq_coe hh' e⟩

theorem le_lim (i : ℕ) : c i ≤ lim c := by
  constructor
  · intro h hh
    cases h with
    | inf f => exact ⟨_, isMaxIn_of_inf hh, rfl⟩
    | fin l =>
      cases hl : (c i).out l with
      | bot =>
        obtain ⟨h', hh', hle⟩ := exists_isMaxIn pre_prefixClosed (mem_pre hh le_rfl)
        exact ⟨h', hh', (approx_fin_of_bot hl).2 hle⟩
      | coe s =>
        exact ⟨_, isMaxIn_of_fin hh hl, (approx_fin_of_coe hl).2 ⟨rfl, limOut_eq_coe hh hl⟩⟩
  · intro h' (hh' : IsMaxIn _ _)
    cases h' with
    | fin l =>
      -- `fin l` is already a trace somewhere along the chain, after `i`
      obtain ⟨j, hij, g, hg, hlg⟩ := pre_lift hh'.1 i
      have e : g = .fin l := hh'.eq_of_le (fun _ hk => mem_pre hg hk) hlg
      subst e
      obtain ⟨h, hh, a⟩ := ((OrderHomClass.mono c) hij).2 _ hg
      exact ⟨h, hh, approx_lim hg a⟩
    | inf f =>
      by_cases hall : ∀ n, ∃ g ∈ (c i).traces, .fin (take f n) ≤ g
      · exact ⟨_, (c i).closed f hall, rfl⟩
      push Not at hall
      obtain ⟨n, hn⟩ := hall
      obtain ⟨j, hij, g, hg, hng⟩ := pre_lift (hh' n) i
      obtain ⟨h, hh, a⟩ := ((OrderHomClass.mono c) hij).2 _ hg
      have hhg := approx_le a
      rcases le_total_of_le hhg hng with hle | hle
      · cases h with
        | inf _ => exact absurd hle not_inf_le_fin
        | fin k =>
          refine ⟨_, hh, ?_⟩
          cases hk : (c i).out k with
          | bot =>
            exact (approx_fin_of_bot hk).2
              (fin_le_inf.2 (eq_take_of_prefix (fin_le_fin.1 hle)))
          | coe s =>
            obtain ⟨rfl, -⟩ := (approx_fin_of_coe hk).1 a
            exact absurd hng (hn _ hh)
      · exact absurd (hle.trans le_rfl) (hn h hh)

/-- If `g i ≤ B` for all `i`, then `g` attains its maximum. -/
theorem _root_.Nat.exists_forall_le_of_bdd (g : ℕ → ℕ) (B : ℕ) (hB : ∀ i, g i ≤ B) :
    ∃ m, ∀ i, g i ≤ g m := by
  have hbdd : BddAbove (Set.range g) := ⟨B, by rintro _ ⟨i, rfl⟩; exact hB i⟩
  obtain ⟨m, hm⟩ := Nat.sSup_mem (Set.range_nonempty g) hbdd
  exact ⟨m, fun i => hm ▸ le_csSup hbdd ⟨i, rfl⟩⟩

theorem lim_le {H' : ExecTree σ} (hH' : ∀ i, c i ≤ H') : lim c ≤ H' := by
  constructor
  · intro h (hh : IsMaxIn _ _)
    cases h with
    | inf f =>
      refine ⟨_, H'.closed f fun n => ?_, rfl⟩
      obtain ⟨i, g, hg, hng⟩ := hh n
      exact exists_le_of_le (hH' i) hg hng
    | fin l =>
      cases hl : limOut c l with
      | bot =>
        obtain ⟨i, g, hg, hlg⟩ := hh.1
        obtain ⟨h', hh', hle⟩ := exists_le_of_le (hH' i) hg hlg
        exact ⟨h', hh', (approx_fin_of_bot (H := lim c) hl).2 hle⟩
      | coe s =>
        obtain ⟨i, hi, his⟩ := exists_of_limOut_eq_coe hl
        obtain ⟨hl', e⟩ := fin_mem_of_le (hH' i) hi his
        exact ⟨_, hl', (approx_fin_of_coe (H := lim c) hl).2 ⟨rfl, e⟩⟩
  · intro h' hh'
    choose hs hhs ha using fun i => (hH' i).2 h' hh'
    -- some trace of the chain below `h'` is already frozen
    by_cases hfr : ∃ i, (∃ f, hs i = .inf f) ∨ ∃ l, ∃ s : σ, hs i = .fin l ∧ (c i).out l = s
    · obtain ⟨i, ⟨f, hf⟩ | ⟨l, s, hl, hls⟩⟩ := hfr
      · have a := ha i
        rw [hf, approx_inf] at a
        subst a
        exact ⟨.inf f, isMaxIn_of_inf (hf ▸ hhs i), rfl⟩
      · have a := ha i
        rw [hl, approx_fin_of_coe hls] at a
        obtain ⟨rfl, e⟩ := a
        have hli := hl ▸ hhs i
        exact ⟨_, isMaxIn_of_fin hli hls,
          (approx_fin_of_coe (H := lim c) (limOut_eq_coe hli hls)).2 ⟨rfl, e⟩⟩
    push Not at hfr
    -- otherwise, every `hs i` is an unfinished prefix of `h'`
    have hunf : ∀ i, ∃ l, hs i = .fin l ∧ (c i).out l = ⊥ := by
      intro i
      cases e : hs i with
      | inf f => exact absurd e ((hfr i).1 f)
      | fin l =>
        refine ⟨l, rfl, ?_⟩
        cases hl : (c i).out l with
        | bot => rfl
        | coe s => exact absurd hl ((hfr i).2 l s e)
    choose ks hks hksb using hunf
    have hle : ∀ i, .fin (ks i) ≤ h' := fun i => by
      have := ha i
      rw [hks i, approx_fin_of_bot (hksb i)] at this
      exact this
    have hmem : ∀ i, .fin (ks i) ∈ (c i).traces := fun i => hks i ▸ hhs i
    have hpre : ∀ i, ks i ∈ pre c := fun i => mem_pre (hmem i) le_rfl
    -- if `h'` is an infinite path through the prefixes of the chain, it is in the limit
    by_cases hinf : ∃ f, h' = .inf f ∧ ∀ n, take f n ∈ pre c
    · obtain ⟨f, rfl, hf⟩ := hinf
      exact ⟨.inf f, hf, rfl⟩
    -- otherwise the lengths of the `ks i` are bounded
    have hbdd : ∃ B, ∀ i, (ks i).length ≤ B := by
      cases h' with
      | fin l' => exact ⟨l'.length, fun i => (fin_le_fin.1 (hle i)).length_le⟩
      | inf f =>
        push Not at hinf
        obtain ⟨n, hn⟩ := hinf f rfl
        refine ⟨n, fun i => ?_⟩
        by_contra hlt
        push Not at hlt
        have hp : take f n <+: ks i :=
          prefix_of_eq_take (by simp only [length_take]) (fin_le_inf.1 (hle i)) (by simp only [length_take]; omega)
        exact hn (pre_prefixClosed _ (hpre i) _ hp)
    obtain ⟨B, hB⟩ := hbdd
    obtain ⟨m, hm⟩ := Nat.exists_forall_le_of_bdd (fun i => (ks i).length) B hB
    -- the longest of them is an unfinished maximal path of the limit
    have hkj : ∀ j, Trace.fin (ks j) ≤ .fin (ks m) := fun j => fin_le_fin_of_le (hle j) (hle m) (hm j)
    have hmax : IsMaxIn (pre c) (.fin (ks m)) := by
      refine ⟨hpre m, fun l'' hl'' hml'' => ?_⟩
      obtain ⟨j, -, g, hg, hl''g⟩ := pre_lift hl'' m
      have e := (c j).flat _ (hmem j) g hg ((hkj j).trans ((fin_le_fin.2 hml'').trans hl''g))
      subst e
      have h₁ : l'' <+: ks m := (fin_le_fin.1 hl''g).trans (fin_le_fin.1 (hkj j))
      exact h₁.eq_of_length (le_antisymm h₁.length_le hml''.length_le)
    have hbot : limOut c (ks m) = ⊥ := by
      by_contra hne
      obtain ⟨s, hs'⟩ := WithBot.ne_bot_iff_exists.1 hne
      obtain ⟨j, hj, hjs⟩ := exists_of_limOut_eq_coe hs'.symm
      obtain ⟨hj', hjs'⟩ := fin_mem_of_le ((OrderHomClass.mono c) (le_max_left j m)) hj hjs
      have e := (c (max j m)).flat _ (hmem (max j m)) _ hj' (hkj _)
      rw [Trace.fin.injEq] at e
      rw [← e, hksb] at hjs'
      exact WithBot.bot_ne_coe hjs'
    exact ⟨_, hmax, (approx_fin_of_bot (H := lim c) hbot).2 (hle m)⟩

end lim

/-- Back's Theorem 3. -/
noncomputable instance : OmegaCompletePartialOrder (ExecTree σ) where
  ωSup := lim
  le_ωSup c i := le_lim (c := c) i
  ωSup_le _ _ := lim_le

end ExecTree
