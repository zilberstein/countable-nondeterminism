import CountableNondeterminism.ExecTree.Monad
import CountableNondeterminism.ExecTree.OmegaCPO
import CountableNondeterminism.Order.OmegaCPO

/-!
# Sequential composition is ω-Scott continuous

`ExecTree.bind` is monotone (Back's Lemma 16) and ω-Scott continuous (Back's Lemmas 18 and 20,
Theorem 5), in each argument and jointly:

* `ExecTree.monotone_bind_left`, `ExecTree.ωScottContinuous_bind_left`: `fun H => H.bind f`;
* `ExecTree.monotone_bind_right`, `ExecTree.ωScottContinuous_bind_right`: `fun f => H.bind f`,
  for the pointwise order on continuations;
* `ExecTree.monotone_bind`, `ExecTree.ωScottContinuous_bind`: `fun p => p.1.bind p.2` on the
  product, from the separate statements.

Both are proved with `ExecTree.eq_of_le_of_subset`: an upper bound `X` of a chain equals its
least upper bound `L` as soon as every path of `X` is a path of `L` and every finished outcome
of `X` is an outcome of `L`.
-/

open OmegaCompletePartialOrder Trace

namespace Trace

theorem fin_le_append_iff {m g : List ℕ} {k : Trace} :
    fin m ≤ append g k ↔ m <+: g ∨ ∃ m', m = g ++ m' ∧ fin m' ≤ k := by
  constructor
  · intro h
    rcases le_total_of_le h (fin_le_append g k) with h' | h'
    · exact Or.inl (fin_le_fin.1 h')
    · obtain ⟨m', rfl⟩ := fin_le_fin.1 h'
      exact Or.inr ⟨m', rfl, (append_le_append_iff (k := fin m')).1 h⟩
  · rintro (h | ⟨m', rfl, h⟩)
    · exact (fin_le_fin.2 h).trans (fin_le_append g k)
    · exact (append_le_append_iff (k := fin m')).2 h

end Trace

namespace ExecTree
variable {α β : Type*}

/-! ### A criterion for equality -/

theorem approx_self {A B : ExecTree β} {h : Trace}
    (ho : ∀ l (t : β), A.out l = t → B.out l = t) : approx A B h h := by
  cases h with
  | inf F => rfl
  | fin l =>
    cases hl : A.out l with
    | bot => exact (approx_fin_of_bot hl).2 le_rfl
    | coe t => exact (approx_fin_of_coe hl).2 ⟨rfl, ho l t hl⟩

/-- If `L ≤ X`, every path of `X` is a path of `L`, and every finished outcome of `X` is
an outcome of `L`, then `X = L`. -/
theorem eq_of_le_of_subset {X L : ExecTree β} (hLX : L ≤ X) (ht : X.traces ⊆ L.traces)
    (ho : ∀ l (t : β), X.out l = t → L.out l = t) : X = L := by
  refine le_antisymm
    (show X ≤ L from ⟨fun h hh => ⟨h, ht hh, approx_self ho⟩, fun h' hh' => ?_⟩) hLX
  obtain ⟨h, hh, a⟩ := hLX.1 h' hh'
  obtain rfl := L.flat h' hh' h (ht hh) (approx_le a)
  exact ⟨h', hh, approx_self ho⟩

/-! ### Unfinished paths and `bind` -/

section bind
variable {H H' : ExecTree α} {f f' : α → ExecTree β}

theorem unfinished_of_not_finished {h : Trace}
    (hfin : ¬ ∃ g, ∃ s : α, h = .fin g ∧ H.out g = s) :
    ∀ l, h = .fin l → H.out l = ⊥ := fun l e => by
  cases hb : H.out l with
  | bot => rfl
  | coe s => exact absurd ⟨l, s, e, hb⟩ hfin

/-- An unfinished path of `H` stays unfinished in `H.bind f`. -/
theorem bind_out_eq_bot {l : List ℕ} (hl : .fin l ∈ H.traces) (hb : H.out l = ⊥) :
    (H.bind f).out l = ⊥ := by
  by_contra hne
  obtain ⟨t, ht⟩ := WithBot.ne_bot_iff_exists.1 hne
  obtain ⟨g, s, l', rfl, hg, -⟩ := bind_out_eq_coe_iff.1 ht.symm
  have e := eq_of_finished_le hg hl (fin_le_fin.2 (List.prefix_append _ _))
  rw [fin.inj e, hg] at hb
  exact WithBot.coe_ne_bot hb

/-- Every path of `H` is a prefix of a path of `H.bind f`. -/
theorem exists_mem_bind_le {h : Trace} (hh : h ∈ H.traces) :
    ∃ h' ∈ (H.bind f).traces, h ≤ h' := by
  by_cases hfin : ∃ g, ∃ s : α, h = .fin g ∧ H.out g = s
  · obtain ⟨g, s, rfl, hg⟩ := hfin
    obtain ⟨k, hk⟩ := (f s).nonempty
    exact ⟨_, Or.inr ⟨g, s, k, hk, hg, rfl⟩, fin_le_append g k⟩
  · exact ⟨h, Or.inl ⟨hh, unfinished_of_not_finished hfin⟩, le_rfl⟩

/-! ### Monotonicity (Back's Lemma 16) -/

theorem bind_out_of_le (hle : H ≤ H') {l : List ℕ} {t : β} (ht : (H.bind f).out l = t) :
    (H'.bind f).out l = t := by
  obtain ⟨g, s, l', rfl, hg, hl'⟩ := bind_out_eq_coe_iff.1 ht
  exact bind_out_eq_coe_iff.2
    ⟨g, s, l', rfl, (fin_mem_of_le hle (fin_mem_of_out_eq_coe hg) hg).2, hl'⟩

theorem monotone_bind_left (f : α → ExecTree β) : Monotone fun H : ExecTree α => H.bind f := by
  intro H H' hle
  have hself : ∀ h, approx (H.bind f) (H'.bind f) h h :=
    fun _ => approx_self fun _ _ => bind_out_of_le hle
  constructor
  · rintro h (⟨hh, hu⟩ | ⟨g, s, k, hk, hg, rfl⟩)
    · obtain ⟨h₁, hh₁, a⟩ := hle.1 h hh
      cases h with
      | inf F =>
        rw [approx_inf] at a
        subst a
        exact ⟨_, Or.inl ⟨hh₁, fun _ e => nomatch e⟩, rfl⟩
      | fin l =>
        rw [approx_fin_of_bot (hu l rfl)] at a
        have hb : ∀ h', Trace.fin l ≤ h' → approx (H.bind f) (H'.bind f) (.fin l) h' :=
          fun _ => (approx_fin_of_bot (bind_out_eq_bot hh (hu l rfl))).2
        by_cases hfin : ∃ g, ∃ s : α, h₁ = .fin g ∧ H'.out g = s
        · obtain ⟨g, s, rfl, hg⟩ := hfin
          obtain ⟨k, hk⟩ := (f s).nonempty
          exact ⟨_, Or.inr ⟨g, s, k, hk, hg, rfl⟩, hb _ (a.trans (fin_le_append g k))⟩
        · exact ⟨h₁, Or.inl ⟨hh₁, unfinished_of_not_finished hfin⟩, hb _ a⟩
    · have hg' := (fin_mem_of_le hle (fin_mem_of_out_eq_coe hg) hg).2
      exact ⟨_, Or.inr ⟨g, s, k, hk, hg', rfl⟩, hself _⟩
  · rintro h' (⟨hh', hu'⟩ | ⟨g, s, k, hk, hg, rfl⟩)
    · obtain ⟨h₁, hh₁, a⟩ := hle.2 h' hh'
      cases h₁ with
      | inf F =>
        rw [approx_inf] at a
        subst a
        exact ⟨_, Or.inl ⟨hh₁, fun _ e => nomatch e⟩, rfl⟩
      | fin l =>
        cases hl : H.out l with
        | bot =>
          refine ⟨_, Or.inl ⟨hh₁, fun l' e => ?_⟩, ?_⟩
          · cases e
            exact hl
          · rw [approx_fin_of_bot (bind_out_eq_bot hh₁ hl)]
            exact (approx_fin_of_bot hl).1 a
        | coe s =>
          obtain ⟨rfl, e⟩ := (approx_fin_of_coe hl).1 a
          rw [hu' l rfl] at e
          exact absurd e WithBot.bot_ne_coe
    · -- `g` is finished in `H'`; look at what it approximates in `H`
      obtain ⟨h₁, hh₁, a⟩ := hle.2 _ (fin_mem_of_out_eq_coe hg)
      cases h₁ with
      | inf F => exact absurd (approx_le a) not_inf_le_fin
      | fin m =>
        cases hm : H.out m with
        | bot =>
          refine ⟨_, Or.inl ⟨hh₁, fun l' e => ?_⟩, ?_⟩
          · cases e
            exact hm
          · rw [approx_fin_of_bot (bind_out_eq_bot hh₁ hm)]
            exact ((approx_fin_of_bot hm).1 a).trans (fin_le_append g k)
        | coe s₁ =>
          obtain ⟨e, -⟩ := (approx_fin_of_coe hm).1 a
          cases e
          obtain rfl : s₁ = s :=
            WithBot.coe_injective ((fin_mem_of_le hle hh₁ hm).2.symm.trans hg)
          exact ⟨_, Or.inr ⟨g, s₁, k, hk, hm, rfl⟩, hself _⟩

theorem approx_bind_append {g : List ℕ} {s : α} (hg : H.out g = s) {k k' : Trace}
    (a : approx (f s) (f' s) k k') :
    approx (H.bind f) (H.bind f') (append g k) (append g k') := by
  cases k with
  | inf F =>
    rw [approx_inf] at a
    subst a
    rfl
  | fin m =>
    cases hm : (f s).out m with
    | bot =>
      rw [approx_fin_of_bot hm] at a
      show approx _ _ (.fin (g ++ m)) _
      rw [approx_fin_of_bot (by rw [bind_out_append hg, hm])]
      exact (append_le_append_iff (k := fin m)).2 a
    | coe t =>
      obtain ⟨rfl, e⟩ := (approx_fin_of_coe hm).1 a
      show approx _ _ (.fin (g ++ m)) (.fin (g ++ m))
      rw [approx_fin_of_coe (s := t) (by rw [bind_out_append hg, hm])]
      exact ⟨rfl, by rw [bind_out_append hg, e]⟩

theorem monotone_bind_right (H : ExecTree α) :
    Monotone fun f : α → ExecTree β => H.bind f := by
  intro f f' hf
  have hun : ∀ h, h ∈ H.traces → (∀ l, h = .fin l → H.out l = ⊥) →
      approx (H.bind f) (H.bind f') h h := fun h hh hu => by
    cases h with
    | inf F => rfl
    | fin l => exact (approx_fin_of_bot (bind_out_eq_bot hh (hu l rfl))).2 le_rfl
  constructor
  · rintro h (⟨hh, hu⟩ | ⟨g, s, k, hk, hg, rfl⟩)
    · exact ⟨h, Or.inl ⟨hh, hu⟩, hun h hh hu⟩
    · obtain ⟨k', hk', a⟩ := (hf s).1 k hk
      exact ⟨_, Or.inr ⟨g, s, k', hk', hg, rfl⟩, approx_bind_append hg a⟩
  · rintro h' (⟨hh, hu⟩ | ⟨g, s, k', hk', hg, rfl⟩)
    · exact ⟨h', Or.inl ⟨hh, hu⟩, hun h' hh hu⟩
    · obtain ⟨k, hk, a⟩ := (hf s).2 k' hk'
      exact ⟨_, Or.inr ⟨g, s, k, hk, hg, rfl⟩, approx_bind_append hg a⟩

end bind

/-! ### Continuity in the first argument (Back's Lemma 18) -/

theorem bind_ωSup_left (c : Chain (ExecTree α)) (f : α → ExecTree β) :
    (ωSup c).bind f = ωSup (c.map ⟨(·.bind f), monotone_bind_left f⟩) := by
  set d := c.map ⟨(·.bind f), monotone_bind_left f⟩
  have hd : ∀ i, d i = (c i).bind f := fun _ => rfl
  have pre_sub : ∀ {l}, l ∈ pre c → l ∈ pre d := by
    rintro l ⟨i, h, hh, hl⟩
    obtain ⟨h', hh', hle⟩ := exists_mem_bind_le (f := f) hh
    exact ⟨i, h', hh', hl.trans hle⟩
  apply eq_of_le_of_subset (ωSup_le _ _ fun i => monotone_bind_left f (le_ωSup c i))
  · intro h hh
    show IsMaxIn (pre d) h
    rcases hh with ⟨hh, hu⟩ | ⟨g, s, k, hk, hg, rfl⟩
    · -- an unfinished or infinite path of the limit
      change IsMaxIn (pre c) h at hh
      cases h with
      | inf F => exact fun n => pre_sub (hh n)
      | fin l =>
        refine ⟨pre_sub hh.1, fun l' hl' hll' => ?_⟩
        obtain ⟨j, h'', hh'', hl'h''⟩ := hl'
        rw [hd] at hh''
        rcases hh'' with ⟨hh'', -⟩ | ⟨g, s, k, -, hg, rfl⟩
        · exact hh.2 l' ⟨j, h'', hh'', hl'h''⟩ hll'
        · -- `l` would be comparable to the finished path `g`, hence equal to it
          exfalso
          have hgj := fin_mem_of_out_eq_coe hg
          have hgmax := isMaxIn_of_fin hgj hg
          have hlim : limOut c g = s := limOut_eq_coe hgj hg
          have e : l = g := by
            rcases le_total_of_le ((fin_le_fin.2 hll').trans hl'h'') (fin_le_append g k) with
              h₁ | h₁
            · exact (hh.2 g hgmax.1 (fin_le_fin.1 h₁)).symm
            · exact hgmax.2 l hh.1 (fin_le_fin.1 h₁)
          subst e
          have := hu l rfl
          change limOut c l = ⊥ at this
          rw [hlim] at this
          exact WithBot.coe_ne_bot this
    · -- a finished path of the limit, continued by a path of `f s`
      obtain ⟨i, hi, his⟩ := exists_of_limOut_eq_coe hg
      have hmem : append g k ∈ (d i).traces := Or.inr ⟨g, s, k, hk, his, rfl⟩
      cases k with
      | inf F' => exact fun n => ⟨i, _, hmem, take_le _ n⟩
      | fin m =>
        refine ⟨⟨i, _, hmem, le_rfl⟩, fun l' hl' hle => ?_⟩
        obtain ⟨j, hij, h'', hh'', hl'h''⟩ := pre_lift hl' i
        have hgj := (fin_mem_of_le ((OrderHomClass.mono c) hij) hi his).2
        have hgl' : Trace.fin g ≤ h'' :=
          (fin_le_fin.2 ((List.prefix_append g m).trans hle)).trans hl'h''
        rw [hd] at hh''
        rcases hh'' with ⟨hh'', hu''⟩ | ⟨g', s', k'', hk'', hg', rfl⟩
        · exfalso
          have := hu'' g (eq_of_finished_le hgj hh'' hgl')
          rw [hgj] at this
          exact WithBot.coe_ne_bot this
        · obtain rfl := finished_unique hgj hg' hgl' (fin_le_append g' k'')
          obtain rfl : s = s' := WithBot.coe_injective (hgj.symm.trans hg')
          obtain ⟨t, rfl⟩ := hle
          have h₁ : Trace.fin (m ++ t) ≤ k'' :=
            (append_le_append_iff (k := fin (m ++ t))).1 (by rwa [List.append_assoc] at hl'h'')
          have e := (f s).flat _ hk _ hk'' ((fin_le_fin.2 (List.prefix_append m t)).trans h₁)
          subst e
          have : m ++ t = m := (fin_le_fin.1 h₁).eq_of_length
            (le_antisymm (fin_le_fin.1 h₁).length_le (List.prefix_append m t).length_le)
          rw [List.append_assoc, this]
  · intro l t ht
    obtain ⟨g, s, l', rfl, hg, hl'⟩ := bind_out_eq_coe_iff.1 ht
    obtain ⟨i, -, his⟩ := exists_of_limOut_eq_coe hg
    have : (d i).out (g ++ l') = t := (bind_out_append his).trans hl'
    exact limOut_eq_coe (fin_mem_of_out_eq_coe this) this

theorem ωScottContinuous_bind_left (f : α → ExecTree β) :
    ωScottContinuous fun H : ExecTree α => H.bind f :=
  ωScottContinuous.of_monotone_map_ωSup
    ⟨monotone_bind_left f, fun c => bind_ωSup_left c f⟩

/-! ### Continuity in the second argument (Back's Lemma 20) -/

theorem bind_ωSup_right (H : ExecTree α) (c : Chain (α → ExecTree β)) :
    H.bind (ωSup c) = ωSup (c.map ⟨H.bind, monotone_bind_right H⟩) := by
  set d := c.map ⟨H.bind, monotone_bind_right H⟩
  have hd : ∀ i, d i = H.bind (c i) := fun _ => rfl
  apply eq_of_le_of_subset (ωSup_le _ _ fun i => monotone_bind_right H (le_ωSup c i))
  · intro h hh
    show IsMaxIn (pre d) h
    rcases hh with ⟨hh, hu⟩ | ⟨g, s, k, hk, hg, rfl⟩
    · -- an unfinished or infinite path of `H`
      have hmem : h ∈ (d 0).traces := Or.inl ⟨hh, hu⟩
      cases h with
      | inf F => exact fun n => ⟨0, _, hmem, take_le F n⟩
      | fin l =>
        refine ⟨⟨0, _, hmem, le_rfl⟩, fun l' hl' hll' => ?_⟩
        obtain ⟨j, h'', hh'', hl'h''⟩ := hl'
        have hlh'' : Trace.fin l ≤ h'' := (fin_le_fin.2 hll').trans hl'h''
        rw [hd] at hh''
        rcases hh'' with ⟨hh'', -⟩ | ⟨g, s, k, -, hg, rfl⟩
        · obtain rfl := H.flat _ hh _ hh'' hlh''
          exact (fin_le_fin.1 hl'h'').eq_of_length
            (le_antisymm (fin_le_fin.1 hl'h'').length_le hll'.length_le)
        · -- `l` would be comparable to the finished path `g`, hence equal to it
          exfalso
          have e : Trace.fin l = .fin g := by
            rcases le_total_of_le hlh'' (fin_le_append g k) with h₁ | h₁
            · exact eq_of_le_finished hg hh h₁
            · exact eq_of_finished_le hg hh h₁
          have := hu g e
          rw [hg] at this
          exact WithBot.coe_ne_bot this
    · -- a finished path `g` of `H`, continued by a path of the limit of `c · s`
      change IsMaxIn (pre (c.map (Pi.evalOrderHom s))) k at hk
      have hpre : ∀ {m}, m ∈ pre (c.map (Pi.evalOrderHom s)) → g ++ m ∈ pre d := by
        rintro m ⟨i, k', hk', hmk'⟩
        exact ⟨i, append g k', Or.inr ⟨g, s, k', hk', hg, rfl⟩,
          (append_le_append_iff (k := fin m)).2 hmk'⟩
      cases k with
      | inf F' =>
        intro n
        rcases (fin_le_append_iff (g := g) (k := inf F')).1 (take_le _ n) with
          h₁ | ⟨m', e, h₁⟩
        · have hg' : g ∈ pre d := by
            have := hpre (m := []) (pre_prefixClosed _ (hk 0) _ List.nil_prefix)
            rwa [List.append_nil] at this
          exact pre_prefixClosed _ hg' _ h₁
        · rw [e]
          exact hpre (hk.mem pre_prefixClosed h₁)
      | fin m =>
        refine ⟨hpre hk.1, fun l' hl' hle => ?_⟩
        obtain ⟨j, h'', hh'', hl'h''⟩ := hl'
        have hgl' : Trace.fin g ≤ h'' :=
          (fin_le_fin.2 ((List.prefix_append g m).trans hle)).trans hl'h''
        rw [hd] at hh''
        rcases hh'' with ⟨hh'', hu''⟩ | ⟨g', s', k'', hk'', hg', rfl⟩
        · exfalso
          have := hu'' g (eq_of_finished_le hg hh'' hgl')
          rw [hg] at this
          exact WithBot.coe_ne_bot this
        · obtain rfl := finished_unique hg hg' hgl' (fin_le_append g' k'')
          obtain rfl : s = s' := WithBot.coe_injective (hg.symm.trans hg')
          obtain ⟨t, rfl⟩ := hle
          have h₁ : Trace.fin (m ++ t) ≤ k'' :=
            (append_le_append_iff (k := fin (m ++ t))).1 (by rwa [List.append_assoc] at hl'h'')
          have := hk.2 (m ++ t) ⟨j, k'', hk'', h₁⟩ (List.prefix_append m t)
          rw [List.append_assoc, this]
  · intro l t ht
    obtain ⟨g, s, l', rfl, hg, hl'⟩ := bind_out_eq_coe_iff.1 ht
    obtain ⟨i, -, his⟩ := exists_of_limOut_eq_coe (c := c.map (Pi.evalOrderHom s)) hl'
    have : (d i).out (g ++ l') = t := (bind_out_append hg).trans his
    exact limOut_eq_coe (fin_mem_of_out_eq_coe this) this

theorem ωScottContinuous_bind_right (H : ExecTree α) :
    ωScottContinuous fun f : α → ExecTree β => H.bind f :=
  ωScottContinuous.of_monotone_map_ωSup
    ⟨monotone_bind_right H, fun c => bind_ωSup_right H c⟩

/-! ### Joint monotonicity and continuity -/

theorem monotone_bind :
    Monotone fun p : ExecTree α × (α → ExecTree β) => p.1.bind p.2 :=
  monotone_uncurry_of_monotone monotone_bind_left monotone_bind_right

theorem ωScottContinuous_bind :
    ωScottContinuous fun p : ExecTree α × (α → ExecTree β) => p.1.bind p.2 :=
  ωScottContinuous_uncurry_of_ωScottContinuous ωScottContinuous_bind_left
    ωScottContinuous_bind_right

end ExecTree
