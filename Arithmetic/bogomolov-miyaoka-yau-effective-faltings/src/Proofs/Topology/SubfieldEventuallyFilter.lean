import Proofs.IntermediateField.IntermediateFieldValuationPoly30

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_170

open Filter

namespace SubfieldEventuallyNs

variable {K : Type} [Field K] {A : Subfield K}

theorem aux_lem_6282 {f g : AuxNs147 K → ℝ} (hf : AuxNs3956 A f) (hfg : ∀ᶠ τ in gen K, f τ = g τ) : AuxNs3956 A g := by
  obtain ⟨S, T, hSA, h_step_8167, hS, hT, hf⟩ := hf
  refine ⟨S, T, hSA, h_step_8167, hS, hT, ?_⟩
  filter_upwards [hf, hfg] with τ h1 h2
  rw [← h2, h1]

theorem aux_lem_17361 : AuxNs3956 A fun _ => 0 :=
  ⟨{1}, {1}, by simp, by simp, ⟨1, by simp, one_ne_zero⟩,
    ⟨1, by simp, one_ne_zero⟩, Eventually.of_forall fun τ => by simp⟩

theorem log_lem_13 (hS : eventuallyFinsetDef) {f : AuxNs147 K → ℝ} (hf : aux_sym_87 A f) : AuxNs3956 A fun τ => Real.log (f τ) := by
  obtain ⟨S, T, hSA, h_step_8167, ⟨t, ht, aux_sym_9449⟩, hf⟩ := hf
  by_cases hs : ∃ s ∈ S, s ≠ 0
  · refine ⟨S, T, hSA, h_step_8167, hs, ⟨t, ht, aux_sym_9449⟩, ?_⟩
    filter_upwards [(hS K S T).2, (hS K T S).2, hf] with τ h1 h2 h3
    rw [h3, Real.log_div (h1.2.mpr hs).ne' (h2.2.mpr ⟨t, ht, aux_sym_9449⟩).ne']
  · refine aux_lem_6282 aux_lem_17361 ?_
    filter_upwards [(hS K S T).2, hf] with τ h1 h2
    have h0 : τ.aux_decl_213 S = 0 := le_antisymm (not_lt.mp fun h => hs (h1.2.mp h)) ((hS K S T).1 τ).1
    rw [h2, h0, zero_div, Real.log_zero]

theorem eventually_log_lt_lem (hS : eventuallyFinsetDef) {f : AuxNs147 K → ℝ} (hf : AuxNs3956 A f) :
    ∃ g, aux_sym_87 A g ∧ ∀ᶠ τ in gen K, 0 < g τ ∧ f τ = Real.log (g τ) := by
  obtain ⟨S, T, hSA, h_step_8167, ⟨s, hs, hs0⟩, ⟨t, ht, aux_sym_9449⟩, hf⟩ := hf
  refine ⟨fun τ => τ.aux_decl_213 S / τ.aux_decl_213 T, ⟨S, T, hSA, h_step_8167, ⟨t, ht, aux_sym_9449⟩, Eventually.of_forall fun _ => rfl⟩, ?_⟩
  filter_upwards [(hS K S T).2, (hS K T S).2, hf] with τ h1 h2 h3
  have p1 : 0 < τ.aux_decl_213 S := h1.2.mpr ⟨s, hs, hs0⟩
  have p2 : 0 < τ.aux_decl_213 T := h2.2.mpr ⟨t, ht, aux_sym_9449⟩
  exact ⟨div_pos p1 p2, by rw [h3, Real.log_div p1.ne' p2.ne']⟩

theorem of_eventually_log_lem (hS : eventuallyFinsetDef) {f g : AuxNs147 K → ℝ} (hg : aux_sym_87 A g)
    (h : ∀ᶠ τ in gen K, f τ = Real.log (g τ)) : AuxNs3956 A f :=
  aux_lem_6282 (log_lem_13 hS hg) (h.mono fun _ h => h.symm)

theorem log_eq_lem_27 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : Real.log (max x y) = max (Real.log x) (Real.log y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_le_log hx h)]
  · rw [max_eq_left h, max_eq_left (Real.log_le_log hy h)]

theorem log_eq_lem_21 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : Real.log (min x y) = min (Real.log x) (Real.log y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (Real.log_le_log hx h)]
  · rw [min_eq_right h, min_eq_right (Real.log_le_log hy h)]

theorem log_i_inf_eq_lem {ι : Type} [Finite ι] {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    Real.log (⨅ i, x i) = ⨅ i, Real.log (x i) := by
  cases isEmpty_or_nonempty ι
  · simp
  · obtain ⟨i, hi⟩ := Finite.exists_min x
    have e1 : ⨅ j, x j = x i := le_antisymm (ciInf_le (Set.finite_range x).bddBelow i) (le_ciInf hi)
    have e2 : ⨅ j, Real.log (x j) = Real.log (x i) :=
      le_antisymm (ciInf_le (Set.finite_range _).bddBelow i)
        (le_ciInf fun j => Real.log_le_log (hx i) (hi j))
    rw [e1, e2]

theorem aux_lem_17495 (hS : eventuallyFinsetDef) (hM : EventuallyFinsetIInfStruct A) {f : AuxNs147 K → ℝ} (hf : AuxNs3956 A f) (n : ℕ) :
    AuxNs3956 A fun τ => (n : ℝ) * f τ := by
  obtain ⟨g, hg, hgf⟩ := eventually_log_lt_lem hS hf
  refine of_eventually_log_lem hS (hM.pow g n hg) ?_
  filter_upwards [hgf] with τ h
  rw [h.2, Real.log_pow]

end SubfieldEventuallyNs

open SubfieldEventuallyNs in
theorem aux_sym_9027 : auxDef_7290 := by
  intro hS hM K _ A
  have hM := hM K A
  have neg : ∀ f, AuxNs3956 A f → AuxNs3956 A fun τ => -f τ := fun f hf => by
    obtain ⟨g, hg, hgf⟩ := eventually_log_lt_lem hS hf
    refine of_eventually_log_lem hS (hM.inv g hg) ?_
    filter_upwards [hgf] with τ h
    rw [h.2, Real.log_inv]
  refine ⟨fun f g hf hfg => aux_lem_6282 hf hfg, fun f hf => log_lem_13 hS hf, aux_lem_17361, ?_, neg, ?_, ?_, ?_, ?_⟩
  · intro f f' hf hf'
    obtain ⟨g, hg, hgf⟩ := eventually_log_lt_lem hS hf
    obtain ⟨g', hg', h_step_49095⟩ := eventually_log_lt_lem hS hf'
    refine of_eventually_log_lem hS (hM.mul g g' hg hg') ?_
    filter_upwards [hgf, h_step_49095] with τ h h'
    rw [h.2, h'.2, Real.log_mul h.1.ne' h'.1.ne']
  · intro f n hf
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · exact aux_lem_6282 (aux_lem_17495 hS hM hf m) (Eventually.of_forall fun τ => by push_cast; rfl)
    · exact aux_lem_6282 (neg _ (aux_lem_17495 hS hM hf m)) (Eventually.of_forall fun τ => by push_cast; ring)
  · intro f f' hf hf'
    obtain ⟨g, hg, hgf⟩ := eventually_log_lt_lem hS hf
    obtain ⟨g', hg', h_step_49095⟩ := eventually_log_lt_lem hS hf'
    refine of_eventually_log_lem hS (hM.max g g' hg hg') ?_
    filter_upwards [hgf, h_step_49095] with τ h h'
    rw [h.2, h'.2, log_eq_lem_27 h.1 h'.1]
  · intro f f' hf hf'
    obtain ⟨g, hg, hgf⟩ := eventually_log_lt_lem hS hf
    obtain ⟨g', hg', h_step_49095⟩ := eventually_log_lt_lem hS hf'
    refine of_eventually_log_lem hS (hM.min g g' hg hg') ?_
    filter_upwards [hgf, h_step_49095] with τ h h'
    rw [h.2, h'.2, log_eq_lem_21 h.1 h'.1]
  · intro ι _ f hf
    choose g hg hgf using fun i => eventually_log_lt_lem hS (hf i)
    refine of_eventually_log_lem hS (hM.inf ι g hg) ?_
    filter_upwards [eventually_all.mpr hgf] with τ h
    rw [log_i_inf_eq_lem fun i => (h i).1]
    exact iInf_congr fun i => (h i).2

end aux_sym_5167.AuxNs6225.aux_sym_170
