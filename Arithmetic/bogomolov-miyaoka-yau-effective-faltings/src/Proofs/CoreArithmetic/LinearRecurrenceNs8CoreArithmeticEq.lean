import Proofs.ArtinGalois.LinearRecurrenceNs8MatrixPred2

noncomputable section

namespace Arithmetic2.Parshin.LinearRecurrenceNs8

open Filter

namespace CoreArithmeticNs1566

variable {K : Type} [Field K] {A : Subfield K}

theorem core_arithmetic_eq_lem_4852 {f g : ConvexMeasureNs42 K → ℝ} (hf : MatrixLinearRingNs2 A f) (hfg : ∀ᶠ τ in gen K, f τ = g τ) : MatrixLinearRingNs2 A g := by
  obtain ⟨S, T, hSA, h_mem_hyp_672, hS, hT, hf⟩ := hf
  refine ⟨S, T, hSA, h_mem_hyp_672, hS, hT, ?_⟩
  filter_upwards [hf, hfg] with τ h1 h2
  rw [← h2, h1]

theorem log_eq_lem_122 : MatrixLinearRingNs2 A fun _ => 0 :=
  ⟨{1}, {1}, by simp, by simp, ⟨1, by simp, one_ne_zero⟩,
    ⟨1, by simp, one_ne_zero⟩, Eventually.of_forall fun τ => by simp⟩

theorem log_eq_lem_38 (hS : ArtinGaloisStruct424) {f : ConvexMeasureNs42 K → ℝ} (hf : CombinatoricsGraphNs4 A f) : MatrixLinearRingNs2 A fun τ => Real.log (f τ) := by
  obtain ⟨S, T, hSA, h_mem_hyp_672, ⟨t, ht, matrix_linear_exists_lem_1318⟩, hf⟩ := hf
  by_cases hs : ∃ s ∈ S, s ≠ 0
  · refine ⟨S, T, hSA, h_mem_hyp_672, hs, ⟨t, ht, matrix_linear_exists_lem_1318⟩, ?_⟩
    filter_upwards [(hS K S T).2, (hS K T S).2, hf] with τ h1 h2 h3
    rw [h3, Real.log_div (h1.2.mpr hs).ne' (h2.2.mpr ⟨t, ht, matrix_linear_exists_lem_1318⟩).ne']
  · refine core_arithmetic_eq_lem_4852 log_eq_lem_122 ?_
    filter_upwards [(hS K S T).2, hf] with τ h1 h2
    have h0 : τ.abs_eq_lem_14 S = 0 := le_antisymm (not_lt.mp fun h => hs (h1.2.mp h)) ((hS K S T).1 τ).1
    rw [h2, h0, zero_div, Real.log_zero]

theorem log_eventually_lem_38 (hS : ArtinGaloisStruct424) {f : ConvexMeasureNs42 K → ℝ} (hf : MatrixLinearRingNs2 A f) :
    ∃ g, CombinatoricsGraphNs4 A g ∧ ∀ᶠ τ in gen K, 0 < g τ ∧ f τ = Real.log (g τ) := by
  obtain ⟨S, T, hSA, h_mem_hyp_672, ⟨s, hs, hs0⟩, ⟨t, ht, matrix_linear_exists_lem_1318⟩, hf⟩ := hf
  refine ⟨fun τ => τ.abs_eq_lem_14 S / τ.abs_eq_lem_14 T, ⟨S, T, hSA, h_mem_hyp_672, ⟨t, ht, matrix_linear_exists_lem_1318⟩, Eventually.of_forall fun _ => rfl⟩, ?_⟩
  filter_upwards [(hS K S T).2, (hS K T S).2, hf] with τ h1 h2 h3
  have p1 : 0 < τ.abs_eq_lem_14 S := h1.2.mpr ⟨s, hs, hs0⟩
  have p2 : 0 < τ.abs_eq_lem_14 T := h2.2.mpr ⟨t, ht, matrix_linear_exists_lem_1318⟩
  exact ⟨div_pos p1 p2, by rw [h3, Real.log_div p1.ne' p2.ne']⟩

theorem core_arithmetic_prop_of_log_lem_30 (hS : ArtinGaloisStruct424) {f g : ConvexMeasureNs42 K → ℝ} (hg : CombinatoricsGraphNs4 A g)
    (h : ∀ᶠ τ in gen K, f τ = Real.log (g τ)) : MatrixLinearRingNs2 A f :=
  core_arithmetic_eq_lem_4852 (log_eq_lem_38 hS hg) (h.mono fun _ h => h.symm)

theorem log_abs_lt_lem_2 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : Real.log (max x y) = max (Real.log x) (Real.log y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_le_log hx h)]
  · rw [max_eq_left h, max_eq_left (Real.log_le_log hy h)]

theorem log_abs_lt_lem {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : Real.log (min x y) = min (Real.log x) (Real.log y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (Real.log_le_log hx h)]
  · rw [min_eq_right h, min_eq_right (Real.log_le_log hy h)]

theorem log_eq_lem_66 {ι : Type} [Finite ι] {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    Real.log (⨅ i, x i) = ⨅ i, Real.log (x i) := by
  cases isEmpty_or_nonempty ι
  · simp
  · obtain ⟨i, hi⟩ := Finite.exists_min x
    have e1 : ⨅ j, x j = x i := le_antisymm (ciInf_le (Set.finite_range x).bddBelow i) (le_ciInf hi)
    have e2 : ⨅ j, Real.log (x j) = Real.log (x i) :=
      le_antisymm (ciInf_le (Set.finite_range _).bddBelow i)
        (le_ciInf fun j => Real.log_le_log (hx i) (hi j))
    rw [e1, e2]

theorem core_arithmetic_eq_lem_13554 (hS : ArtinGaloisStruct424) (hM : ArtinGaloisStruct200 A) {f : ConvexMeasureNs42 K → ℝ} (hf : MatrixLinearRingNs2 A f) (n : ℕ) :
    MatrixLinearRingNs2 A fun τ => (n : ℝ) * f τ := by
  obtain ⟨g, hg, hgf⟩ := log_eventually_lem_38 hS hf
  refine core_arithmetic_prop_of_log_lem_30 hS (hM.pow g n hg) ?_
  filter_upwards [hgf] with τ h
  rw [h.2, Real.log_pow]

end CoreArithmeticNs1566

open CoreArithmeticNs1566 in
theorem core_arithmetic_eq_lem_21002 : IsArtinGaloisEqPred1118 := by
  intro hS hM K _ A
  have hM := hM K A
  have neg : ∀ f, MatrixLinearRingNs2 A f → MatrixLinearRingNs2 A fun τ => -f τ := fun f hf => by
    obtain ⟨g, hg, hgf⟩ := log_eventually_lem_38 hS hf
    refine core_arithmetic_prop_of_log_lem_30 hS (hM.inv g hg) ?_
    filter_upwards [hgf] with τ h
    rw [h.2, Real.log_inv]
  refine ⟨fun f g hf hfg => core_arithmetic_eq_lem_4852 hf hfg, fun f hf => log_eq_lem_38 hS hf, log_eq_lem_122, ?_, neg, ?_, ?_, ?_, ?_⟩
  · intro f f' hf hf'
    obtain ⟨g, hg, hgf⟩ := log_eventually_lem_38 hS hf
    obtain ⟨g', hg', h_sum_le_hyp_120⟩ := log_eventually_lem_38 hS hf'
    refine core_arithmetic_prop_of_log_lem_30 hS (hM.mul g g' hg hg') ?_
    filter_upwards [hgf, h_sum_le_hyp_120] with τ h h'
    rw [h.2, h'.2, Real.log_mul h.1.ne' h'.1.ne']
  · intro f n hf
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · exact core_arithmetic_eq_lem_4852 (core_arithmetic_eq_lem_13554 hS hM hf m) (Eventually.of_forall fun τ => by push_cast; rfl)
    · exact core_arithmetic_eq_lem_4852 (neg _ (core_arithmetic_eq_lem_13554 hS hM hf m)) (Eventually.of_forall fun τ => by push_cast; ring)
  · intro f f' hf hf'
    obtain ⟨g, hg, hgf⟩ := log_eventually_lem_38 hS hf
    obtain ⟨g', hg', h_sum_le_hyp_120⟩ := log_eventually_lem_38 hS hf'
    refine core_arithmetic_prop_of_log_lem_30 hS (hM.max g g' hg hg') ?_
    filter_upwards [hgf, h_sum_le_hyp_120] with τ h h'
    rw [h.2, h'.2, log_abs_lt_lem_2 h.1 h'.1]
  · intro f f' hf hf'
    obtain ⟨g, hg, hgf⟩ := log_eventually_lem_38 hS hf
    obtain ⟨g', hg', h_sum_le_hyp_120⟩ := log_eventually_lem_38 hS hf'
    refine core_arithmetic_prop_of_log_lem_30 hS (hM.min g g' hg hg') ?_
    filter_upwards [hgf, h_sum_le_hyp_120] with τ h h'
    rw [h.2, h'.2, log_abs_lt_lem h.1 h'.1]
  · intro ι _ f hf
    choose g hg hgf using fun i => log_eventually_lem_38 hS (hf i)
    refine core_arithmetic_prop_of_log_lem_30 hS (hM.inf ι g hg) ?_
    filter_upwards [eventually_all.mpr hgf] with τ h
    rw [log_eq_lem_66 fun i => (h i).1]
    exact iInf_congr fun i => (h i).2

end Arithmetic2.Parshin.LinearRecurrenceNs8
