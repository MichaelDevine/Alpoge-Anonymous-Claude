import Proofs.ArtinGalois.ParshinArtinGaloisEq
import Proofs.MatrixLinear.CoreArithmeticNs12ArtinGaloisStruct86

noncomputable section

namespace Arithmetic2.Parshin.CoreArithmeticNs12

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

namespace ArtinGaloisNs2748

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem abs_ne_zero_lem_22 (b : ArtinGaloisDefsNs6 L t) : ∃ u : Ω, u ≠ 0 ∧ matrixLinearDef_900 (b.1 u) = 1 := by
  rcases b.2.2 with h | ⟨c, hc⟩
  · have ht : b.1 t ≠ 0 := by
      intro h1
      rw [h1] at h
      simp [matrixLinearDef_900] at h
    refine ⟨t⁻¹, inv_ne_zero ((Valuation.ne_zero_iff _).mp ht), ?_⟩
    · have e := log_iff_lem_4 (b.1 t) (-1)
      rw [← map_zpow₀, zpow_neg_one, h] at e
      rw [e]
      norm_num
  · refine ⟨t - algebraMap L Ω c, fun h0 => ?_, hc⟩
    rw [h0, map_zero] at hc
    simp [matrixLinearDef_900] at hc

theorem artin_galois_eq_lem_5722 (hm : ArtinGaloisStruct332 L t) (b : ArtinGaloisDefsNs6 L t) (c : Ω) : ∃ q : ℚ, matrixLinearDef_900 (b.1 c) = q := by
  obtain ⟨u, -, hu1⟩ := abs_ne_zero_lem_22 b
  obtain ⟨N, -, hN, -⟩ := hm.level ⟨⊥, inferInstance⟩ {c, u}
  obtain ⟨-, -, hint⟩ := hm.deriv_norm_eventually_lem N b
  obtain ⟨m, hm'⟩ := hint u (hN u (by simp))
  obtain ⟨n, hn⟩ := hint c (hN c (by simp))
  have hm0 : (m : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hm'
    rw [hu1] at hm'
    norm_num at hm'
  refine ⟨n / m, ?_⟩
  push_cast
  rw [hn, eq_div_iff hm0]
  calc (n : ℝ) * b.tensor_liouville_prop_lem_2 N * m = n * (m * b.tensor_liouville_prop_lem_2 N) := by ring
    _ = n := by rw [← hm', hu1, mul_one]

theorem schemes_curves_eq_lem_2302 (q : ℚ) {n : ℕ} (h : q.den ∣ n) : ∃ z : ℤ, (z : ℚ) = n * q := by
  obtain ⟨d, rfl⟩ := h
  refine ⟨d * q.num, ?_⟩
  push_cast
  rw [← Rat.mul_den_eq_num]
  ring

end ArtinGaloisNs2748

theorem ArtinGaloisNs2748 : IsMatrixLinearEqPred376 := by
  intro k hMul hV hG L Ω F _ _ _ _ _ _ t h X b S M hM
  have h_step_hyp_32106 : S.ComplexAnalyticNs122 := k.connect L Ω F b.1 (k.artin_galois_eq_lem_106 h b) X S M (k.coreArithmeticDef_8 h X hM)
  have matrix_linear_eq_lem_10524 := k.loc.coord L Ω F t h X b S M hM
  have hlen : ∀ β ∈ S.convexMeasureDef_14, ∃ q : ℚ, 0 < q ∧ M.mvpolyPolySuppDef β = q := by
    intro β hβ
    obtain ⟨c, hc⟩ := ((k.artin_galois_prop_lem_12 h hM).prop_fld_744 (S.matrix_linear_eq_lem_3368 β).1).2 (M.par β)
    obtain ⟨q, hq⟩ := ArtinGaloisNs2748.artin_galois_eq_lem_5722 (k.artin_galois_eq_lem_4804 h) b c
    have hl : M.mvpolyPolySuppDef β = q := by rw [← hq, ← hc]; rfl
    refine ⟨q, ?_, hl⟩
    have := ((matrix_linear_eq_lem_10524 β).2.2.2 hβ).1
    rw [hl] at this
    exact_mod_cast this
  choose! lq hlq using hlen
  set w : S.CoreArithmeticNs3758 → ℚ := fun β => 1 / lq β with hw
  have hw' : ∀ β ∈ S.convexMeasureDef_14, 0 < w β ∧ w (S.matrix_linear_eq_lem_3368 β) = w β := by
    intro β hβ
    have hβ' : S.matrix_linear_eq_lem_3368 β ∈ S.convexMeasureDef_14 := S.artin_galois_ne_zero_lem_92.mpr hβ
    refine ⟨one_div_pos.mpr (hlq β hβ).1, ?_⟩
    have e : (lq (S.matrix_linear_eq_lem_3368 β) : ℝ) = lq β := by
      rw [← (hlq _ hβ').2, ← (hlq _ hβ).2]
      exact ((matrix_linear_eq_lem_10524 β).2.2.2 hβ).2
    have e' : lq (S.matrix_linear_eq_lem_3368 β) = lq β := by exact_mod_cast e
    simp only [hw, e']
  have finrank_card_le_lem_54 : ∀ e : S.ι → ℤ, ∑ i, e i = 0 → ∃ (n : ℕ) (G : _), 0 < n ∧ AbsStruct16 M G ∧
      log_height_le_lem_26 M G = 0 ∧ ∀ i, artinGaloisDef_464 M G i = n * e i := by
    intro e he
    have matrix_linear_eq_zero_lem_1192 : ∑ i, (e i : ℚ) = 0 := by exact_mod_cast he
    obtain ⟨hh, h_step_hyp_32114⟩ := hG L S w (fun i => (e i : ℚ)) h_step_hyp_32106 hw' matrix_linear_eq_zero_lem_1192
    set r : S.CoreArithmeticNs3758 → ℚ := fun β => (hh (S.matrix_linear_eq_lem_3368 β).1 - hh β.1) * w β with hr
    set n : ℕ := (∏ i, (hh i).den) * ∏ β ∈ S.convexMeasureDef_14, (r β).den with hn
    have core_arithmetic_le_lem_1142 : 0 < n := Nat.mul_pos (Finset.prod_pos fun i _ => (hh i).den_pos)
      (Finset.prod_pos fun β _ => (r β).den_pos)
    have hH : ∀ i, ∃ z : ℤ, (z : ℚ) = n * hh i := fun i =>
      ArtinGaloisNs2748.schemes_curves_eq_lem_2302 _ (Dvd.dvd.mul_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _)
    choose H hH using hH
    have hK : ∀ β, ∃ z : ℤ, β ∈ S.convexMeasureDef_14 → (z : ℚ) = n * r β := by
      intro β
      by_cases hβ : β ∈ S.convexMeasureDef_14
      · obtain ⟨z, hz⟩ := ArtinGaloisNs2748.schemes_curves_eq_lem_2302 (r β) (n := n)
          (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun β => (r β).den) hβ) _)
        exact ⟨z, fun _ => hz⟩
      · exact ⟨0, fun h' => absurd h' hβ⟩
    choose CoreArithmeticNs1236 hK using hK
    obtain ⟨u, hu0, hu1⟩ := ArtinGaloisNs2748.abs_ne_zero_lem_22 b
    have hs : ∀ i, matrixLinearDef_900 (b.1 (u ^ H i)) = H i := by
      intro i
      rw [map_zpow₀, log_iff_lem_4, hu1, mul_one]
    have polynomial_rings_eq_lem_5442 : ∀ β ∈ S.convexMeasureDef_14, matrixLinearDef_900 (b.1 (u ^ H (S.matrix_linear_eq_lem_3368 β).1)) - matrixLinearDef_900 (b.1 (u ^ H β.1)) =
        CoreArithmeticNs1236 β * M.mvpolyPolySuppDef β := by
      intro β hβ
      rw [hs, hs, (hlq β hβ).2]
      have h_ne_zero_hyp_608 : lq β ≠ 0 := (hlq β hβ).1.ne'
      have key : ((H (S.matrix_linear_eq_lem_3368 β).1 : ℚ) - H β.1) = (CoreArithmeticNs1236 β : ℚ) * lq β := by
        rw [hH, hH, hK β hβ]
        simp only [hr, hw]
        field_simp
      have := congrArg (fun q : ℚ => (q : ℝ)) key
      push_cast at this
      exact this
    obtain ⟨h_step_hyp_25904, h_dvd_hyp_4, log_height_finrank_log_le_lem_8⟩ := hV L Ω F t h X b S M hM (fun i => u ^ H i) CoreArithmeticNs1236
      (fun β => (u ^ H β.1) • if β ∈ S.convexMeasureDef_14 then M.par β ^ CoreArithmeticNs1236 β else 1)
      (fun i => zpow_ne_zero _ hu0) polynomial_rings_eq_lem_5442 (fun β => rfl)
    · refine ⟨n, _, core_arithmetic_le_lem_1142, h_step_hyp_25904, h_dvd_hyp_4, fun i => ?_⟩
      rw [(log_height_finrank_log_le_lem_8 i).2]
      have key : ((-∑ β ∈ S.convexMeasureDef_14 with β.1 = i, CoreArithmeticNs1236 β : ℤ) : ℚ) =
          ((n * e i : ℤ) : ℚ) := by
        push_cast
        rw [Finset.sum_congr rfl (fun β hβ => hK β (Finset.mem_filter.1 hβ).1), ← h_step_hyp_32114 i,
          Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun β hβ => ?_
        simp only [hr]
        ring
      exact_mod_cast key
  refine ⟨finrank_card_le_lem_54, fun e c he coeff_ne_zero_of_val_lem => ?_⟩
  obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ : ∃ i, e i ≠ 0 := by
    by_contra hc
    exact coeff_ne_zero_of_val_lem (funext fun i => not_not.mp fun h' => hc ⟨i, h'⟩)
  have hpos : 0 < e i0 := lt_of_le_of_ne (he i0) (Ne.symm matrix_linear_eq_zero_lem_1390)
  set f : S.ι → ℤ := fun i => 1 - if i = i0 then (Fintype.card S.ι : ℤ) else 0 with hf
  have matrix_eq_lem_1888 : ∑ i, f i = 0 := by
    simp [hf, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  obtain ⟨n1, CoreArithmeticNs3954, hn1, val_fld_2938, core_arithmetic_eq_lem_3242, hv1⟩ := finrank_card_le_lem_54 f matrix_eq_lem_1888
  have hm := ((hMul L Ω F t h X b S M hM).2 CoreArithmeticNs3954 val_fld_2938).1 (c.toNat : ℤ)
  refine ⟨(c - c.toNat * (n1 * (1 - Fintype.card S.ι))).toNat, CoreArithmeticNs3954 ^ (c.toNat : ℤ), hm.1, ?_,
    fun n hn i => ?_⟩
  · rw [hm.2.1, core_arithmetic_eq_lem_3242, smul_zero]
  · rw [(hm.2.2 i).2.1, hv1 i]
    have hc0 : c ≤ (c.toNat : ℤ) := Int.self_le_toNat c
    have hc1 : (0 : ℤ) ≤ c.toNat := Int.natCast_nonneg _
    have h_le_hyp_3954 : (1 : ℤ) ≤ n1 := by exact_mod_cast hn1
    have coreArithmeticDef_1336 := he i
    have core_arithmetic_le_lem_1142 : (0 : ℤ) ≤ n := Int.natCast_nonneg _
    by_cases hi : i = i0
    · have hfi : f i = 1 - Fintype.card S.ι := by simp [hf, hi]
      rw [hfi]
      have hn' : c - c.toNat * (n1 * (1 - Fintype.card S.ι)) ≤ (n : ℤ) :=
        le_trans (Int.self_le_toNat _) (by exact_mod_cast hn)
      have hp : 0 < e i := hi ▸ hpos
      have h1 : (n : ℤ) * 1 ≤ n * e i := mul_le_mul_of_nonneg_left (by omega) core_arithmetic_le_lem_1142
      linarith
    · have hfi : f i = 1 := by simp [hf, hi]
      rw [hfi]
      have h1 : (0 : ℤ) ≤ n * e i := mul_nonneg core_arithmetic_le_lem_1142 coreArithmeticDef_1336
      have h2 : (c.toNat : ℤ) * 1 ≤ c.toNat * n1 := mul_le_mul_of_nonneg_left h_le_hyp_3954 hc1
      linarith

end Arithmetic2.Parshin.CoreArithmeticNs12
