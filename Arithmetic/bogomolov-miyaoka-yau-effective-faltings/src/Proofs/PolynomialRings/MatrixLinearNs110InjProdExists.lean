import Proofs.ArtinGalois.MatrixLinearNs110ProdEqPred16

noncomputable section

namespace Arithmetic2.MilnorWood.MatrixLinearNs110

open NumberField Height Module Polynomial

namespace PolynomialRingsNs1044

theorem inj_prod_exists_lem (f : ℤ[X]) :
    ∃ α : Fin f.natDegree → ℂ, IsProdEqPred16 f α ∧ ∀ z ∈ f.rootSet ℂ, ∃ i, α i = z := by
  set p := f.map (algebraMap ℤ ℂ) with hp
  have IsPolyCoeffNatDegLePred6 : p.natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) f
  have hcard : p.roots.card = p.natDegree := splits_iff_card_roots.mp (IsAlgClosed.splits p)
  set l := p.roots.toList with hl
  have hlen : l.length = f.natDegree := by rw [Multiset.length_toList, hcard, IsPolyCoeffNatDegLePred6]
  rw [← hlen]
  refine ⟨fun i => l[(i : ℕ)], ?_, ?_⟩
  · unfold IsProdEqPred16
    rw [Fin.prod_univ_fun_getElem l (fun a => X - C a)]
    have h := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
    rw [← Multiset.coe_toList p.roots, Multiset.map_coe, Multiset.prod_coe] at h
    rw [← leadingCoeff_map_of_injective (RingHom.injective_int (algebraMap ℤ ℂ)) f]
    exact h.symm
  · intro z hz
    rw [mem_rootSet'] at hz
    have h_log_height_finrank_le_hyp : z ∈ l := by
      rw [hl, Multiset.mem_toList, mem_roots']
      refine ⟨hz.1, ?_⟩
      rw [IsRoot, hp, eval_map, ← aeval_def]
      exact hz.2
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp h_log_height_finrank_le_hyp
    exact ⟨⟨i, hi⟩, e⟩

theorem sum_le_lem_4 (α β q x absDef_186 : ℂ) (y : ℝ) (hy : 0 < y) (hyc : absDef_186 = y) (hx : x = q * absDef_186)
    (hq : ‖α - q‖ ≤ ‖α - β‖) (hqa : q ≠ α) (hqb : q ≠ β) :
    1 / (2 * y ^ 2 * ‖α - q‖) ≤ ‖(α - β) / ((x - α * absDef_186) * (x - β * absDef_186))‖ := by
  subst hyc hx
  have h1 : 0 < ‖α - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqa.symm)
  have h2 : 0 < ‖q - β‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqb)
  have h_eq_hyp_2706 : ‖q - β‖ ≤ 2 * ‖α - β‖ := by
    calc ‖q - β‖ = ‖(q - α) + (α - β)‖ := by ring_nf
      _ ≤ ‖q - α‖ + ‖α - β‖ := norm_add_le _ _
      _ ≤ 2 * ‖α - β‖ := by rw [norm_sub_rev]; linarith
  have e1 : ‖q * (y : ℂ) - α * y‖ = y * ‖α - q‖ := by
    rw [← sub_mul, norm_mul, norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg hy.le, mul_comm]
  have e2 : ‖q * (y : ℂ) - β * y‖ = y * ‖q - β‖ := by
    rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.le, mul_comm]
  rw [norm_div, norm_mul, e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h_eq_hyp_2706 (by positivity : 0 ≤ y ^ 2 * ‖α - q‖)]

theorem IsAbsPropPred (c S Y X V D : ℝ) (d : ℕ) (hc : 1 ≤ c) (hS : 1 ≤ S) (hY : 1 ≤ Y)
    (hX : |X| ≤ 3 * c * (S * Y)) (hV : |V| ≤ c * S * max |X| |Y| ^ d)
    (hD : |D| ≤ c * S ^ (2 * d - 2)) :
    |V| * |D| ≤ c ^ 2 * (3 * c) ^ d * (S * Y) ^ (3 * d + 1) := by
  have hT : 1 ≤ S * Y := by nlinarith
  have hm : max |X| |Y| ≤ 3 * c * (S * Y) := by
    refine max_le hX ?_
    rw [abs_of_nonneg (by linarith)]
    nlinarith
  have hV' : |V| ≤ c * (3 * c) ^ d * (S * Y) ^ (d + 1) := by
    calc |V| ≤ c * S * max |X| |Y| ^ d := hV
      _ ≤ c * (S * Y) * (3 * c * (S * Y)) ^ d := by
          gcongr
          exact le_mul_of_one_le_right (by linarith) hY
      _ = c * (3 * c) ^ d * (S * Y) ^ (d + 1) := by ring
  have hD' : |D| ≤ c * (S * Y) ^ (2 * d) := by
    calc |D| ≤ c * S ^ (2 * d - 2) := hD
      _ ≤ c * (S * Y) ^ (2 * d - 2) := by
          gcongr
          exact le_mul_of_one_le_right (by linarith) hY
      _ ≤ c * (S * Y) ^ (2 * d) := by
          gcongr
          omega
  calc |V| * |D| ≤ (c * (3 * c) ^ d * (S * Y) ^ (d + 1)) * (c * (S * Y) ^ (2 * d)) :=
        mul_le_mul hV' hD' (abs_nonneg _) (by positivity)
    _ = c ^ 2 * (3 * c) ^ d * (S * Y) ^ (3 * d + 1) := by ring

end PolynomialRingsNs1044

theorem PolynomialRingsNs1044 : IsArtinGaloisEqPred1254 := by
  intro hS hT hD d ε hε
  obtain ⟨h_integral_hyp_2, log_height_finrank_log_le_lem_8⟩ := hS
  obtain ⟨c0, hc0, hc⟩ := log_height_finrank_log_le_lem_8 d
  set e : ℝ := ε / (3 * d + 1) with h_step_hyp_55846
  have he : 0 < e := by positivity
  obtain ⟨B, hB⟩ := hD d e he
  set WittSubspaceNs1172 := max B 1 with hB1
  set K : ℝ := c0 ^ 2 * (3 * c0) ^ d with hK
  have h_ideal_norm_ideal_lt_hyp_12 : 0 < K := by positivity
  have h_lt_hyp_136 : 0 < WittSubspaceNs1172 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨1 / (2 * WittSubspaceNs1172 * K ^ e),
    div_pos one_pos (mul_pos (mul_pos two_pos h_lt_hyp_136) (Real.rpow_pos_of_pos h_ideal_norm_ideal_lt_hyp_12 e)), ?_⟩
  intro f hf hdisc α hα β hβ q hq h_step_hyp_47564
  subst hf
  have hfne : f ≠ 0 := (mem_rootSet.mp hα).1
  obtain ⟨hS1, -, h_step_hyp_1318, witt_subspace_prop_of_mvpoly_poly_lem_138, -, h_step_hyp_3716⟩ := hc f hfne rfl
  have h_mem_hyp_3014 : ∀ z ∈ f.rootSet ℂ, (q : ℂ) ≠ z := by
    intro z hz hqz
    apply hq
    have h0 := (mem_rootSet.mp hz).2
    rw [← hqz] at h0
    have h1 : aeval ((algebraMap ℚ ℂ) q) f = algebraMap ℚ ℂ (aeval q f) :=
      aeval_algebraMap_apply ℂ q f
    rw [eq_ratCast, h0] at h1
    exact (map_eq_zero_iff (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective).mp h1.symm
  have hqa := h_mem_hyp_3014 α hα
  have hqb := h_mem_hyp_3014 β hβ
  have hm : 0 < ‖α - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqa.symm)
  set x : ℤ := q.num with h_step_hyp_6264
  set y : ℤ := (q.den : ℤ) with h_step_hyp_12596
  have hyR : ((y : ℤ) : ℝ) = (q.den : ℝ) := by simp [h_step_hyp_12596]
  have hy0 : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hy1 : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  have hxC : ((x : ℤ) : ℂ) = (q : ℂ) * ((y : ℤ) : ℂ) := by
    have := q.den_nz
    rw [h_step_hyp_6264, h_step_hyp_12596, Rat.cast_def]
    push_cast
    field_simp
  have h_eq_hyp_3756 : ((y : ℤ) : ℂ) = ((q.den : ℝ) : ℂ) := by simp [h_step_hyp_12596]
  have hcop : IsCoprime x y := Rat.isCoprime_num_den q
  set V : ℤ := MvPolynomial.eval ![x, y] (f.homogenize f.natDegree) with h_step_hyp_56340
  have h_eq_hyp_646 : ((V : ℤ) : ℚ) = aeval q f * (q.den : ℚ) ^ f.natDegree := by
    have h1 := MvPolynomial.map_eval (Int.castRingHom ℚ) ![x, y] (f.homogenize f.natDegree)
    have hx1 : ((Int.castRingHom ℚ) ∘ ![x, y]) 1 ≠ 0 := by simp [h_step_hyp_12596, q.den_nz]
    rw [← homogenize_map, eval_homogenize natDegree_map_le _ hx1] at h1
    have hx0 : ((Int.castRingHom ℚ) ∘ ![x, y]) 0 / ((Int.castRingHom ℚ) ∘ ![x, y]) 1 = q := by
      simp [h_step_hyp_6264, h_step_hyp_12596, Rat.num_div_den]
    have he : eval q (f.map (Int.castRingHom ℚ)) = aeval q f := by
      rw [eval_map, aeval_def]; rfl
    rw [hx0, he] at h1
    rw [← h_step_hyp_56340] at h1
    simpa [h_step_hyp_12596] using h1
  have hV0 : V ≠ 0 := by
    intro h0
    have h2 : aeval q f * (q.den : ℚ) ^ f.natDegree = 0 := by rw [← h_eq_hyp_646, h0]; simp
    rcases mul_eq_zero.mp h2 with h | h
    · exact hq h
    · exact pow_ne_zero _ (by exact_mod_cast q.den_nz) h
  obtain ⟨αs, h_step_hyp_48000, hmem⟩ := PolynomialRingsNs1044.inj_prod_exists_lem f
  obtain ⟨a, ha⟩ := hmem α hα
  obtain ⟨b, hb⟩ := hmem β hβ
  obtain ⟨-, g, β', h_nat_deg_le_hyp_24, h_step_hyp_61168, h_le_hyp_5326, h_step_hyp_8796, h_step_hyp_7296⟩ :=
    hT f f.natDegree x y V αs rfl h_step_hyp_48000 hcop h_step_hyp_56340 hV0
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := PolynomialRingsNs1044.sum_le_lem_4 α β q (x : ℂ) (y : ℂ) (q.den : ℝ) hy0 h_eq_hyp_3756 hxC h_step_hyp_47564 hqa hqb
  have hdiff := h_step_hyp_7296 a b
  rw [ha, hb] at hdiff
  rw [← hdiff] at polynomial_rings_le_of_mvpoly_poly_lem_152
  have mvpoly_poly_ideal_exists_lem_42 := (hB g h_nat_deg_le_hyp_24 (by rw [h_le_hyp_5326]; exact hdisc) (β' a) (h_step_hyp_8796 a) (β' b) (h_step_hyp_8796 b)).1
  have h_step_hyp_40508 : discrNatDegAbsDef g = discrNatDegAbsDef f := by simp only [discrNatDegAbsDef, h_le_hyp_5326, h_nat_deg_le_hyp_24]
  rw [h_step_hyp_40508, h_step_hyp_61168, h_le_hyp_5326] at mvpoly_poly_ideal_exists_lem_42
  have h_discr_ne_zero_hyp : V * f.discr ≠ 0 := mul_ne_zero hV0 hdisc
  obtain ⟨hr1, norm_le_lem_480, -⟩ := h_integral_hyp_2 (V * f.discr)
  have h_discr_eq_hyp := norm_le_lem_480 h_discr_ne_zero_hyp
  have matrix_linear_lt_lem_254 : ‖(q : ℂ)‖ ≤ 3 * c0 * size f := by
    have h1 := witt_subspace_prop_of_mvpoly_poly_lem_138 α hα
    have h2 := witt_subspace_prop_of_mvpoly_poly_lem_138 β hβ
    have h3 : ‖(q : ℂ)‖ ≤ ‖α‖ + ‖α - q‖ := by
      calc ‖(q : ℂ)‖ = ‖α - (α - q)‖ := by ring_nf
        _ ≤ ‖α‖ + ‖α - q‖ := norm_sub_le _ _
    have h4 : ‖α - β‖ ≤ ‖α‖ + ‖β‖ := norm_sub_le _ _
    linarith
  have hxR : |((x : ℤ) : ℝ)| ≤ 3 * c0 * (size f * q.den) := by
    have h := congrArg norm hxC
    rw [norm_mul, Complex.norm_intCast, h_eq_hyp_3756, Complex.norm_real, Real.norm_of_nonneg hy0.le] at h
    rw [h]
    nlinarith [mul_le_mul_of_nonneg_right matrix_linear_lt_lem_254 hy0.le]
  have h_eq_hyp_3812 := h_step_hyp_3716 x y
  rw [← h_step_hyp_56340, hyR] at h_eq_hyp_3812
  have h_step_hyp_26468 := PolynomialRingsNs1044.IsAbsPropPred c0 (size f) (q.den : ℝ) (x : ℝ) (V : ℝ) (f.discr : ℝ) f.natDegree
    hc0 hS1 hy1 hxR h_eq_hyp_3812 h_step_hyp_1318
  have h_discr_abs_le_hyp_2 : sum_mem_of_ideal_lem_10 (V * f.discr) ≤ K * (size f * q.den) ^ (3 * f.natDegree + 1) := by
    calc sum_mem_of_ideal_lem_10 (V * f.discr) ≤ |((V * f.discr : ℤ) : ℝ)| := h_discr_eq_hyp
      _ = |(V : ℝ)| * |(f.discr : ℝ)| := by push_cast; exact abs_mul _ _
      _ ≤ _ := h_step_hyp_26468
  set T := size f * (q.den : ℝ) with h_step_hyp_60652
  have val_fld_5822 : 1 ≤ T := by nlinarith
  have deriv_coeff_nat_deg_le_lem_6 : sum_mem_of_ideal_lem_10 (V * f.discr) ^ e ≤ K ^ e * T ^ ε := by
    calc sum_mem_of_ideal_lem_10 (V * f.discr) ^ e ≤ (K * T ^ (3 * f.natDegree + 1)) ^ e :=
          Real.rpow_le_rpow (by linarith) h_discr_abs_le_hyp_2 he.le
      _ = K ^ e * T ^ ε := by
          rw [Real.mul_rpow h_ideal_norm_ideal_lt_hyp_12.le (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul (by linarith)]
          congr 2
          have h3 : (3 * (f.natDegree : ℝ) + 1) ≠ 0 := by positivity
          rw [h_step_hyp_55846]
          push_cast
          field_simp
  have h_lt_hyp_132 : 0 < discrNatDegAbsDef f := by
    unfold discrNatDegAbsDef
    have hD0 : (0 : ℝ) < |(f.discr : ℝ)| := abs_pos.mpr (by exact_mod_cast hdisc)
    exact lt_min hD0 (mul_pos (lt_of_lt_of_le one_pos (h_integral_hyp_2 f.discr).1)
      (Real.rpow_pos_of_pos hD0 _))
  have witt_subspace_eq_lem_1574 : 0 < K ^ e := Real.rpow_pos_of_pos h_ideal_norm_ideal_lt_hyp_12 e
  have h_step_hyp_45116 : 0 < T ^ ε := Real.rpow_pos_of_pos (by linarith) ε
  have hP : ‖β' a - β' b‖ ≤ WittSubspaceNs1172 * discrNatDegAbsDef f * (K ^ e * T ^ ε) := by
    calc ‖β' a - β' b‖ ≤ B * discrNatDegAbsDef f * sum_mem_of_ideal_lem_10 (V * f.discr) ^ e := mvpoly_poly_ideal_exists_lem_42
      _ ≤ WittSubspaceNs1172 * discrNatDegAbsDef f * sum_mem_of_ideal_lem_10 (V * f.discr) ^ e :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) h_lt_hyp_132.le)
            (Real.rpow_nonneg (by linarith) _)
      _ ≤ WittSubspaceNs1172 * discrNatDegAbsDef f * (K ^ e * T ^ ε) :=
          mul_le_mul_of_nonneg_left deriv_coeff_nat_deg_le_lem_6 (mul_pos h_lt_hyp_136 h_lt_hyp_132).le
  have h2 := polynomial_rings_le_of_mvpoly_poly_lem_152.trans hP
  rw [div_le_iff₀ (mul_pos (mul_pos two_pos (pow_pos hy0 2)) hm)] at h2
  rw [div_div, div_le_iff₀ (mul_pos (mul_pos (mul_pos two_pos h_lt_hyp_136) witt_subspace_eq_lem_1574)
    (mul_pos (mul_pos h_lt_hyp_132 (pow_pos hy0 2)) h_step_hyp_45116))]
  convert h2 using 1
  ring


end Arithmetic2.MilnorWood.MatrixLinearNs110
