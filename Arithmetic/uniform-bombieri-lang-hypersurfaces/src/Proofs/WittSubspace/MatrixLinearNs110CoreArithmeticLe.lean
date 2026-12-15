import Proofs.ArtinGalois.MatrixLinearNs110ProdEqPred16

noncomputable section

namespace Arithmetic2.MilnorWood.MatrixLinearNs110

open NumberField Height Module Polynomial

namespace WittSubspaceNs860

lemma core_arithmetic_le_lem_4066 {K : Type} [Field K] [NumberField K] (w : FinitePlace K) (n : ℤ) :
    w (n : K) ≤ 1 := by
  have core_arithmetic_eq_lem_15176 : IsNonarchimedean (w ·) := FinitePlace.add_le w
  exact core_arithmetic_eq_lem_15176.apply_intCast_le_one (map_zero_le w 1) (map_one w) (map_neg_eq_map w)

lemma nat_deg_exists_lem_26 (m : ℤ) : 0 < sum_mem_of_ideal_lem_10 m :=
  Finset.prod_pos fun _ hp => Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos

lemma nat_deg_prop_lem_8 {K : Type} [Field K] [CharZero K] (f : ℤ[X])
    (hs : (f.map (algebraMap ℤ K)).Splits) : ∃ α : Fin f.natDegree → K, IsProdEqPred16 f α := by
  have hinj : Function.Injective (algebraMap ℤ K) := RingHom.injective_int _
  have IsPolyCoeffNatDegLePred6 : (f.map (algebraMap ℤ K)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective hinj f
  obtain ⟨l, hl⟩ : ∃ l : List K, (l : Multiset K) = (f.map (algebraMap ℤ K)).roots :=
    ⟨_, Multiset.coe_toList _⟩
  have hlen : l.length = f.natDegree := by
    rw [← IsPolyCoeffNatDegLePred6, hs.natDegree_eq_card_roots, ← hl, Multiset.coe_card]
  refine ⟨fun i => l[(Fin.cast hlen.symm i : Fin l.length)], ?_⟩
  unfold IsProdEqPred16
  rw [← leadingCoeff_map_of_injective hinj]
  conv_lhs => rw [hs.eq_prod_roots]
  congr 1
  rw [← hl, Multiset.map_coe, Multiset.prod_coe, ← Fin.prod_univ_fun_getElem]
  exact Fintype.prod_equiv (finCongr hlen) _ _ (fun i => rfl)

lemma sum_exists_lem_270 {K : Type} [Field K] {d : ℕ} (f : ℤ[X]) (α : Fin d → K)
    (hα : IsProdEqPred16 f α) (σ : K →+* ℂ) (z : ℂ) (hz : z ∈ f.rootSet ℂ) : ∃ i, σ (α i) = z := by
  rw [mem_rootSet'] at hz
  obtain ⟨coeff_ne_zero_of_val_lem, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hz
  have hf : f ≠ 0 := by rintro rfl; exact coeff_ne_zero_of_val_lem (Polynomial.map_zero _)
  have mvpoly_poly_coeff_eq_lem_106 : f.map (algebraMap ℤ ℂ) = (f.map (algebraMap ℤ K)).map σ := by
    rw [Polynomial.map_map]; congr 1; exact RingHom.ext_int _ _
  rw [aeval_def, ← eval_map, mvpoly_poly_coeff_eq_lem_106, hα, Polynomial.map_mul, map_C, Polynomial.map_prod,
    eval_mul, eval_C, eval_prod] at matrix_linear_eq_of_mvpoly_poly_lem_12
  rcases mul_eq_zero.mp matrix_linear_eq_of_mvpoly_poly_lem_12 with h | h
  · exfalso
    simp only [eq_intCast, map_intCast, Int.cast_eq_zero, leadingCoeff_eq_zero] at h
    exact hf h
  · obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h
    refine ⟨i, ?_⟩
    simp only [Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C] at hi
    exact (sub_eq_zero.mp hi).symm

lemma bound {E : Type} [Field E] [NumberField E] (core_arithmetic_prop_of_abs_lem_6 : DiscrNatDegProdStruct) (h_eq_hyp_3384 : FinPlaceInjStruct4)
    (ε constantZero : ℝ) (hε : 0 < ε) (f : ℤ[X]) (N : ℕ) (q : ℚ)
    (log_height_le_lem_26 : ∀ (mvpolyPolyProdDef_12 : ℚ[X]) (α : Fin f.natDegree → E), Function.Injective α →
      mvpolyPolyProdDef_12.map (algebraMap ℚ E) = ∏ i, (X - C (α i)) →
        diffHeight α / finrank ℚ E ≤
          (1 + ε) * (primeSum {w | ¬ ArtinGaloisNs3078 mvpolyPolyProdDef_12 w} + Real.log |(NumberField.discr ℚ : ℝ)|) + constantZero)
    (hD : f.discr ≠ 0) (hN : 0 < N) (hq : q ≠ 0)
    (hw : ∀ (α : Fin f.natDegree → E) (w : FinitePlace E), IsProdEqPred16 f α →
      w (q : E) ≤ core_arithmetic_eq_lem_70 w.1 α ^ N)
    (hs : (f.map (algebraMap ℤ E)).Splits) (matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 : ℂ) (matrix_linear_eq_lem_13028 : matrix_linear_mem_lem_1776 ∈ f.rootSet ℂ)
    (hz2 : matrix_linear_ne_zero_lem_38 ∈ f.rootSet ℂ) :
    ‖matrix_linear_mem_lem_1776 - matrix_linear_ne_zero_lem_38‖ ≤ Real.exp constantZero * sum_mem_of_ideal_lem_10 (f.leadingCoeff * f.discr) ^ (1 + ε) * |(q : ℝ)| ^ (N : ℝ)⁻¹ := by
  have h_integral_hyp_2 := nat_deg_exists_lem_26 (f.leadingCoeff * f.discr)
  rcases eq_or_lt_of_le (norm_nonneg (matrix_linear_mem_lem_1776 - matrix_linear_ne_zero_lem_38)) with h0 | hcpos
  · rw [← h0]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos h_integral_hyp_2 _).le)
      (Real.rpow_nonneg (abs_nonneg _) _)
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    rintro rfl; exact (mem_rootSet'.mp matrix_linear_eq_lem_13028).1 (Polynomial.map_zero _)
  have h_ne_zero_hyp_1368 : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr core_arithmetic_eq_zero_lem_46
  have h_step_hyp_29334 : (algebraMap ℚ E).comp (algebraMap ℤ ℚ) = algebraMap ℤ E := RingHom.ext_int _ _
  obtain ⟨α, hα⟩ := nat_deg_prop_lem_8 f hs
  have h_inj_hyp_300 : Function.Injective (algebraMap ℤ E) := RingHom.injective_int _
  have h_inj_hyp_356 : Function.Injective (algebraMap ℚ E) := (algebraMap ℚ E).injective
  obtain ⟨-, h_eq_hyp_7458⟩ := core_arithmetic_prop_of_abs_lem_6 ℤ E f f.natDegree α core_arithmetic_eq_zero_lem_46 hα
  set P := ∏ i, ∏ j ∈ Finset.Ioi i, (α i - α j) ^ 2 with h_step_hyp_50862
  have hP : P ≠ 0 := by
    intro h
    rw [h, mul_zero, map_eq_zero_iff _ h_inj_hyp_300] at h_eq_hyp_7458
    exact hD h_eq_hyp_7458
  have hinj : Function.Injective α := by
    intro i j hij
    by_contra coeff_ne_zero_of_val_lem
    apply hP
    rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h | h
    · exact Finset.prod_eq_zero (Finset.mem_univ i)
        (Finset.prod_eq_zero (Finset.mem_Ioi.mpr h) (by simp [hij]))
    · exact Finset.prod_eq_zero (Finset.mem_univ j)
        (Finset.prod_eq_zero (Finset.mem_Ioi.mpr h) (by simp [hij]))
  set mvpolyPolyProdDef_12 : ℚ[X] := C ((f.leadingCoeff : ℚ)⁻¹) * f.map (algebraMap ℤ ℚ) with h_step_hyp_12446
  have h_mem_hyp_2654 : mvpolyPolyProdDef_12.map (algebraMap ℚ E) = ∏ i, (X - C (α i)) := by
    have h1 : algebraMap ℚ E ((f.leadingCoeff : ℚ)⁻¹) * algebraMap ℤ E f.leadingCoeff = 1 := by
      simp [h_ne_zero_hyp_1368]
    rw [h_step_hyp_12446, Polynomial.map_mul, map_C, Polynomial.map_map, h_step_hyp_29334, hα, ← mul_assoc, ← C_mul,
      h1, C_1, one_mul]
  have hmonic : mvpolyPolyProdDef_12.Monic := by
    rw [Monic.def, h_step_hyp_12446, leadingCoeff_mul, leadingCoeff_C,
      leadingCoeff_map_of_injective (RingHom.injective_int _)]
    simp [h_ne_zero_hyp_1368]
  have h_step_hyp_25422 : IsProdEqPred16 mvpolyPolyProdDef_12 α := by
    rw [IsProdEqPred16, hmonic.leadingCoeff, map_one, C_1, one_mul, h_mem_hyp_2654]
  obtain ⟨-, hQP⟩ := core_arithmetic_prop_of_abs_lem_6 ℚ E mvpolyPolyProdDef_12 f.natDegree α hmonic.ne_zero h_step_hyp_25422
  rw [hmonic.leadingCoeff, map_one, one_pow, one_mul] at hQP
  have h_discr_hyp : mvpolyPolyProdDef_12.discr * (f.leadingCoeff : ℚ) ^ (2 * f.natDegree - 2) = (f.discr : ℚ) := by
    apply h_inj_hyp_356
    rw [map_mul, hQP, map_pow, mul_comm]
    simpa using h_eq_hyp_7458.symm
  have hAD : f.leadingCoeff * f.discr ≠ 0 := mul_ne_zero h_ne_zero_hyp_1368 hD
  obtain ⟨hTfin, h_eq_hyp_5438⟩ := h_eq_hyp_3384.2.2.2 _ hAD
  have hsub : {w : FinitePlace ℚ | ¬ ArtinGaloisNs3078 mvpolyPolyProdDef_12 w} ⊆
      {w : FinitePlace ℚ | w ((f.leadingCoeff * f.discr : ℤ) : ℚ) < 1} := by
    intro w hw'
    simp only [Set.mem_ofPred_eq] at hw' ⊢
    by_contra hlt
    apply hw'
    have h1 : w ((f.leadingCoeff * f.discr : ℤ) : ℚ) = 1 :=
      le_antisymm (core_arithmetic_le_lem_4066 w _) (not_lt.mp hlt)
    rw [Int.cast_mul, map_mul] at h1
    have ha := core_arithmetic_le_lem_4066 w f.leadingCoeff
    have hb := core_arithmetic_le_lem_4066 w f.discr
    have ha0 : 0 ≤ w (f.leadingCoeff : ℚ) := by positivity
    have polynomial_rings_eq_lem_496 : 0 ≤ w (f.discr : ℚ) := by positivity
    have hA1 : w (f.leadingCoeff : ℚ) = 1 := le_antisymm ha (by nlinarith)
    have hD1 : w (f.discr : ℚ) = 1 := le_antisymm hb (by nlinarith)
    refine ⟨1, 0, 1, mvpolyPolyProdDef_12, one_ne_zero, by simp, hmonic, fun i => ?_, ?_⟩
    · rw [h_step_hyp_12446, coeff_C_mul, coeff_map, map_mul, map_inv₀, hA1, inv_one, one_mul]
      simpa using core_arithmetic_le_lem_4066 w (f.coeff i)
    · have h2 := congrArg w h_discr_hyp
      rw [map_mul, map_pow, hA1, one_pow, mul_one, hD1] at h2
      exact h2
  have h_step_hyp_23802 : primeSum {w : FinitePlace ℚ | ¬ ArtinGaloisNs3078 mvpolyPolyProdDef_12 w} ≤
      Real.log (sum_mem_of_ideal_lem_10 (f.leadingCoeff * f.discr)) := by
    rw [← h_eq_hyp_5438]
    exact (h_eq_hyp_3384.1 ℚ _ _).2 hTfin hsub
  have h_eq_hyp_6330 := log_height_le_lem_26 mvpolyPolyProdDef_12 α hinj h_mem_hyp_2654
  rw [NumberField.discr_rat] at h_eq_hyp_6330
  simp only [Int.cast_one, abs_one, Real.log_one, add_zero] at h_eq_hyp_6330
  have h_log_hyp_368 : diffHeight α / finrank ℚ E ≤
      (1 + ε) * Real.log (sum_mem_of_ideal_lem_10 (f.leadingCoeff * f.discr)) + constantZero := by
    have : (1 + ε) * primeSum {w : FinitePlace ℚ | ¬ ArtinGaloisNs3078 mvpolyPolyProdDef_12 w} ≤
        (1 + ε) * Real.log (sum_mem_of_ideal_lem_10 (f.leadingCoeff * f.discr)) :=
      mul_le_mul_of_nonneg_left h_step_hyp_23802 (by linarith)
    linarith
  let x : Fin f.natDegree × Fin f.natDegree → E := fun p => α p.1 - α p.2
  have hdiff : diffHeight α = Real.log (mulHeight x) := rfl
  have h_step_hyp_14294 : ∀ v : InfinitePlace E, ∃ p, v (x p) = ‖matrix_linear_mem_lem_1776 - matrix_linear_ne_zero_lem_38‖ := by
    intro v
    obtain ⟨i, hi⟩ := sum_exists_lem_270 f α hα v.embedding matrix_linear_mem_lem_1776 matrix_linear_eq_lem_13028
    obtain ⟨j, hj⟩ := sum_exists_lem_270 f α hα v.embedding matrix_linear_ne_zero_lem_38 hz2
    refine ⟨(i, j), ?_⟩
    rw [← InfinitePlace.norm_embedding_eq, map_sub, hi, hj]
  have hqv : ∀ v : InfinitePlace E, v (q : E) = |(q : ℝ)| := by
    intro v
    rw [← InfinitePlace.norm_embedding_eq, map_ratCast, Complex.norm_ratCast]
  obtain ⟨v0⟩ := (inferInstance : Nonempty (InfinitePlace E))
  have hx : x ≠ 0 := by
    obtain ⟨p, hp⟩ := h_step_hyp_14294 v0
    intro h
    rw [h] at hp
    simp only [Pi.zero_apply, map_zero] at hp
    linarith
  have h_ne_zero_hyp_1862 : (q : E) ≠ 0 := Rat.cast_ne_zero.mpr hq
  have hy : (q : E)⁻¹ • x ^ N ≠ 0 := by
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hx
    intro h
    have := congrFun h p
    simp only [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero,
      inv_eq_zero, h_ne_zero_hyp_1862, false_or] at this
    exact hp (pow_eq_zero_iff hN.ne' |>.mp this)
  have h_matrix_mem_hyp_2 : mulHeight x ^ N = mulHeight ((q : E)⁻¹ • x ^ N) := by
    rw [mulHeight_smul_eq_mulHeight _ (inv_ne_zero h_ne_zero_hyp_1862), mulHeight_pow]
  rw [NumberField.mulHeight_eq hy] at h_matrix_mem_hyp_2
  obtain ⟨p0, -⟩ := Function.ne_iff.mp hx
  have : Nonempty (Fin f.natDegree × Fin f.natDegree) := ⟨p0⟩
  have hfin : 1 ≤ ∏ᶠ w : FinitePlace E, ⨆ p, w (((q : E)⁻¹ • x ^ N) p) := by
    refine one_le_finprod fun w => ?_
    have hwq := hw α w hα
    obtain ⟨p, hp⟩ := exists_eq_ciSup_of_finite (f := fun p => w (x p))
    have h_step_hyp_52586 : core_arithmetic_eq_lem_70 w.1 α = w (x p) := hp.symm
    rw [h_step_hyp_52586] at hwq
    have h_le_hyp_3166 : 0 < w (q : E) := w.1.pos h_ne_zero_hyp_1862
    refine le_trans ?_ (le_ciSup (Finite.bddAbove_range _) p)
    rw [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, map_mul, map_inv₀, map_pow,
      le_inv_mul_iff₀ h_le_hyp_3166, mul_one]
    exact hwq
  have h_mem_hyp_368 : (‖matrix_linear_mem_lem_1776 - matrix_linear_ne_zero_lem_38‖ ^ N / |(q : ℝ)|) ^ finrank ℚ E ≤
      ∏ v : InfinitePlace E, (⨆ p, v (((q : E)⁻¹ • x ^ N) p)) ^ v.mult := by
    rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun v _ => by positivity) (fun v _ => ?_)
    refine pow_le_pow_left₀ (by positivity) ?_ _
    obtain ⟨p, hp⟩ := h_step_hyp_14294 v
    refine le_trans (le_of_eq ?_) (le_ciSup (Finite.bddAbove_range _) p)
    rw [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, map_mul, map_inv₀, map_pow, hp, hqv]
    ring
  have h_eq_hyp_1326 : (‖matrix_linear_mem_lem_1776 - matrix_linear_ne_zero_lem_38‖ ^ N / |(q : ℝ)|) ^ finrank ℚ E ≤ mulHeight x ^ N := by
    rw [h_matrix_mem_hyp_2]
    refine h_mem_hyp_368.trans (le_mul_of_one_le_right ?_ hfin)
    exact Finset.prod_nonneg fun v _ => pow_nonneg (Real.iSup_nonneg fun p => by positivity) _
  have hn : (0 : ℝ) < finrank ℚ E := Nat.cast_pos.mpr finrank_pos
  have log_le_fld_16 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h_mem_hyp_2086 : 0 < |(q : ℝ)| := abs_pos.mpr (Rat.cast_ne_zero.mpr hq)
  have hH := mulHeight_pos x
  have diff_on_diff_exists_lem_8 := Real.log_le_log (by positivity) h_eq_hyp_1326
  rw [Real.log_pow, Real.log_pow, Real.log_div (by positivity) h_mem_hyp_2086.ne', Real.log_pow] at diff_on_diff_exists_lem_8
  rw [hdiff, div_le_iff₀ hn] at h_log_hyp_368
  set L := Real.log (sum_mem_of_ideal_lem_10 (f.leadingCoeff * f.discr)) with hL
  set K := (1 + ε) * L + constantZero with hK
  have h1 : (finrank ℚ E : ℝ) * (N * Real.log ‖matrix_linear_mem_lem_1776 - matrix_linear_ne_zero_lem_38‖ - Real.log |(q : ℝ)|) ≤
      finrank ℚ E * (N * K) := by nlinarith
  have h2 := le_of_mul_le_mul_left h1 hn
  have h3 : (N : ℝ) * Real.log ‖matrix_linear_mem_lem_1776 - matrix_linear_ne_zero_lem_38‖ ≤ N * (K + Real.log |(q : ℝ)| * (N : ℝ)⁻¹) := by
    rw [mul_add, mul_comm (N : ℝ) (_ * _), mul_assoc, inv_mul_cancel₀ log_le_fld_16.ne', mul_one]
    linarith
  have key := le_of_mul_le_mul_left h3 log_le_fld_16
  rw [Real.rpow_def_of_pos h_integral_hyp_2, Real.rpow_def_of_pos h_mem_hyp_2086, ← Real.exp_add, ← Real.exp_add]
  calc ‖matrix_linear_mem_lem_1776 - matrix_linear_ne_zero_lem_38‖ = Real.exp (Real.log ‖matrix_linear_mem_lem_1776 - matrix_linear_ne_zero_lem_38‖) := (Real.exp_log hcpos).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by rw [← hL]; linarith)

end WittSubspaceNs860


theorem WittSubspaceNs860 : IsArtinGaloisEqPred1806 := by
  intro core_arithmetic_prop_of_abs_lem_6 h_eq_hyp_3384 log_height_le_lem_26 d ε hε
  obtain ⟨constantZero, hB0⟩ := log_height_le_lem_26 d 1 ε hε
  refine ⟨Real.exp constantZero, (Real.exp_pos _).le, ?_⟩
  intro f N q hd hD hN hq hw matrix_linear_mem_lem_1776 matrix_linear_eq_lem_13028 matrix_linear_ne_zero_lem_38 hz2
  subst hd
  let E := SplittingField (f.map (algebraMap ℤ ℚ))
  have : NumberField E := {}
  have hs : (f.map (algebraMap ℤ E)).Splits := by
    rw [show algebraMap ℤ E = (algebraMap ℚ E).comp (algebraMap ℤ ℚ) from RingHom.ext_int _ _,
      ← Polynomial.map_map]
    exact SplittingField.splits _
  exact WittSubspaceNs860.bound core_arithmetic_prop_of_abs_lem_6 h_eq_hyp_3384 ε constantZero hε f N q
    (fun mvpolyPolyProdDef_12 α => hB0 ℚ E (by simp) mvpolyPolyProdDef_12 α) hD hN hq (hw E) hs matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 matrix_linear_eq_lem_13028 hz2

end Arithmetic2.MilnorWood.MatrixLinearNs110
