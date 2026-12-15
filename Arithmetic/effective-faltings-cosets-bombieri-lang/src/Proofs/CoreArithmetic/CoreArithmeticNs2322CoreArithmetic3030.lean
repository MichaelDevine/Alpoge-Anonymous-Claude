import Proofs.CoreArithmetic.CoreArithmeticNs2322CoreArithmeticLePart5

namespace Arithmetic2.E.CoreArithmeticNs2322
open PlacedTensorLiouville
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs CoreArithmeticNs3364)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)

theorem core_arithmetic_prop_lem_3030 (h1 : IsCoreArithmeticLePred384) (h2 : IsCoreArithmeticLePred52) (h3 : IsPrimeLePred46) (h4 : AbsStruct80) (h5 : CoreArithmeticStruct434)
    (core_arithmetic_eq_lem_23628 : IsAbsLePred150) (h7 : IsCoreArithmeticLePred8) (h_dvd_hyp_98 : IsCoreArithmeticLePred372) : Arithmetic2.E.IsPolynomialRingsEqPred398 := by
  intro MatrixLinearNs1232 FP hD hP T hT hτ
  have hk : 1 ≤ T.k := hT.card.2.2
  have h_le_hyp_14932 : T.k + 1 ≤ 20 * T.k ^ 4 := (h7 T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, h_norm_lt_hyp_12, hsN, h_sqrt_le_hyp_74, hs⟩ := hD T.dep T.n (20 * T.k ^ 4) hT.ne hT.dep (by have := hT.card.1; omega)
    (by have := hT.card.2.1; omega)
  obtain ⟨-, artin_galois_eq_lem_8704, h_measurable_hyp_14, hmN⟩ := h7 T.k (MatrixLinearNs1232 (20 * T.k ^ 4)) (2 * T.k * MatrixLinearNs1232 (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN h_sqrt_le_hyp_74
  intro J matrix_eq_zero_lem_168 M hM h_matrix_hyp_10
  have hJ1 : ((FP (2 * T.k * MatrixLinearNs1232 (20 * T.k ^ 4)) : ℕ) : ℝ) ≤ J := matrix_eq_zero_lem_168
  have h_lt_hyp_1466 : 0 ≤ J := le_trans (Nat.cast_nonneg _) hJ1
  have h_step_hyp_27176 : Arithmetic2.artinGaloisDef M ≤ ((2 * T.k * MatrixLinearNs1232 (20 * T.k ^ 4) : ℕ) : ℝ) * J :=
    h_matrix_hyp_10.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast artin_galois_eq_lem_8704) h_lt_hyp_1466)
  obtain ⟨q, hq, h_dvd_hyp_212, norm_le_lem_540, hy⟩ := hP T s (2 * T.k * MatrixLinearNs1232 (20 * T.k ^ 4)) hT hτ artin_galois_eq_lem_8704 h_measurable_hyp_14 h_norm_lt_hyp_12 hsN hmN J hJ1 M hM h_step_hyp_27176
  have h_lt_hyp_600 : 0 < J := h3 q J hq h_lt_hyp_1466 norm_le_lem_540
  refine ⟨q, hq, h_dvd_hyp_212, norm_le_lem_540, fun y e hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, E, h_step_hyp_3920, h_step_hyp_10822, hU, h_eq_hyp_9184, h_le_hyp_3124, hR⟩ := hy y e hV
  obtain ⟨h_le_hyp_13218, prop_fld_854, hkp, h_diff_on_diff_hyp_34⟩ :=
    h_dvd_hyp_98 T.k (MatrixLinearNs1232 (20 * T.k ^ 4)) (2 * T.k * MatrixLinearNs1232 (20 * T.k ^ 4)) p s.N σ hk rfl h_sqrt_le_hyp_74 hsN h_eq_hyp_9184 h_le_hyp_3124
  refine ⟨p, hp, s.N * σ, h_step_hyp_3920, hkp, h_le_hyp_13218, prop_fld_854, fun y' hy' => ?_⟩
  obtain ⟨h_ne_zero_hyp_608, h_step_hyp_43110⟩ := hs p W ζ σ E y' h_step_hyp_10822 hU h_diff_on_diff_hyp_34 h_le_hyp_3124
  have h_step_hyp_53930 := hR y' hy'
  have core_arithmetic_prop_of_abs_lem_6 := h2 T _ J q y e hT h_lt_hyp_600 hV
  intro r hr
  obtain ⟨hS, hK, h_step_hyp_15320, h_le_hyp_8336, h_le_hyp_5806, hlen, matrix_linear_eq_lem_8968⟩ := h1 T hT (20 * T.k ^ 4) (by omega) r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ Arithmetic2.artinGaloisDef (y r.z f.ϖ) / J * f.g ∧ Arithmetic2.artinGaloisDef (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    have h_eq_hyp_8490 := core_arithmetic_prop_of_abs_lem_6 r hr f hf
    have h2' := matrix_linear_eq_lem_8968 f hf
    refine ⟨mul_nonneg h_eq_hyp_8490.1 h2'.1, ?_⟩
    have := mul_le_mul h_eq_hyp_8490.2 h2'.2.1 h2'.1 (by norm_num)
    have : (0 : ℝ) ≤ T.k := Nat.cast_nonneg _
    linarith
  obtain ⟨val_fld_5594, hC⟩ := h5 r.pl (fun f => Arithmetic2.artinGaloisDef (y r.z f.ϖ) / J * f.g) T.k (3 * T.k) hlen (by positivity) hc
  have h_sum_hyp_8 := core_arithmetic_eq_lem_23628 T.k (MatrixLinearNs1232 (20 * T.k ^ 4)) (2 * T.k * MatrixLinearNs1232 (20 * T.k ^ 4)) _ r.γ _ hk rfl h_ne_zero_hyp_608 val_fld_5594 hC h_le_hyp_8336 h_le_hyp_5806
  have h_lt_hyp_936 : 0 < G.zmodDef_352 s ζ E σ := by
    by_contra h
    push_neg at h
    have : (MatrixLinearNs1232 (20 * T.k ^ 4) : ℝ) * G.zmodDef_352 s ζ E σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have h_step_hyp_46938 : absDef_456 r.S = 1 := rfl
  have ht := h4 r.pl (fun f => Arithmetic2.artinGaloisDef (y r.z f.ϖ) / J * f.g)
    (fun f => ConvexMeasureNs2062.rel (G.zmodDef_250 s ζ E σ y' r.S) (G.zmodDef_250 s ζ E σ y' f.P))
    (fun f => ConvexMeasureNs2062.rel (G.zmodDef_250 s ζ E σ y' r.S) (G.zmodDef_250 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => Arithmetic2.IsConvexMeasureLePred102 p T.dep (s.N * σ) y' r.S f.P)
    (fun f => Arithmetic2.IsConvexMeasureLePred102 p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (ConvexMeasureNs2062.rel (G.zmodDef_250 s ζ E σ y' r.S) (G.zmodDef_250 s ζ E σ y' (r.K T.o)))
    (Arithmetic2.IsConvexMeasureLePred102 p T.dep (s.N * σ) y' r.S (r.K T.o)) (G.zmodDef_352 s ζ E σ) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * MatrixLinearNs1232 (20 * T.k ^ 4) : ℕ) : ℝ)) h_lt_hyp_936 (by positivity) (fun f hf => (hc f hf).1)
    (h_step_hyp_43110 _ _ hS hK (by rw [h_step_hyp_46938]; omega))
    (fun f hf => ⟨h_step_hyp_43110 _ _ hS (matrix_linear_eq_lem_8968 f hf).2.2.1 (by have := (matrix_linear_eq_lem_8968 f hf).2.2.2.1; rw [h_step_hyp_46938]; omega),
      h_step_hyp_43110 _ _ hS (matrix_linear_eq_lem_8968 f hf).2.2.2.2 (by rw [h_step_hyp_46938]; show 1 + 1 ≤ _; omega)⟩)
    (h_step_hyp_53930 r hr)
  exact ht.trans (add_le_add le_rfl h_sum_hyp_8)

end Arithmetic2.E.CoreArithmeticNs2322
