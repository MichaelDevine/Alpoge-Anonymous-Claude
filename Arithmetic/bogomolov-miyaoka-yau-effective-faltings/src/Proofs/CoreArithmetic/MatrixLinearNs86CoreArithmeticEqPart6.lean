import Proofs.CoreArithmetic.MatrixLinearNs86CoreArithmeticEqPart5

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open scoped Classical NNReal

theorem core_arithmetic_eq_lem_21114 : IsMatrixLinearEqPred1600 := by
  intro cl artin_galois_le_lem_818 polynomial_rings_eq_lem_4466 la matrix_linear_iff_lem_120 L Ω F _ _ _ _ _ _ t ht hg X b S M hM d a i hd hf ha hz
  have le := hM.deriv_sum_eq_of_coeff_lem i a (fun c => by rw [ha c, hM.ext]; exact hd c) hz
  choose s s1 s2 using hM.prop_fld_1048 i
  have key : ∀ h, M.v i h ≤ 1 → M.red i (a (s (M.red i h))) = M.red i (a h) := fun h hh => by
    rw [hM.toCoreArithmeticNs1792.zmod_iff_lem_40 ((le _).trans (s1 _)) ((le _).trans hh), ← map_sub]
    exact (le _).trans_lt ((hM.toCoreArithmeticNs1792.zmod_iff_lem_40 (s1 _) hh).1 (s2 _))
  have witt_subspace_eq_lem_2272 := fun y => (le _).trans (s1 y)
  have mul : ∀ y y', M.red i (a (s (y * y'))) = y * M.red i (a (s y')) + y' * M.red i (a (s y)) := fun y y' => by
    have := key _ (hM.toCoreArithmeticNs1792.core_arithmetic_le_lem_4136 (s1 y) (s1 y'))
    rwa [hM.zmod_le_lem_74 i _ _ (s1 y) (s1 y'), a.leibniz, smul_eq_mul, smul_eq_mul, hM.zmod_le_lem_42 i _ _
      (hM.toCoreArithmeticNs1792.core_arithmetic_le_lem_4136 (s1 y) (witt_subspace_eq_lem_2272 y')) (hM.toCoreArithmeticNs1792.core_arithmetic_le_lem_4136 (s1 y') (witt_subspace_eq_lem_2272 y)), hM.zmod_le_lem_74 i _ _ (s1 y) (witt_subspace_eq_lem_2272 y'),
      hM.zmod_le_lem_74 i _ _ (s1 y') (witt_subspace_eq_lem_2272 y), s2, s2] at this
  have IsAbelianHeightsLePred24 : ∀ l : L, M.red i (a (s (algebraMap L _ l))) = 0 := fun l => by
    have h : M.v i (a (algebraMap Ω F (algebraMap L Ω l))) < 1 := by rw [ha, hM.ext]; exact hf l
    rw [← hM.val_iff_lem_208, key _ (by rw [hM.ext]; exact b.artin_galois_exists_lem_4 l), (hM.core_arithmetic_eq_zero_lem_196 i _ h.le).2 h]
  let δ : Derivation L (S.K i) (S.K i) := Derivation.mk'
    { toFun := fun y => M.red i (a (s y))
      map_add' := fun y y' => by
        have := key _ ((M.v i).map_add_le (s1 y) (s1 y'))
        rwa [hM.zmod_le_lem_42 i _ _ (s1 y) (s1 y'), map_add, hM.zmod_le_lem_42 i _ _ (witt_subspace_eq_lem_2272 y) (witt_subspace_eq_lem_2272 y'), s2, s2] at this
      map_smul' := fun l y => by simp [Algebra.smul_def, mul, IsAbelianHeightsLePred24] } mul
  have one : ∀ h, M.v i h ≤ 1 → M.red i (a h) = coreArithmeticDef_2802 M a i * (S.X i).D (M.red i h) := fun h hh => by
    have := congrArg (fun D : Derivation L (S.K i) (S.K i) => D (M.red i h))
      (cl.val_fld_2134 L _ (S.X i).D δ _ (S.X i).hD)
    rw [← key h hh, coreArithmeticDef_2802, ← key _ (hM.frame i).1, (hM.frame i).2]
    exact this
  refine ⟨one, fun n q hq => ?_⟩
  have z0 := (artin_galois_le_lem_818.vertex L Ω F t ht X b S M hM.pre i).2.2
  have h1 : M.v i (X.D (a (M.z i)) / X.D (M.z i)) ≤ 1 := by
    rw [div_eq_inv_mul]
    exact (hM.deriv_sum_eq_of_coeff_lem i (mvpoly_poly_val_exists_lem X (X.D (M.z i))⁻¹) (by simp) (by simp [z0]) _).trans hz
  have h2 := (polynomial_rings_eq_lem_4466 L Ω F t ht hg X b S M hM).1 i _ hz
  rw [ComplexAnalyticNs64.norm_le_lem_972, zpow_one] at h2
  obtain ⟨h3, h4⟩ := matrix_linear_eq_lem_886 hM (core_arithmetic_le_lem_5498 n) (hM.toCoreArithmeticNs1792.core_arithmetic_le_lem_4136 h1 hq)
  rw [Algebra.smul_def, map_intCast, ← mul_assoc] at h3 h4
  rw [ComplexAnalyticNs64.val_le_lem_110, ComplexAnalyticNs64.norm_le_lem_972, (((la Ω F X).2.2.2 d a ha).2 n _ q z0)]
  refine ⟨(M.v i).map_add_le ((le _).trans hq) h3, ?_⟩
  rw [hM.zmod_le_lem_42 i _ _ ((le _).trans hq) h3, h4, hM.zmod_le_lem_74 i _ _ h1 hq, h2, one _ hq]
  simp [IsCoreArithmeticEqPred2178, sum_eq_lem_6, (S.X i).hD, ComplexAnalyticNs64.norm_le_lem_972, coreArithmeticDef_2802, Algebra.smul_def, mul_assoc]

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86
