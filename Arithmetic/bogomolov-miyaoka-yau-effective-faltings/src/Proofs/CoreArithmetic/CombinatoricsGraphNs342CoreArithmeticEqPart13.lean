import Proofs.ArtinGalois.CombinatoricsGraphNs342SchemesCurvesEq
import Proofs.CoreArithmetic.CoreArithmeticNs3662CoreArithmeticNePart4

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342

open Module
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_19268 : IsArtinGaloisEqPred372 := by
  intro G K hT L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ h2 coeff_ne_zero_of_val_lem
  have hC := G.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hV := hM.toCoreArithmeticNs1792
  obtain ⟨f1, f2, -, linear_recurrence_eq_lem_836⟩ := (K.skel L S).2.2.2.1 β hβ h2
  have tt := (linear_recurrence_eq_lem_836 _ (S.artin_galois_ne_zero_lem_92.mpr f1)).mpr (.inr rfl)
  unfold ComplexAnalyticNs64.log_card_sum_le_lem
  generalize S.log_eventually_lem_8 β = φ at *
  obtain ⟨c₁, matrix_linear_le_lem_1420, -, e1⟩ := (hM.par β).2.2 hβ
  obtain ⟨c₂, h_step_hyp_53424, -, e2⟩ := (hM.par φ).2.2 f1
  have PolynomialRingsNs1990 : ∀ γ, M.v γ.1 (M.par γ) = 1 := fun γ => (K.coord L Ω F t hB X b S M hM γ).2.2.1
  have nz : ∀ γ, M.par γ ≠ 0 := fun γ h => by simpa [h] using PolynomialRingsNs1990 γ
  have MatrixLinearNs1474 : ∀ γ c, M.par γ * M.par (S.matrix_linear_eq_lem_3368 γ) = algebraMap Ω F c →
      M.v (S.matrix_linear_eq_lem_3368 γ).1 (M.par γ) = b.1 c ∧ M.v γ.1 (M.par (S.matrix_linear_eq_lem_3368 γ)) = b.1 c := fun γ c h =>
    ⟨by rw [← hV.ext (S.matrix_linear_eq_lem_3368 γ).1, ← h, map_mul, PolynomialRingsNs1990, mul_one], by rw [← hV.ext γ.1, ← h, map_mul, PolynomialRingsNs1990, one_mul]⟩
  have matrix_linear_le_lem_2040 := S.other β (S.inj_iff_lem_34.mp hβ)
  have polynomial_rings_le_lem_1078 := S.other φ (S.inj_iff_lem_34.mp f1)
  let s : S.ι → Ω := fun i => if i = β.1 then 1 else if i = (S.matrix_linear_eq_lem_3368 β).1 then c₁⁻¹ else (c₁ * c₂)⁻¹
  have s0 : ∀ i, s i ≠ 0 := fun i => by
    simp only [s]
    split_ifs
    exacts [one_ne_zero, inv_ne_zero matrix_linear_le_lem_1420, inv_ne_zero (mul_ne_zero matrix_linear_le_lem_1420 h_step_hyp_53424)]
  have s1 : s β.1 = 1 := if_pos rfl
  have s2 : s (S.matrix_linear_eq_lem_3368 β).1 = c₁⁻¹ := (if_neg matrix_linear_le_lem_2040).trans (if_pos rfl)
  have witt_subspace_eq_lem_2272 : s (S.matrix_linear_eq_lem_3368 φ).1 = c₁⁻¹ := tt ▸ s2
  have witt_subspace_eq_lem_3180 : s φ.1 = (c₁ * c₂)⁻¹ := (if_neg coeff_ne_zero_of_val_lem).trans (if_neg (tt ▸ polynomial_rings_le_lem_1078.symm))
  have a1 : M.v β.1 (M.par β)⁻¹ = b.1 (s β.1) := by rw [s1, map_inv₀, PolynomialRingsNs1990, inv_one, map_one]
  have a2 : M.v (S.matrix_linear_eq_lem_3368 β).1 (M.par β)⁻¹ = b.1 (s (S.matrix_linear_eq_lem_3368 β).1) := by rw [s2, map_inv₀, map_inv₀, (MatrixLinearNs1474 β _ e1).1]
  have a3 : M.v (S.matrix_linear_eq_lem_3368 φ).1 (c₁ • M.par (S.matrix_linear_eq_lem_3368 φ))⁻¹ = b.1 (s (S.matrix_linear_eq_lem_3368 φ).1) := by
    rw [witt_subspace_eq_lem_2272, map_inv₀, map_inv₀, hV.core_arithmetic_le_lem_834, PolynomialRingsNs1990, mul_one]
  have polynomial_rings_le_lem_1128 : M.v φ.1 (c₁ • M.par (S.matrix_linear_eq_lem_3368 φ))⁻¹ = b.1 (s φ.1) := by
    rw [witt_subspace_eq_lem_3180, map_inv₀, map_inv₀, hV.core_arithmetic_le_lem_834, (MatrixLinearNs1474 φ _ e2).2, map_mul]
  have ex : ∀ γ ∈ S.convexMeasureDef_14, ∃ g : F, (M.v γ.1 g = b.1 (s γ.1) ∧ M.v (S.matrix_linear_eq_lem_3368 γ).1 g = b.1 (s (S.matrix_linear_eq_lem_3368 γ).1)) ∧
      (γ = β ∨ γ = S.matrix_linear_eq_lem_3368 β → g = (M.par β)⁻¹) ∧ (γ = φ ∨ γ = S.matrix_linear_eq_lem_3368 φ → g = (c₁ • M.par (S.matrix_linear_eq_lem_3368 φ))⁻¹) := by
    intro γ hγ
    by_cases p1 : γ = β ∨ γ = S.matrix_linear_eq_lem_3368 β
    · refine ⟨_, ?_, fun _ => rfl, fun p2 => False.elim ?_⟩
      · rcases p1 with rfl | rfl
        exacts [⟨a1, a2⟩, ⟨a2, by rwa [S.prop_fld_1118]⟩]
      · rcases p1 with rfl | rfl <;> rcases p2 with h | h
        exacts [f2 h.symm, matrix_linear_le_lem_2040 (tt.symm.trans (congrArg _ h.symm)), polynomial_rings_le_lem_1078 (tt.trans (congrArg _ h)),
          f2 (S.inj_bij_eq_lem_2 h).symm]
    by_cases p2 : γ = φ ∨ γ = S.matrix_linear_eq_lem_3368 φ
    · refine ⟨_, ?_, fun h => (p1 h).elim, fun _ => rfl⟩
      rcases p2 with rfl | rfl
      exacts [⟨polynomial_rings_le_lem_1128, a3⟩, ⟨a3, by rwa [S.prop_fld_1118]⟩]
    · obtain ⟨g, hg⟩ := (hT L Ω F t hB X b S M hM γ hγ).2 _ _ (s0 γ.1) (s0 (S.matrix_linear_eq_lem_3368 γ).1)
      exact ⟨g, hg, fun h => (p1 h).elim, fun h => (p2 h).elim⟩
  choose! g g1 g2 coreArithmeticDef_2204 using ex
  obtain ⟨r, -, r1, -⟩ := coreArithmeticDef_2784 S.matrix_linear_eq_lem_3368 S.convexMeasureDef_14 (fun _ => S.artin_galois_ne_zero_lem_92.mpr) (fun γ _ => S.prop_fld_1118 γ)
    (fun _ => S.inj_iff_lem_34.mp) (fun _ => True) fun _ _ => .inl trivial
  let H : S.CoreArithmeticNs3758 → F := fun γ => if γ ∈ r then g γ else g (S.matrix_linear_eq_lem_3368 γ)
  have H0 : ∀ γ ∈ S.convexMeasureDef_14, H (S.matrix_linear_eq_lem_3368 γ) = H γ ∧ M.v γ.1 (H γ) = b.1 (s γ.1) := fun γ hγ => by
    by_cases h : γ ∈ r
    · simp only [H, if_pos h, if_neg ((r1 γ hγ).mp h), S.prop_fld_1118]
      exact ⟨trivial, (g1 γ hγ).1⟩
    · simp only [H, if_neg h, if_pos (not_not.mp ((r1 γ hγ).not.mp h))]
      exact ⟨trivial, by simpa only [S.prop_fld_1118] using (g1 _ (S.artin_galois_ne_zero_lem_92.mpr hγ)).2⟩
  have H1 : H β = (M.par β)⁻¹ := by
    simp only [H, g2 β hβ (.inl rfl), g2 _ (S.artin_galois_ne_zero_lem_92.mpr hβ) (.inr rfl), ite_self]
  have H2 : H φ = (c₁ • M.par (S.matrix_linear_eq_lem_3368 φ))⁻¹ := by
    simp only [H, coreArithmeticDef_2204 φ f1 (.inl rfl), coreArithmeticDef_2204 _ (S.artin_galois_ne_zero_lem_92.mpr f1) (.inr rfl), ite_self]
  have inv : ∀ γ : S.CoreArithmeticNs3758, γ.2.nat_deg_exists_lem (M.red γ.1 (M.par γ)⁻¹) = -1 := fun γ => by
    rw [hV.core_arithmetic_ne_zero_lem_542 (PolynomialRingsNs1990 γ), γ.2.artin_galois_eq_lem_9850 hC.val_eq_lem_308 ((hV.core_arithmetic_iff_lem_1046 (PolynomialRingsNs1990 γ).le).mp (PolynomialRingsNs1990 γ)), (hM.par γ).2.1]
  have cF : algebraMap Ω F c₁ ≠ 0 := (map_ne_zero _).mpr matrix_linear_le_lem_1420
  refine ⟨s, H, s0, s1, ?_, H0, fun x => ⟨fun hx => ?_, fun hx => ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [witt_subspace_eq_lem_3180, map_inv₀, log_le_lem_40, map_mul, artin_galois_le_lem_1172 ((map_ne_zero _).mpr matrix_linear_le_lem_1420) ((map_ne_zero _).mpr h_step_hyp_53424), ComplexAnalyticNs64.mvpolyPolySuppDef,
      ComplexAnalyticNs64.mvpolyPolySuppDef, (MatrixLinearNs1474 β _ e1).1, (MatrixLinearNs1474 φ _ e2).1]
  · rw [H1, x.artin_galois_eq_lem_9850 hC.val_eq_lem_308 (nz β), (K.clear L Ω F t hB X b S M hM β).2.1 hβ x hx, neg_zero]
  · rw [H2, x.artin_galois_eq_lem_9850 hC.val_eq_lem_308 (smul_ne_zero matrix_linear_le_lem_1420 (nz _)), Algebra.smul_def,
      x.matrix_linear_eq_lem_1704 hC.val_eq_lem_308 hC.val_fld_270 matrix_linear_le_lem_1420,
      (K.clear L Ω F t hB X b S M hM _).2.1 (S.artin_galois_ne_zero_lem_92.mpr f1) x (M.core_arithmetic_iff_lem_572.mpr hx), neg_zero]
  · rw [ComplexAnalyticNs64.IsPolynomialRingsExistsPred102, s1, H1, inv_one, one_smul, inv]
  · rw [ComplexAnalyticNs64.IsPolynomialRingsExistsPred102, s2, (H0 β hβ).1, H1, inv_inv, Algebra.smul_def, ← e1, mul_comm, inv_mul_cancel_left₀ (nz β),
      (hM.par _).2.1]
  · rw [ComplexAnalyticNs64.IsPolynomialRingsExistsPred102, witt_subspace_eq_lem_2272, (H0 φ f1).1, H2, inv_inv, smul_inv₀, smul_inv_smul₀ matrix_linear_le_lem_1420, inv]
  · rw [ComplexAnalyticNs64.IsPolynomialRingsExistsPred102, witt_subspace_eq_lem_3180, H2, inv_inv, smul_inv₀, mul_comm, mul_smul, smul_inv_smul₀ matrix_linear_le_lem_1420, Algebra.smul_def, ← e2,
      mul_inv_cancel_right₀ (nz _), (hM.par _).2.1]

end Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342
