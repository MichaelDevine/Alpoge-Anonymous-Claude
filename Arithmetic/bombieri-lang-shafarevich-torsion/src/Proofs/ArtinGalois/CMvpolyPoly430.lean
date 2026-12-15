import Mathlib
import Proofs.ArtinGalois.CNatDegAbs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.C

noncomputable section

namespace ArtinGaloisNs866

open Polynomial IntermediateField

def mvpolyPolyDef_430 {r : ℕ} (Ψ : Polynomial (Polynomial AlgebraicNumbers)) : MvPolynomial (Fin r ⊕ Fin 2) AlgebraicNumbers :=
  Polynomial.eval₂ (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (Sum.inr 0)))
    (MvPolynomial.X (Sum.inr 1)) Ψ

theorem mvpoly_poly_eq_lem_1294 {r : ℕ} (v : Fin r ⊕ Fin 2 → ℂ) (Ψ : Polynomial (Polynomial AlgebraicNumbers)) :
    MvPolynomial.aeval v (mvpolyPolyDef_430 Ψ) = evalEval (v (Sum.inr 0)) (v (Sum.inr 1)) (polyDef_30 AlgebraicNumbers Ψ) := by
  have key : ((MvPolynomial.aeval v).toRingHom.comp
      (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (Sum.inr 0)))
        (MvPolynomial.X (Sum.inr 1)))) =
      (Polynomial.evalEvalRingHom (v (Sum.inr 0)) (v (Sum.inr 1))).comp (polyDef_30 AlgebraicNumbers) := by
    apply Polynomial.ringHom_ext
    · intro q
      have h2 : (((MvPolynomial.aeval v).toRingHom.comp
          (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (Sum.inr 0)))
            (MvPolynomial.X (Sum.inr 1)))).comp Polynomial.C) =
          (((Polynomial.evalEvalRingHom (v (Sum.inr 0)) (v (Sum.inr 1))).comp (polyDef_30 AlgebraicNumbers)).comp
            Polynomial.C) := by
        apply Polynomial.ringHom_ext
        · intro c
          simp [polyDef_30]
        · simp [polyDef_30]
      exact RingHom.congr_fun h2 q
    · simp [polyDef_30]
  have := RingHom.congr_fun key Ψ
  simpa [mvpolyPolyDef_430, Polynomial.coe_evalEvalRingHom] using this

theorem artin_galois_prop_lem_578 (h_ne_zero_hyp_1506 : MatrixLinearNs1222) (h_step_hyp_20296 : PolynomialRingsNs360.G.MvpolyPolyCardStruct66) (matrix_eq_zero_lem_168 : PolynomialRingsNs360.J.IsMatrixLinearIffPred146) (c' x : ℂ) (hc' : IsCM c')
    (hint : IsIntegral ℚ c') (hx : aeval x (minpoly ℚ c') = 0) : IsCM x := by
  have : FiniteDimensional ℚ ℚ⟮c'⟯ := adjoin.finiteDimensional hint
  have : Algebra.IsAlgebraic ℚ ℚ⟮c'⟯ := Algebra.IsAlgebraic.of_finite ℚ ℚ⟮c'⟯
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : x ∈ (minpoly ℚ c').aroots ℂ := Polynomial.mem_aroots.2 ⟨minpoly.ne_zero hint, hx⟩
  let ι' : ℚ⟮c'⟯ →ₐ[ℚ] ℂ := (algHomAdjoinIntegralEquiv ℚ hint).symm ⟨x, witt_subspace_prop_of_mvpoly_poly_lem_138⟩
  obtain ⟨σ, hσ⟩ := h_ne_zero_hyp_1506.1 ℚ ℚ⟮c'⟯ (ℚ⟮c'⟯).val ι'
  have h_cont_hyp_160 : σ c' = x := by
    have h1 : σ ((ℚ⟮c'⟯).val (AdjoinSimple.gen ℚ c')) = ι' (AdjoinSimple.gen ℚ c') := by
      exact DFunLike.congr_fun hσ (AdjoinSimple.gen ℚ c')
    have h2 : ι' (AdjoinSimple.gen ℚ c') = x :=
      algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hint ⟨x, witt_subspace_prop_of_mvpoly_poly_lem_138⟩
    rw [h2] at h1
    simpa using h1
  obtain ⟨N, hN, hm⟩ := (matrix_eq_zero_lem_168 c').1 hc'
  have h2 := h_step_hyp_20296 (σ : ℂ →+* ℂ) N c' c' hm
  simp only [RingHom.coe_coe, h_cont_hyp_160] at h2
  exact (matrix_eq_zero_lem_168 x).2 ⟨N, hN, h2⟩

theorem artin_galois_le_lem_1178 {c κ f M : ℝ} (hc : 1 ≤ c) (hκ : 1 ≤ κ) (hf : 1 ≤ f) (hfM : f ≤ M) :
    c * f ^ κ ≤ c * M ^ κ :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hfM (by linarith)) (by linarith)

theorem artin_galois_mem_lem_1244 (m : ℕ) (κ : ℝ) : ((m : ℝ) ^ 2) ^ κ = (m : ℝ) ^ (2 * κ) := by
  rw [Real.rpow_mul (Nat.cast_nonneg m), Real.rpow_two]

theorem poly_eq_lem_198 (z : ℂ) (hz : z ∈ algebraicClosure ℚ ℂ) : IsIntegral ℚ z :=
  (mem_algebraicClosure_iff.1 hz).isIntegral

end ArtinGaloisNs866

open Polynomial IntermediateField in
theorem artin_galois_eq_lem_3456 : IsArtinGaloisEqPred724 := by
  intro val_fld_3706 val_fld_1626 val_fld_4990 h_ne_zero_hyp_1506 h_step_hyp_20296 h_eq_hyp_3868 h_step_hyp_52242 h_eq_hyp_7796 B
  obtain ⟨κ, hκ, h_step_hyp_36432⟩ := h_step_hyp_52242 B
  refine ⟨κ, hκ, fun A hA1 hU => ?_⟩
  obtain ⟨c, hc, hF⟩ := h_step_hyp_36432 A hA1 hU
  refine ⟨c, hc, fun r t ht m => ⟨?_, ?_⟩⟩
  · intro x y N hxa hya hdx hdy h_not_hyp_142 absDef_164
    classical
    have hfin := val_fld_3706 A B hA1 hU m
    let b : Polynomial ℚ := ∏ c' ∈ hfin.toFinset, minpoly ℚ c'
    have hbx : aeval x b ≠ 0 := by
      simp only [b, map_prod]
      rw [Finset.prod_ne_zero_iff]
      intro c' hc' h0
      rw [Set.Finite.mem_toFinset] at hc'
      exact h_not_hyp_142 (ArtinGaloisNs866.artin_galois_prop_lem_578 h_ne_zero_hyp_1506 h_step_hyp_20296 h_eq_hyp_3868 c' x hc'.1 (ArtinGaloisNs866.poly_eq_lem_198 c' hc'.2.1) h0)
    have hN : 1 ≤ N := by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · subst h0
        exact absurd absDef_164 (polynomial_rings_eq_lem_5200 _ _)
      · exact h0
    obtain ⟨q, Ψ, hΨ⟩ := val_fld_1626 N hN
    have hxy := (hΨ x y).1 absDef_164
    obtain ⟨a, x', y', h_step_hyp_25058, h_mem_hyp_1130, h_mem_hyp_934, hP⟩ := val_fld_4990 r t ht m x y hxa hya hdx hdy b hbx
    have h_step_hyp_48954 : IsPolynomialRingsExistsPred266 N (x' : ℂ) (y' : ℂ) := by
      refine (hΨ (x' : ℂ) (y' : ℂ)).2 fun j => ?_
      have h1 := hP (ArtinGaloisNs866.mvpolyPolyDef_430 (Ψ j)) (by
        rw [ArtinGaloisNs866.mvpoly_poly_eq_lem_1294]
        simpa using hxy j)
      rw [ArtinGaloisNs866.mvpoly_poly_eq_lem_1294] at h1
      simpa using h1
    have h_not_hyp_106 : ¬ IsCM (x' : ℂ) := by
      intro abs_eq_lem_1044
      apply h_step_hyp_25058
      simp only [b, map_prod]
      refine Finset.prod_eq_zero (i := (x' : ℂ)) ?_ (minpoly.aeval ℚ (x' : ℂ))
      rw [Set.Finite.mem_toFinset]
      exact ⟨abs_eq_lem_1044, x'.2, h_mem_hyp_1130⟩
    have hix := ArtinGaloisNs866.poly_eq_lem_198 (x' : ℂ) x'.2
    have h_lt_hyp_560 := ArtinGaloisNs866.poly_eq_lem_198 (y' : ℂ) y'.2
    have : FiniteDimensional ℚ ℚ⟮(x' : ℂ)⟯ := adjoin.finiteDimensional hix
    have : FiniteDimensional ℚ ℚ⟮(y' : ℂ)⟯ := adjoin.finiteDimensional h_lt_hyp_560
    have hfd : FiniteDimensional ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := inferInstance
    have hbound := (hF (ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) hfd).1 (x' : ℂ) (y' : ℂ) N
      ((le_sup_left : ℚ⟮(x' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (x' : ℂ)))
      ((le_sup_right : ℚ⟮(y' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (y' : ℂ))) h_not_hyp_106 h_step_hyp_48954
    have hfr : Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) ≤ m * m := by
      refine (finrank_sup_le _ _).trans ?_
      rw [adjoin.finrank hix, adjoin.finrank h_lt_hyp_560]
      exact Nat.mul_le_mul h_mem_hyp_1130 h_mem_hyp_934
    have hpos : 0 < Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := Module.finrank_pos
    refine hbound.trans ?_
    rw [← ArtinGaloisNs866.artin_galois_mem_lem_1244]
    refine ArtinGaloisNs866.artin_galois_le_lem_1178 hc hκ (by exact_mod_cast hpos) ?_
    have : ((Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) : ℕ) : ℝ) ≤ ((m * m : ℕ) : ℝ) :=
      by exact_mod_cast hfr
    simpa [sq] using this
  · intro x hxa hdx abs_eq_lem_1044
    obtain ⟨MatrixLinearNs996, val_fld_4070, hm0⟩ := (h_eq_hyp_3868 x).1 abs_eq_lem_1044
    have h_mem_hyp_4264 : x ∈ algebraicClosure ℚ ℂ := h_eq_hyp_7796 MatrixLinearNs996 val_fld_4070 x hm0
    have h_diff_hyp_96 := artin_galois_eq_lem_5950 val_fld_4990 r t ht m x h_mem_hyp_4264 hdx
    have hix := ArtinGaloisNs866.poly_eq_lem_198 x h_mem_hyp_4264
    have hfd : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hix
    obtain ⟨N, hN2, h_le_hyp_4398, hmN⟩ := (hF ℚ⟮x⟯ hfd).2 x (mem_adjoin_simple_self ℚ x) abs_eq_lem_1044
    refine ⟨N, hN2, h_le_hyp_4398.trans ?_, hmN⟩
    rw [adjoin.finrank hix]
    have core_arithmetic_eq_lem_3242 : 1 ≤ (minpoly ℚ x).natDegree := minpoly.natDegree_pos hix
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast core_arithmetic_eq_lem_3242.trans h_diff_hyp_96
    refine (ArtinGaloisNs866.artin_galois_le_lem_1178 (M := (m : ℝ)) hc hκ (by exact_mod_cast core_arithmetic_eq_lem_3242)
      (by exact_mod_cast h_diff_hyp_96)).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)) (by linarith)

end

end PolynomialRingsNs360.C
