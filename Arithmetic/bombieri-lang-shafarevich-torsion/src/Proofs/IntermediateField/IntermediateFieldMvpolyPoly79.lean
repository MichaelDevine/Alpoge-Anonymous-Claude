import Mathlib
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly52

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.C

noncomputable section

namespace AuxNs2065

open Polynomial IntermediateField

def mvpolyPolyEvalDef_2 {r : ℕ} (Ψ : Polynomial (Polynomial aux_sym_4014)) : MvPolynomial (Fin r ⊕ Fin 2) aux_sym_4014 :=
  Polynomial.eval₂ (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (Sum.inr 0)))
    (MvPolynomial.X (Sum.inr 1)) Ψ

theorem mvpoly_aeval_eq_of_poly_lem_6 {r : ℕ} (v : Fin r ⊕ Fin 2 → ℂ) (Ψ : Polynomial (Polynomial aux_sym_4014)) :
    MvPolynomial.aeval v (mvpolyPolyEvalDef_2 Ψ) = evalEval (v (Sum.inr 0)) (v (Sum.inr 1)) (polyRingHomAlgHomDef_4 aux_sym_4014 Ψ) := by
  have key : ((MvPolynomial.aeval v).toRingHom.comp
      (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (Sum.inr 0)))
        (MvPolynomial.X (Sum.inr 1)))) =
      (Polynomial.evalEvalRingHom (v (Sum.inr 0)) (v (Sum.inr 1))).comp (polyRingHomAlgHomDef_4 aux_sym_4014) := by
    apply Polynomial.ringHom_ext
    · intro q
      have h2 : (((MvPolynomial.aeval v).toRingHom.comp
          (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (Sum.inr 0)))
            (MvPolynomial.X (Sum.inr 1)))).comp Polynomial.C) =
          (((Polynomial.evalEvalRingHom (v (Sum.inr 0)) (v (Sum.inr 1))).comp (polyRingHomAlgHomDef_4 aux_sym_4014)).comp
            Polynomial.C) := by
        apply Polynomial.ringHom_ext
        · intro c
          simp [polyRingHomAlgHomDef_4]
        · simp [polyRingHomAlgHomDef_4]
      exact RingHom.congr_fun h2 q
    · simp [polyRingHomAlgHomDef_4]
  have := RingHom.congr_fun key Ψ
  simpa [mvpolyPolyEvalDef_2, Polynomial.coe_evalEvalRingHom] using this

theorem of_complex_aeval_lem_2 (h_step_41509 : aux_sym_4746) (h_step_17952 : aux_sym_1422.G.auxDef_12186) (aux_sym_5952 : aux_sym_1422.J.complexDef_616) (c' x : ℂ) (hc' : complexDef_637 c')
    (hint : IsIntegral ℚ c') (hx : aeval x (minpoly ℚ c') = 0) : complexDef_637 x := by
  have : FiniteDimensional ℚ ℚ⟮c'⟯ := adjoin.finiteDimensional hint
  have : Algebra.IsAlgebraic ℚ ℚ⟮c'⟯ := Algebra.IsAlgebraic.of_finite ℚ ℚ⟮c'⟯
  have aux_sym_5102 : x ∈ (minpoly ℚ c').aroots ℂ := Polynomial.mem_aroots.2 ⟨minpoly.ne_zero hint, hx⟩
  let ι' : ℚ⟮c'⟯ →ₐ[ℚ] ℂ := (algHomAdjoinIntegralEquiv ℚ hint).symm ⟨x, aux_sym_5102⟩
  obtain ⟨σ, hσ⟩ := h_step_41509.1 ℚ ℚ⟮c'⟯ (ℚ⟮c'⟯).val ι'
  have h_step_34771 : σ c' = x := by
    have h1 : σ ((ℚ⟮c'⟯).val (AdjoinSimple.gen ℚ c')) = ι' (AdjoinSimple.gen ℚ c') := by
      exact DFunLike.congr_fun hσ (AdjoinSimple.gen ℚ c')
    have h2 : ι' (AdjoinSimple.gen ℚ c') = x :=
      algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hint ⟨x, aux_sym_5102⟩
    rw [h2] at h1
    simpa using h1
  obtain ⟨N, hN, hm⟩ := (aux_sym_5952 c').1 hc'
  have h2 := h_step_17952 (σ : ℂ →+* ℂ) N c' c' hm
  simp only [RingHom.coe_coe, h_step_34771] at h2
  exact (aux_sym_5952 x).2 ⟨N, hN, h2⟩

theorem aux_le_lem_3405 {c κ f M : ℝ} (hc : 1 ≤ c) (hκ : 1 ≤ κ) (hf : 1 ≤ f) (hfM : f ≤ M) :
    c * f ^ κ ≤ c * M ^ κ :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hfM (by linarith)) (by linarith)

theorem aux_eq_lem_14619 (m : ℕ) (κ : ℝ) : ((m : ℝ) ^ 2) ^ κ = (m : ℝ) ^ (2 * κ) := by
  rw [Real.rpow_mul (Nat.cast_nonneg m), Real.rpow_two]

theorem of_complex_lem_513 (z : ℂ) (hz : z ∈ algebraicClosure ℚ ℂ) : IsIntegral ℚ z :=
  (mem_algebraicClosure_iff.1 hz).isIntegral

end AuxNs2065

open Polynomial IntermediateField in
theorem aux_lem_11297 : auxDef_4467 := by
  intro aux_sym_6184 aux_sym_2909 aux_sym_8179 h_step_41509 h_step_17952 h_step_21902 h_step_46242 h_step_44840 B
  obtain ⟨κ, hκ, h_step_32148⟩ := h_step_46242 B
  refine ⟨κ, hκ, fun A hA1 hU => ?_⟩
  obtain ⟨c, hc, hF⟩ := h_step_32148 A hA1 hU
  refine ⟨c, hc, fun r t ht m => ⟨?_, ?_⟩⟩
  · intro x y N hxa hya hdx hdy h_step_36138 aux_sym_3024
    classical
    have hfin := aux_sym_6184 A B hA1 hU m
    let b : Polynomial ℚ := ∏ c' ∈ hfin.toFinset, minpoly ℚ c'
    have hbx : aeval x b ≠ 0 := by
      simp only [b, map_prod]
      rw [Finset.prod_ne_zero_iff]
      intro c' hc' h0
      rw [Set.Finite.mem_toFinset] at hc'
      exact h_step_36138 (AuxNs2065.of_complex_aeval_lem_2 h_step_41509 h_step_17952 h_step_21902 c' x hc'.1 (AuxNs2065.of_complex_lem_513 c' hc'.2.1) h0)
    have hN : 1 ≤ N := by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · subst h0
        exact absurd aux_sym_3024 (of_complex_lem_649 _ _)
      · exact h0
    obtain ⟨q, Ψ, hΨ⟩ := aux_sym_2909 N hN
    have hxy := (hΨ x y).1 aux_sym_3024
    obtain ⟨a, x', y', h_step_22186, h_step_14100, h_step_11672, hP⟩ := aux_sym_8179 r t ht m x y hxa hya hdx hdy b hbx
    have h_step_43319 : complexDef_349 N (x' : ℂ) (y' : ℂ) := by
      refine (hΨ (x' : ℂ) (y' : ℂ)).2 fun j => ?_
      have h1 := hP (AuxNs2065.mvpolyPolyEvalDef_2 (Ψ j)) (by
        rw [AuxNs2065.mvpoly_aeval_eq_of_poly_lem_6]
        simpa using hxy j)
      rw [AuxNs2065.mvpoly_aeval_eq_of_poly_lem_6] at h1
      simpa using h1
    have h_step_22958 : ¬ complexDef_637 (x' : ℂ) := by
      intro aux_sym_7610
      apply h_step_22186
      simp only [b, map_prod]
      refine Finset.prod_eq_zero (i := (x' : ℂ)) ?_ (minpoly.aeval ℚ (x' : ℂ))
      rw [Set.Finite.mem_toFinset]
      exact ⟨aux_sym_7610, x'.2, h_step_14100⟩
    have hix := AuxNs2065.of_complex_lem_513 (x' : ℂ) x'.2
    have h_step_14855 := AuxNs2065.of_complex_lem_513 (y' : ℂ) y'.2
    have : FiniteDimensional ℚ ℚ⟮(x' : ℂ)⟯ := adjoin.finiteDimensional hix
    have : FiniteDimensional ℚ ℚ⟮(y' : ℂ)⟯ := adjoin.finiteDimensional h_step_14855
    have hfd : FiniteDimensional ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := inferInstance
    have hbound := (hF (ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) hfd).1 (x' : ℂ) (y' : ℂ) N
      ((le_sup_left : ℚ⟮(x' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (x' : ℂ)))
      ((le_sup_right : ℚ⟮(y' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (y' : ℂ))) h_step_22958 h_step_43319
    have hfr : Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) ≤ m * m := by
      refine (finrank_sup_le _ _).trans ?_
      rw [adjoin.finrank hix, adjoin.finrank h_step_14855]
      exact Nat.mul_le_mul h_step_14100 h_step_11672
    have hpos : 0 < Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := Module.finrank_pos
    refine hbound.trans ?_
    rw [← AuxNs2065.aux_eq_lem_14619]
    refine AuxNs2065.aux_le_lem_3405 hc hκ (by exact_mod_cast hpos) ?_
    have : ((Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) : ℕ) : ℝ) ≤ ((m * m : ℕ) : ℝ) :=
      by exact_mod_cast hfr
    simpa [sq] using this
  · intro x hxa hdx aux_sym_7610
    obtain ⟨aux_sym_3759, aux_sym_6804, hm0⟩ := (h_step_21902 x).1 aux_sym_7610
    have h_step_54860 : x ∈ algebraicClosure ℚ ℂ := h_step_44840 aux_sym_3759 aux_sym_6804 x hm0
    have h_step_49406 := aux_lem_19066 aux_sym_8179 r t ht m x h_step_54860 hdx
    have hix := AuxNs2065.of_complex_lem_513 x h_step_54860
    have hfd : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hix
    obtain ⟨N, hN2, h_step_16038, hmN⟩ := (hF ℚ⟮x⟯ hfd).2 x (mem_adjoin_simple_self ℚ x) aux_sym_7610
    refine ⟨N, hN2, h_step_16038.trans ?_, hmN⟩
    rw [adjoin.finrank hix]
    have aux_sym_1538 : 1 ≤ (minpoly ℚ x).natDegree := minpoly.natDegree_pos hix
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast aux_sym_1538.trans h_step_49406
    refine (AuxNs2065.aux_le_lem_3405 (M := (m : ℝ)) hc hκ (by exact_mod_cast aux_sym_1538)
      (by exact_mod_cast h_step_49406)).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)) (by linarith)

end

end aux_sym_1422.C
