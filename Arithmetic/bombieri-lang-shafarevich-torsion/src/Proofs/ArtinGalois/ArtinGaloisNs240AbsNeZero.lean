import Mathlib
import Proofs.ArtinGalois.CNatDegAbs
import Proofs.PolynomialRings.PolynomialRingsNs1476LogSqrtSum
import Proofs.MatrixLinear.MatrixLinearNs2352PolyDiscrCoeff
import Proofs.MatrixLinear.MatrixLinearNs1378CoreArithmeticNs180

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.C.ArtinGaloisNs240

open Polynomial

noncomputable section

theorem abs_ne_zero_lem_248 : {x : ℂ | IsCM x}.Countable := by
  have hsub : {x : ℂ | IsCM x} ⊆ ⋃ v : ℤ × ℤ × ℤ,
      discrDef_12 '' {τ : UpperHalfPlane | v.1 ≠ 0 ∧
        (v.1 : ℂ) * (τ : ℂ) ^ 2 + (v.2.1 : ℂ) * (τ : ℂ) + (v.2.2 : ℂ) = 0} := by
    rintro x ⟨τ, a, b, c, ha, hq, rfl⟩
    exact Set.mem_iUnion.2 ⟨(a, b, c), τ, ⟨ha, hq⟩, rfl⟩
  refine Set.Countable.mono hsub (Set.countable_iUnion fun v => ?_)
  refine Set.Countable.image ?_ _
  by_cases ha : v.1 = 0
  · have : {τ : UpperHalfPlane | v.1 ≠ 0 ∧
        (v.1 : ℂ) * (τ : ℂ) ^ 2 + (v.2.1 : ℂ) * (τ : ℂ) + (v.2.2 : ℂ) = 0} = ∅ := by
      ext τ; simp [ha]
    rw [this]; exact Set.countable_empty
  · set P : Polynomial ℂ := C (v.1 : ℂ) * X ^ 2 + C (v.2.1 : ℂ) * X + C (v.2.2 : ℂ) with hP
    have IsPolyCoeffNatDegLePred6 : P.natDegree = 2 := by
      rw [hP]; compute_degree!
    have hP0 : P ≠ 0 := by
      intro h; rw [h] at IsPolyCoeffNatDegLePred6; simp at IsPolyCoeffNatDegLePred6
    have hfin : {z : ℂ | P.IsRoot z}.Finite := Polynomial.finite_setOfPred_isRoot hP0
    refine Set.Countable.mono (s₂ := (fun τ : UpperHalfPlane => (τ : ℂ)) ⁻¹' {z : ℂ | P.IsRoot z}) ?_ ?_
    · rintro τ ⟨-, hq⟩
      show P.IsRoot (τ : ℂ)
      simp [hP, Polynomial.IsRoot, hq]
    · exact (hfin.preimage UpperHalfPlane.coe_injective.injOn).countable

theorem artin_galois_eq_of_poly_lem_16 (Φ : Polynomial (Polynomial ℂ)) (x : ℂ) :
    (Φ.eval X).eval x = evalEval x x Φ := by
  have h1 : (Φ.eval X).eval x = eval₂ (evalRingHom x) x Φ := by
    rw [← coe_evalRingHom, ← eval₂_hom, coe_evalRingHom, eval_X]
  have h2 : evalEval x x Φ = eval₂ (evalRingHom x) x Φ := by
    rw [Polynomial.evalEval, ← coe_evalRingHom, ← eval₂_hom, coe_evalRingHom, eval_C]
  rw [h1, h2]

theorem artin_galois_eq_lem_9736 (val_fld_6672 : PolynomialRingsNs360.J.IsPolyIffPred) (h_step_hyp_44514 : PolynomialRingsNs360.J.IsMatrixLinearIffPred146) : IsAbsLePred138 := by
  intro N hN
  obtain ⟨Φ, -, hΦ⟩ := val_fld_6672 N (by omega)
  set ψ : Polynomial ℂ := Φ.eval X
  have hψ : ∀ x, ψ.eval x = 0 ↔ IsPolynomialRingsExistsPred266 N x x := fun x => by
    rw [artin_galois_eq_of_poly_lem_16]; exact hΦ x x
  have h_ne_zero_hyp_1598 : ψ ≠ 0 := by
    intro h0
    have huniv : (Set.univ : Set ℂ) ⊆ {x : ℂ | IsCM x} := fun x _ =>
      (h_step_hyp_44514 x).2 ⟨N, hN, (hψ x).1 (by rw [h0]; simp)⟩
    have hc : (Set.univ : Set ℂ).Countable := Set.Countable.mono huniv abs_ne_zero_lem_248
    exact not_countable_complex hc
  refine (Polynomial.finite_setOfPred_isRoot h_ne_zero_hyp_1598).subset fun x hx => ?_
  exact (hψ x).2 hx

theorem artin_galois_eq_lem_8592 (hfin : IsAbsLePred138) (val_fld_5610 : SchemesCurvesNs34) (hst : IsArtinGaloisEqPred1110) : IsDerivEqPred18 := by
  intro N hN x hx
  by_contra hq
  have matrix_linear_mem_lem_1702 : Transcendental ℚ x := fun h => hq (mem_algebraicClosure_iff.2 h)
  have hmem : ∀ m : ℤ, x + (m : ℂ) ∈ {z : ℂ | IsPolynomialRingsExistsPred266 N z z} := by
    intro m
    obtain ⟨σ, hσ⟩ := val_fld_5610 ℚ x matrix_linear_mem_lem_1702 m
    have := hst N σ.toRingHom x hx
    simpa [hσ] using this
  have hinj : Function.Injective (fun m : ℤ => x + (m : ℂ)) := by
    intro a b h
    simpa using h
  exact Set.infinite_of_injective_forall_mem hinj hmem (hfin N hN)

theorem artin_galois_eq_lem_5178 (hfin : IsAbsLePred138) (h_step_hyp_52242 : IsFinrankExistsPred28) : MatrixLinearNs540 := by
  intro A B hA hU m
  obtain ⟨κ, hκ, h_prod_mem_hyp_4⟩ := h_step_hyp_52242 B
  obtain ⟨c, hc, hF⟩ := h_prod_mem_hyp_4 A hA hU
  refine (Set.Finite.biUnion (Set.finite_Icc 2 ⌊c * (m : ℝ) ^ κ⌋₊)
    fun N hN => hfin N hN.1).subset ?_
  rintro x ⟨abs_eq_lem_1044, hq, IsPolyCoeffNatDegLePred6⟩
  have hint : IsIntegral ℚ x := (mem_algebraicClosure_iff.1 hq).isIntegral
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {x}) :=
    IntermediateField.adjoin.finiteDimensional hint
  obtain ⟨N, hN2, h_abs_le_hyp_192, hrel⟩ := (hF (IntermediateField.adjoin ℚ {x}) inferInstance).2 x
    (IntermediateField.mem_adjoin_simple_self ℚ x) abs_eq_lem_1044
  rw [IntermediateField.adjoin.finrank hint] at h_abs_le_hyp_192
  have hle : (N : ℝ) ≤ c * (m : ℝ) ^ κ := h_abs_le_hyp_192.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast IsPolyCoeffNatDegLePred6)
      (by linarith)) (by linarith))
  exact Set.mem_biUnion ⟨hN2, Nat.le_floor hle⟩ hrel

end

end PolynomialRingsNs360.C.ArtinGaloisNs240

namespace PolynomialRingsNs360.C

theorem artin_galois_eq_lem_5402 : IsAbsLePred138 := ArtinGaloisNs240.artin_galois_eq_lem_9736 PolynomialRingsNs360.J.matrix_linear_eq_lem_9994 PolynomialRingsNs360.J.matrix_linear_eq_lem_2022

theorem artin_galois_eq_lem_6146 (h : IsArtinGaloisEqPred1110) : IsDerivEqPred18 := ArtinGaloisNs240.artin_galois_eq_lem_8592 artin_galois_eq_lem_5402 polynomial_rings_eq_lem_3572 h

theorem artin_galois_eq_lem_9422 (h : PolynomialRingsNs360.G.MvpolyPolyCardStruct66) : IsDerivEqPred18 := artin_galois_eq_lem_6146 (artin_galois_eq_lem_5238 h)

theorem artin_galois_eq_lem_594 : IsArtinGaloisEqPred1172 := fun val_fld_6672 h_step_hyp_44514 val_fld_2938 val_fld_5610 =>
  ⟨ArtinGaloisNs240.artin_galois_eq_lem_9736 val_fld_6672 h_step_hyp_44514,
    ArtinGaloisNs240.artin_galois_eq_lem_8592 (ArtinGaloisNs240.artin_galois_eq_lem_9736 val_fld_6672 h_step_hyp_44514) val_fld_5610 (artin_galois_eq_lem_5238 val_fld_2938)⟩

theorem artin_galois_eq_lem_3280 (h : IsFinrankExistsPred28) : MatrixLinearNs540 := ArtinGaloisNs240.artin_galois_eq_lem_5178 artin_galois_eq_lem_5402 h

theorem artin_galois_eq_lem_6208 : IsArtinGaloisEqPred2034 := fun hfin h_step_hyp_52242 => ArtinGaloisNs240.artin_galois_eq_lem_5178 hfin h_step_hyp_52242

end PolynomialRingsNs360.C
