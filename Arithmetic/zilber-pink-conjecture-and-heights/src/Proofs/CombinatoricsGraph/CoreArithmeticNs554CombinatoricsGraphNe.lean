import Mathlib
import Proofs.AbelianHeights.ADefsMatrixLinearNs104

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace AbelianHeightsNs446.MatrixLinearNs1640.CoreArithmeticNs554

open AbelianHeightsNs446.MatrixLinearNs1640

variable {l : ℂ} (Λ : AbelianHeightsNs22 l)

theorem combinatorics_graph_ne_lem_74 (i j : Fin 4) : (Fin.castAdd 4 i : Fin 8) ≠ Fin.natAdd 4 j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

theorem combinatorics_graph_ne_lem_44 {i j : Fin 4} (h : i ≠ j) : (Fin.castAdd 4 i : Fin 8) ≠ Fin.castAdd 4 j := by
  intro h'
  apply h
  have := congrArg Fin.val h'
  simp at this
  exact Fin.ext this

theorem combinatorics_graph_ne_lem_82 {i j : Fin 4} (h : i ≠ j) : (Fin.natAdd 4 i : Fin 8) ≠ Fin.natAdd 4 j := by
  intro h'
  apply h
  have := congrArg Fin.val h'
  simp at this
  exact Fin.ext this

theorem mvpoly_poly_eq_zero_lem_148 (i : Fin 4) (k : Fin 8) (h1 : k ≠ Fin.castAdd 4 i) (h2 : k ≠ Fin.natAdd 4 i) :
    Λ.mvpolyPolyDerivDef_18 i (MvPolynomial.X k) = 0 := by
  simp only [AbelianHeightsNs22.mvpolyPolyDerivDef_18, Derivation.add_apply, Derivation.smul_apply, MvPolynomial.pderiv_X,
    Pi.single_apply, if_neg h1, if_neg h2, smul_zero, add_zero]

theorem mvpoly_poly_deriv_eq_lem_94 (j : Fin 4) (k : Fin 8) :
    Λ.mvpolyPolyDerivDef_18 j (MvPolynomial.X k) = 2 * artinGaloisDef_864 j * (Pi.single (Fin.castAdd 4 j) (1 : MatrixLinearNs2040) : Fin 8 → MatrixLinearNs2040) k +
      Polynomial.aeval (convexMeasureDef_152 j) (Polynomial.derivative (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 j)) *
        (Pi.single (Fin.natAdd 4 j) (1 : MatrixLinearNs2040) : Fin 8 → MatrixLinearNs2040) k := by
  simp only [AbelianHeightsNs22.mvpolyPolyDerivDef_18, Derivation.add_apply, Derivation.smul_apply, MvPolynomial.pderiv_X,
    smul_eq_mul]

theorem combinatorics_graph_eq_zero_lem_206 {i j : Fin 4} (h : i ≠ j) : Λ.mvpolyPolyDerivDef_18 i (convexMeasureDef_152 j) = 0 :=
  mvpoly_poly_eq_zero_lem_148 Λ i _ (combinatorics_graph_ne_lem_44 (Ne.symm h)) (combinatorics_graph_ne_lem_74 j i)

theorem mvpoly_poly_eq_zero_lem_138 {i j : Fin 4} (h : i ≠ j) : Λ.mvpolyPolyDerivDef_18 i (artinGaloisDef_864 j) = 0 :=
  mvpoly_poly_eq_zero_lem_148 Λ i _ (fun e => combinatorics_graph_ne_lem_74 i j e.symm) (combinatorics_graph_ne_lem_82 (Ne.symm h))

theorem mvpoly_poly_eq_zero_lem_54 {i j : Fin 4} (h : i ≠ j) (k : Fin 8) :
    Λ.mvpolyPolyDerivDef_18 i (Λ.mvpolyPolyDerivDef_18 j (MvPolynomial.X k)) = 0 := by
  have hx := combinatorics_graph_eq_zero_lem_206 Λ h
  have hy := mvpoly_poly_eq_zero_lem_138 Λ h
  have ha : ∀ p : Polynomial ℂ, Λ.mvpolyPolyDerivDef_18 i (Polynomial.aeval (convexMeasureDef_152 j) p) = 0 := by
    intro p
    rw [Derivation.map_aeval, hx, smul_zero]
  have h2 : Λ.mvpolyPolyDerivDef_18 i (2 * artinGaloisDef_864 j) = 0 := by
    rw [two_mul, map_add, hy, add_zero]
  rw [mvpoly_poly_deriv_eq_lem_94]
  simp only [Pi.single_apply]
  split_ifs <;> simp only [mul_one, mul_zero, map_add, map_zero, h2, ha, add_zero]

theorem mvpoly_poly_deriv_eq_zero_lem_4 (i j : Fin 4) : ⁅Λ.mvpolyPolyDerivDef_18 i, Λ.mvpolyPolyDerivDef_18 j⁆ = 0 := by
  by_cases h : i = j
  · subst h
    exact lie_self _
  · apply MvPolynomial.derivation_ext
    intro k
    rw [Derivation.commutator_apply, mvpoly_poly_eq_zero_lem_54 Λ h k, mvpoly_poly_eq_zero_lem_54 Λ (Ne.symm h) k, sub_zero]
    rfl

theorem mvpoly_poly_abs_eq_lem_8 (v w : Fin 4 → ℂ) : ⁅Λ.val_iff_lem_160 v, Λ.val_iff_lem_160 w⁆ = 0 := by
  simp only [AbelianHeightsNs22.val_iff_lem_160, sum_lie, lie_sum, smul_lie, lie_smul, mvpoly_poly_deriv_eq_zero_lem_4, smul_zero,
    Finset.sum_const_zero]

theorem combinatorics_graph_prop_lem_1110 (v w : Fin 4 → ℂ) :
    Commute (Λ.val_iff_lem_160 v : Module.End ℂ MatrixLinearNs2040) (Λ.val_iff_lem_160 w : Module.End ℂ MatrixLinearNs2040) := by
  have h := congrArg (fun D : Derivation ℂ MatrixLinearNs2040 MatrixLinearNs2040 => (D : Module.End ℂ MatrixLinearNs2040)) (mvpoly_poly_abs_eq_lem_8 Λ v w)
  simp only [Derivation.commutator_coe_linear_map, Ring.lie_def] at h
  have h' : (Λ.val_iff_lem_160 v : Module.End ℂ MatrixLinearNs2040) * (Λ.val_iff_lem_160 w : Module.End ℂ MatrixLinearNs2040) -
      (Λ.val_iff_lem_160 w : Module.End ℂ MatrixLinearNs2040) * (Λ.val_iff_lem_160 v : Module.End ℂ MatrixLinearNs2040) = 0 := by
    rw [h]
    rfl
  exact sub_eq_zero.mp h'

theorem combinatorics_graph_eq_lem_1962 (v w : Fin 4 → ℂ) (c : ℂ) : Λ.val_iff_lem_160 (v + c • w) = Λ.val_iff_lem_160 v + c • Λ.val_iff_lem_160 w := by
  simp only [AbelianHeightsNs22.val_iff_lem_160, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
    Finset.sum_add_distrib, Finset.smul_sum]

theorem combinatorics_graph_eq_lem_1866 (a : ℂ) (k : ℕ) (P : MatrixLinearNs2040) :
    (⇑(Λ.val_iff_lem_160 (Λ.abelianHeightsDef_260 + a • Λ.complexAnalyticDef_38)))^[k] P =
      ((a • (Λ.val_iff_lem_160 Λ.complexAnalyticDef_38 : Module.End ℂ MatrixLinearNs2040) + (Λ.val_iff_lem_160 Λ.abelianHeightsDef_260 : Module.End ℂ MatrixLinearNs2040)) ^ k) P := by
  have e : (Λ.val_iff_lem_160 (Λ.abelianHeightsDef_260 + a • Λ.complexAnalyticDef_38) : Module.End ℂ MatrixLinearNs2040) =
      a • (Λ.val_iff_lem_160 Λ.complexAnalyticDef_38 : Module.End ℂ MatrixLinearNs2040) + (Λ.val_iff_lem_160 Λ.abelianHeightsDef_260 : Module.End ℂ MatrixLinearNs2040) := by
    rw [combinatorics_graph_eq_lem_1962, add_comm]
    ext x
    simp
  rw [← e, Module.End.coe_pow, Derivation.coeFn_coe]

theorem combinatorics_graph_eq_lem_3410 (D : Derivation ℂ MatrixLinearNs2040 MatrixLinearNs2040) (k : ℕ) (P : MatrixLinearNs2040) :
    (⇑D)^[k] P = ((D : Module.End ℂ MatrixLinearNs2040) ^ k) P := by
  rw [Module.End.coe_pow, Derivation.coeFn_coe]

end AbelianHeightsNs446.MatrixLinearNs1640.CoreArithmeticNs554

namespace AbelianHeightsNs446.MatrixLinearNs1640

open AbelianHeightsNs446.MatrixLinearNs1640.CoreArithmeticNs554

theorem combinatorics_graph_eq_lem_4020 : AbelianHeightsNs446.MatrixLinearNs1640.A.IsMvpolyPolyEqZeroPred40 := by
  intro l Λ T P hP κ hκ
  set A : Module.End ℂ MatrixLinearNs2040 := (Λ.val_iff_lem_160 Λ.abelianHeightsDef_260 : Module.End ℂ MatrixLinearNs2040) with hA
  set B : Module.End ℂ MatrixLinearNs2040 := (Λ.val_iff_lem_160 Λ.complexAnalyticDef_38 : Module.End ℂ MatrixLinearNs2040) with hB
  have hAB : Commute A B := combinatorics_graph_prop_lem_1110 Λ Λ.abelianHeightsDef_260 Λ.complexAnalyticDef_38
  set k := κ 0 + κ 1 with hk
  let c : ℕ → ℂ := fun m => MvPolynomial.aeval Λ.tensorLiouvilleDef_20 ((B ^ m * A ^ (k - m)) P)
  let Q : Polynomial ℂ := ∑ m ∈ Finset.range (k + 1),
    Polynomial.C ((k.choose m : ℂ) * c m) * Polynomial.X ^ m
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ a : ℕ, a ≤ T → Q.eval (a : ℂ) = 0 := by
    intro a ha
    have h0 := hP a ha k hκ
    rw [combinatorics_graph_eq_lem_1866, (hAB.symm.smul_left (a : ℂ)).add_pow] at h0
    rw [← h0]
    simp only [Q, c, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, LinearMap.sum_apply, map_sum,
      smul_pow, Module.End.mul_apply, LinearMap.smul_apply, Module.End.natCast_apply,
      map_nsmul, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [nsmul_eq_mul]
    ring
  have hQ : Q = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q
      ((Finset.range (T + 1)).image (fun n : ℕ => (n : ℂ)))
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      exact matrix_linear_eq_of_mvpoly_poly_lem_12 a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
    · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      have : Q.natDegree ≤ k := by
        apply Polynomial.natDegree_sum_le_of_forall_le
        intro m hm
        exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
      omega
  have h_step_hyp_40776 := congrArg (fun q : Polynomial ℂ => q.coeff (κ 1)) hQ
  simp only [Q, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at h_step_hyp_40776
  rw [Finset.sum_eq_single (κ 1)] at h_step_hyp_40776
  · rw [if_pos rfl] at h_step_hyp_40776
    have hch : (k.choose (κ 1) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have hc := (mul_eq_zero.mp h_step_hyp_40776).resolve_left hch
    simp only [c] at hc
    have artin_galois_eq_lem_8704 : k - κ 1 = κ 0 := by omega
    rw [artin_galois_eq_lem_8704, ((hAB.pow_pow (κ 0) (κ 1)).eq).symm] at hc
    rw [AbelianHeightsNs22.abelianHeightsDef_568, Function.comp_apply, combinatorics_graph_eq_lem_3410, combinatorics_graph_eq_lem_3410]
    simpa [Module.End.mul_apply] using hc
  · intro m _ hm
    rw [if_neg (Ne.symm hm)]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

end AbelianHeightsNs446.MatrixLinearNs1640
