import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixMatrix264
import Proofs.CoreArithmetic.CoreArithmeticNs2522Matrix428
import Proofs.WittSubspace.CoreArithmeticNs2522LogHeightExists
import Proofs.AbelianHeights.CoreArithmeticNs2522Computable24

namespace CoreArithmeticNs2522

open Matrix NumberField Module ArtinGaloisNs2628 ArtinGaloisNs790 CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 CoreArithmeticNs3620

theorem matrix_linear_eq_of_matrix_lem_554 {h : ℕ} (Ω : Matrix (Fin h) (Fin h) ℂ) (v) :
    v ∈ matrixMatrixDef_12 (matrixMatrixDef_58 Ω) ↔ ∃ m : _ → ℤ, v = matrixMatrixDef_264 Ω *ᵥ fun i => (m i : ℂ) := by
  let s : Fin (h * 4) ≃ Fin h × Fin 4 := finProdFinEquiv.symm
  let c := (s.sumCongr s).trans (Equiv.sumProdDistrib _ _ _).symm
  have e : fromCols (matrixMatrixDef_58 Ω) 1 = (matrixMatrixDef_264 Ω).submatrix id c := by
    ext a b
    obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective a
    rcases b with b | b <;> obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective b <;>
      simp [c, s, matrixMatrixDef_58, matrixDef_428, matrixMatrixDef_264, blockDiagonal_apply, blockDiagonal'_apply, one_apply, ← ite_and,
        and_comm, -finProdFinEquiv_symm_apply]
  refine (c.arrowCongr (Equiv.refl ℤ)).exists_congr fun m => ?_
  change (fromCols (matrixMatrixDef_58 Ω) 1 *ᵥ fun i => (m i : ℂ)) = v ↔ _
  rw [e, submatrix_mulVec_equiv, eq_comm]
  rfl

theorem discr_finrank_matrix_iff_lem_2 {n b M : ℕ} (hM : M ≠ 0) (h_dvd_hyp_98 : 8 ∣ M) (hn : n ≤ b) (hb : M ≤ b) :
    IsSchemesCurvesPropPred70 n fun {g} Λ => ∀ (W : Matrix (Fin g) (Fin g) ℂ) (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
      CoreArithmeticNs1168.K.MatrixLinearNs1282 W → (∀ z, z ∈ matrixMatrixDef_12 W ↔ T z ∈ Λ) → ∃ (L : AlgClosureLoc10) (_ : NumberField L) (z : WittSubspaceNs800 g M L), z.Ω = W ∧
        finrank ℚ L ≤ IsFinrankNeZeroPred b ∧
          Real.log |(discr L : ℝ)| ≤ (towerConst (IsFinrankNeZeroPred b) * (n * n.factorial + n + 1) : ℕ) := by
  rintro K _ A σ U t u hK hA good x W T hW polynomial_rings_ne_zero_of_matrix_abs_lem
  obtain ⟨S, out, size⟩ := coprime_exists_of_sum_lem K n
  obtain ⟨e, ε, _, _, X, ρ, k, rfl, -, q⟩ := schemes_curves_prop_of_matrix_lem_2 (A := IsNormLePred22 A) (g := SchemesCurvesGaloisNs4.dim A) (u := u)
    (N := LinearMap.toMatrix' T.toLinearMap) rfl ⟨x.1, x.2, x.3, x.4⟩ hW
    (by rw [LinearMap.det_toMatrix']; exact T.isUnit_det'.ne_zero) one_ne_zero
    (fun z o => ((polynomial_rings_ne_zero_of_matrix_abs_lem z).2 (by rwa [LinearMap.toMatrix'_mulVec] at o)).imp fun _ => Eq.symm)
    fun a => by rw [one_smul, LinearMap.toMatrix'_mulVec]; exact (polynomial_rings_ne_zero_of_matrix_abs_lem _).1 ⟨a, rfl⟩
  obtain ⟨L, _, y, e, deg, matrix_linear_eq_lem_10600⟩ := core_arithmetic_prop_of_finrank_matrix_lem (hK.1.trans hn) (hA.trans hn) hM hb h_dvd_hyp_98
    (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (k.subsetEqualIndicator one_ne_zero q) (by omega) one_ne_zero
    (by omega) fun _ => k.mvpoly_poly_le_of_submodule_lem one_ne_zero q
  exact ⟨L, inferInstance, y, e, deg, matrix_linear_eq_lem_10600.trans (discr_abs_le_of_finrank_lem_2 hK size).2⟩

theorem matrix_linear_eq_lem_12824 (h : IsMatrixComputableExistsPred6) : IsDiscrFinrankMatrixExistsPred4 := by
  obtain ⟨H, hH, h⟩ := h
  have := computable_eq_lem_78
  refine ⟨fun s => computableDef_24 (H s + s) * (H s * (H s).factorial + H s + 1), by fun_prop,
    fun n M hM h_dvd_hyp_98 K _ A σ U t u hK hA good x => ?_⟩
  obtain ⟨Ω, factor, k⟩ := h (n + M) K A σ U t u ⟨hK.1.trans le_self_add, hK.2.trans le_self_add⟩
    (hA.trans le_self_add) (fun w E c => good w E (by omega)) x
  obtain ⟨Λ, p, T, hT⟩ := k _ (discr_finrank_matrix_iff_lem_2 (b := H (n + M) + (n + M)) hM h_dvd_hyp_98 le_self_add (by omega))
  refine ⟨Ω, factor, fun W ⟨hW, N, hN, polynomial_rings_ne_zero_of_matrix_abs_lem⟩ => ?_⟩
  obtain ⟨L, _, z, e, deg, matrix_linear_eq_lem_10600⟩ := p W ((N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).trans T.symm)
    hW fun z => by
      rw [polynomial_rings_ne_zero_of_matrix_abs_lem, ← matrix_linear_eq_of_matrix_lem_554, ← hT, LinearEquiv.trans_apply, T.apply_symm_apply]
      rfl
  exact ⟨L, inferInstance, z, e, (deg.trans (Nat.le_add_right _ _)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)),
    matrix_linear_eq_lem_10600.trans (Nat.cast_le.2 (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))⟩

end CoreArithmeticNs2522
