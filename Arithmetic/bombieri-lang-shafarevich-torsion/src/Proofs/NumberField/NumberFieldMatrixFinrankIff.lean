import Proofs.NumberField.NumberFieldMatrixDet18
import Proofs.Matrix.MatrixComplexComputable
import Proofs.NumberField.NumberFieldPlacePadicLe
import Proofs.NumberField.NumberFieldFinrankRingHom5

namespace AuxNs4304

open Matrix NumberField Module AuxNs5712 AuxNs1944 aux_sym_4240 aux_sym_4240.aux_sym_7528 aux_sym_9917

theorem complex_iff_of_matrix_lem_3 {h : ℕ} (Ω : Matrix (Fin h) (Fin h) ℂ) (v) :
    v ∈ auxDef_170 (matrixComplexDef_25 Ω) ↔ ∃ m : _ → ℤ, v = matrixComplexDef_178 Ω *ᵥ fun i => (m i : ℂ) := by
  let s : Fin (h * 4) ≃ Fin h × Fin 4 := finProdFinEquiv.symm
  let c := (s.sumCongr s).trans (Equiv.sumProdDistrib _ _ _).symm
  have e : fromCols (matrixComplexDef_25 Ω) 1 = (matrixComplexDef_178 Ω).submatrix id c := by
    ext a b
    obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective a
    rcases b with b | b <;> obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective b <;>
      simp [c, s, matrixComplexDef_25, auxDef_5869, matrixComplexDef_178, blockDiagonal_apply, blockDiagonal'_apply, one_apply, ← ite_and,
        and_comm, -finProdFinEquiv_symm_apply]
  refine (c.arrowCongr (Equiv.refl ℤ)).exists_congr fun m => ?_
  change (fromCols (matrixComplexDef_25 Ω) 1 *ᵥ fun i => (m i : ℂ)) = v ↔ _
  rw [e, submatrix_mulVec_equiv, eq_comm]
  rfl

theorem number_field_matrix_iff_lem_2 {n b M : ℕ} (hM : M ≠ 0) (h_step_21241 : 8 ∣ M) (hn : n ≤ b) (hb : M ≤ b) :
    numberFieldFinrankDef_82 n fun {g} Λ => ∀ (W : Matrix (Fin g) (Fin g) ℂ) (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
      AuxNs2092.K.aux_sym_4990 W → (∀ z, z ∈ auxDef_170 W ↔ T z ∈ Λ) → ∃ (L : AuxStruct297) (_ : NumberField L) (z : AuxNs4635 g M L), z.Ω = W ∧
        finrank ℚ L ≤ auxDef_743 b ∧
          Real.log |(discr L : ℝ)| ≤ (auxDef_5311 (auxDef_743 b) * (n * n.factorial + n + 1) : ℕ) := by
  rintro K _ A σ U t u hK hA good x W T hW aux_sym_5846
  obtain ⟨S, out, size⟩ := aux_lem_15662 K n
  obtain ⟨e, ε, _, _, X, ρ, k, rfl, -, q⟩ := aux_lem_8347 (A := aux_sym_3836 A) (g := SchemeGaloisNs.dim A) (u := u)
    (N := LinearMap.toMatrix' T.toLinearMap) rfl ⟨x.1, x.2, x.3, x.4⟩ hW
    (by rw [LinearMap.det_toMatrix']; exact T.isUnit_det'.ne_zero) one_ne_zero
    (fun z o => ((aux_sym_5846 z).2 (by rwa [LinearMap.toMatrix'_mulVec] at o)).imp fun _ => Eq.symm)
    fun a => by rw [one_smul, LinearMap.toMatrix'_mulVec]; exact (aux_sym_5846 _).1 ⟨a, rfl⟩
  obtain ⟨L, _, y, e, deg, aux_sym_8326⟩ := number_field_finrank_le_of_matrix_lem_2 (hK.1.trans hn) (hA.trans hn) hM hb h_step_21241
    (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (k.aux_decl_215 one_ne_zero q) (by omega) one_ne_zero
    (by omega) fun _ => k.aux_sym_4565 one_ne_zero q
  exact ⟨L, inferInstance, y, e, deg, aux_sym_8326.trans (aux_le_lem_3028 hK size).2⟩

theorem aux_lem_30405 (h : matrixComplexComputableDef_3) : numberFieldMatrixFinrankDef_17 := by
  obtain ⟨H, hH, h⟩ := h
  have := computable_lem_25
  refine ⟨fun s => auxDef_6245 (H s + s) * (H s * (H s).factorial + H s + 1), by fun_prop,
    fun n M hM h_step_21241 K _ A σ U t u hK hA good x => ?_⟩
  obtain ⟨Ω, factor, k⟩ := h (n + M) K A σ U t u ⟨hK.1.trans le_self_add, hK.2.trans le_self_add⟩
    (hA.trans le_self_add) (fun w E c => good w E (by omega)) x
  obtain ⟨Λ, p, T, hT⟩ := k _ (number_field_matrix_iff_lem_2 (b := H (n + M) + (n + M)) hM h_step_21241 le_self_add (by omega))
  refine ⟨Ω, factor, fun W ⟨hW, N, hN, aux_sym_5846⟩ => ?_⟩
  obtain ⟨L, _, z, e, deg, aux_sym_8326⟩ := p W ((N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).trans T.symm)
    hW fun z => by
      rw [aux_sym_5846, ← complex_iff_of_matrix_lem_3, ← hT, LinearEquiv.trans_apply, T.apply_symm_apply]
      rfl
  exact ⟨L, inferInstance, z, e, (deg.trans (Nat.le_add_right _ _)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)),
    aux_sym_8326.trans (Nat.cast_le.2 (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))⟩

end AuxNs4304
