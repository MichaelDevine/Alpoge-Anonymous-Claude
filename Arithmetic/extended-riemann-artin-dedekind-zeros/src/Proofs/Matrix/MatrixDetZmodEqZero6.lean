module

public import Proofs.Measure.MeasureMatrixZmod11
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Measure.MeasureMatrixDet30

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs214

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829
open scoped Matrix

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W}

theorem matrix_zmod_eq_zero_lem_5 (S : aux_sym_10109 D) {n r : ℕ} {a : aux_decl_584 r} (ha : auxDef_3059 n a) (hf : AuxNs3837 p a) {s s' : ℤ}
    (hu : IsUnit (((s - s' : ℤ)) : ZMod (p ^ n))) {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z) :
    ∃ T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n)), (∀ i j, i < j → T i j = 0) ∧
      (∀ i, IsUnit (T i i)) ∧
      zmodDef_34 S n a Z s = aux_sym_9833.Cone.aux_decl_413 S n (a ∘ Fin.rev) fun ω => T.mulVec (aux_sym_8814 (s' : ZMod (p ^ n)) (Z ω)) := by
  have hu' : IsUnit ((s' : ZMod (p ^ n)) - (s : ZMod (p ^ n))) := by
    have e : (s' : ZMod (p ^ n)) - (s : ZMod (p ^ n)) = -(((s - s' : ℤ)) : ZMod (p ^ n)) := by
      push_cast; ring
    rw [e]
    exact hu.neg
  obtain ⟨C, T₁, T₂, hC, h1, h2, hT₁, h_step_16399, hT₂, h_step_34723⟩ :=
    AuxNs829.matrix_det_eq_lem_5 r (s' : ZMod (p ^ n)) (s : ZMod (p ^ n)) hu'
  have hx : AuxNs2909 fun ω => C *ᵥ Z ω := AuxNs1417.of_matrix_det_lem_47 aux_sym_5944 hC
  have aux_sym_6395 : IsUnit T₂.det := AuxNs1417.det_of_matrix_lem_21 hT₂ h_step_34723
  haveI : Invertible T₂ := Matrix.invertibleOfIsUnitDet T₂ aux_sym_6395
  have h_step_7495 : (T₂⁻¹).BlockTriangular id := Matrix.blockTriangular_inv_of_blockTriangular hT₂
  have hinv : T₂⁻¹ * T₂ = 1 := Matrix.nonsing_inv_mul T₂ aux_sym_6395
  have hdiag : ∀ j, IsUnit (T₂⁻¹ j j) := by
    intro j
    have e : (T₂⁻¹ * T₂) j j = 1 := by rw [hinv, Matrix.one_apply_eq]
    rw [Matrix.mul_apply, Finset.sum_eq_single j] at e
    · exact isUnit_iff_exists_inv.2 ⟨_, e⟩
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · rw [h_step_7495 h, zero_mul]
      · rw [hT₂ h, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ j) h
  refine ⟨(T₂⁻¹).submatrix Fin.rev Fin.rev, fun i j hij => h_step_7495 (Fin.rev_lt_rev.2 hij), fun i => hdiag _, ?_⟩
  have e1 : zmodDef_34 S n a Z s = aux_sym_9833.Cone.aux_decl_413 S n a fun ω => C *ᵥ Z ω := by
    have e : (fun ω => aux_sym_8814 (s : ZMod (p ^ n)) (Z ω)) = fun ω => T₁ *ᵥ (C *ᵥ Z ω) := by
      funext ω
      rw [aux_sym_8814, h1, Matrix.mulVec_mulVec]
    unfold zmodDef_34
    rw [e]
    exact eq_of_matrix_zmod_lem_79 S ha hf hT₁ h_step_16399 hx
  rw [e1, AuxNs1417.eq_of_zmod_lem_145 S ha hx]
  congr 1
  funext ω i
  have hy : ∀ k, aux_sym_8814 (s' : ZMod (p ^ n)) (Z ω) (Fin.rev k) = (T₂ *ᵥ (C *ᵥ Z ω)) k := by
    intro k
    have e : aux_sym_8814 (s' : ZMod (p ^ n)) (Z ω) (Fin.rev k) =
        ((matrixDef_314 r (s' : ZMod (p ^ n))).submatrix Fin.rev id *ᵥ Z ω) k := rfl
    rw [e, h2, Matrix.mulVec_mulVec]
  calc ((C *ᵥ Z ω) ∘ Fin.rev) i = ((T₂⁻¹ * T₂) *ᵥ (C *ᵥ Z ω)) (Fin.rev i) := by
        rw [hinv, Matrix.one_mulVec]
        rfl
    _ = ∑ k, T₂⁻¹ (Fin.rev i) k * (T₂ *ᵥ (C *ᵥ Z ω)) k := by
        rw [← Matrix.mulVec_mulVec]
        rfl
    _ = ∑ k, T₂⁻¹ (Fin.rev i) k * aux_sym_8814 (s' : ZMod (p ^ n)) (Z ω) (Fin.rev k) := by
        simp only [hy]
    _ = ∑ j, T₂⁻¹ (Fin.rev i) (Fin.rev j) * aux_sym_8814 (s' : ZMod (p ^ n)) (Z ω) j := by
        rw [← Equiv.sum_comp Fin.revPerm]
        simp only [Fin.revPerm_apply, Fin.rev_rev]
    _ = ((T₂⁻¹).submatrix Fin.rev Fin.rev *ᵥ aux_sym_8814 (s' : ZMod (p ^ n)) (Z ω)) i := rfl

end aux_sym_10207.AuxNs214
