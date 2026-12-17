import Proofs.Matrix.MatrixDetTraceEq43

set_option autoImplicit false
noncomputable section
namespace aux_sym_2281.AuxNs2912
open Matrix Complex AuxNs383 AuxNs383.AuxNs4960 aux_sym_2281.B
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_5458 Lie aux_sym_6975 aux_sym_47 den auxDef_6068 aux_sym_108 aux_sym_5808 aux_sym_822 toR aux_sym_345 aux_sym_7570 aux_sym_5355 aux_sym_4713 aux_sym_19 aux_sym_2941 AuxNs382 AuxNs459 aux_sym_6390 aux_sym_1764 aux_sym_9137 aux_sym_5787 aux_sym_179)
open aux_sym_6671 (MatrixSumStruct ad aux_sym_9261 aux_sym_8060 aux_sym_94 aux_sym_3558 aux_sym_2504 AuxNs564 auxDef_4889 AuxNs326)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : MatrixSumStruct n} {J₀ : Fin n → ℝ}

theorem complex_eq_lem_93 (x : Fin n → ℝ) : (ad L ℝ x).map ofReal = ad L ℂ fun i => x i := by
  ext p q; simp [ad, Matrix.sum_apply]

theorem complex_lem_254 {γ : GL (Fin n) ℤ} (h : auxDef_4889 L J₀ γ) {x : Fin n → ℝ} {F : aux_sym_2504 L J₀} (f : AuxNs564 L J₀ x F) :
    AuxNs564 L J₀ (aux_sym_6671.aux_sym_47 γ x) (aux_sym_7426 ℂ γ * of F :) := by
  refine ⟨h.2.subset ⟨x, f.1, rfl⟩, ?_, (rank_mul_eq_right_of_isUnit_det (aux_sym_7426 ℂ γ) (of F)
    (isUnit_det_of_right_inverse (aux_eq_lem_10532 γ).1)).trans f.2.2⟩
  show (ad L ℝ (aux_sym_6671.aux_sym_47 γ x)).map ofReal * (aux_sym_7426 ℂ γ * of F) = I • (aux_sym_7426 ℂ γ * of F)
  rw [complex_eq_lem_93, show (fun i => ((aux_sym_6671.aux_sym_47 γ x i : ℝ) : ℂ)) = aux_sym_7426 ℂ γ *ᵥ fun i => (x i : ℂ) from
    funext fun i => by simp [aux_sym_6671.aux_sym_47, mulVec, dotProduct], ← Matrix.mul_assoc, ← aux_eq_lem_13218 h, Matrix.mul_assoc, ← complex_eq_lem_93, f.2.1,
    Matrix.mul_smul]

theorem of_matrix_det_lem_8 {x : Fin n → ℝ} {F : aux_sym_2504 L J₀} (f : AuxNs564 L J₀ x F) {u : Matrix (Fin (aux_sym_3558 L J₀)) (Fin (aux_sym_3558 L J₀)) ℂ}
    (h : u.det ≠ 0) : AuxNs564 L J₀ x (of F * u :) := by
  refine ⟨f.1, ?_, (rank_mul_eq_left_of_isUnit_det u (of F) h.isUnit).trans f.2.2⟩
  show (ad L ℝ x).map ofReal * (of F * u) = I • (of F * u)
  rw [← Matrix.mul_assoc, f.2.1, Matrix.smul_mul]

theorem aux_lem_114 {k : ℕ} {F : Matrix (Fin n) (Fin k) ℂ} (h : F.rank = k) {u v : Matrix (Fin k) (Fin k) ℂ}
    (e : F * u = F * v) : u = v := by
  have a := F.mulVecLin.finrank_range_add_finrank_ker
  rw [show Module.finrank ℂ F.mulVecLin.range = k from h, Module.finrank_fin_fun] at a
  have b := LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 (show Module.finrank ℂ F.mulVecLin.ker = 0 by omega))
  exact aux_lem_10768 fun x y => congrArg _ (b (show F *ᵥ u *ᵥ y = F *ᵥ v *ᵥ y by rw [mulVec_mulVec, mulVec_mulVec, e]))

theorem aux_decl_156 {k : ℕ} (F : Matrix (Fin n) (Fin k) ℂ) (u : Matrix (Fin k) (Fin k) ℂ) :
    ‖((F * u)ᴴ * aux_sym_9261 L ℂ * (F * u)).det‖ = ‖u.det‖ ^ 2 * ‖(Fᴴ * aux_sym_9261 L ℂ * F).det‖ := by
  rw [show (F * u)ᴴ * aux_sym_9261 L ℂ * (F * u) = uᴴ * (Fᴴ * aux_sym_9261 L ℂ * F) * u by
    simp only [conjTranspose_mul, Matrix.mul_assoc], det_mul, det_mul, det_conjTranspose, norm_mul, norm_mul, norm_star]
  ring

theorem aux_eq_lem_14987 {γ : GL (Fin n) ℤ} (h : auxDef_4889 L J₀ γ) {k : ℕ} (F : Matrix (Fin n) (Fin k) ℂ) :
    (aux_sym_7426 ℂ γ * F)ᴴ * aux_sym_9261 L ℂ * (aux_sym_7426 ℂ γ * F) = Fᴴ * aux_sym_9261 L ℂ * F := by
  conv_rhs => rw [← aux_eq_lem_15457 h]
  rw [conjTranspose_mul, show (aux_sym_7426 ℂ γ)ᴴ = (aux_sym_7426 ℂ γ)ᵀ from Matrix.ext fun i j => by simp]
  simp only [Matrix.mul_assoc]

end aux_sym_2281.AuxNs2912
