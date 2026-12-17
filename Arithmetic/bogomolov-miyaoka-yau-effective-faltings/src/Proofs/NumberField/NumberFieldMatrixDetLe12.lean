module
public import Proofs.NumberField.NumberFieldPolyRingHom5
public import Proofs.Matrix.MatrixDetFinrankEq11
import all Proofs.NumberField.NumberFieldMatrixFinrankEq23

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096
open aux_sym_5167.V.aux_sym_7037 NumberField Matrix

variable {F : Type} [Field F] [NumberField F] {J : ℝ} {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b : ℕ}
  {m n : Type*} [Finite m] [Fintype n]
include hG

theorem le_of_matrix_lin_indep_lem_2 {A : Matrix m n F} {v : m → F} {c : n → F} (hn : Nat.card n ≤ G^[i] b)
    (hA : ∀ k l, (auxDef_6454 F J).size (A k l) ≤ G^[i] b) (aux_sym_6589 : ∀ k, (auxDef_6454 F J).size (v k) ≤ G^[i] b)
    (hli : LinearIndependent F A.col) (h : A *ᵥ c = v) (l : n) : (auxDef_6454 F J).size (c l) ≤ G^[i + 5] b := by
  classical
  obtain ⟨I, hI⟩ := det_ne_zero_lem_39 A hli
  have hM : ∀ k l, (auxDef_6454 F J).size ((A.submatrix I id) k l) ≤ G^[i] b := fun k l => hA (I k) l
  have h_step_22929 : A.submatrix I id *ᵥ c = v ∘ I := by
    funext k
    simpa [Matrix.mulVec, dotProduct] using congr_fun h (I k)
  have h_step_36781 : (A.submatrix I id).cramer (v ∘ I) = (A.submatrix I id).det • c := by
    rw [← h_step_22929, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have aux_sym_446 : c l = (A.submatrix I id).cramer (v ∘ I) l / (A.submatrix I id).det := by
    rw [h_step_36781, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hI]
  have h₁ := (auxDef_6454 F J).aux_le_lem_5562 hG hn hM (fun k => aux_sym_6589 (I k)) l
  have h₂ := (auxDef_6454 F J).aux_le_lem_104 hG hn hM
  rw [aux_sym_446]
  exact hG.up ((aux_le_lem_1397 _ _).trans (hG.aux_sym_266 h₁ h₂)) (by omega)

theorem le_of_matrix_card_lem_3 {A : Matrix m n F} {v : m → F} (hn : Nat.card n ≤ G^[i] b)
    (hA : ∀ k l, (auxDef_6454 F J).size (A k l) ≤ G^[i] b) (aux_sym_6589 : ∀ k, (auxDef_6454 F J).size (v k) ≤ G^[i] b)
    (h : ∃ c, A *ᵥ c = v) : ∃ c : n → F, (∀ l, (auxDef_6454 F J).size (c l) ≤ G^[i + 5] b) ∧ A *ᵥ c = v := by
  classical
  obtain ⟨c₀, hc₀⟩ := h
  obtain ⟨t, hli, hcols⟩ := lin_indep_finset_eq_of_matrix_lem A
  obtain ⟨y, hy⟩ := eq_of_matrix_lem_501 hcols hc₀
  have ht : Nat.card t ≤ G^[i] b := by
    refine le_trans ?_ hn
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe]
    exact Finset.card_le_univ t
  have hy' := le_of_matrix_lin_indep_lem_2 hG ht (fun k l => hA k l) aux_sym_6589 hli hy
  refine ⟨auxDef_9926 t y, fun l => ?_, by rw [eq_of_matrix_finset_lem, hy]⟩
  by_cases hl : l ∈ t
  · simpa [auxDef_9926, hl] using hy' ⟨l, hl⟩
  · simp only [auxDef_9926, hl, dite_false]
    exact (auxDef_6454 F J).aux_le_lem_111 hG (i := i + 5) (b := b)

end aux_sym_5167.aux_sym_3096
