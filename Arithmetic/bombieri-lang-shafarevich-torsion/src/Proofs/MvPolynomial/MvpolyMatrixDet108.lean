import Proofs.MvPolynomial.MvpolyMatrixLinIndepEq

noncomputable section

open Metric
open scoped ComplexOrder

namespace aux_sym_5167.AuxNs5459.AuxNs376.MvpolyMatrixNs30

open aux_sym_5167.AuxNs5459.AuxNs376.MvpolyMatrixNs41 aux_sym_5167.AuxNs5459.AuxNs376.MvpolyMatrixNs58

variable {N n : ℕ}

theorem sum_of_complex_lem_20 (C : Pair N n) (U : ℂ → Fin n → Fin n → ℂ) (c : ℂ → Fin n → AuxStruct22 C.R) (y : AuxStruct22 N)
    (z : ℂ) : C.aux_sym_77 y (auxDef_4436 U c z) =
      Fin.cons (C.aux_sym_77 y (c z) 0) fun j => ∑ a, U z j a • C.aux_sym_77 y (c z) a.succ := by
  unfold Pair.aux_sym_77
  congr 1
  funext j
  simp only [auxDef_4436, sum_eq_of_mvpoly_complex_lem_3, Fin.cons_succ]

theorem of_matrix_det_lem_3 {C : Pair N n} {T : ℝ} {X : ℂ → AuxStruct22 N} {c : ℂ → Fin n → AuxStruct22 C.R}
    {L : ℂ → Fin (n + 1) → AuxStruct22 C.P} (hX : C.complexDistDef_11 T X c L) {U : ℂ → Fin n → Fin n → ℂ} {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) (aux_sym_6395 : (Matrix.of (U z)).det ≠ 0) : C.AuxNs146 (X z) (auxDef_4436 U c z) := by
  refine ⟨(hX.1 z hz).1, ?_⟩
  have hd := (hX.1 z hz).2
  rw [sum_of_complex_lem_20, Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrArg (fun v => L z 0 ⬝ᵥ v) hg
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, dotProduct_add, dotProduct_smul, dotProduct_sum,
    hd, smul_eq_mul, dotProduct_zero] at h0
  have aux_sym_8036 : ∀ a : Fin n, ((0 : Fin (n + 1)) = a.succ) = False := fun a => eq_false (Fin.succ_ne_zero a).symm
  simp only [aux_sym_8036, ite_false, ite_true, mul_zero, mul_one, Finset.sum_const_zero, add_zero] at h0
  have hs : Matrix.vecMul (fun j => g j.succ) (Matrix.of (U z)) = 0 := by
    funext a
    have h1 := congrArg (fun v => L z a.succ ⬝ᵥ v) hg
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, dotProduct_add, dotProduct_smul, dotProduct_sum,
      hd, smul_eq_mul, dotProduct_zero, Fin.succ_inj] at h1
    simpa [Matrix.vecMul, dotProduct, Fin.succ_ne_zero, (Fin.succ_ne_zero a).symm] using h1
  have hz' := Matrix.eq_zero_of_vecMul_eq_zero aux_sym_6395 hs
  intro b
  exact Fin.cases h0 (fun j => congrFun hz' j) b

theorem matrix_of_complex_lem_2 {C : Pair N n} (U : ℂ → Fin n → Fin n → ℂ) (c : ℂ → Fin n → AuxStruct22 C.R) (z : ℂ)
    (y : AuxStruct22 N) (ξ : AuxStruct22 C.P) : (fun j => ξ ⬝ᵥ aux_decl_119 C.value y (auxDef_4436 U c z j)) =
      (Matrix.of (U z)).mulVec fun a => ξ ⬝ᵥ aux_decl_119 C.value y (c z a) := by
  funext j
  show _ = ∑ a, U z j a * (ξ ⬝ᵥ aux_decl_119 C.value y (c z a))
  simp only [auxDef_4436, sum_eq_of_mvpoly_complex_lem_3, dotProduct_sum, dotProduct_smul, smul_eq_mul]

theorem complex_dist_le_of_mvpoly_lem_2 (hPL : auxDef_3803) {C : aux_sym_1527 N n} {δ : ℝ} {φ : AuxStruct22 N → ℝ}
    {h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ} (hc : C.mvpolyMatrixComplexDef_14 δ φ h) {T : ℝ}
    {X : ℂ → AuxStruct22 N} {c : ℂ → Fin n → AuxStruct22 C.R} {L : ℂ → Fin (n + 1) → AuxStruct22 C.P} (hX : C.complexDistDef_11 T X c L)
    (hX1 : ∀ z ∈ sphere (0 : ℂ) 1, aux_sym_1914 (X z) = 1) {U : ℂ → Fin n → Fin n → ℂ}
    (aux_sym_6395 : ∀ z ∈ closedBall (0 : ℂ) 1, (Matrix.of (U z)).det ≠ 0)
    (h_step_54005 : ∀ z ∈ sphere (0 : ℂ) 1,
      (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (mvpolyComplexDef_12 C.value h L X z)) :
    (∀ z ∈ closedBall (0 : ℂ) 1, C.AuxNs146 (X z) (auxDef_4436 U c z)) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, ∑ j, C.aux_sym_198 δ φ (X z) (aux_decl_119 C.field (X z) (auxDef_4436 U c z j)) ≤ n ∧
        Real.exp (-φ (X z)) ≤ aux_decl_156 (C.aux_sym_77 (X z) (auxDef_4436 U c z)) := by
  have hbasis : ∀ z ∈ closedBall (0 : ℂ) 1, C.AuxNs146 (X z) (auxDef_4436 U c z) := fun z hz =>
    of_matrix_det_lem_3 hX hz (aux_sym_6395 z hz)
  refine ⟨hbasis, fun z hz => ?_⟩
  have hz' := sphere_subset_closedBall hz
  have hn1 := hX1 z hz
  refine (hc (X z) (hX.1 z hz').1 hn1).2 (auxDef_4436 U c z) (hbasis z hz') fun ξ hξ => ?_
  have h_step_35614 : MeasureMvpolyNs26.mvpolyMatrixComplexDef_7 h (X z) =
      Matrix.of fun i j => MvPolynomial.eval (fun p => X z p.1 * star (X z p.2)) (h i j) := by
    simp only [MeasureMvpolyNs26.mvpolyMatrixComplexDef_7, hn1, Complex.ofReal_one, div_one]
  rw [matrix_of_complex_lem_2, matrix_eq_of_complex_lem_7, h_step_54005 z hz, ← h_step_35614, mvpoly_matrix_of_complex_lem hPL hX hz' hξ]
  exact matrix_eq_of_complex_lem_5 _ _ _

end aux_sym_5167.AuxNs5459.AuxNs376.MvpolyMatrixNs30
