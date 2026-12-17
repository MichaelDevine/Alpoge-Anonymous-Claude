import Proofs.MvPolynomial.MvpolyMatrixDet114
import Proofs.Measure.MeasureMatrixSubmodule2

set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.B
open Matrix Complex aux_sym_9078

variable {g : ℕ}

def aux_sym_173 (y : aux_sym_6975 g → ℝ) : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
def aux_decl_363 (y : aux_sym_6975 g → ℝ) : Fin g → ℂ := fun j => (y (.inr j) : ℂ)
def aux_decl_329 (n : Fin g → ℤ) : Fin g → ℂ := fun j => (n j : ℂ)
def aux_sym_4636 (τ : aux_sym_3628 g) (y : aux_sym_6975 g → ℝ) : Fin g → ℂ := aux_sym_173 y - τ *ᵥ aux_decl_363 y
def complexDef_484 (τ : aux_sym_3628 g) (x : aux_sym_6975 g → ℝ) (z : Fin g → ℂ) (n : Fin g → ℤ) : ℂ :=
  ex ((aux_decl_329 n - aux_decl_363 x) ⬝ᵥ τ *ᵥ (aux_decl_329 n - aux_decl_363 x) / 2 + (aux_decl_329 n - aux_decl_363 x) ⬝ᵥ (aux_sym_173 x + z) + aux_decl_363 x ⬝ᵥ aux_sym_173 x / 2)
def aux_sym_3879 (τ : aux_sym_3628 g) (x : aux_sym_6975 g → ℝ) (z : Fin g → ℂ) : ℂ := ∑' n, complexDef_484 τ x z n

theorem aux_lem_32162 (a b : ℂ) : ex (a + b) = ex a * ex b := by rw [ex, mul_add, exp_add]; rfl
theorem aux_ne_zero_lem_866 (a : ℂ) : ex a ≠ 0 := exp_ne_zero _
theorem aux_lem_5761 (n : ℤ) : ex n = 1 := by rw [ex, exp_eq_one_iff]; exact ⟨n, by ring⟩
theorem aux_eq_lem_5043 : ex 0 = 1 := by simp [ex]
theorem aux_lem_1349 (a : ℂ) : ‖ex a‖ = Real.exp (-(2 * Real.pi * a.im)) := by simp [ex, norm_exp]
theorem norm_eq_lem_121 (a : ℝ) : ‖ex a‖ = 1 := by simp [aux_lem_1349]

theorem aux_eq_lem_4993 (x y : aux_sym_6975 g → ℝ) : aux_sym_173 (x + y) = aux_sym_173 x + aux_sym_173 y := funext fun j => by simp [aux_sym_173]
theorem aux_eq_lem_9407 (x y : aux_sym_6975 g → ℝ) : aux_decl_363 (x + y) = aux_decl_363 x + aux_decl_363 y := funext fun j => by simp [aux_decl_363]
theorem complex_eq_lem_630 (t : ℝ) (y : aux_sym_6975 g → ℝ) : aux_sym_173 (t • y) = (t : ℂ) • aux_sym_173 y := funext fun j => by simp [aux_sym_173]
theorem complex_eq_lem_417 (t : ℝ) (y : aux_sym_6975 g → ℝ) : aux_decl_363 (t • y) = (t : ℂ) • aux_decl_363 y := funext fun j => by simp [aux_decl_363]
theorem aux_eq_lem_11949 (τ : aux_sym_3628 g) (x y : aux_sym_6975 g → ℝ) : aux_sym_4636 τ (x + y) = aux_sym_4636 τ x + aux_sym_4636 τ y := by
  rw [aux_sym_4636, aux_sym_4636, aux_sym_4636, aux_eq_lem_4993, aux_eq_lem_9407, mulVec_add]; abel
theorem complex_eq_lem_266 (τ : aux_sym_3628 g) (t : ℝ) (y : aux_sym_6975 g → ℝ) : aux_sym_4636 τ (t • y) = (t : ℂ) • aux_sym_4636 τ y := by
  rw [aux_sym_4636, aux_sym_4636, complex_eq_lem_630, complex_eq_lem_417, mulVec_smul, smul_sub]

theorem aux_eq_lem_14182 (x y : aux_sym_6975 g → ℝ) : ((x ⬝ᵥ J (Fin g) ℝ *ᵥ y : ℝ) : ℂ) = -(aux_sym_173 x ⬝ᵥ aux_decl_363 y) + aux_decl_363 x ⬝ᵥ aux_sym_173 y := by
  simp [J, fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, neg_mulVec, aux_sym_173, aux_decl_363]

theorem aux_eq_lem_7025 (τ : aux_sym_3628 g) (y : aux_sym_6975 g → ℝ) : auxDef_4665 τ y = aux_sym_3879 τ y 0 := by
  refine tsum_congr fun n => ?_
  show ex ((aux_decl_329 n + -aux_decl_363 y) ⬝ᵥ τ *ᵥ (aux_decl_329 n + -aux_decl_363 y) / 2 + (aux_decl_329 n + -aux_decl_363 y) ⬝ᵥ aux_sym_173 y - (-aux_decl_363 y) ⬝ᵥ aux_sym_173 y / 2) = _
  rw [complexDef_484, ← sub_eq_add_neg, add_zero, neg_dotProduct]
  congr 1; ring

theorem complex_eq_lem_632 (τ : aux_sym_3628 g) (y : aux_sym_6975 g → ℝ) : auxDef_4665 τ y = AuxNs6879.auxDef_12410 τ fun i => (y i : ℂ) := by
  rw [aux_eq_lem_7025]
  refine tsum_congr fun n => ?_
  rw [complexDef_484, add_zero]; rfl

theorem aux_eq_lem_67 {τ : aux_sym_3628 g} (hτ : τ.IsSymm) (x y : aux_sym_6975 g → ℝ) :
    aux_sym_117 τ x y = ex (-(aux_decl_363 y ⬝ᵥ aux_sym_4636 τ y) / 2) * aux_sym_3879 τ x (aux_sym_4636 τ y) := by
  rw [aux_sym_117, aux_eq_lem_7025, aux_sym_3879, aux_sym_3879, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [complexDef_484, complexDef_484, ← aux_lem_32162, ← aux_lem_32162, aux_eq_lem_14182, aux_eq_lem_4993, aux_eq_lem_9407, aux_sym_4636, ← sub_sub]
  generalize aux_decl_329 n - aux_decl_363 x = u
  congr 1
  simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, mulVec_sub, add_zero]
  linear_combination (1 / 2 : ℂ) * AuxNs6879.eq_of_complex_lem_875 hτ u (aux_decl_363 y) + (1 / 2 : ℂ) * dotProduct_comm (aux_sym_173 x) (aux_decl_363 y)

theorem norm_eq_lem_138 (τ : aux_sym_3628 g) (x y : aux_sym_6975 g → ℝ) : ‖aux_sym_117 τ x y‖ = ‖auxDef_4665 τ (x + y)‖ := by
  rw [aux_sym_117, norm_mul, aux_lem_1349]; simp

theorem aux_eq_lem_2258 (τ : aux_sym_3628 g) (y : aux_sym_6975 g → ℝ) : (fun j => (aux_sym_4636 τ y j).im) = -(τ.map im *ᵥ fun j => y (.inr j)) := by
  ext j; simp [aux_sym_4636, aux_sym_173, aux_decl_363, mulVec, dotProduct, im_sum]

theorem aux_eq_lem_8398 (τ : aux_sym_3628 g) (y : aux_sym_6975 g → ℝ) :
    (fun j => (aux_sym_4636 τ y j).re) = (fun j => y (.inl j)) - τ.map re *ᵥ fun j => y (.inr j) := by
  ext j; simp [aux_sym_4636, aux_sym_173, aux_decl_363, mulVec, dotProduct, re_sum]

theorem aux_eq_zero_lem_304 {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) {y : aux_sym_6975 g → ℝ} (h : aux_sym_4636 τ y = 0) : y = 0 := by
  have h1 := aux_eq_lem_2258 τ y
  have h2 := aux_eq_lem_8398 τ y
  rw [h] at h1 h2
  have h3 : (fun j => y (.inr j)) = 0 :=
    Matrix.eq_zero_of_mulVec_eq_zero hτ.2.det_pos.ne' (neg_eq_zero.1 (h1.symm.trans (funext fun _ => rfl)))
  rw [h3, mulVec_zero, sub_zero] at h2
  ext (j | j)
  exacts [(congrFun h2 j).symm, congrFun h3 j]

theorem aux_eq_lem_1500 {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) {y y' : aux_sym_6975 g → ℝ} (h : aux_sym_4636 τ y = aux_sym_4636 τ y') : y = y' := by
  refine sub_eq_zero.1 (aux_eq_zero_lem_304 hτ ?_)
  rw [sub_eq_add_neg, ← neg_one_smul ℝ y', aux_eq_lem_11949, complex_eq_lem_266, h]; simp

theorem eq_of_complex_lem_856 {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) (z : Fin g → ℂ) : ∃ y, aux_sym_4636 τ y = z := by
  let w : Fin g → ℝ := -((τ.map im)⁻¹ *ᵥ fun j => (z j).im)
  refine ⟨Sum.elim ((fun j => (z j).re) + τ.map re *ᵥ w) w, funext fun j => Complex.ext ?_ ?_⟩
  · exact (congrFun (aux_eq_lem_8398 τ _) j).trans (add_sub_cancel_right _ _)
  · refine (congrFun (aux_eq_lem_2258 τ _) j).trans ?_
    show (-(τ.map im *ᵥ w)) j = _
    rw [mulVec_neg, neg_neg, mulVec_mulVec, mul_nonsing_inv _ hτ.2.det_pos.ne'.isUnit, one_mulVec]

end aux_sym_2832.B
