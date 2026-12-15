import Proofs.ComplexAnalytic.OptimalSubvarietiesComplexAnalytic96
import Proofs.MatrixLinear.CoreArithmeticNs4000Term

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.B
open Matrix Complex MatrixLinearNs2372

variable {g : ℕ}

def coreArithmeticDef_42 (y : artinGaloisDef_1040 g → ℝ) : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
def IsCoreArithmeticLePred4 (y : artinGaloisDef_1040 g → ℝ) : Fin g → ℂ := fun j => (y (.inr j) : ℂ)
def torusFourierDef (n : Fin g → ℤ) : Fin g → ℂ := fun j => (n j : ℂ)
def mvpolyPolyDef_626 (τ : ArtinGaloisNs1088 g) (y : artinGaloisDef_1040 g → ℝ) : Fin g → ℂ := coreArithmeticDef_42 y - τ *ᵥ IsCoreArithmeticLePred4 y
def coreArithmeticDef_2226 (τ : ArtinGaloisNs1088 g) (x : artinGaloisDef_1040 g → ℝ) (z : Fin g → ℂ) (n : Fin g → ℤ) : ℂ :=
  ex ((torusFourierDef n - IsCoreArithmeticLePred4 x) ⬝ᵥ τ *ᵥ (torusFourierDef n - IsCoreArithmeticLePred4 x) / 2 + (torusFourierDef n - IsCoreArithmeticLePred4 x) ⬝ᵥ (coreArithmeticDef_42 x + z) + IsCoreArithmeticLePred4 x ⬝ᵥ coreArithmeticDef_42 x / 2)
def witt_subspace_prop_lem_328 (τ : ArtinGaloisNs1088 g) (x : artinGaloisDef_1040 g → ℝ) (z : Fin g → ℂ) : ℂ := ∑' n, coreArithmeticDef_2226 τ x z n

theorem artin_galois_eq_lem_10166 (a b : ℂ) : ex (a + b) = ex a * ex b := by rw [ex, mul_add, exp_add]; rfl
theorem torus_fourier_ne_zero_lem_4 (a : ℂ) : ex a ≠ 0 := exp_ne_zero _
theorem artin_galois_ne_zero_lem_124 (n : ℤ) : ex n = 1 := by rw [ex, exp_eq_one_iff]; exact ⟨n, by ring⟩
theorem torus_fourier_ne_zero_lem : ex 0 = 1 := by simp [ex]
theorem exp_norm_eq_lem_4 (a : ℂ) : ‖ex a‖ = Real.exp (-(2 * Real.pi * a.im)) := by simp [ex, norm_exp]
theorem norm_exists_lem_202 (a : ℝ) : ‖ex a‖ = 1 := by simp [exp_norm_eq_lem_4]

theorem core_arithmetic_eq_lem_7716 (x y : artinGaloisDef_1040 g → ℝ) : coreArithmeticDef_42 (x + y) = coreArithmeticDef_42 x + coreArithmeticDef_42 y := funext fun j => by simp [coreArithmeticDef_42]
theorem core_arithmetic_eq_lem_14616 (x y : artinGaloisDef_1040 g → ℝ) : IsCoreArithmeticLePred4 (x + y) = IsCoreArithmeticLePred4 x + IsCoreArithmeticLePred4 y := funext fun j => by simp [IsCoreArithmeticLePred4]
theorem core_arithmetic_eq_lem_21224 (t : ℝ) (y : artinGaloisDef_1040 g → ℝ) : coreArithmeticDef_42 (t • y) = (t : ℂ) • coreArithmeticDef_42 y := funext fun j => by simp [coreArithmeticDef_42]
theorem core_arithmetic_eq_lem_14098 (t : ℝ) (y : artinGaloisDef_1040 g → ℝ) : IsCoreArithmeticLePred4 (t • y) = (t : ℂ) • IsCoreArithmeticLePred4 y := funext fun j => by simp [IsCoreArithmeticLePred4]
theorem core_arithmetic_eq_lem_18502 (τ : ArtinGaloisNs1088 g) (x y : artinGaloisDef_1040 g → ℝ) : mvpolyPolyDef_626 τ (x + y) = mvpolyPolyDef_626 τ x + mvpolyPolyDef_626 τ y := by
  rw [mvpolyPolyDef_626, mvpolyPolyDef_626, mvpolyPolyDef_626, core_arithmetic_eq_lem_7716, core_arithmetic_eq_lem_14616, mulVec_add]; abel
theorem core_arithmetic_eq_lem_8338 (τ : ArtinGaloisNs1088 g) (t : ℝ) (y : artinGaloisDef_1040 g → ℝ) : mvpolyPolyDef_626 τ (t • y) = (t : ℂ) • mvpolyPolyDef_626 τ y := by
  rw [mvpolyPolyDef_626, mvpolyPolyDef_626, core_arithmetic_eq_lem_21224, core_arithmetic_eq_lem_14098, mulVec_smul, smul_sub]

theorem matrix_sum_eq_lem_172 (x y : artinGaloisDef_1040 g → ℝ) : ((x ⬝ᵥ J (Fin g) ℝ *ᵥ y : ℝ) : ℂ) = -(coreArithmeticDef_42 x ⬝ᵥ IsCoreArithmeticLePred4 y) + IsCoreArithmeticLePred4 x ⬝ᵥ coreArithmeticDef_42 y := by
  simp [J, fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, neg_mulVec, coreArithmeticDef_42, IsCoreArithmeticLePred4]

theorem combinatorics_graph_eq_lem_2566 (τ : ArtinGaloisNs1088 g) (y : artinGaloisDef_1040 g → ℝ) : IsArtinGaloisLePred46 τ y = witt_subspace_prop_lem_328 τ y 0 := by
  refine tsum_congr fun n => ?_
  show ex ((torusFourierDef n + -IsCoreArithmeticLePred4 y) ⬝ᵥ τ *ᵥ (torusFourierDef n + -IsCoreArithmeticLePred4 y) / 2 + (torusFourierDef n + -IsCoreArithmeticLePred4 y) ⬝ᵥ coreArithmeticDef_42 y - (-IsCoreArithmeticLePred4 y) ⬝ᵥ coreArithmeticDef_42 y / 2) = _
  rw [coreArithmeticDef_2226, ← sub_eq_add_neg, add_zero, neg_dotProduct]
  congr 1; ring

theorem core_arithmetic_eq_lem_21248 (τ : ArtinGaloisNs1088 g) (y : artinGaloisDef_1040 g → ℝ) : IsArtinGaloisLePred46 τ y = CoreArithmeticNs4000.artinGaloisDef_1422 τ fun i => (y i : ℂ) := by
  rw [combinatorics_graph_eq_lem_2566]
  refine tsum_congr fun n => ?_
  rw [coreArithmeticDef_2226, add_zero]; rfl

theorem convex_measure_eq_lem_46 {τ : ArtinGaloisNs1088 g} (hτ : τ.IsSymm) (x y : artinGaloisDef_1040 g → ℝ) :
    core_arithmetic_le_lem_36 τ x y = ex (-(IsCoreArithmeticLePred4 y ⬝ᵥ mvpolyPolyDef_626 τ y) / 2) * witt_subspace_prop_lem_328 τ x (mvpolyPolyDef_626 τ y) := by
  rw [core_arithmetic_le_lem_36, combinatorics_graph_eq_lem_2566, witt_subspace_prop_lem_328, witt_subspace_prop_lem_328, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [coreArithmeticDef_2226, coreArithmeticDef_2226, ← artin_galois_eq_lem_10166, ← artin_galois_eq_lem_10166, matrix_sum_eq_lem_172, core_arithmetic_eq_lem_7716, core_arithmetic_eq_lem_14616, mvpolyPolyDef_626, ← sub_sub]
  generalize torusFourierDef n - IsCoreArithmeticLePred4 x = u
  congr 1
  simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, mulVec_sub, add_zero]
  linear_combination (1 / 2 : ℂ) * CoreArithmeticNs4000.matrix_linear_eq_lem_11084 hτ u (IsCoreArithmeticLePred4 y) + (1 / 2 : ℂ) * dotProduct_comm (coreArithmeticDef_42 x) (IsCoreArithmeticLePred4 y)

theorem norm_eq_lem_448 (τ : ArtinGaloisNs1088 g) (x y : artinGaloisDef_1040 g → ℝ) : ‖core_arithmetic_le_lem_36 τ x y‖ = ‖IsArtinGaloisLePred46 τ (x + y)‖ := by
  rw [core_arithmetic_le_lem_36, norm_mul, exp_norm_eq_lem_4]; simp

theorem core_arithmetic_eq_lem_3322 (τ : ArtinGaloisNs1088 g) (y : artinGaloisDef_1040 g → ℝ) : (fun j => (mvpolyPolyDef_626 τ y j).im) = -(τ.map im *ᵥ fun j => y (.inr j)) := by
  ext j; simp [mvpolyPolyDef_626, coreArithmeticDef_42, IsCoreArithmeticLePred4, mulVec, dotProduct, im_sum]

theorem core_arithmetic_eq_lem_13064 (τ : ArtinGaloisNs1088 g) (y : artinGaloisDef_1040 g → ℝ) :
    (fun j => (mvpolyPolyDef_626 τ y j).re) = (fun j => y (.inl j)) - τ.map re *ᵥ fun j => y (.inr j) := by
  ext j; simp [mvpolyPolyDef_626, coreArithmeticDef_42, IsCoreArithmeticLePred4, mulVec, dotProduct, re_sum]

theorem core_arithmetic_eq_zero_lem_160 {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) {y : artinGaloisDef_1040 g → ℝ} (h : mvpolyPolyDef_626 τ y = 0) : y = 0 := by
  have h1 := core_arithmetic_eq_lem_3322 τ y
  have h2 := core_arithmetic_eq_lem_13064 τ y
  rw [h] at h1 h2
  have h3 : (fun j => y (.inr j)) = 0 :=
    Matrix.eq_zero_of_mulVec_eq_zero hτ.2.det_pos.ne' (neg_eq_zero.1 (h1.symm.trans (funext fun _ => rfl)))
  rw [h3, mulVec_zero, sub_zero] at h2
  ext (j | j)
  exacts [(congrFun h2 j).symm, congrFun h3 j]

theorem matrix_linear_eq_lem_1214 {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) {y y' : artinGaloisDef_1040 g → ℝ} (h : mvpolyPolyDef_626 τ y = mvpolyPolyDef_626 τ y') : y = y' := by
  refine sub_eq_zero.1 (core_arithmetic_eq_zero_lem_160 hτ ?_)
  rw [sub_eq_add_neg, ← neg_one_smul ℝ y', core_arithmetic_eq_lem_18502, core_arithmetic_eq_lem_8338, h]; simp

theorem core_arithmetic_exists_lem_1058 {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) (z : Fin g → ℂ) : ∃ y, mvpolyPolyDef_626 τ y = z := by
  let w : Fin g → ℝ := -((τ.map im)⁻¹ *ᵥ fun j => (z j).im)
  refine ⟨Sum.elim ((fun j => (z j).re) + τ.map re *ᵥ w) w, funext fun j => Complex.ext ?_ ?_⟩
  · exact (congrFun (core_arithmetic_eq_lem_13064 τ _) j).trans (add_sub_cancel_right _ _)
  · refine (congrFun (core_arithmetic_eq_lem_3322 τ _) j).trans ?_
    show (-(τ.map im *ᵥ w)) j = _
    rw [mulVec_neg, neg_neg, mulVec_mulVec, mul_nonsing_inv _ hτ.2.det_pos.ne'.isUnit, one_mulVec]

end OptimalSubvarieties.B
