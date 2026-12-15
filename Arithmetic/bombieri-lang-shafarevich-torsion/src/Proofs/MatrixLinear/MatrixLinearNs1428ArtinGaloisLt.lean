import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428MatrixLinear320
import Proofs.MatrixLinear.MatrixLinearNs1428SumEqMatrix
import Proofs.MatrixLinear.MatrixLinearNs1428MatrixDerivEq
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

def IsArtinGaloisLtPred2 (i j : Fin g) : complexAnalyticDef_106 g := if h : i ≤ j then ⟨(i, j), h⟩ else ⟨(j, i), le_of_not_ge h⟩
theorem matrix_linear_lt_lem_346 (v : complexAnalyticDef_90 g) (i j : Fin g) : sym v i j = v (IsArtinGaloisLtPred2 i j) := by
  unfold sym IsArtinGaloisLtPred2
  rw [of_apply]
  split_ifs <;> rfl
theorem matrix_linear_eq_lem_7826 (i j : Fin g) : IsArtinGaloisLtPred2 i j = IsArtinGaloisLtPred2 j i := by
  unfold IsArtinGaloisLtPred2
  split_ifs with h1 h2 h2
  · obtain rfl := le_antisymm h1 h2
    rfl
  · rfl
  · rfl
  · exact absurd (le_of_not_ge h1) h2
theorem matrix_linear_eq_lem_8988 (v : complexAnalyticDef_90 g) : (sym v)ᵀ = sym v := by
  ext i j
  rw [transpose_apply, matrix_linear_lt_lem_346, matrix_linear_lt_lem_346, matrix_linear_eq_lem_7826]
theorem core_arithmetic_eq_lem_766 (v : complexAnalyticDef_90 g) : mvpolyPolySuppDef_10 (sym v) = v := by
  funext p
  unfold mvpolyPolySuppDef_10
  rw [matrix_linear_lt_lem_346, IsArtinGaloisLtPred2, dif_pos p.2]
theorem matrix_eq_lem_2478 {A : ArtinGaloisNs1088 g} (h : Aᵀ = A) : sym (mvpolyPolySuppDef_10 A) = A := by
  ext i j
  unfold sym mvpolyPolySuppDef_10
  rw [of_apply]
  split_ifs
  · rfl
  · exact congrFun (congrFun h i) j
theorem matrix_linear_eq_lem_5826 {v w : complexAnalyticDef_90 g} (h : sym v = sym w) : v = w := by rw [← core_arithmetic_eq_lem_766 v, h, core_arithmetic_eq_lem_766]
def matrixLinearDef_920 : complexAnalyticDef_90 g →ₗ[ℂ] ArtinGaloisNs1088 g where
  toFun := sym
  map_add' := fun v w => by ext i j; simp only [matrix_linear_lt_lem_346, Pi.add_apply, Matrix.add_apply]
  map_smul' := fun c v => by ext i j; simp only [matrix_linear_lt_lem_346, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply]
def matrixLinearDef_594 : ArtinGaloisNs1088 g →ₗ[ℂ] complexAnalyticDef_90 g where
  toFun := mvpolyPolySuppDef_10
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
theorem matrix_linear_eq_lem_9988 (a : Fin g) : sym (Pi.single (⟨(a, a), le_rfl⟩ : complexAnalyticDef_106 g) (1 : ℂ)) = single a a 1 := by
  rw [← matrix_eq_lem_2478 (A := single a a 1) (transpose_single a a 1)]
  congr 1
  funext p
  simp only [mvpolyPolySuppDef_10, single, of_apply, Pi.single_apply, Subtype.ext_iff, Prod.ext_iff, eq_comm]

theorem core_arithmetic_eq_lem_11582 (R : Type) [CommRing R] (γ : IsMultiplicativeSpectrumPoint g) : (complexAnalyticDef_30 R γ)ᵀ * Matrix.J (Fin g) R * complexAnalyticDef_30 R γ = Matrix.J (Fin g) R := by
  have matrix_eq_zero_lem_168 : (Matrix.J (Fin g) ℤ).map (Int.castRingHom R) = Matrix.J (Fin g) R := by
    ext (i | i) (j | j) <;> simp [Matrix.J, one_apply]
  have := congrArg (fun A => A.map (Int.castRingHom R)) (SymplecticGroup.mem_iff'.1 γ.2)
  simp only [Matrix.map_mul, transpose_map, matrix_eq_zero_lem_168] at this
  exact this

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
theorem cont_lt_lem_4 {φ : E → complexAnalyticDef_90 g} {x : E} (h : AnalyticAt ℂ φ x) (i j : Fin g) :
    AnalyticAt ℂ (fun y => sym (φ y) i j) x := by
  simp only [matrix_linear_lt_lem_346]
  exact analyticAt_pi_iff.1 h _
theorem deriv_eq_of_diff_lem_68 {φ : E → complexAnalyticDef_90 g} {x : E} (h : DifferentiableAt ℂ φ x) (z : E) :
    convexMeasureDef_96 ℂ (fun y => sym (φ y)) x z = sym (fderiv ℂ φ x z) := by
  ext i j
  simp only [convexMeasureDef_96, of_apply, matrix_linear_lt_lem_346]
  rw [(hasFDerivAt_pi'.1 h.hasFDerivAt (IsArtinGaloisLtPred2 i j)).fderiv]
  rfl
theorem matrix_eq_zero_lem_218 {m n : Type} (A : Matrix m n ℂ) (x z : E) : convexMeasureDef_96 ℂ (fun _ => A) x z = 0 := by
  ext i j
  simp [convexMeasureDef_96]
theorem matrix_linear_eq_of_matrix_lem_420 {m m' n : Type} (f : E → Matrix m n ℂ) (f' : E → Matrix m' n ℂ) (x z : E) :
    convexMeasureDef_96 ℂ (fun y => fromRows (f y) (f' y)) x z = fromRows (convexMeasureDef_96 ℂ f x z) (convexMeasureDef_96 ℂ f' x z) := by
  ext (i | i) j <;> rfl
theorem matrix_linear_eq_of_matrix_lem_1258 {m m' n : Type} {f : E → Matrix m n ℂ} {f' : E → Matrix m' n ℂ} {x : E}
    (h : ∀ i j, AnalyticAt ℂ (fun y => f y i j) x) (h' : ∀ i j, AnalyticAt ℂ (fun y => f' y i j) x) :
    ∀ i j, AnalyticAt ℂ (fun y => fromRows (f y) (f' y) i j) x := by
  rintro (i | i) j
  exacts [h i j, h' i j]
theorem matrix_linear_eq_of_matrix_lem_930 {l m n : Type} [Fintype m] (A : Matrix l m ℂ) {f : E → Matrix m n ℂ} {x : E}
    (h : ∀ i j, AnalyticAt ℂ (fun y => f y i j) x) (z : E) : convexMeasureDef_96 ℂ (fun y => A * f y) x z = A * convexMeasureDef_96 ℂ f x z := by
  rw [matrix_linear_eq_of_matrix_lem_1342 (f := fun _ => A) (fun _ _ => analyticAt_const) h, matrix_eq_zero_lem_218, Matrix.zero_mul, zero_add]
theorem sum_eq_of_matrix_lem_96 {m n κ : Type} [Fintype κ] (f : E → Matrix m n ℂ) (x : E) (t : κ → ℂ) (z : κ → E) :
    convexMeasureDef_96 ℂ f x (∑ p, t p • z p) = ∑ p, t p • convexMeasureDef_96 ℂ f x (z p) := by
  ext i j
  simp only [convexMeasureDef_96, of_apply, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply]
end

theorem matrix_linear_eq_lem_2892 (v z : complexAnalyticDef_90 g) : convexMeasureDef_96 ℂ (fun y => sym y) v z = sym z := by
  have h1 := deriv_eq_of_diff_lem_68 (g := g) (differentiableAt_id (x := v)) z
  rw [fderiv_id] at h1
  exact h1

theorem matrix_linear_eq_lem_8034 (γ : IsMultiplicativeSpectrumPoint g) (v : complexAnalyticDef_90 g) (i j : Fin g) : AnalyticAt ℂ (fun y => den γ.1 (sym y) i j) v :=
  (matrix_linear_eq_of_matrix_lem_238 (f := fun _ => (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₂₁) (fun _ _ => analyticAt_const)
    (cont_lt_lem_4 analyticAt_id) i j).add analyticAt_const

theorem matrix_eq_lem_2560 (τ a b : ArtinGaloisNs1088 g) : (fromRows τ (1 : ArtinGaloisNs1088 g))ᵀ * Matrix.J (Fin g) ℂ * fromRows a b = a - τᵀ * b := by
  rw [Matrix.mul_assoc, Matrix.J, fromBlocks_mul_fromRows, transpose_fromRows, fromCols_mul_fromRows]
  simp [sub_eq_neg_add]

theorem det_eventually_lem : IsComplexAnalyticEqPred44 := by
  intro _ complex_analytic_mem_lem_50 g γ v z hd
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ y in 𝓝 v, (den γ.1 (sym y)).det ≠ 0 := (det_eq_of_matrix_lem_122 (matrix_linear_eq_lem_8034 γ v)).continuousAt.eventually_ne hd
  obtain ⟨han, -, hP, -⟩ := (complex_analytic_mem_lem_50 g v).2 γ hd
  have h1 := complex_analytic_eq_of_matrix_lem_34 (𝕜 := ℂ) (matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun y hy => ((complex_analytic_mem_lem_50 g y).2 γ hy).2.2.1) z
  rw [matrix_linear_eq_of_matrix_lem_930 (f := fun y => fromRows (sym y) (1 : ArtinGaloisNs1088 g)) _
      (matrix_linear_eq_of_matrix_lem_1258 (f' := fun _ => 1) (cont_lt_lem_4 analyticAt_id) fun _ _ => analyticAt_const),
    matrix_linear_eq_of_matrix_lem_1342 (f := fun y => fromRows (sym (complexAnalyticDef_36 γ y)) (1 : ArtinGaloisNs1088 g))
      (matrix_linear_eq_of_matrix_lem_1258 (f' := fun _ => 1) (cont_lt_lem_4 han) fun _ _ => analyticAt_const) (matrix_linear_eq_lem_8034 γ v),
    matrix_linear_eq_of_matrix_lem_420, matrix_linear_eq_of_matrix_lem_420, matrix_eq_zero_lem_218, deriv_eq_of_diff_lem_68 han.differentiableAt, matrix_linear_eq_lem_2892] at h1
  have h2 := congrArg (fun A => (complexAnalyticDef_30 ℂ γ * fromRows (sym v) (1 : ArtinGaloisNs1088 g))ᵀ * Matrix.J (Fin g) ℂ * A) h1
  conv_rhs at h2 => rw [hP]
  have h3 : ∀ A : Matrix (PolynomialRingsNs1822 g) (Fin g) ℂ, (complexAnalyticDef_30 ℂ γ * fromRows (sym v) (1 : ArtinGaloisNs1088 g))ᵀ * Matrix.J (Fin g) ℂ *
      (complexAnalyticDef_30 ℂ γ * A) = (fromRows (sym v) (1 : ArtinGaloisNs1088 g))ᵀ * Matrix.J (Fin g) ℂ * A := fun A => by
    conv_rhs => rw [← core_arithmetic_eq_lem_11582 ℂ γ]
    simp only [transpose_mul, Matrix.mul_assoc]
  have h4 : ∀ (P A : Matrix (PolynomialRingsNs1822 g) (Fin g) ℂ) (j k : ArtinGaloisNs1088 g), (P * j)ᵀ * Matrix.J (Fin g) ℂ * (A * k) =
      jᵀ * (Pᵀ * Matrix.J (Fin g) ℂ * A) * k := fun P A j k => by
    simp only [transpose_mul, Matrix.mul_assoc]
  rw [h3, Matrix.mul_add, h4, h4, matrix_eq_lem_2560, matrix_eq_lem_2560, matrix_eq_lem_2560, matrix_linear_eq_lem_8988, matrix_linear_eq_lem_8988] at h2
  simpa using h2.symm

section
variable {X : Type} (𝓜 : Subalgebra ℂ (X → ℂ))
def MatrixLinearNs382 {m n : Type} (f : X → Matrix m n ℂ) : Prop := ∀ i j, (fun v => f v i j) ∈ 𝓜
variable {𝓜}
theorem sum_mem_lem_2140 {κ : Type} (s : Finset κ) {f : κ → X → ℂ} (h : ∀ k, f k ∈ 𝓜) :
    (fun v => ∑ k ∈ s, f k v) ∈ 𝓜 := by
  have := 𝓜.sum_mem (t := s) fun k _ => h k
  rwa [Finset.sum_fn] at this
theorem prod_mem_lem_256 {κ : Type} (s : Finset κ) {f : κ → X → ℂ} (h : ∀ k, f k ∈ 𝓜) :
    (fun v => ∏ k ∈ s, f k v) ∈ 𝓜 := by
  have := 𝓜.prod_mem (t := s) fun k _ => h k
  rwa [Finset.prod_fn] at this
theorem matrix_mem_lem_250 (c : ℂ) : (fun _ => c) ∈ 𝓜 := 𝓜.algebraMap_mem c
theorem MatrixLinearNs382.const {m n : Type} (A : Matrix m n ℂ) : MatrixLinearNs382 𝓜 fun _ => A := fun _ _ => matrix_mem_lem_250 _
theorem MatrixLinearNs382.mul {l m n : Type} [Fintype m] {f : X → Matrix l m ℂ} {f' : X → Matrix m n ℂ} (h : MatrixLinearNs382 𝓜 f)
    (h' : MatrixLinearNs382 𝓜 f') : MatrixLinearNs382 𝓜 fun v => f v * f' v := fun i j =>
  sum_mem_lem_2140 Finset.univ fun k => 𝓜.mul_mem (h i k) (h' k j)
theorem MatrixLinearNs382.mvpoly_poly_eq_lem_4 {m n : Type} {f : X → Matrix m n ℂ} (h : MatrixLinearNs382 𝓜 f) : MatrixLinearNs382 𝓜 fun v => (f v)ᵀ := fun i j => h j i
theorem MatrixLinearNs382.smul {m n : Type} {f : X → Matrix m n ℂ} {c : X → ℂ} (hc : c ∈ 𝓜) (h : MatrixLinearNs382 𝓜 f) :
    MatrixLinearNs382 𝓜 fun v => c v • f v := fun i j => 𝓜.mul_mem hc (h i j)
theorem MatrixLinearNs382.det {n : Type} [Fintype n] [DecidableEq n] {f : X → Matrix n n ℂ} (h : MatrixLinearNs382 𝓜 f) :
    (fun v => (f v).det) ∈ 𝓜 := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact sum_mem_lem_2140 _ fun σ => 𝓜.mul_mem (matrix_mem_lem_250 _) (prod_mem_lem_256 _ fun i => h (σ i) i)
theorem MatrixLinearNs382.matrix_linear_eventually_lem_2 {n : Type} [Fintype n] [DecidableEq n] {f : X → Matrix n n ℂ} (h : MatrixLinearNs382 𝓜 f) :
    MatrixLinearNs382 𝓜 fun v => (f v).adjugate := fun i j => by
  simp only [Matrix.adjugate_apply]
  refine MatrixLinearNs382.det (f := fun y => (f y).updateRow j (Pi.single i 1)) fun a b => ?_
  by_cases hh : a = j
  · subst hh
    simp only [Matrix.updateRow_self]
    exact matrix_mem_lem_250 _
  · simp only [Matrix.updateRow_ne hh]
    exact h a b
theorem MatrixLinearNs382.core_arithmetic_eq_lem_90 {n : Type} [Fintype n] [DecidableEq n] {f : X → Matrix n n ℂ} (h : MatrixLinearNs382 𝓜 f)
    (hd : (fun v => (f v).det⁻¹) ∈ 𝓜) : MatrixLinearNs382 𝓜 fun v => (f v)⁻¹ := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact h.matrix_linear_eventually_lem_2.smul hd
end

end MatrixLinearNs2372.MatrixLinearNs1428
