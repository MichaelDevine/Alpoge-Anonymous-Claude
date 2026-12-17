import Mathlib
import Proofs.Matrix.MatrixDetLinIndep4
import Proofs.Matrix.MatrixSubmoduleLinearMapEq15
import Proofs.Matrix.MatrixDetTrace
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_9078.aux_sym_5475
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

def aux_sym_204 (i j : Fin g) : aux_sym_6959 g := if h : i ≤ j then ⟨(i, j), h⟩ else ⟨(j, i), le_of_not_ge h⟩
theorem aux_eq_lem_12467 (v : complexDef_360 g) (i j : Fin g) : sym v i j = v (aux_sym_204 i j) := by
  unfold sym aux_sym_204
  rw [of_apply]
  split_ifs <;> rfl
theorem aux_eq_lem_9166 (i j : Fin g) : aux_sym_204 i j = aux_sym_204 j i := by
  unfold aux_sym_204
  split_ifs with h1 h2 h2
  · obtain rfl := le_antisymm h1 h2
    rfl
  · rfl
  · rfl
  · exact absurd (le_of_not_ge h1) h2
theorem aux_eq_lem_10538 (v : complexDef_360 g) : (sym v)ᵀ = sym v := by
  ext i j
  rw [transpose_apply, aux_eq_lem_12467, aux_eq_lem_12467, aux_eq_lem_9166]
theorem aux_eq_lem_569 (v : complexDef_360 g) : aux_sym_1184 (sym v) = v := by
  funext p
  unfold aux_sym_1184
  rw [aux_eq_lem_12467, aux_sym_204, dif_pos p.2]
theorem aux_eq_lem_13595 {A : aux_sym_3628 g} (h : Aᵀ = A) : sym (aux_sym_1184 A) = A := by
  ext i j
  unfold sym aux_sym_1184
  rw [of_apply]
  split_ifs
  · rfl
  · exact congrFun (congrFun h i) j
theorem aux_eq_lem_6860 {v w : complexDef_360 g} (h : sym v = sym w) : v = w := by rw [← aux_eq_lem_569 v, h, aux_eq_lem_569]
def linearMapDef_78 : complexDef_360 g →ₗ[ℂ] aux_sym_3628 g where
  toFun := sym
  map_add' := fun v w => by ext i j; simp only [aux_eq_lem_12467, Pi.add_apply, Matrix.add_apply]
  map_smul' := fun c v => by ext i j; simp only [aux_eq_lem_12467, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply]
def linearMapComplexDef_18 : aux_sym_3628 g →ₗ[ℂ] complexDef_360 g where
  toFun := aux_sym_1184
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
theorem complex_eq_lem_530 (a : Fin g) : sym (Pi.single (⟨(a, a), le_rfl⟩ : aux_sym_6959 g) (1 : ℂ)) = single a a 1 := by
  rw [← aux_eq_lem_13595 (A := single a a 1) (transpose_single a a 1)]
  congr 1
  funext p
  simp only [aux_sym_1184, single, of_apply, Pi.single_apply, Subtype.ext_iff, Prod.ext_iff, eq_comm]

theorem aux_eq_lem_7439 (R : Type) [CommRing R] (γ : aux_sym_5458 g) : (aux_sym_2041 R γ)ᵀ * Matrix.J (Fin g) R * aux_sym_2041 R γ = Matrix.J (Fin g) R := by
  have aux_sym_5952 : (Matrix.J (Fin g) ℤ).map (Int.castRingHom R) = Matrix.J (Fin g) R := by
    ext (i | i) (j | j) <;> simp [Matrix.J, one_apply]
  have := congrArg (fun A => A.map (Int.castRingHom R)) (SymplecticGroup.mem_iff'.1 γ.2)
  simp only [Matrix.map_mul, transpose_map, aux_sym_5952] at this
  exact this

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
theorem complex_analytic_lem_51 {φ : E → complexDef_360 g} {x : E} (h : AnalyticAt ℂ φ x) (i j : Fin g) :
    AnalyticAt ℂ (fun y => sym (φ y) i j) x := by
  simp only [aux_eq_lem_12467]
  exact analyticAt_pi_iff.1 h _
theorem complex_deriv_eq_lem_44 {φ : E → complexDef_360 g} {x : E} (h : DifferentiableAt ℂ φ x) (z : E) :
    aux_sym_1133 ℂ (fun y => sym (φ y)) x z = sym (fderiv ℂ φ x z) := by
  ext i j
  simp only [aux_sym_1133, of_apply, aux_eq_lem_12467]
  rw [(hasFDerivAt_pi'.1 h.hasFDerivAt (aux_sym_204 i j)).fderiv]
  rfl
theorem eq_zero_of_matrix_lem_41 {m n : Type} (A : Matrix m n ℂ) (x z : E) : aux_sym_1133 ℂ (fun _ => A) x z = 0 := by
  ext i j
  simp [aux_sym_1133]
theorem complex_eq_of_matrix_lem_32 {m m' n : Type} (f : E → Matrix m n ℂ) (f' : E → Matrix m' n ℂ) (x z : E) :
    aux_sym_1133 ℂ (fun y => fromRows (f y) (f' y)) x z = fromRows (aux_sym_1133 ℂ f x z) (aux_sym_1133 ℂ f' x z) := by
  ext (i | i) j <;> rfl
theorem complex_analytic_of_matrix_lem_5 {m m' n : Type} {f : E → Matrix m n ℂ} {f' : E → Matrix m' n ℂ} {x : E}
    (h : ∀ i j, AnalyticAt ℂ (fun y => f y i j) x) (h' : ∀ i j, AnalyticAt ℂ (fun y => f' y i j) x) :
    ∀ i j, AnalyticAt ℂ (fun y => fromRows (f y) (f' y) i j) x := by
  rintro (i | i) j
  exacts [h i j, h' i j]
theorem complex_eq_of_matrix_analytic_lem {l m n : Type} [Fintype m] (A : Matrix l m ℂ) {f : E → Matrix m n ℂ} {x : E}
    (h : ∀ i j, AnalyticAt ℂ (fun y => f y i j) x) (z : E) : aux_sym_1133 ℂ (fun y => A * f y) x z = A * aux_sym_1133 ℂ f x z := by
  rw [eq_of_matrix_analytic_lem (f := fun _ => A) (fun _ _ => analyticAt_const) h, eq_zero_of_matrix_lem_41, Matrix.zero_mul, zero_add]
theorem complex_sum_eq_of_matrix_lem_2 {m n κ : Type} [Fintype κ] (f : E → Matrix m n ℂ) (x : E) (t : κ → ℂ) (z : κ → E) :
    aux_sym_1133 ℂ f x (∑ p, t p • z p) = ∑ p, t p • aux_sym_1133 ℂ f x (z p) := by
  ext i j
  simp only [aux_sym_1133, of_apply, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply]
end

theorem complex_eq_lem_168 (v z : complexDef_360 g) : aux_sym_1133 ℂ (fun y => sym y) v z = sym z := by
  have h1 := complex_deriv_eq_lem_44 (g := g) (differentiableAt_id (x := v)) z
  rw [fderiv_id] at h1
  exact h1

theorem complex_analytic_lem_81 (γ : aux_sym_5458 g) (v : complexDef_360 g) (i j : Fin g) : AnalyticAt ℂ (fun y => den γ.1 (sym y) i j) v :=
  (analytic_of_matrix_lem (f := fun _ => (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₂₁) (fun _ _ => analyticAt_const)
    (complex_analytic_lem_51 analyticAt_id) i j).add analyticAt_const

theorem matrix_complex_eq_lem_45 (τ a b : aux_sym_3628 g) : (fromRows τ (1 : aux_sym_3628 g))ᵀ * Matrix.J (Fin g) ℂ * fromRows a b = a - τᵀ * b := by
  rw [Matrix.mul_assoc, Matrix.J, fromBlocks_mul_fromRows, transpose_fromRows, fromCols_mul_fromRows]
  simp [sub_eq_neg_add]

theorem aux_lem_8343 : auxDef_1831 := by
  intro _ aux_sym_4079 g γ v z hd
  have aux_sym_398 : ∀ᶠ y in 𝓝 v, (den γ.1 (sym y)).det ≠ 0 := (det_analytic_of_matrix_lem (complex_analytic_lem_81 γ v)).continuousAt.eventually_ne hd
  obtain ⟨han, -, hP, -⟩ := (aux_sym_4079 g v).2 γ hd
  have h1 := eq_of_nhds_lem_7 (𝕜 := ℂ) (aux_sym_398.mono fun y hy => ((aux_sym_4079 g y).2 γ hy).2.2.1) z
  rw [complex_eq_of_matrix_analytic_lem (f := fun y => fromRows (sym y) (1 : aux_sym_3628 g)) _
      (complex_analytic_of_matrix_lem_5 (f' := fun _ => 1) (complex_analytic_lem_51 analyticAt_id) fun _ _ => analyticAt_const),
    eq_of_matrix_analytic_lem (f := fun y => fromRows (sym (auxDef_2809 γ y)) (1 : aux_sym_3628 g))
      (complex_analytic_of_matrix_lem_5 (f' := fun _ => 1) (complex_analytic_lem_51 han) fun _ _ => analyticAt_const) (complex_analytic_lem_81 γ v),
    complex_eq_of_matrix_lem_32, complex_eq_of_matrix_lem_32, eq_zero_of_matrix_lem_41, complex_deriv_eq_lem_44 han.differentiableAt, complex_eq_lem_168] at h1
  have h2 := congrArg (fun A => (aux_sym_2041 ℂ γ * fromRows (sym v) (1 : aux_sym_3628 g))ᵀ * Matrix.J (Fin g) ℂ * A) h1
  conv_rhs at h2 => rw [hP]
  have h3 : ∀ A : Matrix (aux_sym_8611 g) (Fin g) ℂ, (aux_sym_2041 ℂ γ * fromRows (sym v) (1 : aux_sym_3628 g))ᵀ * Matrix.J (Fin g) ℂ *
      (aux_sym_2041 ℂ γ * A) = (fromRows (sym v) (1 : aux_sym_3628 g))ᵀ * Matrix.J (Fin g) ℂ * A := fun A => by
    conv_rhs => rw [← aux_eq_lem_7439 ℂ γ]
    simp only [transpose_mul, Matrix.mul_assoc]
  have h4 : ∀ (P A : Matrix (aux_sym_8611 g) (Fin g) ℂ) (j k : aux_sym_3628 g), (P * j)ᵀ * Matrix.J (Fin g) ℂ * (A * k) =
      jᵀ * (Pᵀ * Matrix.J (Fin g) ℂ * A) * k := fun P A j k => by
    simp only [transpose_mul, Matrix.mul_assoc]
  rw [h3, Matrix.mul_add, h4, h4, matrix_complex_eq_lem_45, matrix_complex_eq_lem_45, matrix_complex_eq_lem_45, aux_eq_lem_10538, aux_eq_lem_10538] at h2
  simpa using h2.symm

section
variable {X : Type} (𝓜 : Subalgebra ℂ (X → ℂ))
def AuxNs1096 {m n : Type} (f : X → Matrix m n ℂ) : Prop := ∀ i j, (fun v => f v i j) ∈ 𝓜
variable {𝓜}
theorem sum_mem_of_complex_finset_lem_26 {κ : Type} (s : Finset κ) {f : κ → X → ℂ} (h : ∀ k, f k ∈ 𝓜) :
    (fun v => ∑ k ∈ s, f k v) ∈ 𝓜 := by
  have := 𝓜.sum_mem (t := s) fun k _ => h k
  rwa [Finset.sum_fn] at this
theorem prod_mem_of_complex_finset_lem_11 {κ : Type} (s : Finset κ) {f : κ → X → ℂ} (h : ∀ k, f k ∈ 𝓜) :
    (fun v => ∏ k ∈ s, f k v) ∈ 𝓜 := by
  have := 𝓜.prod_mem (t := s) fun k _ => h k
  rwa [Finset.prod_fn] at this
theorem mem_of_complex_lem_184 (c : ℂ) : (fun _ => c) ∈ 𝓜 := 𝓜.algebraMap_mem c
theorem AuxNs1096.const {m n : Type} (A : Matrix m n ℂ) : AuxNs1096 𝓜 fun _ => A := fun _ _ => mem_of_complex_lem_184 _
theorem AuxNs1096.mul {l m n : Type} [Fintype m] {f : X → Matrix l m ℂ} {f' : X → Matrix m n ℂ} (h : AuxNs1096 𝓜 f)
    (h' : AuxNs1096 𝓜 f') : AuxNs1096 𝓜 fun v => f v * f' v := fun i j =>
  sum_mem_of_complex_finset_lem_26 Finset.univ fun k => 𝓜.mul_mem (h i k) (h' k j)
theorem AuxNs1096.aux_sym_79 {m n : Type} {f : X → Matrix m n ℂ} (h : AuxNs1096 𝓜 f) : AuxNs1096 𝓜 fun v => (f v)ᵀ := fun i j => h j i
theorem AuxNs1096.smul {m n : Type} {f : X → Matrix m n ℂ} {c : X → ℂ} (hc : c ∈ 𝓜) (h : AuxNs1096 𝓜 f) :
    AuxNs1096 𝓜 fun v => c v • f v := fun i j => 𝓜.mul_mem hc (h i j)
theorem AuxNs1096.det {n : Type} [Fintype n] [DecidableEq n] {f : X → Matrix n n ℂ} (h : AuxNs1096 𝓜 f) :
    (fun v => (f v).det) ∈ 𝓜 := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact sum_mem_of_complex_finset_lem_26 _ fun σ => 𝓜.mul_mem (mem_of_complex_lem_184 _) (prod_mem_of_complex_finset_lem_11 _ fun i => h (σ i) i)
theorem AuxNs1096.aux_decl_76 {n : Type} [Fintype n] [DecidableEq n] {f : X → Matrix n n ℂ} (h : AuxNs1096 𝓜 f) :
    AuxNs1096 𝓜 fun v => (f v).adjugate := fun i j => by
  simp only [Matrix.adjugate_apply]
  refine AuxNs1096.det (f := fun y => (f y).updateRow j (Pi.single i 1)) fun a b => ?_
  by_cases hh : a = j
  · subst hh
    simp only [Matrix.updateRow_self]
    exact mem_of_complex_lem_184 _
  · simp only [Matrix.updateRow_ne hh]
    exact h a b
theorem AuxNs1096.aux_decl_130 {n : Type} [Fintype n] [DecidableEq n] {f : X → Matrix n n ℂ} (h : AuxNs1096 𝓜 f)
    (hd : (fun v => (f v).det⁻¹) ∈ 𝓜) : AuxNs1096 𝓜 fun v => (f v)⁻¹ := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact h.aux_decl_76.smul hd
end

end aux_sym_9078.aux_sym_5475
