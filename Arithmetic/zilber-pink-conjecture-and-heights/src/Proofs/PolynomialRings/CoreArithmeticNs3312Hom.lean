import Proofs.MatrixLinear.CoreArithmeticNs3312ArtinGaloisEq
import Proofs.MatrixLinear.CoreArithmeticNs3312ConvexMeasureEq
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428.CoreArithmeticNs3312
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

open MvPolynomial (eval)

section
variable {G : ℕ} {m n k : Type}
def Hom (e : ℕ) (F : AbelianHeightsNs14 G ℂ → ℂ) : Prop :=
  ∃ Φ : MvPolynomial (PolynomialRingsNs1822 G × PolynomialRingsNs1822 G) ℂ, Φ.IsHomogeneous e ∧ ∀ c : AbelianHeightsNs14 G ℂ, eval (fun x => c x.1 x.2) Φ = F c
theorem mvpoly_poly_eq_lem_2564 (a : ℂ) : Hom 0 fun _ : AbelianHeightsNs14 G ℂ => a :=
  ⟨_, MvPolynomial.isHomogeneous_C _ a, fun _ => MvPolynomial.eval_C _⟩
theorem mvpoly_poly_eq_lem_2538 (i j : PolynomialRingsNs1822 G) : Hom 1 fun c : AbelianHeightsNs14 G ℂ => c i j :=
  ⟨_, MvPolynomial.isHomogeneous_X _ (i, j), fun _ => MvPolynomial.eval_X _⟩
theorem Hom.mul {e e' : ℕ} {F F' : AbelianHeightsNs14 G ℂ → ℂ} (h : Hom e F) (h' : Hom e' F') : Hom (e + e') fun c => F c * F' c :=
  let ⟨_, a, b⟩ := h
  let ⟨_, a', b'⟩ := h'
  ⟨_, a.mul a', fun c => by rw [map_mul, b, b']⟩
theorem matrix_linear_iff_of_matrix_lem_12 [Fintype m] {e : ℕ} {F : m → AbelianHeightsNs14 G ℂ → ℂ} (h : ∀ i, Hom e (F i)) : Hom e fun c => ∑ i, F i c := by
  choose Φ a b using h
  exact ⟨_, MvPolynomial.IsHomogeneous.sum Finset.univ Φ e fun i _ => a i, fun c => by simp only [map_sum, b]⟩
def PolynomialRingsNs1916 (e : ℕ) (F : AbelianHeightsNs14 G ℂ → Matrix m n ℂ) : Prop := ∀ i j, Hom e fun c => F c i j
theorem matrix_eq_lem_70 (a : Matrix m n ℂ) : PolynomialRingsNs1916 0 fun _ : AbelianHeightsNs14 G ℂ => a := fun _ _ => mvpoly_poly_eq_lem_2564 _
theorem PolynomialRingsNs1916.mul [Fintype n] {e e' : ℕ} {F : AbelianHeightsNs14 G ℂ → Matrix m n ℂ} {F' : AbelianHeightsNs14 G ℂ → Matrix n k ℂ} (h : PolynomialRingsNs1916 e F)
    (h' : PolynomialRingsNs1916 e' F') : PolynomialRingsNs1916 (e + e') fun c => F c * F' c := fun i j => matrix_linear_iff_of_matrix_lem_12 fun l => (h i l).mul (h' l j)
theorem PolynomialRingsNs1916.matrix_linear_prop_of_mvpoly_poly_lem_16 {e : ℕ} {F : AbelianHeightsNs14 G ℂ → AbelianHeightsNs14 g ℂ} (h : PolynomialRingsNs1916 e F) (p : AbelianHeightsNs14 g ℂ →ₗ[ℂ] AbelianHeightsNs14 g ℂ) :
    PolynomialRingsNs1916 e fun c => p (F c) := fun i j => by
  have h1 := matrix_linear_iff_of_matrix_lem_12 fun a : artinGaloisDef_1040 g × artinGaloisDef_1040 g => (h a.1 a.2).mul (mvpoly_poly_eq_lem_2564 (p (single a.1 a.2 1) i j))
  convert h1 using 2 with c
  beta_reduce
  rw [measurable_abs_sum_le_lem_2 p, Matrix.sum_apply]
  rfl
variable {Γ : Subgroup (IsMultiplicativeSpectrumPoint G)} {𝒵 : Set (AbelianHeightsNs14 G ℂ × ℂ)}
theorem polynomial_rings_ne_zero_lem_162 (C : PolynomialRingsPointsNs Γ 𝒵) (e : ℕ) {F : AbelianHeightsNs14 G ℂ → ℂ} (h : Hom (2 * e) F)
    (hi : ∀ z ∈ 𝒵, ∀ γ ∈ Γ, F (z.1 * complexAnalyticDef_30 ℂ γ) = F z.1) :
    ∀ z ∈ 𝒵, F z.1 = z.2 ^ (2 * e) * F 1 ∧ (z.2 ≠ 0 → F (z.2⁻¹ • z.1) = F 1) := by
  obtain ⟨Φ, a, b⟩ := h
  intro z hz
  have h1 := C e Φ a (fun z hz γ hγ => by rw [b, b, hi z hz γ hγ]) z hz
  rw [b, b] at h1
  refine ⟨h1, fun h0 => ?_⟩
  rw [← b, show eval (fun x => (z.2⁻¹ • z.1) x.1 x.2) Φ = _ from artin_galois_eq_zero_of_mvpoly_poly_lem_26 a z.2⁻¹ fun x => z.1 x.1 x.2, b, h1,
    ← mul_assoc, ← mul_pow, inv_mul_cancel₀ h0, one_pow, one_mul]
theorem polynomial_rings_eq_of_matrix_lem_48 (C : PolynomialRingsPointsNs Γ 𝒵) (e : ℕ) {F : AbelianHeightsNs14 G ℂ → Matrix m n ℂ} (h : PolynomialRingsNs1916 (2 * e) F)
    (hi : ∀ z ∈ 𝒵, ∀ γ ∈ Γ, F (z.1 * complexAnalyticDef_30 ℂ γ) = F z.1) {z : AbelianHeightsNs14 G ℂ × ℂ} (hz : z ∈ 𝒵) (h0 : z.2 ≠ 0) :
    F (z.2⁻¹ • z.1) = F 1 :=
  Matrix.ext fun i j => (polynomial_rings_ne_zero_lem_162 C e (h i j) (fun z hz γ hγ => by rw [hi z hz γ hγ]) z hz).2 h0
end

theorem abs_eq_zero_lem_142 {R : Type} (A : AbelianHeightsNs14 (g + r) R) (x y : artinGaloisDef_1040 g) : artin_galois_mem_lem_1100 A x y = A (matrix_linear_eq_lem_9940 g r (.inl x)) (matrix_linear_eq_lem_9940 g r (.inl y)) := by
  rcases x with x | x <;> rcases y with y | y <;> rfl
theorem matrix_linear_eq_lem_5092 {c γ : AbelianHeightsNs14 (g + r) ℂ} (h : ∀ x j, c (matrix_linear_eq_lem_9940 g r (.inl x)) (.inl (Fin.natAdd g j)) = 0)
    (h' : ∀ j y, γ (matrix_linear_eq_lem_9940 g r (.inr (.inr j))) (matrix_linear_eq_lem_9940 g r (.inl y)) = 0) : artin_galois_mem_lem_1100 (c * γ) = artin_galois_mem_lem_1100 c * artin_galois_mem_lem_1100 γ := by
  ext x y
  have h1 : ∀ j, c (matrix_linear_eq_lem_9940 g r (.inl x)) (matrix_linear_eq_lem_9940 g r (.inr (.inl j))) = 0 := h x
  rw [abs_eq_zero_lem_142, Matrix.mul_apply, Matrix.mul_apply, ← (matrix_linear_eq_lem_9940 g r).sum_comp, Fintype.sum_sum_type,
    Fintype.sum_sum_type (α₁ := Fin r)]
  simp only [h1, h', zero_mul, mul_zero, Finset.sum_const_zero, add_zero, abs_eq_zero_lem_142]
def linear_recurrence_eq_lem_508 (x : AbelianHeightsNs14 g ℂ) : AbelianHeightsNs14 g ℂ := -J (Fin g) ℂ * xᵀ * J (Fin g) ℂ
theorem matrix_eq_lem_720 (x y : AbelianHeightsNs14 g ℂ) : linear_recurrence_eq_lem_508 (x * y) = linear_recurrence_eq_lem_508 y * linear_recurrence_eq_lem_508 x := by
  simp only [linear_recurrence_eq_lem_508, transpose_mul, Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg,
    ← Matrix.mul_assoc (J (Fin g) ℂ) (J (Fin g) ℂ), J_squared, Matrix.one_mul, neg_neg]
theorem matrix_eq_lem_2254 : linear_recurrence_eq_lem_508 (1 : AbelianHeightsNs14 g ℂ) = 1 := by
  rw [linear_recurrence_eq_lem_508, transpose_one, Matrix.mul_one, Matrix.neg_mul, J_squared, neg_neg]

theorem polynomial_rings_eq_lem_3388 : IsComplexAnalyticEqPred78 := by
  intro _ core_arithmetic_le_lem_6338 log_sum_prod_exists_lem g r Γ 𝒵 𝔫 τ C hn hΓ z hz h0
  obtain ⟨nd, p, hp⟩ := matrix_linear_eq_zero_lem_120 core_arithmetic_le_lem_6338 hn
  have ne : ∀ (x : artinGaloisDef_1040 g) (j : Fin r), matrix_linear_eq_lem_9940 g r (.inl x) ≠ .inl (Fin.natAdd g j) := fun x j h =>
    Sum.inl_ne_inr ((matrix_linear_eq_lem_9940 g r).injective (a₂ := .inr (.inl j)) h)
  have col : ∀ γ ∈ Γ, ∀ j i, complexAnalyticDef_30 ℂ γ i (.inl (Fin.natAdd g j)) = (1 : AbelianHeightsNs14 (g + r) ℂ) i (.inl (Fin.natAdd g j)) := by
    intro γ hγ j i
    have h1 := congrFun ((hΓ γ hγ).1 j) i
    rw [low, mulVec_single_one, col_apply, Pi.single_apply] at h1
    rw [complexAnalyticDef_30, map_apply, h1, one_apply, apply_ite (Int.cast : ℤ → ℂ), Int.cast_one, Int.cast_zero]
  have row : ∀ γ ∈ Γ, (∀ j y, complexAnalyticDef_30 ℂ γ (matrix_linear_eq_lem_9940 g r (.inr (.inr j))) (matrix_linear_eq_lem_9940 g r (.inl y)) = 0) ∧
      linear_recurrence_eq_lem_508 (artin_galois_mem_lem_1100 (complexAnalyticDef_30 ℂ γ)) * artin_galois_mem_lem_1100 (complexAnalyticDef_30 ℂ γ) = 1 := by
    intro γ hγ
    obtain ⟨-, γ₀, b, c, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := (log_sum_prod_exists_lem g r).2.2.1 γ (hΓ γ hγ).1
    refine ⟨fun j y => ?_, ?_⟩
    · rw [← matrix_linear_eq_lem_7666, core_arithmetic_exists_lem_182]
      simp [OptimalSubvarieties.toC, combinatorics_graph_eq_lem_20, core_arithmetic_eq_lem_17920]
    · rw [show artin_galois_mem_lem_1100 (complexAnalyticDef_30 ℂ γ) = complexAnalyticDef_30 ℂ γ₀ by rw [complexAnalyticDef_30, complexAnalyticDef_30, witt_subspace_eq_lem_336]; rfl, linear_recurrence_eq_lem_508, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc (complexAnalyticDef_30 ℂ γ₀)ᵀ, SymplecticGroup.mem_iff'.1 (matrix_mem_lem_60 ℂ γ₀), Matrix.neg_mul, J_squared, neg_neg]
  have sq := fun j i => polynomial_rings_ne_zero_lem_162 C 1 ((mvpoly_poly_eq_lem_2538 i (.inl (Fin.natAdd g j))).mul (mvpoly_poly_eq_lem_2538 i (.inl (Fin.natAdd g j))))
    fun z _ γ hγ => by
      have h1 : (z.1 * complexAnalyticDef_30 ℂ γ) i (.inl (Fin.natAdd g j)) = z.1 i (.inl (Fin.natAdd g j)) := by
        conv_rhs => rw [← Matrix.mul_one z.1]
        simp only [Matrix.mul_apply, col γ hγ]
      rw [h1]
  have pm : ∀ z ∈ 𝒵, ∀ γ ∈ Γ, artin_galois_mem_lem_1100 (z.1 * complexAnalyticDef_30 ℂ γ) = artin_galois_mem_lem_1100 z.1 * artin_galois_mem_lem_1100 (complexAnalyticDef_30 ℂ γ) := fun z hz γ hγ =>
    matrix_linear_eq_lem_5092 (fun x j => by
      have h1 := (sq j (matrix_linear_eq_lem_9940 g r (.inl x)) z hz).1
      rw [one_apply_ne (ne x j), mul_zero, mul_zero] at h1
      exact mul_self_eq_zero.1 h1) (row γ hγ).1
  have hp1 : PolynomialRingsNs1916 1 fun c : AbelianHeightsNs14 (g + r) ℂ => artin_galois_mem_lem_1100 c := fun i j => mvpoly_poly_eq_lem_2538 _ _
  have core_arithmetic_eq_lem_3242 : PolynomialRingsNs1916 1 fun c : AbelianHeightsNs14 (g + r) ℂ => linear_recurrence_eq_lem_508 (artin_galois_mem_lem_1100 c) :=
    ((matrix_eq_lem_70 _).mul (e' := 1) fun i j => hp1 j i).mul (matrix_eq_lem_70 _)
  have linear_recurrence_eq_lem_320 : ∀ y : AbelianHeightsNs14 g ℚ, (∀ a ∈ 𝔫, y * a = a * y) →
      artin_galois_mem_lem_1100 (z.2⁻¹ • z.1) * OptimalSubvarieties.toC y * linear_recurrence_eq_lem_508 (artin_galois_mem_lem_1100 (z.2⁻¹ • z.1)) = OptimalSubvarieties.toC y := fun y hy => by
    have h1 := polynomial_rings_eq_of_matrix_lem_48 C 1 ((hp1.mul (matrix_eq_lem_70 (OptimalSubvarieties.toC y))).mul core_arithmetic_eq_lem_3242) (fun z hz γ hγ => by
      rw [pm z hz γ hγ, matrix_eq_lem_720, Matrix.mul_assoc (artin_galois_mem_lem_1100 z.1), (hΓ γ hγ).2.1 y hy, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, Matrix.mul_assoc _ (artin_galois_mem_lem_1100 (complexAnalyticDef_30 ℂ γ)), mul_eq_one_comm.1 (row γ hγ).2, Matrix.mul_one]) hz h0
    rwa [inj_eq_lem_324, matrix_eq_lem_2254, Matrix.one_mul, Matrix.mul_one] at h1
  have linear_recurrence_eq_lem_844 : ∀ y : AbelianHeightsNs14 g ℂ, artin_galois_mem_lem_1100 (z.2⁻¹ • z.1) * p (linear_recurrence_eq_lem_508 (artin_galois_mem_lem_1100 (z.2⁻¹ • z.1)) * y * artin_galois_mem_lem_1100 (z.2⁻¹ • z.1)) *
      linear_recurrence_eq_lem_508 (artin_galois_mem_lem_1100 (z.2⁻¹ • z.1)) = p y := fun y => by
    have h1 := polynomial_rings_eq_of_matrix_lem_48 C 2 ((hp1.mul (((core_arithmetic_eq_lem_3242.mul (matrix_eq_lem_70 y)).mul hp1).matrix_linear_prop_of_mvpoly_poly_lem_16 p)).mul core_arithmetic_eq_lem_3242) (fun z hz γ hγ => by
      have core_arithmetic_le_lem_4728 := (row γ hγ).2
      have core_arithmetic_le_lem_2850 := mul_eq_one_comm.1 core_arithmetic_le_lem_4728
      have core_arithmetic_le_lem_3670 : artin_galois_mem_lem_1100 (complexAnalyticDef_30 ℂ γ⁻¹) = linear_recurrence_eq_lem_508 (artin_galois_mem_lem_1100 (complexAnalyticDef_30 ℂ γ)) := (left_inv_eq_right_inv core_arithmetic_le_lem_4728 (by
        rw [← matrix_linear_eq_lem_5092 (fun x j => by rw [col γ hγ, one_apply_ne (ne x j)]) (row _ (Γ.inv_mem hγ)).1, ← matrix_eq_lem_660,
          mul_inv_cancel, matrix_eq_lem_334, inj_eq_lem_324])).symm
      have f1 := (hΓ γ hγ).2.2
      have f2 := (hΓ _ (Γ.inv_mem hγ)).2.2
      rw [core_arithmetic_le_lem_3670, Matrix.inv_eq_right_inv core_arithmetic_le_lem_4728] at f2
      rw [Matrix.inv_eq_right_inv core_arithmetic_le_lem_2850] at f1
      rw [pm z hz γ hγ, matrix_eq_lem_720]
      generalize linear_recurrence_eq_lem_508 (artin_galois_mem_lem_1100 (complexAnalyticDef_30 ℂ γ)) = x' at *
      generalize artin_galois_mem_lem_1100 (complexAnalyticDef_30 ℂ γ) = x at *
      have e : ∀ Y, p (x' * Y * x) = x' * p Y * x := fun Y =>
        sub_eq_zero.1 (nd _ (sub_mem (hp _).1 (f2 _ (hp Y).1)) fun Z IsConvexMeasureExistsPred82 => by
          have t1 := (hp (x' * Y * x)).2 Z IsConvexMeasureExistsPred82
          have t2 := (hp Y).2 _ (f1 Z IsConvexMeasureExistsPred82)
          rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm] at t2
          simp only [Matrix.mul_sub, Matrix.sub_mul, trace_sub, Matrix.mul_assoc] at t1 t2 ⊢
          linear_combination t2 - t1)
      rw [show x' * linear_recurrence_eq_lem_508 (artin_galois_mem_lem_1100 z.1) * y * (artin_galois_mem_lem_1100 z.1 * x) = x' * (linear_recurrence_eq_lem_508 (artin_galois_mem_lem_1100 z.1) * y * artin_galois_mem_lem_1100 z.1) * x by
        simp only [Matrix.mul_assoc], e]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc x x', core_arithmetic_le_lem_2850, Matrix.one_mul]) hz h0
    rwa [inj_eq_lem_324, matrix_eq_lem_2254, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one] at h1
  have linear_recurrence_eq_lem_486 := linear_recurrence_eq_lem_320 1 fun a _ => by rw [Matrix.one_mul, Matrix.mul_one]
  rw [core_arithmetic_lt_lem_194, Matrix.mul_one] at linear_recurrence_eq_lem_486
  have linear_recurrence_eq_lem_500 := mul_eq_one_comm.1 linear_recurrence_eq_lem_486
  refine ⟨SymplecticGroup.mem_iff.2 ?_, fun j => ?_, fun y hy => ?_, fun a ha => ?_⟩
  · have h1 : PolynomialRingsNs1916 1 fun c : AbelianHeightsNs14 (g + r) ℂ => c := mvpoly_poly_eq_lem_2538
    have h2 := polynomial_rings_eq_of_matrix_lem_48 C 1 (F := fun c => c * J (Fin (g + r)) ℂ * cᵀ)
      ((h1.mul (matrix_eq_lem_70 _)).mul (e' := 1) fun i j => h1 j i) (fun z _ γ _ => by
        conv_rhs => rw [← SymplecticGroup.mem_iff.1 (matrix_mem_lem_60 ℂ γ)]
        simp only [transpose_mul, Matrix.mul_assoc]) hz h0
    rwa [transpose_one, Matrix.mul_one, Matrix.one_mul] at h2
  · have h1 := fun i => (sq j i z hz).2 h0
    have h2 := h1 (.inl (Fin.natAdd g j))
    rw [one_apply_eq, mul_self_eq_mul_self_iff] at h2
    generalize z.2⁻¹ • z.1 = c at h1 h2
    have h3 : ∀ i, i ≠ .inl (Fin.natAdd g j) → c i (.inl (Fin.natAdd g j)) = 0 := fun i hi => by
      have h4 := h1 i
      rw [one_apply_ne hi, mul_zero] at h4
      exact mul_self_eq_zero.1 h4
    refine h2.imp (fun h => funext fun i => ?_) fun h => funext fun i => ?_ <;>
    · by_cases hi : i = .inl (Fin.natAdd g j)
      · simp [low, hi, h]
      · simp [low, hi, h3 i hi]
  · conv_rhs => rw [← linear_recurrence_eq_lem_320 y hy, Matrix.mul_assoc, linear_recurrence_eq_lem_500, Matrix.mul_one]
  · have h1 := linear_recurrence_eq_lem_844 (artin_galois_mem_lem_1100 (z.2⁻¹ • z.1) * a * linear_recurrence_eq_lem_508 (artin_galois_mem_lem_1100 (z.2⁻¹ • z.1)))
    have h2 : p a = a := (sub_eq_zero.1 (nd _ (sub_mem ha (hp a).1) (hp a).2)).symm
    rw [Matrix.inv_eq_right_inv linear_recurrence_eq_lem_486]
    generalize linear_recurrence_eq_lem_508 (artin_galois_mem_lem_1100 (z.2⁻¹ • z.1)) = x' at *
    generalize artin_galois_mem_lem_1100 (z.2⁻¹ • z.1) = x at *
    rw [show x' * (x * a * x') * x = a by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc x' x, linear_recurrence_eq_lem_500, Matrix.one_mul, Matrix.mul_one], h2] at h1
    rw [h1]
    exact (hp _).1

end OptimalSubvarieties.MatrixLinearNs1428.CoreArithmeticNs3312
