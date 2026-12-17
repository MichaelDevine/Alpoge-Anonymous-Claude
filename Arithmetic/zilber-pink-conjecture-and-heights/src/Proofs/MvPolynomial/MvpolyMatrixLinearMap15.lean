import Proofs.MvPolynomial.MvpolyMatrixDetEq81
import Proofs.Matrix.MatrixSubmoduleLinearMapEq54
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_5475.aux_sym_8961
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

open MvPolynomial (eval)

section
variable {G : ℕ} {m n k : Type}
def Hom (e : ℕ) (F : AuxNs196 G ℂ → ℂ) : Prop :=
  ∃ Φ : MvPolynomial (aux_sym_8611 G × aux_sym_8611 G) ℂ, Φ.IsHomogeneous e ∧ ∀ c : AuxNs196 G ℂ, eval (fun x => c x.1 x.2) Φ = F c
theorem complex_lem_379 (a : ℂ) : Hom 0 fun _ : AuxNs196 G ℂ => a :=
  ⟨_, MvPolynomial.isHomogeneous_C _ a, fun _ => MvPolynomial.eval_C _⟩
theorem complex_lem_374 (i j : aux_sym_8611 G) : Hom 1 fun c : AuxNs196 G ℂ => c i j :=
  ⟨_, MvPolynomial.isHomogeneous_X _ (i, j), fun _ => MvPolynomial.eval_X _⟩
theorem Hom.mul {e e' : ℕ} {F F' : AuxNs196 G ℂ → ℂ} (h : Hom e F) (h' : Hom e' F') : Hom (e + e') fun c => F c * F' c :=
  let ⟨_, a, b⟩ := h
  let ⟨_, a', b'⟩ := h'
  ⟨_, a.mul a', fun c => by rw [map_mul, b, b']⟩
theorem aux_lem_8705 [Fintype m] {e : ℕ} {F : m → AuxNs196 G ℂ → ℂ} (h : ∀ i, Hom e (F i)) : Hom e fun c => ∑ i, F i c := by
  choose Φ a b using h
  exact ⟨_, MvPolynomial.IsHomogeneous.sum Finset.univ Φ e fun i _ => a i, fun c => by simp only [map_sum, b]⟩
def AuxNs5723 (e : ℕ) (F : AuxNs196 G ℂ → Matrix m n ℂ) : Prop := ∀ i j, Hom e fun c => F c i j
theorem complex_of_matrix_lem_3 (a : Matrix m n ℂ) : AuxNs5723 0 fun _ : AuxNs196 G ℂ => a := fun _ _ => complex_lem_379 _
theorem AuxNs5723.mul [Fintype n] {e e' : ℕ} {F : AuxNs196 G ℂ → Matrix m n ℂ} {F' : AuxNs196 G ℂ → Matrix n k ℂ} (h : AuxNs5723 e F)
    (h' : AuxNs5723 e' F') : AuxNs5723 (e + e') fun c => F c * F' c := fun i j => aux_lem_8705 fun l => (h i l).mul (h' l j)
theorem AuxNs5723.aux_sym_378 {e : ℕ} {F : AuxNs196 G ℂ → AuxNs196 g ℂ} (h : AuxNs5723 e F) (p : AuxNs196 g ℂ →ₗ[ℂ] AuxNs196 g ℂ) :
    AuxNs5723 e fun c => p (F c) := fun i j => by
  have h1 := aux_lem_8705 fun a : aux_sym_6975 g × aux_sym_6975 g => (h a.1 a.2).mul (complex_lem_379 (p (single a.1 a.2 1) i j))
  convert h1 using 2 with c
  beta_reduce
  rw [sum_eq_lem_953 p, Matrix.sum_apply]
  rfl
variable {Γ : Subgroup (aux_sym_5458 G)} {𝒵 : Set (AuxNs196 G ℂ × ℂ)}
theorem ne_zero_of_complex_lem_24 (C : aux_sym_584 Γ 𝒵) (e : ℕ) {F : AuxNs196 G ℂ → ℂ} (h : Hom (2 * e) F)
    (hi : ∀ z ∈ 𝒵, ∀ γ ∈ Γ, F (z.1 * aux_sym_2041 ℂ γ) = F z.1) :
    ∀ z ∈ 𝒵, F z.1 = z.2 ^ (2 * e) * F 1 ∧ (z.2 ≠ 0 → F (z.2⁻¹ • z.1) = F 1) := by
  obtain ⟨Φ, a, b⟩ := h
  intro z hz
  have h1 := C e Φ a (fun z hz γ hγ => by rw [b, b, hi z hz γ hγ]) z hz
  rw [b, b] at h1
  refine ⟨h1, fun h0 => ?_⟩
  rw [← b, show eval (fun x => (z.2⁻¹ • z.1) x.1 x.2) Φ = _ from aux_lem_5346 a z.2⁻¹ fun x => z.1 x.1 x.2, b, h1,
    ← mul_assoc, ← mul_pow, inv_mul_cancel₀ h0, one_pow, one_mul]
theorem eq_of_matrix_complex_lem_84 (C : aux_sym_584 Γ 𝒵) (e : ℕ) {F : AuxNs196 G ℂ → Matrix m n ℂ} (h : AuxNs5723 (2 * e) F)
    (hi : ∀ z ∈ 𝒵, ∀ γ ∈ Γ, F (z.1 * aux_sym_2041 ℂ γ) = F z.1) {z : AuxNs196 G ℂ × ℂ} (hz : z ∈ 𝒵) (h0 : z.2 ≠ 0) :
    F (z.2⁻¹ • z.1) = F 1 :=
  Matrix.ext fun i j => (ne_zero_of_complex_lem_24 C e (h i j) (fun z hz γ hγ => by rw [hi z hz γ hγ]) z hz).2 h0
end

theorem aux_eq_lem_5379 {R : Type} (A : AuxNs196 (g + r) R) (x y : aux_sym_6975 g) : aux_sym_8626 A x y = A (aux_sym_7858 g r (.inl x)) (aux_sym_7858 g r (.inl y)) := by
  rcases x with x | x <;> rcases y with y | y <;> rfl
theorem aux_eq_lem_6043 {c γ : AuxNs196 (g + r) ℂ} (h : ∀ x j, c (aux_sym_7858 g r (.inl x)) (.inl (Fin.natAdd g j)) = 0)
    (h' : ∀ j y, γ (aux_sym_7858 g r (.inr (.inr j))) (aux_sym_7858 g r (.inl y)) = 0) : aux_sym_8626 (c * γ) = aux_sym_8626 c * aux_sym_8626 γ := by
  ext x y
  have h1 : ∀ j, c (aux_sym_7858 g r (.inl x)) (aux_sym_7858 g r (.inr (.inl j))) = 0 := h x
  rw [aux_eq_lem_5379, Matrix.mul_apply, Matrix.mul_apply, ← (aux_sym_7858 g r).sum_comp, Fintype.sum_sum_type,
    Fintype.sum_sum_type (α₁ := Fin r)]
  simp only [h1, h', zero_mul, mul_zero, Finset.sum_const_zero, add_zero, aux_eq_lem_5379]
def aux_sym_5610 (x : AuxNs196 g ℂ) : AuxNs196 g ℂ := -J (Fin g) ℂ * xᵀ * J (Fin g) ℂ
theorem eq_of_complex_lem_240 (x y : AuxNs196 g ℂ) : aux_sym_5610 (x * y) = aux_sym_5610 y * aux_sym_5610 x := by
  simp only [aux_sym_5610, transpose_mul, Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg,
    ← Matrix.mul_assoc (J (Fin g) ℂ) (J (Fin g) ℂ), J_squared, Matrix.one_mul, neg_neg]
theorem complex_eq_lem_552 : aux_sym_5610 (1 : AuxNs196 g ℂ) = 1 := by
  rw [aux_sym_5610, transpose_one, Matrix.mul_one, Matrix.neg_mul, J_squared, neg_neg]

theorem aux_lem_15359 : auxDef_2863 := by
  intro _ aux_sym_10256 aux_sym_1112 g r Γ 𝒵 𝔫 τ C hn hΓ z hz h0
  obtain ⟨nd, p, hp⟩ := trace_linear_map_eq_zero_lem aux_sym_10256 hn
  have ne : ∀ (x : aux_sym_6975 g) (j : Fin r), aux_sym_7858 g r (.inl x) ≠ .inl (Fin.natAdd g j) := fun x j h =>
    Sum.inl_ne_inr ((aux_sym_7858 g r).injective (a₂ := .inr (.inl j)) h)
  have col : ∀ γ ∈ Γ, ∀ j i, aux_sym_2041 ℂ γ i (.inl (Fin.natAdd g j)) = (1 : AuxNs196 (g + r) ℂ) i (.inl (Fin.natAdd g j)) := by
    intro γ hγ j i
    have h1 := congrFun ((hΓ γ hγ).1 j) i
    rw [low, mulVec_single_one, col_apply, Pi.single_apply] at h1
    rw [aux_sym_2041, map_apply, h1, one_apply, apply_ite (Int.cast : ℤ → ℂ), Int.cast_one, Int.cast_zero]
  have row : ∀ γ ∈ Γ, (∀ j y, aux_sym_2041 ℂ γ (aux_sym_7858 g r (.inr (.inr j))) (aux_sym_7858 g r (.inl y)) = 0) ∧
      aux_sym_5610 (aux_sym_8626 (aux_sym_2041 ℂ γ)) * aux_sym_8626 (aux_sym_2041 ℂ γ) = 1 := by
    intro γ hγ
    obtain ⟨-, γ₀, b, c, aux_sym_1323, aux_sym_1492⟩ := (aux_sym_1112 g r).2.2.1 γ (hΓ γ hγ).1
    refine ⟨fun j y => ?_, ?_⟩
    · rw [← complex_eq_lem_409, aux_sym_1492]
      simp [aux_sym_2832.toC, aux_sym_175, aux_sym_7739]
    · rw [show aux_sym_8626 (aux_sym_2041 ℂ γ) = aux_sym_2041 ℂ γ₀ by rw [aux_sym_2041, aux_sym_2041, aux_sym_1323]; rfl, aux_sym_5610, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc (aux_sym_2041 ℂ γ₀)ᵀ, SymplecticGroup.mem_iff'.1 (aux_mem_lem_669 ℂ γ₀), Matrix.neg_mul, J_squared, neg_neg]
  have sq := fun j i => ne_zero_of_complex_lem_24 C 1 ((complex_lem_374 i (.inl (Fin.natAdd g j))).mul (complex_lem_374 i (.inl (Fin.natAdd g j))))
    fun z _ γ hγ => by
      have h1 : (z.1 * aux_sym_2041 ℂ γ) i (.inl (Fin.natAdd g j)) = z.1 i (.inl (Fin.natAdd g j)) := by
        conv_rhs => rw [← Matrix.mul_one z.1]
        simp only [Matrix.mul_apply, col γ hγ]
      rw [h1]
  have pm : ∀ z ∈ 𝒵, ∀ γ ∈ Γ, aux_sym_8626 (z.1 * aux_sym_2041 ℂ γ) = aux_sym_8626 z.1 * aux_sym_8626 (aux_sym_2041 ℂ γ) := fun z hz γ hγ =>
    aux_eq_lem_6043 (fun x j => by
      have h1 := (sq j (aux_sym_7858 g r (.inl x)) z hz).1
      rw [one_apply_ne (ne x j), mul_zero, mul_zero] at h1
      exact mul_self_eq_zero.1 h1) (row γ hγ).1
  have hp1 : AuxNs5723 1 fun c : AuxNs196 (g + r) ℂ => aux_sym_8626 c := fun i j => complex_lem_374 _ _
  have aux_sym_1538 : AuxNs5723 1 fun c : AuxNs196 (g + r) ℂ => aux_sym_5610 (aux_sym_8626 c) :=
    ((complex_of_matrix_lem_3 _).mul (e' := 1) fun i j => hp1 j i).mul (complex_of_matrix_lem_3 _)
  have aux_sym_3657 : ∀ y : AuxNs196 g ℚ, (∀ a ∈ 𝔫, y * a = a * y) →
      aux_sym_8626 (z.2⁻¹ • z.1) * aux_sym_2832.toC y * aux_sym_5610 (aux_sym_8626 (z.2⁻¹ • z.1)) = aux_sym_2832.toC y := fun y hy => by
    have h1 := eq_of_matrix_complex_lem_84 C 1 ((hp1.mul (complex_of_matrix_lem_3 (aux_sym_2832.toC y))).mul aux_sym_1538) (fun z hz γ hγ => by
      rw [pm z hz γ hγ, eq_of_complex_lem_240, Matrix.mul_assoc (aux_sym_8626 z.1), (hΓ γ hγ).2.1 y hy, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, Matrix.mul_assoc _ (aux_sym_8626 (aux_sym_2041 ℂ γ)), mul_eq_one_comm.1 (row γ hγ).2, Matrix.mul_one]) hz h0
    rwa [aux_eq_lem_10130, complex_eq_lem_552, Matrix.one_mul, Matrix.mul_one] at h1
  have aux_sym_9236 : ∀ y : AuxNs196 g ℂ, aux_sym_8626 (z.2⁻¹ • z.1) * p (aux_sym_5610 (aux_sym_8626 (z.2⁻¹ • z.1)) * y * aux_sym_8626 (z.2⁻¹ • z.1)) *
      aux_sym_5610 (aux_sym_8626 (z.2⁻¹ • z.1)) = p y := fun y => by
    have h1 := eq_of_matrix_complex_lem_84 C 2 ((hp1.mul (((aux_sym_1538.mul (complex_of_matrix_lem_3 y)).mul hp1).aux_sym_378 p)).mul aux_sym_1538) (fun z hz γ hγ => by
      have aux_sym_7635 := (row γ hγ).2
      have aux_sym_4725 := mul_eq_one_comm.1 aux_sym_7635
      have aux_sym_5959 : aux_sym_8626 (aux_sym_2041 ℂ γ⁻¹) = aux_sym_5610 (aux_sym_8626 (aux_sym_2041 ℂ γ)) := (left_inv_eq_right_inv aux_sym_7635 (by
        rw [← aux_eq_lem_6043 (fun x j => by rw [col γ hγ, one_apply_ne (ne x j)]) (row _ (Γ.inv_mem hγ)).1, ← aux_eq_lem_3513,
          mul_inv_cancel, aux_eq_lem_1694, aux_eq_lem_10130])).symm
      have f1 := (hΓ γ hγ).2.2
      have f2 := (hΓ _ (Γ.inv_mem hγ)).2.2
      rw [aux_sym_5959, Matrix.inv_eq_right_inv aux_sym_7635] at f2
      rw [Matrix.inv_eq_right_inv aux_sym_4725] at f1
      rw [pm z hz γ hγ, eq_of_complex_lem_240]
      generalize aux_sym_5610 (aux_sym_8626 (aux_sym_2041 ℂ γ)) = x' at *
      generalize aux_sym_8626 (aux_sym_2041 ℂ γ) = x at *
      have e : ∀ Y, p (x' * Y * x) = x' * p Y * x := fun Y =>
        sub_eq_zero.1 (nd _ (sub_mem (hp _).1 (f2 _ (hp Y).1)) fun Z aux_sym_5944 => by
          have t1 := (hp (x' * Y * x)).2 Z aux_sym_5944
          have t2 := (hp Y).2 _ (f1 Z aux_sym_5944)
          rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm] at t2
          simp only [Matrix.mul_sub, Matrix.sub_mul, trace_sub, Matrix.mul_assoc] at t1 t2 ⊢
          linear_combination t2 - t1)
      rw [show x' * aux_sym_5610 (aux_sym_8626 z.1) * y * (aux_sym_8626 z.1 * x) = x' * (aux_sym_5610 (aux_sym_8626 z.1) * y * aux_sym_8626 z.1) * x by
        simp only [Matrix.mul_assoc], e]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc x x', aux_sym_4725, Matrix.one_mul]) hz h0
    rwa [aux_eq_lem_10130, complex_eq_lem_552, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one] at h1
  have aux_sym_5336 := aux_sym_3657 1 fun a _ => by rw [Matrix.one_mul, Matrix.mul_one]
  rw [aux_eq_lem_3985, Matrix.mul_one] at aux_sym_5336
  have aux_sym_5555 := mul_eq_one_comm.1 aux_sym_5336
  refine ⟨SymplecticGroup.mem_iff.2 ?_, fun j => ?_, fun y hy => ?_, fun a ha => ?_⟩
  · have h1 : AuxNs5723 1 fun c : AuxNs196 (g + r) ℂ => c := complex_lem_374
    have h2 := eq_of_matrix_complex_lem_84 C 1 (F := fun c => c * J (Fin (g + r)) ℂ * cᵀ)
      ((h1.mul (complex_of_matrix_lem_3 _)).mul (e' := 1) fun i j => h1 j i) (fun z _ γ _ => by
        conv_rhs => rw [← SymplecticGroup.mem_iff.1 (aux_mem_lem_669 ℂ γ)]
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
  · conv_rhs => rw [← aux_sym_3657 y hy, Matrix.mul_assoc, aux_sym_5555, Matrix.mul_one]
  · have h1 := aux_sym_9236 (aux_sym_8626 (z.2⁻¹ • z.1) * a * aux_sym_5610 (aux_sym_8626 (z.2⁻¹ • z.1)))
    have h2 : p a = a := (sub_eq_zero.1 (nd _ (sub_mem ha (hp a).1) (hp a).2)).symm
    rw [Matrix.inv_eq_right_inv aux_sym_5336]
    generalize aux_sym_5610 (aux_sym_8626 (z.2⁻¹ • z.1)) = x' at *
    generalize aux_sym_8626 (z.2⁻¹ • z.1) = x at *
    rw [show x' * (x * a * x') * x = a by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc x' x, aux_sym_5555, Matrix.one_mul, Matrix.mul_one], h2] at h1
    rw [h1]
    exact (hp _).1

end aux_sym_2832.aux_sym_5475.aux_sym_8961
