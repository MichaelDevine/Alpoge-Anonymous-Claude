import Mathlib
import Proofs.MvPolynomial.MvpolyPolyIdeal13

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422

open UpperHalfPlane Metric

noncomputable section

def aux_sym_2758 (u : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * u)

def AuxNs14 : Set ℂ := {u | 0 < u.im}

def R : Set ℂ := {u | 0 ≤ u.re ∧ u.re ≤ 1 ∧ 1 ≤ u.im}

def aux_sym_5590 (z : ℂ) : ℂ := aux_sym_8934 (UpperHalfPlane.ofComplex z)

def aux_sym_3524 {n : ℕ} (z : Fin n → ℂ) : Fin n → ℂ := fun k => aux_sym_5590 (z k)

def aux_sym_905 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (l : ℕ) (f : ℂ → F) (ζ : ℂ) : F :=
  ((l.factorial : ℂ)⁻¹) • iteratedDeriv l f ζ

structure AuxStruct203 (n : ℕ) where
  e : Fin n → ℕ
  φ : Fin n → ℂ → ℂ
  B : ℝ
  aux_sym_3129 : ℝ
  diff : ∀ k, DifferentiableOn ℂ (φ k) (ball 0 1)
  bound : ∀ k, ∀ q ∈ ball (0 : ℂ) 1, ‖φ k q‖ ≤ B
  fld_2935 : 0 < aux_sym_3129
  complex_dist_fld : ∀ k, ∀ q ∈ ball (0 : ℂ) 1, aux_sym_3129 ≤ (φ k q).im

def AuxStruct203.β {n : ℕ} (P : AuxStruct203 n) (u : ℂ) : Fin n → ℂ :=
  fun k => (P.e k : ℂ) * u + P.φ k (aux_sym_2758 u)

def mvpolyComplexFinsetDef_5 {n : ℕ} (G : Finset (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {x | ∀ F ∈ G, MvPolynomial.eval x F = 0}

structure AuxStruct209 (n : ℕ) where
  G : Finset (MvPolynomial (Fin n) ℂ)
  S : Finset (Fin n)
  c : Fin n → ℂ
  poly_complex_fld : Fin n → Fin n → Polynomial (Polynomial ℂ)
  const : ∀ k, k ∉ S → ∀ x ∈ mvpolyComplexFinsetDef_5 G, x k = c k
  fld_1863 : ∀ i ∈ S, ∀ k ∈ S, poly_complex_fld i k ≠ 0
  poly_fld : ∀ i ∈ S, ∀ k ∈ S, ∀ x ∈ mvpolyComplexFinsetDef_5 G, Polynomial.evalEval (x i) (x k) (poly_complex_fld i k) = 0
  fibre : ∀ i ∈ S, ∀ a : ℂ, {x | x ∈ mvpolyComplexFinsetDef_5 G ∧ x i = a}.Finite

def AuxStruct209.V {n : ℕ} (C : AuxStruct209 n) : Set (Fin n → ℂ) := mvpolyComplexFinsetDef_5 C.G

def Over {n : ℕ} (P : AuxStruct203 n) (C : AuxStruct209 n) : Prop :=
  (∀ u ∈ AuxNs14, aux_sym_3524 (P.β u) ∈ C.V) ∧
    (∀ k, k ∉ C.S → P.e k = 0 ∧ ∃ z : ℂ, ∀ u ∈ AuxNs14, P.β u k = z) ∧
      ∀ k ∈ C.S, ¬ ∃ z : ℂ, ∀ u ∈ AuxNs14, P.β u k = z

def mvpolyComplexFinsetDef_6 {n : ℕ} (f : ℂ → Fin n → ℂ) (S : Finset (Fin n)) : Prop :=
  ∀ Q : MvPolynomial S ℂ, (∀ u ∈ AuxNs14, MvPolynomial.eval (fun k : S => f u k) Q = 0) → Q = 0

def Indep {n : ℕ} (P : AuxStruct203 n) (S : Finset (Fin n)) : Prop := mvpolyComplexFinsetDef_6 P.β S

def matrixDetComplexDef_46 (g : Matrix (Fin 2) (Fin 2) ℤ) (z w : ℂ) : Prop :=
  0 < g.det ∧ (g 0 0 : ℂ) * z + (g 0 1 : ℂ) = w * ((g 1 0 : ℂ) * z + (g 1 1 : ℂ))

def aux_sym_371 {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) (U : Set ℂ) : Prop :=
  ∃ (t : ℂ → ℂ) (ch : (a : ι) → ℂ → κ a → ℂ),
    (∀ u ∈ U, ‖t u‖ ≤ r) ∧
      (∀ a, DifferentiableOn ℂ (ch a) (ball 0 1)) ∧
        (∀ a, ∀ q ∈ ball (0 : ℂ) 1, ‖ch a q‖ ≤ 2) ∧
          (∀ a, ‖ch a 0‖ = 1) ∧
            ∀ u ∈ U, ∀ a, ∃ l : ℂ, ‖l • c a u - ch a (t u)‖ ≤ η

def AuxNs2555 {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) (U : Set ℂ) (N : ℝ) : Prop :=
  ∃ (m : ℕ) (W : Fin m → Set ℂ), (m : ℝ) ≤ N ∧ U ⊆ ⋃ j, W j ∧
    ∀ j, aux_sym_371 c r η (W j) ∨ (W j).Subsingleton

def complexDef_32 : Prop :=
  ∀ (ι : Type) [Fintype ι] (κ : ι → Type) [∀ a, Fintype (κ a)] (c : (a : ι) → ℂ → κ a → ℂ)
    (r r' η η' : ℝ) (U U' : Set ℂ), r ≤ r' → η ≤ η' → U' ⊆ U → aux_sym_371 c r η U → aux_sym_371 c r' η' U'

def complexDef_323 : Prop :=
  ∀ (ι : Type) [Fintype ι] (κ : ι → Type) [∀ a, Fintype (κ a)] (c : (a : ι) → ℂ → κ a → ℂ)
    (r r' η η' : ℝ) (U U' : Set ℂ) (N N' : ℝ), r ≤ r' → η ≤ η' → U' ⊆ U → N ≤ N' →
      AuxNs2555 c r η U N → AuxNs2555 c r' η' U' N'

def complexDef_593 : Prop :=
  ∀ (ι : Type) [Fintype ι] (κ : ι → Type) [∀ a, Fintype (κ a)] (c : (a : ι) → ℂ → κ a → ℂ)
    (r η : ℝ) (U U' : Set ℂ) (N N' : ℝ), AuxNs2555 c r η U N → AuxNs2555 c r η U' N' →
      AuxNs2555 c r η (U ∪ U') (N + N')

def complexIUnionSumDef : Prop :=
  ∀ (ι : Type) [Fintype ι] (κ : ι → Type) [∀ a, Fintype (κ a)] (c : (a : ι) → ℂ → κ a → ℂ)
    (r η : ℝ) (m : ℕ) (U : Fin m → Set ℂ) (N : Fin m → ℝ), (∀ j, AuxNs2555 c r η (U j) (N j)) →
      AuxNs2555 c r η (⋃ j, U j) (∑ j, N j)

def aux_sym_1354 (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℂ) : ℂ :=
  ((g 0 0 : ℂ) * z + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * z + (g 1 1 : ℂ))

def aux_sym_47 {n : ℕ} (γ : Fin n → Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : Fin n → ℂ) : Fin n → ℂ :=
  fun k => aux_sym_1354 (γ k) (z k)

def AuxNs297 {n : ℕ} (N : ℕ) (x : Fin n → ℂ) (i k : Fin n) : Prop :=
  complexDef_349 N (x i) (x k) ∧ (i = k → 2 ≤ N)

def mvpolyIdealComplexDef_21 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K))
    (i k i' k' : Fin n) (X : ℝ) : Set (Fin n → ℂ) :=
  {x | x ∈ mvpolyIdealComplexDef_50 p ∧ ∃ N N' : ℕ, (N : ℝ) ≤ X ∧ (N' : ℝ) ≤ X ∧ AuxNs297 N x i k ∧ AuxNs297 N' x i' k'}

def mvpolyIdealAlgHomDef_14 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (T : Finset (Fin n))
    (p : Ideal (MvPolynomial (Fin n) K)) : Prop :=
  (∀ i ∈ T, ∀ c : ℂ, complexDef_637 c → ∃ x ∈ aux_sym_2823 p, algebraMap K ℂ (x i) ≠ c) ∧
    ∀ i ∈ T, ∀ k ∈ T, ∀ N : ℕ, i ≠ k →
      ∃ x ∈ aux_sym_2823 p, ¬ complexDef_349 N (algebraMap K ℂ (x i)) (algebraMap K ℂ (x k))

def auxDef_12337 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ) (p : Ideal (MvPolynomial (Fin n) K)),
    p.IsPrime → ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1 →
      ∀ i k i' k' : Fin n, s(i, k) ≠ s(i', k') → mvpolyIdealAlgHomDef_14 {i, k, i', k'} p → ∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
          (mvpolyIdealComplexDef_21 p i k i' k' X).Finite ∧ ((mvpolyIdealComplexDef_21 p i k i' k' X).ncard : ℝ) ≤ C * X ^ ε

def aux_sym_2277 : Prop :=
  ∀ B : ℕ, ∃ κ : ℝ, 1 ≤ κ ∧ ∀ A : ℝ, 1 ≤ A → aux_sym_8266.numberFieldFinrankDef_51 A B → ∃ c : ℝ, 1 ≤ c ∧
    ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F →
      (∀ (x y : ℂ) (N : ℕ), x ∈ F → y ∈ F → ¬ complexDef_637 x → complexDef_349 N x y →
          (N : ℝ) ≤ c * (Module.finrank ℚ F : ℝ) ^ κ) ∧
        ∀ x : ℂ, x ∈ F → complexDef_637 x →
          ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ c * (Module.finrank ℚ F : ℝ) ^ κ ∧ complexDef_349 N x x

theorem norm_eq_lem_101 (u : ℂ) : ‖aux_sym_2758 u‖ = Real.exp (-2 * Real.pi * u.im) := by
  unfold aux_sym_2758
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem eq_of_complex_lem_853 (u : ℂ) : aux_sym_2758 (u + 1) = aux_sym_2758 u := by
  unfold aux_sym_2758
  rw [mul_add, Complex.exp_add, mul_one, Complex.exp_two_pi_mul_I, mul_one]

theorem eq_of_complex_lem_73 (u : ℂ) : aux_sym_2758 u = Function.Periodic.qParam 1 u := by
  unfold aux_sym_2758 Function.Periodic.qParam
  congr 1
  push_cast
  ring

theorem complex_mem_lem_18 : Complex.I ∈ R := by
  simp [R]

theorem aux_subset_lem_185 : R ⊆ AuxNs14 := fun u hu => by
  have h : 1 ≤ u.im := hu.2.2
  show 0 < u.im
  linarith

theorem complex_eq_lem_22 (τ : ℍ) : aux_sym_5590 (τ : ℂ) = aux_sym_8934 τ := by
  unfold aux_sym_5590
  rw [UpperHalfPlane.ofComplex_apply]

theorem norm_iff_of_complex_lem_3 {ι : Type} [Fintype ι] (v : ι → ℂ) {C : ℝ} (hC : 0 ≤ C) :
    ‖v‖ ≤ C ↔ ∀ k, ‖v k‖ ≤ C :=
  pi_norm_le_iff_of_nonneg hC

theorem AuxStruct203.eq_of_complex_lem_184 {n : ℕ} (P : AuxStruct203 n) (u : ℂ) (k : Fin n) :
    P.β (u + 1) k = P.β u k + P.e k := by
  simp only [AuxStruct203.β, eq_of_complex_lem_853]
  ring

def AuxStruct203.complexDef_84 (n : ℕ) : AuxStruct203 n where
  e := fun _ => 0
  φ := fun _ _ => Complex.I
  B := 1
  aux_sym_3129 := 1
  diff := fun _ => differentiableOn_const _
  bound := fun _ _ _ => by simp
  fld_2935 := one_pos
  complex_dist_fld := fun _ _ _ => by simp

instance (n : ℕ) : Inhabited (AuxStruct203 n) := ⟨AuxStruct203.complexDef_84 n⟩

theorem of_complex_lem_72 (z : ℂ) : matrixDetComplexDef_46 1 z z := by
  refine ⟨by simp, ?_⟩
  simp

theorem AuxNs297.aux_sym_95 {n : ℕ} {N : ℕ} {x : Fin n → ℂ} {i k : Fin n} (h : AuxNs297 N x i k) : 1 ≤ N := by
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · subst h0
    exact absurd h.1 (of_complex_lem_649 _ _)
  · exact h0

theorem of_complex_lem_912 {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) {U : Set ℂ} (hU : U.Subsingleton) : AuxNs2555 c r η U 1 :=
  ⟨1, fun _ => U, by simp, fun u hu => Set.mem_iUnion.2 ⟨0, hu⟩, fun _ => Or.inr hU⟩

theorem of_complex_lem_819 {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) : AuxNs2555 c r η ∅ 0 :=
  ⟨0, Fin.elim0, by simp, Set.empty_subset _, fun j => Fin.elim0 j⟩

theorem alg_hom_complex_mem_of_mvpoly_lem_2 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K))
    (x : Fin n → K) (hx : x ∈ aux_sym_2823 p) : (fun k => algebraMap K ℂ (x k)) ∈ mvpolyIdealComplexDef_50 p := by
  intro F hF
  have h := hx F hF
  have : MvPolynomial.aeval (fun k => algebraMap K ℂ (x k)) F = algebraMap K ℂ (MvPolynomial.eval x F) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left]
    rfl
  rw [this, h, map_zero]

end

end aux_sym_1422
