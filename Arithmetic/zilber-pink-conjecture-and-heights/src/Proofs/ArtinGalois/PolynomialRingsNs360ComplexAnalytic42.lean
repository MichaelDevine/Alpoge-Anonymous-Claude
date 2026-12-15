import Mathlib
import Proofs.PolynomialRings.PolynomialRingsNs360AlgebraicNumbers

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360

open UpperHalfPlane Metric

noncomputable section

def complexAnalyticDef_42 (u : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * u)

def MatrixLinearNs4 : Set ℂ := {u | 0 < u.im}

def R : Set ℂ := {u | 0 ≤ u.re ∧ u.re ≤ 1 ∧ 1 ≤ u.im}

def artinGaloisDef_834 (z : ℂ) : ℂ := discrDef_12 (UpperHalfPlane.ofComplex z)

def artinGaloisDef_534 {n : ℕ} (z : Fin n → ℂ) : Fin n → ℂ := fun k => artinGaloisDef_834 (z k)

def artinGaloisDef_152 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (l : ℕ) (f : ℂ → F) (ζ : ℂ) : F :=
  ((l.factorial : ℂ)⁻¹) • iteratedDeriv l f ζ

structure ArtinGaloisNs1844 (n : ℕ) where
  e : Fin n → ℕ
  φ : Fin n → ℂ → ℂ
  B : ℝ
  sumDef_200 : ℝ
  diff : ∀ k, DifferentiableOn ℂ (φ k) (ball 0 1)
  bound : ∀ k, ∀ q ∈ ball (0 : ℂ) 1, ‖φ k q‖ ≤ B
  val_fld_6608 : 0 < sumDef_200
  prop_fld_328 : ∀ k, ∀ q ∈ ball (0 : ℂ) 1, sumDef_200 ≤ (φ k q).im

def ArtinGaloisNs1844.β {n : ℕ} (P : ArtinGaloisNs1844 n) (u : ℂ) : Fin n → ℂ :=
  fun k => (P.e k : ℂ) * u + P.φ k (complexAnalyticDef_42 u)

def IsMvpolyPolyAbsEqZeroPred2 {n : ℕ} (G : Finset (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {x | ∀ F ∈ G, MvPolynomial.eval x F = 0}

structure CoreArithmeticNs2430 (n : ℕ) where
  G : Finset (MvPolynomial (Fin n) ℂ)
  S : Finset (Fin n)
  c : Fin n → ℂ
  poly_fld_2 : Fin n → Fin n → Polynomial (Polynomial ℂ)
  const : ∀ k, k ∉ S → ∀ x ∈ IsMvpolyPolyAbsEqZeroPred2 G, x k = c k
  prop_fld_1472 : ∀ i ∈ S, ∀ k ∈ S, poly_fld_2 i k ≠ 0
  poly_eq_zero_fld : ∀ i ∈ S, ∀ k ∈ S, ∀ x ∈ IsMvpolyPolyAbsEqZeroPred2 G, Polynomial.evalEval (x i) (x k) (poly_fld_2 i k) = 0
  fibre : ∀ i ∈ S, ∀ a : ℂ, {x | x ∈ IsMvpolyPolyAbsEqZeroPred2 G ∧ x i = a}.Finite

def CoreArithmeticNs2430.V {n : ℕ} (C : CoreArithmeticNs2430 n) : Set (Fin n → ℂ) := IsMvpolyPolyAbsEqZeroPred2 C.G

def Over {n : ℕ} (P : ArtinGaloisNs1844 n) (C : CoreArithmeticNs2430 n) : Prop :=
  (∀ u ∈ MatrixLinearNs4, artinGaloisDef_534 (P.β u) ∈ C.V) ∧
    (∀ k, k ∉ C.S → P.e k = 0 ∧ ∃ z : ℂ, ∀ u ∈ MatrixLinearNs4, P.β u k = z) ∧
      ∀ k ∈ C.S, ¬ ∃ z : ℂ, ∀ u ∈ MatrixLinearNs4, P.β u k = z

def IsMvpolyPolyEqZeroPred12 {n : ℕ} (f : ℂ → Fin n → ℂ) (S : Finset (Fin n)) : Prop :=
  ∀ Q : MvPolynomial S ℂ, (∀ u ∈ MatrixLinearNs4, MvPolynomial.eval (fun k : S => f u k) Q = 0) → Q = 0

def Indep {n : ℕ} (P : ArtinGaloisNs1844 n) (S : Finset (Fin n)) : Prop := IsMvpolyPolyEqZeroPred12 P.β S

def IsDetMatrixLtPred (g : Matrix (Fin 2) (Fin 2) ℤ) (z w : ℂ) : Prop :=
  0 < g.det ∧ (g 0 0 : ℂ) * z + (g 0 1 : ℂ) = w * ((g 1 0 : ℂ) * z + (g 1 1 : ℂ))

def WittSubspaceNs76 {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) (U : Set ℂ) : Prop :=
  ∃ (t : ℂ → ℂ) (ch : (a : ι) → ℂ → κ a → ℂ),
    (∀ u ∈ U, ‖t u‖ ≤ r) ∧
      (∀ a, DifferentiableOn ℂ (ch a) (ball 0 1)) ∧
        (∀ a, ∀ q ∈ ball (0 : ℂ) 1, ‖ch a q‖ ≤ 2) ∧
          (∀ a, ‖ch a 0‖ = 1) ∧
            ∀ u ∈ U, ∀ a, ∃ l : ℂ, ‖l • c a u - ch a (t u)‖ ≤ η

def CoreArithmeticNs1474 {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) (U : Set ℂ) (N : ℝ) : Prop :=
  ∃ (m : ℕ) (W : Fin m → Set ℂ), (m : ℝ) ≤ N ∧ U ⊆ ⋃ j, W j ∧
    ∀ j, WittSubspaceNs76 c r η (W j) ∨ (W j).Subsingleton

def ArtinGaloisStruct28 : Prop :=
  ∀ (ι : Type) [Fintype ι] (κ : ι → Type) [∀ a, Fintype (κ a)] (c : (a : ι) → ℂ → κ a → ℂ)
    (r r' η η' : ℝ) (U U' : Set ℂ), r ≤ r' → η ≤ η' → U' ⊆ U → WittSubspaceNs76 c r η U → WittSubspaceNs76 c r' η' U'

def ArtinGaloisStruct352 : Prop :=
  ∀ (ι : Type) [Fintype ι] (κ : ι → Type) [∀ a, Fintype (κ a)] (c : (a : ι) → ℂ → κ a → ℂ)
    (r r' η η' : ℝ) (U U' : Set ℂ) (N N' : ℝ), r ≤ r' → η ≤ η' → U' ⊆ U → N ≤ N' →
      CoreArithmeticNs1474 c r η U N → CoreArithmeticNs1474 c r' η' U' N'

def ArtinGaloisStruct608 : Prop :=
  ∀ (ι : Type) [Fintype ι] (κ : ι → Type) [∀ a, Fintype (κ a)] (c : (a : ι) → ℂ → κ a → ℂ)
    (r η : ℝ) (U U' : Set ℂ) (N N' : ℝ), CoreArithmeticNs1474 c r η U N → CoreArithmeticNs1474 c r η U' N' →
      CoreArithmeticNs1474 c r η (U ∪ U') (N + N')

def MatrixSumStruct4 : Prop :=
  ∀ (ι : Type) [Fintype ι] (κ : ι → Type) [∀ a, Fintype (κ a)] (c : (a : ι) → ℂ → κ a → ℂ)
    (r η : ℝ) (m : ℕ) (U : Fin m → Set ℂ) (N : Fin m → ℝ), (∀ j, CoreArithmeticNs1474 c r η (U j) (N j)) →
      CoreArithmeticNs1474 c r η (⋃ j, U j) (∑ j, N j)

def artin_galois_eq_zero_of_mvpoly_poly_lem_20 (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℂ) : ℂ :=
  ((g 0 0 : ℂ) * z + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * z + (g 1 1 : ℂ))

def arithmeticAction {n : ℕ} (γ : Fin n → Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : Fin n → ℂ) : Fin n → ℂ :=
  fun k => artin_galois_eq_zero_of_mvpoly_poly_lem_20 (γ k) (z k)

def MatrixLinearNs100 {n : ℕ} (N : ℕ) (x : Fin n → ℂ) (i k : Fin n) : Prop :=
  IsPolynomialRingsExistsPred266 N (x i) (x k) ∧ (i = k → 2 ≤ N)

def mvpolyPolyDef_448 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K))
    (i k i' k' : Fin n) (X : ℝ) : Set (Fin n → ℂ) :=
  {x | x ∈ mvpolyPolyDef_1024 p ∧ ∃ N N' : ℕ, (N : ℝ) ≤ X ∧ (N' : ℝ) ≤ X ∧ MatrixLinearNs100 N x i k ∧ MatrixLinearNs100 N' x i' k'}

def IsMvpolyPolyPropPred132 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (T : Finset (Fin n))
    (p : Ideal (MvPolynomial (Fin n) K)) : Prop :=
  (∀ i ∈ T, ∀ c : ℂ, IsCM c → ∃ x ∈ IsMvpolyPolyIdealEqZeroPred6 p, algebraMap K ℂ (x i) ≠ c) ∧
    ∀ i ∈ T, ∀ k ∈ T, ∀ N : ℕ, i ≠ k →
      ∃ x ∈ IsMvpolyPolyIdealEqZeroPred6 p, ¬ IsPolynomialRingsExistsPred266 N (algebraMap K ℂ (x i)) (algebraMap K ℂ (x k))

def MvpolyPolyIdealStruct166 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ) (p : Ideal (MvPolynomial (Fin n) K)),
    p.IsPrime → ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1 →
      ∀ i k i' k' : Fin n, s(i, k) ≠ s(i', k') → IsMvpolyPolyPropPred132 {i, k, i', k'} p → ∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
          (mvpolyPolyDef_448 p i k i' k' X).Finite ∧ ((mvpolyPolyDef_448 p i k i' k' X).ncard : ℝ) ≤ C * X ^ ε

def IsFinrankExistsPred28 : Prop :=
  ∀ B : ℕ, ∃ κ : ℝ, 1 ≤ κ ∧ ∀ A : ℝ, 1 ≤ A → AbelianHeightsNs446.FinrankStruct54 A B → ∃ c : ℝ, 1 ≤ c ∧
    ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F →
      (∀ (x y : ℂ) (N : ℕ), x ∈ F → y ∈ F → ¬ IsCM x → IsPolynomialRingsExistsPred266 N x y →
          (N : ℝ) ≤ c * (Module.finrank ℚ F : ℝ) ^ κ) ∧
        ∀ x : ℂ, x ∈ F → IsCM x →
          ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ c * (Module.finrank ℚ F : ℝ) ^ κ ∧ IsPolynomialRingsExistsPred266 N x x

theorem exp_norm_eq_lem_42 (u : ℂ) : ‖complexAnalyticDef_42 u‖ = Real.exp (-2 * Real.pi * u.im) := by
  unfold complexAnalyticDef_42
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem artin_galois_eq_lem_8108 (u : ℂ) : complexAnalyticDef_42 (u + 1) = complexAnalyticDef_42 u := by
  unfold complexAnalyticDef_42
  rw [mul_add, Complex.exp_add, mul_one, Complex.exp_two_pi_mul_I, mul_one]

theorem artin_galois_mem_lem_100 (u : ℂ) : complexAnalyticDef_42 u = Function.Periodic.qParam 1 u := by
  unfold complexAnalyticDef_42 Function.Periodic.qParam
  congr 1
  push_cast
  ring

theorem artin_galois_mem_lem_286 : Complex.I ∈ R := by
  simp [R]

theorem artin_galois_le_lem_3008 : R ⊆ MatrixLinearNs4 := fun u hu => by
  have h : 1 ≤ u.im := hu.2.2
  show 0 < u.im
  linarith

theorem norm_iff_lem_6 (τ : ℍ) : artinGaloisDef_834 (τ : ℂ) = discrDef_12 τ := by
  unfold artinGaloisDef_834
  rw [UpperHalfPlane.ofComplex_apply]

theorem norm_iff_lem_48 {ι : Type} [Fintype ι] (v : ι → ℂ) {C : ℝ} (hC : 0 ≤ C) :
    ‖v‖ ≤ C ↔ ∀ k, ‖v k‖ ≤ C :=
  pi_norm_le_iff_of_nonneg hC

theorem ArtinGaloisNs1844.artin_galois_eq_lem_1792 {n : ℕ} (P : ArtinGaloisNs1844 n) (u : ℂ) (k : Fin n) :
    P.β (u + 1) k = P.β u k + P.e k := by
  simp only [ArtinGaloisNs1844.β, artin_galois_eq_lem_8108]
  ring

def ArtinGaloisNs1844.artinGaloisDef_246 (n : ℕ) : ArtinGaloisNs1844 n where
  e := fun _ => 0
  φ := fun _ _ => Complex.I
  B := 1
  sumDef_200 := 1
  diff := fun _ => differentiableOn_const _
  bound := fun _ _ _ => by simp
  val_fld_6608 := one_pos
  prop_fld_328 := fun _ _ _ => by simp

instance (n : ℕ) : Inhabited (ArtinGaloisNs1844 n) := ⟨ArtinGaloisNs1844.artinGaloisDef_246 n⟩

theorem artin_galois_le_lem_284 (z : ℂ) : IsDetMatrixLtPred 1 z z := by
  refine ⟨by simp, ?_⟩
  simp

theorem MatrixLinearNs100.matrix_linear_le_lem_14 {n : ℕ} {N : ℕ} {x : Fin n → ℂ} {i k : Fin n} (h : MatrixLinearNs100 N x i k) : 1 ≤ N := by
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · subst h0
    exact absurd h.1 (polynomial_rings_eq_lem_5200 _ _)
  · exact h0

theorem artin_galois_prop_lem_2958 {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) {U : Set ℂ} (hU : U.Subsingleton) : CoreArithmeticNs1474 c r η U 1 :=
  ⟨1, fun _ => U, by simp, fun u hu => Set.mem_iUnion.2 ⟨0, hu⟩, fun _ => Or.inr hU⟩

theorem artin_galois_prop_lem_2696 {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) : CoreArithmeticNs1474 c r η ∅ 0 :=
  ⟨0, Fin.elim0, by simp, Set.empty_subset _, fun j => Fin.elim0 j⟩

theorem artin_galois_mem_of_mvpoly_poly_lem_48 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K))
    (x : Fin n → K) (hx : x ∈ IsMvpolyPolyIdealEqZeroPred6 p) : (fun k => algebraMap K ℂ (x k)) ∈ mvpolyPolyDef_1024 p := by
  intro F hF
  have h := hx F hF
  have : MvPolynomial.aeval (fun k => algebraMap K ℂ (x k)) F = algebraMap K ℂ (MvPolynomial.eval x F) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left]
    rfl
  rw [this, h, map_zero]

end

end PolynomialRingsNs360
