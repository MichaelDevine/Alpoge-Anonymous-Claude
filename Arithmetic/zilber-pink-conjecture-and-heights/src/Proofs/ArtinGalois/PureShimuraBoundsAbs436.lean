import Proofs.MatrixLinear.PureShimuraMatrixMatrixSum

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds
open PureShimura MvPolynomial

def absDef_436 : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ absDef_436 k x

variable {n : ℕ} (L : MatrixMatrixSumStruct n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def ConvexMeasurePermNs (s : ℕ) : Prop := n ≤ s ∧ ∀ i j k, |L.c i j k| ≤ s

def WittSubspaceNs16 (s : ℕ) : Prop := (∀ γ ∈ Γ, IsMatrixLinearEqPred634 L J₀ γ) ∧
  ∃ T : Finset (GL (Fin n) ℤ), T.card ≤ s ∧ ∀ γ, IsMatrixLinearEqPred634 L J₀ γ → ∃ t ∈ T, t⁻¹ * γ ∈ Γ

def Comp2 (W Z : Set (Fin n → ℝ)) : Prop := Maximal (fun Y => Subvariety L J₀ Γ Y ∧ Y ⊆ Z) W

def CutOutInWeight (δ : ℕ) (V : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set (MatrixLinearNs718 L J₀ → ℂ), (∀ f ∈ T, ∃ k ≤ δ, IsForm L J₀ Γ k f) ∧
    V = {J ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀ | ∀ f ∈ T, ∀ B, IsFrame L J₀ J B → f B = 0}

def OptimalBound (C : ℕ → ℕ) : Prop := ∀ V, Closed2 L J₀ Γ V → (∃ δ, CutOutInWeight L J₀ Γ δ V) ∧ ∀ δ, CutOutInWeight L J₀ Γ δ V →
  {W | Optimal L J₀ Γ V W}.Finite ∧ {W | Optimal L J₀ Γ V W}.ncard ≤ C δ ∧
    ∀ W, Optimal L J₀ Γ V W → ∃ Z, CutOutInWeight L J₀ Γ (C δ) Z ∧ Comp2 L J₀ Γ W Z

def core_arithmetic_eq_of_matrix_lem_476 (M : ℕ) : Subgroup (GL (Fin n) ℤ) :=
  Subgroup.closure {γ | IsMatrixLinearEqPred634 L J₀ γ ∧ ∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j}

def MatrixLinearNs466 {κ : Type} (R : ℕ) (P : MvPolynomial κ ℤ) : Prop := P.totalDegree ≤ R ∧ ∀ m, |P.coeff m| ≤ R

variable {r : ℕ} (θ : Fin r → MatrixLinearNs718 L J₀ → ℂ)

def cone_2 (W : Set (Fin n → ℝ)) : Set (Fin r → ℂ) :=
  {x | ∃ J ∈ W, ∃ B, IsFrame L J₀ J B ∧ ∃ s : ℂ, s ≠ 0 ∧ x = fun i => s * θ i B}

structure ArtinGaloisNs80 (M R : ℕ) (ζ : ℂ) : Prop where
  card : r ≤ R
  form : ∃ k, 0 < k ∧ k ≤ R ∧ (∀ i, IsForm L J₀ (core_arithmetic_eq_of_matrix_lem_476 L J₀ M) k (θ i)) ∧
    ∀ j f, IsForm L J₀ (core_arithmetic_eq_of_matrix_lem_476 L J₀ M) (k * j) f → ∀ x ∈ cone_2 L J₀ θ (matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀), ∃ (e : ℕ) (P Q : MvPolynomial (Fin r) ℂ),
      P.IsHomogeneous (e + j) ∧ Q.IsHomogeneous e ∧ eval x Q ≠ 0 ∧
        ∀ J B, IsFrame L J₀ J B → f B * eval (θ · B) Q = eval (θ · B) P
  ne : 0 ∉ cone_2 L J₀ θ (matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀)
  sep : ∀ J ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀, ∀ J' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀, cone_2 L J₀ θ {J} = cone_2 L J₀ θ {J'} → ∃ γ ∈ core_arithmetic_eq_of_matrix_lem_476 L J₀ M, J' = arithmeticAction γ J
  alg : ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ MatrixLinearNs466 R P ∧ aeval (fun _ => ζ) P = 0
  eqn : ∃ 𝓔 𝓧 : Set (MvPolynomial (Option (Fin r)) ℤ), (∀ P ∈ 𝓔 ∪ 𝓧, MatrixLinearNs466 R P) ∧ cone_2 L J₀ θ (matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀) =
    {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧ ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0}

def IsMvpolyPolyCoeffExistsPred22 (K : Set ℂ) (δ : ℝ) (V : Set (Fin n → ℝ)) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial (Fin r) ℂ), (∀ P ∈ 𝒢, (P.totalDegree : ℝ) ≤ δ ∧ ∀ m, P.coeff m ∈ K) ∧
    V = {J ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀ | ∀ P ∈ 𝒢, ∀ x ∈ cone_2 L J₀ θ {J}, eval x P = 0}

def FinitelyGeneratedOfDegree (D : ℕ) (K : IntermediateField ℚ ℂ) : Prop :=
  ∃ (m : ℕ) (t : Fin m → ℂ) (K₀ : IntermediateField (IntermediateField.adjoin ℚ (Set.range t)) ℂ),
    AlgebraicIndependent ℚ t ∧ FiniteDimensional (IntermediateField.adjoin ℚ (Set.range t)) K₀ ∧
      Module.finrank (IntermediateField.adjoin ℚ (Set.range t)) K₀ ≤ D ∧ K₀.restrictScalars ℚ = K

def IsSubmoduleAbsExistsPred56 (ω : ℝ) (S : Set (Fin n → ℝ)) : Prop :=
  ∃ A : Set (Fin n → ℤ), (∀ a ∈ A, ∀ i, (|a i| : ℝ) ≤ ω) ∧
    let U := Submodule.span ℚ ((fun (a : Fin n → ℤ) i => (a i : ℚ)) '' A)
    (∀ x ∈ U, ∀ y ∈ U, Matrix.mulVec (ad L ℚ x) y ∈ U) ∧ S = {J | ∃ γ ∈ Γ, ∃ J' ∈ IsAbsExistsPred6 L J₀ U, J = arithmeticAction γ J'}

def FewOptimal (K : Set ℂ) (ω ω' : ℝ) (V : Set (Fin n → ℝ)) : Prop :=
  {W | Optimal L J₀ Γ V W}.Finite ∧ ({W | Optimal L J₀ Γ V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, Optimal L J₀ Γ V W → (∃ Z, IsMvpolyPolyCoeffExistsPred22 L J₀ θ K ω Z ∧ Comp2 L J₀ Γ W Z) ∧
      ∃ S, IsLeast {S | WittSubspaceNs904 L J₀ Γ S ∧ W ⊆ S} S ∧ IsSubmoduleAbsExistsPred56 L J₀ Γ ω' S

def ConvexMeasureNs48 (M : ℕ) (ζ : ℂ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ : Subgroup (GL (Fin n) ℤ), core_arithmetic_eq_of_matrix_lem_476 L J₀ M ≤ Γ → Γ ≤ core_arithmetic_eq_of_matrix_lem_476 L J₀ 1 → ∀ V, Closed2 L J₀ Γ V →
    (∃ (δ D : ℕ) (K : IntermediateField ℚ ℂ), FinitelyGeneratedOfDegree D K ∧ ζ ∈ K ∧ IsMvpolyPolyCoeffExistsPred22 L J₀ θ K δ V) ∧
    ∀ (δ D e : ℕ) (K : IntermediateField ℚ ℂ), 0 < e → FinitelyGeneratedOfDegree D K → ζ ∈ K → IsMvpolyPolyCoeffExistsPred22 L J₀ θ K δ V →
      FewOptimal L J₀ Γ θ K (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) V

def ackermannBound (s : ℕ) : ℕ := ack 20 (s + 9)
def towerBound (n κ δ e : ℕ) : ℕ := absDef_436 (n ^ 2 + 99) (δ + e + κ)

def CoreArithmeticNs186 (P : ∀ {n : ℕ} (_ : MatrixMatrixSumStruct n) (_ : Fin n → ℝ) (_ _ : ℕ), Prop) : Prop :=
  ∀ (n : ℕ) (L : MatrixMatrixSumStruct n) (J₀ : Fin n → ℝ) (M s : ℕ), J₀ ∈ matrix_linear_nonempty_lem_12 L → ConvexMeasurePermNs L s → 0 < M → 3 ∣ M → M ≤ s → P L J₀ M s

def Uniform2 : Prop := CoreArithmeticNs186 fun L J₀ M _ => ∃ (R r : ℕ) (θ : Fin r → MatrixLinearNs718 L J₀ → ℂ), ∃ ζ C κ,
  ArtinGaloisNs80 L J₀ θ M R ζ ∧ ConvexMeasureNs48 L J₀ θ M ζ C κ
def ExplicitConstantsForm : Prop := CoreArithmeticNs186 fun {n} L J₀ M _ => ∃ (κ r : ℕ) (θ : Fin r → MatrixLinearNs718 L J₀ → ℂ), ∃ ζ,
  ArtinGaloisNs80 L J₀ θ M κ ζ ∧ ConvexMeasureNs48 L J₀ θ M ζ (towerBound n κ) κ
def RelativeForm : Prop := CoreArithmeticNs186 fun {n} L J₀ M s => ∀ (r : ℕ) (θ : Fin r → MatrixLinearNs718 L J₀ → ℂ) ζ,
  ArtinGaloisNs80 L J₀ θ M s ζ → ConvexMeasureNs48 L J₀ θ M ζ (towerBound n (ackermannBound s)) (ackermannBound s)
def IsArtinGaloisExistsPred90 : Prop := CoreArithmeticNs186 fun L J₀ M s => ∃ (r : ℕ) (θ : Fin r → MatrixLinearNs718 L J₀ → ℂ), ∃ ζ, ArtinGaloisNs80 L J₀ θ M (ackermannBound s) ζ
def PolynomialRingsNs966 : Prop := CoreArithmeticNs186 fun {n} L J₀ M s => ∃ (r : ℕ) (θ : Fin r → MatrixLinearNs718 L J₀ → ℂ), ∃ ζ,
  ArtinGaloisNs80 L J₀ θ M (ackermannBound s) ζ ∧ ConvexMeasureNs48 L J₀ θ M ζ (towerBound n (ackermannBound (ackermannBound s))) (ackermannBound (ackermannBound s))
def EffectiveBound : Prop := ∀ (n : ℕ) (L : MatrixMatrixSumStruct n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (s : ℕ),
  J₀ ∈ matrix_linear_nonempty_lem_12 L → ConvexMeasurePermNs L s → WittSubspaceNs16 L J₀ Γ s → OptimalBound L J₀ Γ fun δ => ack 22 (δ + s + 1)
def IsArtinGaloisExistsPred176 : Prop := ∀ (n : ℕ) (L : MatrixMatrixSumStruct n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)),
  J₀ ∈ matrix_linear_nonempty_lem_12 L → SchemesCurvesGaloisNs L J₀ Γ → ∃ C, OptimalBound L J₀ Γ C

theorem artin_galois_le_lem_36 (s : ℕ) : s ≤ ackermannBound s := (Nat.le_add_right s 9).trans (lt_ack_right 20 _).le

theorem core_arithmetic_eq_lem_15276 (a : RelativeForm) (b : IsArtinGaloisExistsPred90) : PolynomialRingsNs966 := fun n L J₀ M s h₀ h₁ h₂ h₃ h₄ => by
  obtain ⟨r, θ, ζ, h⟩ := b n L J₀ M s h₀ h₁ h₂ h₃ h₄
  exact ⟨r, θ, ζ, h, a n L J₀ M (ackermannBound s) h₀ ⟨h₁.1.trans (artin_galois_le_lem_36 s), fun i j k => (h₁.2 i j k).trans (by exact_mod_cast artin_galois_le_lem_36 s)⟩
    h₂ h₃ (h₄.trans (artin_galois_le_lem_36 s)) r θ ζ h⟩

end PureShimuraBounds
