import Proofs.MatrixLinear.TorsionPointsBound
import Proofs.CoreArithmetic.CoreArithmeticNs1418InjCardAbs
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixCardStruct6
import Proofs.CoreArithmetic.MatrixLinearNs1854CoreArithmeticExists

set_option autoImplicit false
noncomputable section
namespace TorsionPoints
open Matrix
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 artinGaloisDef_1040 absDef_314 artinGaloisDef_132 SchemesCurvesNs244 ConvexMeasureNs1494)
open MatrixLinearNs2372.MatrixLinearNs1854 (AlgClosureLoc10)
open CoreArithmeticNs1418 (ContainsSpecialLinear)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def CoreArithmeticNs2548 : Subring (∀ N : ℕ+, ZMod N) := ⨅ (N : ℕ+) (N' : ℕ+) (h : (N : ℕ) ∣ N'),
  RingHom.eqLocus ((ZMod.castHom h (ZMod N)).comp (Pi.evalRingHom (fun N : ℕ+ => ZMod N) N'))
    (Pi.evalRingHom (fun N : ℕ+ => ZMod N) N)
def tensorPower (k R X : ℕ) : ℕ := (X + 2) ^ CoreArithmeticNs1418.E k R

section
variable {ι κ : Type}
abbrev IsAbsPropPred2 (R : Type) [Ring R] (a : Matrix κ ι ℤ) : Matrix κ ι R := a.map (Int.cast : ℤ → R)
def matrix_linear_exists_lem_470 (n : ℕ+) (u : Matrix κ ι CoreArithmeticNs2548) : Matrix κ ι (ZMod n) := u.map fun x => x.1 n
variable {R : Type} [Ring R]
theorem matrix_eq_lem_586 (a b : Matrix κ ι ℤ) : IsAbsPropPred2 R (a + b) = IsAbsPropPred2 R a + IsAbsPropPred2 R b := by ext; simp
theorem matrix_eq_lem_2754 (a : Matrix κ ι ℤ) : IsAbsPropPred2 R (-a) = -IsAbsPropPred2 R a := by ext; simp
theorem matrix_eq_lem_372 {μ : Type} [Fintype ι] (a : Matrix κ ι ℤ) (b : Matrix ι μ ℤ) : IsAbsPropPred2 R (a * b) = IsAbsPropPred2 R a * IsAbsPropPred2 R b := by
  ext; simp [mul_apply]
end

structure WittSubspaceNs1120 (Γ ι : Type) [Group Γ] [Fintype ι] [DecidableEq ι] where
  j : Matrix ι ι ℝ
  ρ : Γ →* Matrix ι ι CoreArithmeticNs2548

variable {Γ Γ' ι κ : Type} [Group Γ] [Group Γ'] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (L : WittSubspaceNs1120 Γ ι) (L' : WittSubspaceNs1120 Γ κ)

def WittSubspaceNs1120.core_arithmetic_prop_lem_8 : WittSubspaceNs1120 Γ (ι ⊕ κ) := ⟨fromBlocks L.j 0 0 L'.j, ⟨⟨fun s => fromBlocks (L.ρ s) 0 0 (L'.ρ s), by
  simp only [map_one, fromBlocks_one]⟩, fun s t => by simp [fromBlocks_multiply]⟩⟩
def WittSubspaceNs1120.pow (μ : Type) [Fintype μ] [DecidableEq μ] : WittSubspaceNs1120 Γ (ι × μ) := ⟨blockDiagonal fun _ => L.j,
  ⟨⟨fun s => blockDiagonal fun _ => L.ρ s, by simp only [map_one]; exact blockDiagonal_one⟩, fun s t => by
    simp only [map_mul]; exact blockDiagonal_mul _ _⟩⟩
def WittSubspaceNs1120.tensorLiouvilleDef_10 (r : Γ' →* Γ) : WittSubspaceNs1120 Γ' ι := ⟨L.j, L.ρ.comp r⟩
def WittSubspaceNs1120.IsPolynomialRingsExistsPred102 (c : Γ →* Γ) : WittSubspaceNs1120 Γ ι := ⟨-L.j, L.ρ.comp c⟩
def WittSubspaceNs1120.matrixMatrixDef_216 (j : Matrix ι ι ℝ) : WittSubspaceNs1120 Unit ι := ⟨j, 1⟩

def Hom (Δ : Subgroup Γ) : AddSubgroup (Matrix κ ι ℤ) where
  carrier := {a | IsAbsPropPred2 ℝ a * L.j = L'.j * IsAbsPropPred2 ℝ a ∧ ∀ s ∈ Δ, IsAbsPropPred2 CoreArithmeticNs2548 a * L.ρ s = L'.ρ s * IsAbsPropPred2 CoreArithmeticNs2548 a}
  zero_mem' := by simp [IsAbsPropPred2]
  add_mem' h k := ⟨by rw [matrix_eq_lem_586, Matrix.add_mul, Matrix.mul_add, h.1, k.1], fun s m => by
    rw [matrix_eq_lem_586, Matrix.add_mul, Matrix.mul_add, h.2 s m, k.2 s m]⟩
  neg_mem' h := ⟨by rw [matrix_eq_lem_2754, Matrix.neg_mul, Matrix.mul_neg, h.1], fun s m => by
    rw [matrix_eq_lem_2754, Matrix.neg_mul, Matrix.mul_neg, h.2 s m]⟩

def AbelianHeightsNs216 (a : Matrix κ ι ℤ) (δ : ℕ) : Prop := 0 < δ ∧ ∃ a' : Matrix ι κ ℤ, a' * a = δ • 1
def CoreArithmeticNs2436 : Prop := Fintype.card ι = Fintype.card κ ∧ ∃ T ∈ Hom L L' ⊤, ∃ δ, AbelianHeightsNs216 T δ
def MatrixLinearNs92 (χ : Γ → CoreArithmeticNs2548) (L : WittSubspaceNs1120 Γ ι) (E : Matrix ι ι ℤ) : Prop :=
  L.j * L.j = -1 ∧ IsMatrixMatrixEqPred L.j E ∧ ∀ s, (L.ρ s)ᵀ * IsAbsPropPred2 CoreArithmeticNs2548 E * L.ρ s = χ s • IsAbsPropPred2 CoreArithmeticNs2548 E
def MatrixLinearNs2040 (χ : Γ → CoreArithmeticNs2548) (L : WittSubspaceNs1120 Γ ι) : Prop := ∃ E, MatrixLinearNs92 χ L E
def ArtinGaloisNs1668 : Prop := ∀ s, ∀ a ∈ Hom L L' ⊥, ∃ a' ∈ Hom L L' ⊥, L'.ρ s * IsAbsPropPred2 CoreArithmeticNs2548 a = IsAbsPropPred2 CoreArithmeticNs2548 a' * L.ρ s
def Proj (U : AddSubgroup (Matrix ι ι ℤ)) (N : ℕ) : Prop := 0 < N ∧ ∀ x, ∃ y ∈ U, ∀ z ∈ U, ((N • x - y) * z).trace = 0
def Full (Δ : Subgroup Γ) (X : ℕ) : Prop := ∀ L₁ : WittSubspaceNs1120 Γ ι, CoreArithmeticNs2436 L₁ L → ∃ N ≤ X, Proj (Hom L₁ L₁ Δ) N
def MatrixLinearNs42 (Q : Matrix ι ι ℝ) (U : AddSubgroup (Matrix ι ι ℤ)) : Prop :=
  ∀ a ∈ U, ∃ (m : ℕ) (b : _), 0 < m ∧ b ∈ U ∧ Q * IsAbsPropPred2 ℝ b = m • ((IsAbsPropPred2 ℝ a)ᵀ * Q)
def IsSaturated (U : AddSubgroup (Matrix κ ι ℤ)) : Prop := ∀ (m : ℕ) a, 0 < m → m • a ∈ U → a ∈ U
def Stab (n : ℕ+) (H : AddSubgroup (ι → ZMod n)) : Prop := ∀ s, ∀ p ∈ H, matrix_linear_exists_lem_470 n (L.ρ s) *ᵥ p ∈ H
def CoreArithmeticNs2718 (n : ℕ+) (H : AddSubgroup (ι → ZMod n)) (x : Matrix ι ι ℤ) : Prop := ∀ m : ι → ℤ,
  (fun i => (m i : ZMod n)) ∈ H → ∃ m' : ι → ℤ, (fun i => (m' i : ZMod n)) ∈ H ∧ x *ᵥ m = (n : ℕ) • m'
def MatrixLinearFormNs (Δ : Subgroup Γ) (X : ℕ) : Prop := ∀ n H, Stab L n H → ∃ N, 0 < N ∧ N ≤ X ∧ ∀ x, CoreArithmeticNs2718 n H x →
  ∃ y ∈ Hom L L Δ, CoreArithmeticNs2718 n H y ∧ ∀ z ∈ Hom L L Δ, ((N • x - y) * z).trace = 0

def CoreArithmeticNs28 (Δ : Subgroup Γ) (X : ℕ) : Prop := ∃ (γ : GL ι ℤ) (R : Subring (Matrix ι ι ℤ)), Order X R ∧ IsSaturated R.toAddSubgroup ∧
  ∀ a, a ∈ R ↔ γ.1 * a * γ⁻¹.1 ∈ Hom L L Δ
def CoreArithmeticNs2628 (j : Matrix ι ι ℝ) (X : ℕ) : Prop := ∃ (γ : GL ι ℤ) (j₁ : Matrix ι ι ℝ) (E : Matrix ι ι ℤ),
  IsAbsPropPred2 ℝ γ.1 * j₁ = j * IsAbsPropPred2 ℝ γ.1 ∧ IsMatrixMatrixEqPred j₁ E ∧ SchemesCurvesNs262 X (submoduleMatrixAbsDef j₁, E)
def MatrixLinearNs62 (Δ : Subgroup Γ) (X : ℕ) : Prop := (∃ a ∈ Hom L L' Δ, ∃ δ, AbelianHeightsNs216 a δ) → ∃ a ∈ Hom L L' Δ, ∃ δ ≤ X, AbelianHeightsNs216 a δ
def CoreArithmeticNs1952 (X : ℕ) : Prop := ∃ N, 0 < N ∧ N ≤ X ∧ ∀ (n : ℕ+) (φ : Matrix κ ι (ZMod n)),
  (∀ s, φ * matrix_linear_exists_lem_470 n (L.ρ s) = matrix_linear_exists_lem_470 n (L'.ρ s) * φ) → ∃ a ∈ Hom L L' ⊤, IsAbsPropPred2 (ZMod n) a = N • φ
def Sub (X : ℕ) : Prop := ∀ n H, Stab L n H → ∃ N, ∃ u ∈ Hom L L ⊤, 0 < N ∧ N ≤ X ∧ (∀ p, IsAbsPropPred2 (ZMod n) u *ᵥ p ∈ H) ∧
  ∀ p ∈ H, ∃ q, IsAbsPropPred2 (ZMod n) u *ᵥ q = N • p
def MatrixLinearGenNs (X : ℕ) : Prop := ∀ n H, Stab L n H → (n : ℕ).Prime → X < n → ∃ u ∈ Hom L L ⊤,
  (∀ p, IsAbsPropPred2 (ZMod n) u *ᵥ p ∈ H) ∧ ∀ p ∈ H, IsAbsPropPred2 (ZMod n) u *ᵥ p = p
def TensorLiouvilleNs146 (X : ℕ) : Prop := ∀ n : ℕ+, ∃ N, 0 < N ∧ N ≤ X ∧ ∀ φ : Matrix ι ι (ZMod n),
  (∀ u ∈ Hom L L ⊤, φ * IsAbsPropPred2 (ZMod n) u = IsAbsPropPred2 (ZMod n) u * φ) → ∃ l : List Γ, N • φ = (l.map fun s => matrix_linear_exists_lem_470 n (L.ρ s)).sum
def WittSubspaceNs24 (c : Γ →* Γ) (X : ℕ) : Prop := ∀ n : ℕ+, ∃ N, 0 < N ∧ N ≤ X ∧ ∀ p : ι → ZMod n,
  (∀ s, matrix_linear_exists_lem_470 n (L.ρ (c s)) *ᵥ p = matrix_linear_exists_lem_470 n (L.ρ s) *ᵥ p) → N • p = 0

def SchemesCurvesNs450 (k : AlgClosureLoc10) : Subgroup (RingAut ℂ) := fixingSubgroup (RingAut ℂ) (k : Set ℂ)
def IsZmodExistsPred18 {h : ℕ} (σ : ℂ ≃+* ℂ) (τ : ArtinGaloisNs1088 h) (u : AbelianHeightsNs14 h CoreArithmeticNs2548) : Prop :=
  ∃ u', SchemesCurvesNs244 σ τ τ u' ∧ ∀ N : ℕ+, matrix_linear_exists_lem_470 N u = IsAbsPropPred2 (ZMod N) (u' N)
def MatrixLinearNs2044 (k : AlgClosureLoc10) (L : WittSubspaceNs1120 (SchemesCurvesNs450 k) ι) : Prop := ∃ (h : ℕ) (τ : ArtinGaloisNs1088 h) (E : Matrix ι ι ℚ) (φ : Fin 8 → Matrix ι (artinGaloisDef_1040 h) ℤ),
  h = 4 * Fintype.card ι ∧ τ ∈ absDef_314 h ∧ Eᵀ = -E ∧ ∑ i, (IsAbsPropPred2 ℚ (φ i))ᵀ * E * IsAbsPropPred2 ℚ (φ i) = J (Fin h) ℚ ∧
    (∀ i, IsAbsPropPred2 ℝ (φ i) * -artinGaloisDef_132 τ = L.j * IsAbsPropPred2 ℝ (φ i)) ∧
    ∀ σ : SchemesCurvesNs450 k, ∃ u, IsZmodExistsPred18 σ.1 τ u ∧ ∀ i, IsAbsPropPred2 CoreArithmeticNs2548 (φ i) * u = L.ρ σ * IsAbsPropPred2 CoreArithmeticNs2548 (φ i)
def CoreArithmeticNs638 {h : ℕ} (j : Matrix ι ι ℝ) (τ : ArtinGaloisNs1088 h) : Prop := ∃ (a : Matrix (artinGaloisDef_1040 h) ι ℤ) (b : Matrix ι (artinGaloisDef_1040 h) ℤ),
  b * a = 1 ∧ IsAbsPropPred2 ℝ a * j = -artinGaloisDef_132 τ * IsAbsPropPred2 ℝ a ∧ IsAbsPropPred2 ℝ b * -artinGaloisDef_132 τ = j * IsAbsPropPred2 ℝ b
def Over {h : ℕ} (k : AlgClosureLoc10) (τ : ArtinGaloisNs1088 h) : Prop := τ ∈ absDef_314 h ∧
  ∀ σ, MatrixLinearNs2372.MatrixLinearNs1854.ConvexMeasureConeNs2 k σ → ∃ (τ' : ArtinGaloisNs1088 h) (u : _) (γ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint h), SchemesCurvesNs244 σ τ τ' u ∧ MatrixLinearNs2372.arithmeticAction γ.1 τ' = τ
def Core {h : ℕ} (τ : ArtinGaloisNs1088 h) (X : ℕ) : Prop := MatrixLinearNs2372.CombinatoricsGraphNs10 (1 / MatrixLinearNs2372.N.zmodZmodDef h) τ ∧ MatrixLinearNs790.ConvexMeasurePermNs (MatrixLinearNs2372.MatrixLinearNs1854.matrix_linear_le_lem_32 (MatrixLinearNs2372.submoduleDef_14 τ)) X
def IsCoreArithmeticEqPred1126 {k : AlgClosureLoc10} (c : SchemesCurvesNs450 k →* SchemesCurvesNs450 k) : Prop := ∀ σ z, (c σ).1 z = starRingEnd ℂ (σ.1 (starRingEnd ℂ z))
def Sc (h R : ℕ) : Prop := ContainsSpecialLinear R ∧ ∀ h' ≤ h, CoreArithmeticNs1418.ackermannBound (CoreArithmeticNs1418.core_arithmetic_eq_of_matrix_lem_476 h') ≤ R ∧ MatrixLinearNs2372.N.zmodZmodDef h' ≤ R ∧ 4 * h' ≤ R

structure CoreArithmeticNs3170 (k : AlgClosureLoc10) (r : SchemesCurvesNs450 k →* Γ) (χ : Γ → CoreArithmeticNs2548) (L : WittSubspaceNs1120 Γ ι) : Prop where
  matrix_linear_eq_of_mvpoly_poly_lem_274 : MatrixLinearNs2040 χ L
  matrix_linear_prop_lem_2132 : ArtinGaloisNs1668 L L
  core_arithmetic_eq_lem_2488 : MatrixLinearNs2044 k (L.tensorLiouvilleDef_10 r)
structure CoreArithmeticNs66 {k : AlgClosureLoc10} (r : SchemesCurvesNs450 k →* Γ) (c : SchemesCurvesNs450 k →* SchemesCurvesNs450 k) (X : ℕ) : Prop where
  ord : ∀ Δ, CoreArithmeticNs28 L Δ X
  matrix_linear_eq_lem_5466 : CoreArithmeticNs2628 L.j X
  iso : ∀ Δ, MatrixLinearNs62 L L' Δ X
  core_arithmetic_le_lem_5018 : CoreArithmeticNs1952 L L' X
  sub : Sub L X
  mvpoly_poly_ideal_eq_zero_lem_18 : MatrixLinearGenNs L X
  IsAbsExistsPred156 : TensorLiouvilleNs146 L X
  tor : WittSubspaceNs24 (L.tensorLiouvilleDef_10 r) c X

def One (P : ∀ {Γ ι : Type} [Group Γ] [Fintype ι] [DecidableEq ι], WittSubspaceNs1120 Γ ι → Prop) : Prop :=
  ∀ (Γ ι : Type) [Group Γ] [Fintype ι] [DecidableEq ι] (L : WittSubspaceNs1120 Γ ι), P L
def CoreArithmeticNs6 (P : ∀ {Γ ι κ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ],
    WittSubspaceNs1120 Γ ι → WittSubspaceNs1120 Γ κ → Prop) : Prop :=
  ∀ (Γ ι κ : Type) [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (L : WittSubspaceNs1120 Γ ι) (L' : WittSubspaceNs1120 Γ κ), P L L'

end TorsionPoints
