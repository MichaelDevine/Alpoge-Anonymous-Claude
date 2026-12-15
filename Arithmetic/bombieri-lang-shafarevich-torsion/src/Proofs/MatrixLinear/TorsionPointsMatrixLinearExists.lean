import Proofs.MatrixLinear.TorsionPointsPolynomialRingsExists

set_option autoImplicit false
noncomputable section
namespace TorsionPoints
open Matrix Module
open MatrixLinearNs2372 (ArtinGaloisNs1088 ConvexMeasureNs1494)
open MatrixLinearNs2372.MatrixLinearNs1854 (AlgClosureLoc10)
open CoreArithmeticNs1418 (ContainsSpecialLinear)
open Fintype (card)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {Γ ι κ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (L : WittSubspaceNs1120 Γ ι) (L' : WittSubspaceNs1120 Γ κ)
def IsMatrixLinearExistsPred170 (X : ℕ) : Prop := ∃ N, 0 < N ∧ N ≤ X ∧ ∀ a ∈ Hom L L' ⊤, AbelianHeightsNs216 a 1 → ∃ a' ∈ Hom L' L ⊤, a' * a = N • 1
def IsMatrixLinearExistsPred618 (Δ : Subgroup Γ) : Prop := ∃ n, ∀ s, matrix_linear_exists_lem_470 n (L.ρ s) = 1 → s ∈ Δ
def CoreArithmeticNs2844 (c D : ℕ) : Prop := ∀ Δ, IsMatrixLinearExistsPred618 L Δ → ∀ n : ℕ+, ∃ N, 0 < N ∧ N ≤ (D * Δ.index + 2) ^ c ∧
  ∀ φ : Matrix ι ι (ZMod n), ∃ l : List Δ, N • φ = (l.map fun s => matrix_linear_exists_lem_470 n (L.ρ s)).sum
def ConvexMeasureCellNs8 (M : ℕ) : Prop := ∀ (n : ℕ+) (a : Matrix ι ι (ZMod n)), a.det = 1 → (∃ Y : Matrix ι ι (ZMod n), a = 1 + M • Y) →
  ∃ s ∈ commutator Γ, matrix_linear_exists_lem_470 n (L.ρ s) = a
def IsDetCardLePred (D : ℕ) : Prop := ∀ n : ℕ+, (n : ℕ).totient ≤ D * Nat.card (Set.range fun s => (matrix_linear_exists_lem_470 n (L.ρ s)).det)
def CoreArithmeticNs30 (X : ℕ) : Prop := ∀ n : ℕ+, Nat.card (GL ι (ZMod n)) ≤ X * Nat.card (Set.range fun s => matrix_linear_exists_lem_470 n (L.ρ s))
end

def IsMatrixLinearEqPred1916 : Prop := CoreArithmeticNs6 fun L L' => ∀ χ N, MatrixLinearNs2040 χ L → Proj (Hom (L.core_arithmetic_prop_lem_8 L') (L.core_arithmetic_prop_lem_8 L') ⊤) N → IsMatrixLinearExistsPred170 L L' N
def MatrixZmodStruct14 : Prop := ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (a : Matrix κ ι ℤ),
  (∀ (n : ℕ+) p, IsAbsPropPred2 (ZMod n) a *ᵥ p = 0 → p = 0) → AbelianHeightsNs216 a 1
def MatrixStruct48 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (j j' : Matrix ι ι ℝ) E, j * j = -1 → j' * j' = -1 →
  IsMatrixMatrixEqPred j E → IsMatrixMatrixEqPred j' E → submoduleMatrixAbsDef j = submoduleMatrixAbsDef j' → IsLieAbelian (submoduleMatrixAbsDef j) → j = j'
def MatrixStruct118 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] g Λ (P P' : Matrix (Fin g) ι ℂ) j j', LinearRecurrenceNs4 Λ P j →
  LinearRecurrenceNs4 Λ P' j' → j * j = -1 ∧ (IsLieAbelian (submoduleMatrixAbsDef j) → IsLieAbelian (submoduleMatrixAbsDef j'))
def IsMatrixLinearExistsPred320 : Prop := One fun {Γ ι} _ _ _ L => ∀ χ E, MatrixLinearNs92 χ L E → ∃ (L' : WittSubspaceNs1120 Γ ι) (E' : _) (t : ℕ), L'.j = -L.jᵀ ∧
  (∀ s, (L.ρ s)ᵀ * L'.ρ s = χ s • 1) ∧ MatrixLinearNs92 χ L' E' ∧ E ∈ Hom L L' ⊤ ∧ E' ∈ Hom L' L ⊤ ∧ 0 < t ∧ -E' * E = t • 1 ∧
    L'.jᵀ * IsAbsPropPred2 ℝ E' = (t : ℝ) • (L.jᵀ * IsAbsPropPred2 ℝ E)⁻¹
def MatrixStruct18 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q b c : Matrix ι ι ℝ), Q.PosDef → (Q * b).PosDef →
  (Q * c).IsSymm → (∀ k : ℕ, (c * c ^ k).trace = (b * c ^ k).trace) → (Q * c).PosDef
def MatrixAbsStruct2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R X : ℕ) (U : AddSubgroup (Matrix ι ι ℤ)) (x : Matrix ι ι ℤ),
  ContainsSpecialLinear R → card ι ≤ R → ConvexMeasurePermNs X (U : Set (Matrix ι ι ℤ)) → (∀ y ∈ U, (∀ z ∈ U, (y * z).trace = 0) → y = 0) →
    (∀ i j, |x i j| ≤ X) → ∃ N : ℕ, ∃ y ∈ U, 0 < N ∧ (∀ i j, |y i j| ≤ tensorPower 1 R X) ∧ ∀ z ∈ U, ((N • x - y) * z).trace = 0
def MatrixAbsStruct : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] h R X (τ : ArtinGaloisNs1088 h) (j : Matrix ι ι ℝ) E w, Sc h R → CoreArithmeticNs638 j τ →
  Core τ X → IsMatrixMatrixEqPred j E → ConvexMeasureNs1494 (1 / (card ι + 1).factorial) (jᵀ * IsAbsPropPred2 ℝ E) w →
    ∃ E₀, IsMatrixMatrixEqPred j E₀ ∧ ∀ a b, |E₀ a b| ≤ tensorPower 24 R X
def IsDetExistsPred12 : Prop := One fun L => ∀ h R X (τ : ArtinGaloisNs1088 h) χ, Sc h R → CoreArithmeticNs638 L.j τ → Core τ X → MatrixLinearNs2040 χ L → Full (L.core_arithmetic_prop_lem_8 L) ⊤ X →
  ∃ E, MatrixLinearNs92 χ L E ∧ E.det ≤ tensorPower 30 R X
def IsFinrankEqPred8 : Prop := ∀ (k : AlgClosureLoc10) (ι : Type) [Fintype ι] [DecidableEq ι] (L : WittSubspaceNs1120 (SchemesCurvesNs450 k) ι), card ι = 2 →
  FiniteDimensional ℚ k → MatrixLinearNs2044 k L → IsDetCardLePred L (finrank ℚ k)
def IsMatrixLinearLtPred70 : Prop := One fun {_ ι} _ _ _ L => ∀ M D, card ι = 2 → 0 < M → ConvexMeasureCellNs8 L M → IsDetCardLePred L D → CoreArithmeticNs30 L (D * M ^ 4)
def IsMatrixLinearExistsPred626 : Prop := One fun {_ ι} _ _ _ L => ∀ R k D, card ι = 2 → ContainsSpecialLinear R → CoreArithmeticNs2844 L (CoreArithmeticNs1418.E k R) D →
  ∃ M, 0 < M ∧ M ≤ tensorPower (k + 5) R D ∧ ConvexMeasureCellNs8 L M

end TorsionPoints
