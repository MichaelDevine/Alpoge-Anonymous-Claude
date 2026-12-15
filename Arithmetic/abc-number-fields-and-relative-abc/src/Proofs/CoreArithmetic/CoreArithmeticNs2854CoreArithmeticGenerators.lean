import Proofs.CoreArithmetic.CoreArithmeticNs2854CardStruct28Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90 IsZmodZmodExistsPred4)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20 sumDef_428 CoreArithmeticNs82)

structure CoreArithmeticGeneratorsNs (A : ConvexMeasureReductionNs) (n : ℕ) where
  S : CoreArithmeticNs106 A n
  J : ℝ
  U : ℕ
  π : ℝ
  x : ℝ
  H : ℝ
  μ₁ : ℝ
  N : ℕ

namespace CoreArithmeticGeneratorsNs
variable {A : ConvexMeasureReductionNs} {n : ℕ} (L : CoreArithmeticGeneratorsNs A n)
def ε : ℝ := L.S.lam / (L.U : ℝ) ^ 5
def ρ : ℕ := ⌈(L.U : ℝ) ^ 9 * L.S.lam⌉₊
def h : ℝ := (L.S.lam : ℝ) ^ 2 * L.J / (L.U : ℝ) ^ 3
def κ₁ : ℝ := L.S.κ + (L.S.lam : ℝ) ^ 2 / L.U
def top : ℝ := L.U * (L.S.lam : ℝ) ^ 2 * L.J

variable {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
def Lift (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.CoreArithmeticNs16) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) : Prop :=
  ∀ Z, ConvexMeasureNs2086 Z z 0 → ∃ y, A.ConvexMeasureNs4 L.ρ (D + c * L.h) y ∧
      L.S.MatrixLinearCommNs Z w a y (c * L.ε) (100 * L.π) (c * L.μ₁)
structure ConvexMeasureSitesNs2 (z : 𝒜 → ℝ) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) : Prop where
  card : Fintype.card 𝒜 ≤ L.N
  matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ α, L.x ≤ z α
  sum : ∑ q, (a q : ℝ) ≤ L.U
  ht : 2 * D ≤ L.top
  card_le_of_mvpoly_poly_lem_20 : c ≤ L.U
def Base (z : ℝ) : Prop := ∀ (j : Fin n) (Z : Unit → convexMeasureDef_52), ConvexMeasureNs2086 Z (fun _ => z) 0 →
    ∃ (y : A.M.F) (R : ℕ),
  A.ConvexMeasureNs4 R (L.h / 2) y ∧ L.S.MatrixLinearCommNs Z (fun _ _ : Unit => 1) (Pi.single ((), j) 1) y (L.ε / 2)
      (100 * L.π) (L.μ₁ / 2)
def sumDef_10 (z : ℝ) : ℕ := ⌊Real.exp (z / 2)⌋₊
def core_arithmetic_prop_lem_3652 (x : ℝ) : ℕ → ℝ → Finset ℝ
  | 0, z => {z}
  | p + 1, z => open Classical in core_arithmetic_prop_lem_3652 x p (z / 2 + 3 * x) ∪ core_arithmetic_prop_lem_3652 x p (z - Real.log (sumDef_10 z))
end CoreArithmeticGeneratorsNs

def absDef_190 {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) : σ ⊕ σ' → 𝒜 ⊕ 𝒜' → R
  | .inl α, .inl l => w α l
  | .inr α, .inr l => w' α l
  | _, _ => 0
def absDef_178 {σ σ' : Type} {n : ℕ} (a : σ × Fin n → ℝ≥0) (a' : σ' × Fin n → ℝ≥0) :
    (σ ⊕ σ') × Fin n → ℝ≥0
  | (.inl α, j) => a (α, j)
  | (.inr α, j) => a' (α, j)
def cardDef_2 {r : ℕ} (x : ℝ) (I : Finset (Fin r)) : ℝ := 2 * x * ((r : ℝ) - I.card)

def CoreArithmeticNs2028 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (S : CoreArithmeticNs106 A n) (P : A.CoreArithmeticInjNs2) {𝒜 σ 𝒜' σ' : Type}
    [Fintype 𝒜] [DecidableEq 𝒜]
  [Fintype σ] [DecidableEq σ] [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ']
      (Z : 𝒜 → convexMeasureDef_52) (Z' : 𝒜' → convexMeasureDef_52)
  (w : σ → 𝒜 → A.CoreArithmeticNs16) (w' : σ' → 𝒜' → A.CoreArithmeticNs16) a a' (y y' : A.M.F) (e e' p t : ℝ), P ∈ S.W →
      (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) →
  S.AbelianHeightsLogDerivNs P Z w a y e p → S.AbelianHeightsLogDerivNs P Z' w' a' y' e' p →
      dist (A.primeDef_126 P (y ⊞₂ y')) (A.primeDef_126 P y ⊞₂ A.primeDef_126 P y') ≤ t →
  S.AbelianHeightsLogDerivNs P (Sum.elim Z Z') (absDef_190 w w') (absDef_178 a a') (y ⊞₂ y') (e + e' + t) p
def CoreArithmeticStruct148 : Prop := ∀ {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (y z : X) (r e : ℝ),
    norm_integral_eq_of_measurable_lem z = r → dist y z ≤ e →
  0 < r → 2 * e ≤ r → dist ((2 : ℝ≥0)⁻¹ • y) z ≤ r - norm_integral_eq_of_measurable_lem y / 2 + e ^ 2 / r

def IsCardLePred136 : Prop := ∀ (x : ℝ) (p : ℕ) (z : ℝ), 1 ≤ x → 0 ≤ z →
    (CoreArithmeticGeneratorsNs.core_arithmetic_prop_lem_3652 x p z).card ≤ 2 ^ p ∧
  ∀ z' ∈ CoreArithmeticGeneratorsNs.core_arithmetic_prop_lem_3652 x p z, z / 2 ^ p ≤ z' ∧ z' ≤ z / 2 ^ p + 6 * x

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
