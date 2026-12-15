import Proofs.PolynomialRings.EAuxiliaryConstant
import Proofs.MatrixLinear.ConstantTuplePolynomialRingsLe

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.WittSubspaceNs908
open PlacedTensorLiouville MvPolynomial ConstantTuple

section val_prod_le_lem
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {s k : ℕ}
open Classical in
def IsAbsMvpolyPolyLePred2 (n : ℕ) (y : ι → ℤ) (w : ℕ → φ → ℤ) (ρ : κ → MvPolynomial ι ℤ) (pl : ℕ → φ → ι) :
    CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k) → CombinatoricsGraphNs618 ι κ φ s → ℤ
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => y m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => w j f
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then y m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => artinGaloisDef_864 (s := s) (k := k) n 0 ρ (fun j f => X (pl j f)) (.inr (.inr (i, g))) l

open Classical in
def IsAbsPropPred30 (n : ℕ) (e : ι → ℕ) (pl : ℕ → φ → ι) : CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k) → CombinatoricsGraphNs618 ι κ φ s → ℕ
  | .inr (.inl i), l => match l with
    | .inl m => e m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => e (pl j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then e m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | _, _ => 0
end val_prod_le_lem

def PolynomialRingsStruct70 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (x : CoreArithmeticNs30 ι φ s k), 1 ≤ k →
  ∀ l, (polynomialRingsDef_1060 ι κ φ n s k x).τ l ≤ 1

def IsMvpolyPolyCardLePred24 : Prop := MvpolyPolyLogStruct6 → IsLogLePred80 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → φ → ι) (w : ℕ → φ → ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ) (q : ℕ)
    (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ) (x : CoreArithmeticNs30 ι φ s k),
    (((Q + 1) * constantSizeC k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 < w j f ∧ w j f ∣ M ∧ artinGaloisDef (w j f) ≤ J / 4) ∧
      Pairwise (fun f f' => IsCoprime (w j f) (w j f'))) →
    ¬ (q : ℤ) ∣ M →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * constantSizeC k : ℕ) : ℝ) * (artinGaloisDef (y l) - e l * Real.log q) ≤ J) →
    (∀ i, ArtinGaloisNs60 k ((Q + 1) * constantSizeC k) J (ρ i)) → (∀ j < s, ∀ f, y (pl j f) = w j f) → IsPolynomialRingsLePred62 x g τ γ →
    CoprimeLogStruct (polynomialRingsDef_1060 ι κ φ n s k x) Q J q (IsAbsMvpolyPolyLePred2 (s := s) (k := k) n y w ρ pl) (IsAbsPropPred30 (s := s) (k := k) n e pl)

def MvpolyPolyPrimeStruct52 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (pl : ℕ → φ → ι)
  (w : ℕ → φ → ℤ) (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ) (q p : ℕ) (z : ι → ℤ), p.Prime → ¬ (p : ℤ) ∣ q →
  (∀ i, aeval (fun l => (y l : ℚ) / (q : ℚ) ^ e l) (ρ i) = 0) → (∀ j < s, ∀ f, y (pl j f) = w j f) →
  IsPolynomialRingsEqPred136 q ((p : ℤ) ^ n) y e z →
  (∀ v, IsPolynomialRingsEqPred136 q ((p : ℤ) ^ n) (IsAbsMvpolyPolyLePred2 (s := s) (k := k) n y w ρ pl v) (IsAbsPropPred30 (s := s) (k := k) n e pl v)
      (artinGaloisDef_864 (s := s) (k := k) n z ρ (fun j f => X (pl j f)) v)) ∧
    ∀ c, (p : ℤ) ^ n ∣ eval z (ρ c)

end Arithmetic2.E.WittSubspaceNs908
