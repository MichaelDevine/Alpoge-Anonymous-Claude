module
public import Proofs.Weierstrass.WeierstrassValuationMvpoly2
public import Proofs.Weierstrass.WeierstrassNumberFieldPoly11

@[expose] public section

namespace AuxNs3019.AuxNs345

open UpperHalfPlane Matrix Real
open scoped MatrixGroups NNReal

def matrixZmodDef_19 : Prop :=
  ∀ (k : Fin 3) (p : ℕ) [Fact (1 < p)] (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) (τ : ℍ),
    zmodComplexDef_17 k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) (g • τ) = zmodComplexDef_17 k p v τ

def zmodComplexDef_3 : Prop :=
  ∀ (k : Fin 3) (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p), v ≠ 0 → ∃ β : ℕ → ℂ,
    (∀ n, β n ∈ aux_sym_540 p) ∧
      AuxNs6518 p p (fun τ => aux_sym_3180 k p * zmodComplexDef_17 k p v τ) β

def ringHomZmodComplexDef : Prop :=
  ∀ (k : Fin 3) (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p) (s : ZMod p) (σ : ℂ ≃+* ℂ)
    (β β' : ℕ → ℂ), v ≠ 0 → IsUnit s → σ (zmodComplexDef_20 p) = zmodComplexDef_20 p ^ s.val →
    AuxNs6518 p p (fun τ => aux_sym_3180 k p * zmodComplexDef_17 k p v τ) β →
    AuxNs6518 p p (fun τ => aux_sym_3180 k p * zmodComplexDef_17 k p ![s * v 0, v 1] τ) β' →
      ∀ n, σ (β n) = β' n

def zmodDef_293 : Prop :=
  ∀ (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p) (τ : ℍ),
    zmodComplexDef_17 0 p v τ ^ 2 = (aux_sym_10519 τ - 1728) * zmodComplexDef_17 1 p v τ ∧
      zmodComplexDef_17 0 p v τ ^ 3 = aux_sym_10519 τ * (aux_sym_10519 τ - 1728) * zmodComplexDef_17 2 p v τ

def zmodComplexDef_18 : Prop :=
  ∀ (p : ℕ) [Fact (1 < p)] (a b : Fin 2 → ZMod p), a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ -b →
    (∀ τ, weierstrassZmodComplexDef p a τ ≠ weierstrassZmodComplexDef p b τ) ∧ ∃ (m A : ℕ) (β β' : ℕ → ℂ),
      (∀ n, β n ∈ aux_sym_540 p ∧ β' n ∈ aux_sym_540 p) ∧
      AuxNs6518 p A (fun τ => p ^ m * zmodComplexDef_13 p a b τ) β ∧
      AuxNs6518 p A (fun τ => p ^ m / zmodComplexDef_13 p a b τ) β'

def matrixZmodFinsetDef : Prop :=
  ∀ (p : ℕ) [Fact (1 < p)] (μ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p)))
    (M M' : Matrix (Fin 2) (Fin 2) (ZMod p)), 37 ≤ p → μ.card ≤ 6 → matrixDef_2 μ →
    IsUnit M'.det →
    (∀ a, ∃ U ∈ μ, M.mulVec a = U.mulVec (M'.mulVec a)) → ∃ U ∈ μ, M = U * M'

def mvpolyMatrixZmodDef : Prop :=
  ∀ (k : Fin 3) (p l : ℕ) [Fact (1 < p)], l.Prime → ¬ l ∣ 6 * p →
    (∀ (g : SL(2, ℤ)) (τ : ℍ), mvpolyMatrixZmodDef_4 k p l (g • τ) =
      MvPolynomial.rename (Option.map ((g.1.map ((↑) : ℤ → ZMod p)).mulVec ·))
        (mvpolyMatrixZmodDef_4 k p l τ)) ∧
    ∀ (m : Option (Fin 2 → ZMod p) →₀ ℕ) (g : SL(2, ℤ)), ∃ (A : ℕ) (β : ℕ → ℂ),
      (∀ n, ∃ c ∈ aux_sym_540 p, β n = l * c) ∧
      AuxNs6518 p A (fun τ => (mvpolyMatrixZmodDef_4 k p l (g • τ)).coeff m) β

def matrixZmodComplexDef_17 : Prop :=
  ∀ (p : ℕ) [Fact (1 < p)] (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) (τ : ℍ),
    weierstrassZmodComplexDef p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) (g • τ) =
      ((g.1 1 0 : ℂ) * τ + g.1 1 1) ^ 2 * weierstrassZmodComplexDef p v τ

def zmodComplexDef_7 : Prop :=
  ∀ (p : ℕ) [Fact (1 < p)], 3 ≤ p → ∃ c : ℤ, c ≠ 0 ∧ c ∣ 12 * p ∧
    ∀ (s s' : ZMod p) (β β' : ℕ → ℂ),
      AuxNs6518 p p (fun τ => aux_sym_3180 0 p * zmodComplexDef_17 0 p ![s, -1] τ) β →
      AuxNs6518 p p (fun τ => aux_sym_3180 0 p * zmodComplexDef_17 0 p ![s', -1] τ) β' →
      β 0 = β' 0 ∧ β 1 - β' 1 = c * (zmodComplexDef_20 p ^ s.val - zmodComplexDef_20 p ^ s'.val)

end AuxNs3019.AuxNs345
