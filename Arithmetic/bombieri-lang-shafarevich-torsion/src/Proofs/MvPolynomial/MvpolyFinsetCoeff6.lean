module
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual.AuxNs4317
open MvPolynomial

variable {ι B : Type} [Fintype ι]

def finsetSumDef_7 [DecidableEq B] (β : ι → B) (b : B) (m : ι →₀ ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i => β i = b), m i

def mvpolyCoeffFinsuppDef_14 [Fintype B] [DecidableEq B] {R : Type} [CommSemiring R] (β : ι → B) (o : B → ι) (D : B → ℕ)
    (P : MvPolynomial ι R) : MvPolynomial ι R :=
  ∑ m ∈ P.support, MvPolynomial.monomial (m + ∑ b, (D b - finsetSumDef_7 β b m) • Finsupp.single (o b) 1) (P.coeff m)

def AuxNs3338 : Prop :=
  ∀ (ι B R K : Type) [Fintype ι] [Fintype B] [DecidableEq B] [CommRing R] [Field K] [Algebra R K]
    (β : ι → B) (o : B → ι) (D : B → ℕ) (P : MvPolynomial ι R), (∀ b, β (o b) = b) →
    (∀ m ∈ P.support, ∀ b, finsetSumDef_7 β b m ≤ D b) →
    (∀ y : ι → K, (∀ b, y (o b) ≠ 0) → aeval y (mvpolyCoeffFinsuppDef_14 β o D P) =
      (∏ b, y (o b) ^ D b) * aeval (fun i => y i / y (o (β i))) P) ∧
    (∀ (κ : B → K) (y : ι → K), aeval (fun i => κ (β i) * y i) (mvpolyCoeffFinsuppDef_14 β o D P) =
      (∏ b, κ b ^ D b) * aeval y (mvpolyCoeffFinsuppDef_14 β o D P)) ∧
    (mvpolyCoeffFinsuppDef_14 β o D P).IsHomogeneous (∑ b, D b)

end aux_sym_5167.aux_sym_6953.Dual.AuxNs4317
