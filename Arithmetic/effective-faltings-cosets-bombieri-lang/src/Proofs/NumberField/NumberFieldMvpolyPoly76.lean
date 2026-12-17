module
public import Proofs.Polynomial.PolyPrimeLog4

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6011
open Polynomial NumberField

def auxDef_618 (g : ℤ[X]) : MvPolynomial (Fin 2) (𝓞 ℚ) :=
  MvPolynomial.X 1 * ∑ i ∈ Finset.range (g.natDegree + 1),
    MvPolynomial.C ((g.coeff i : ℤ) : 𝓞 ℚ) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (g.natDegree - i)

def polyDef_194 : Prop := ∀ g : ℤ[X], (auxDef_618 g).IsHomogeneous (g.natDegree + 1)

def AuxNs6611 : Prop :=
  ∀ g : ℤ[X], 1 ≤ g.natDegree → (g.map (Int.castRingHom ℚ)).Separable →
    Squarefree (MvPolynomial.map (algebraMap (𝓞 ℚ) ℚ) (auxDef_618 g))

def AuxNs1768 : Prop :=
  ∀ (g : ℤ[X]) (B : ℝ), (∀ i, Real.log (max 1 |(g.coeff i : ℝ)|) ≤ B) → ∀ c, aux_sym_5167.aux_sym_349.aux_sym_2211 ((auxDef_618 g).coeff c) ≤ B

def polyDef_169 : Prop :=
  ∀ (g : ℤ[X]) (a b : ℤ),
    aux_sym_5167.AuxNs477.auxDef_426 (auxDef_618 g) (a : 𝓞 ℚ) (b : 𝓞 ℚ) = ((b * AuxNs3019.aux_decl_911 g a b : ℤ) : 𝓞 ℚ)

def AuxNs2164 : Prop :=
  ∀ (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 ℚ)) (a b c : ℤ), IsCoprime a b → c ≠ 0 →
    aux_sym_5167.AuxNs477.auxDef_426 G (a : 𝓞 ℚ) (b : 𝓞 ℚ) = (c : 𝓞 ℚ) →
      aux_sym_5167.AuxNs477.mvpolyFinrankIdealDef_2 q G (a : 𝓞 ℚ) (b : 𝓞 ℚ) ≤ Real.log (aux_sym_4157.aux_sym_9553 c.natAbs)

def AuxNs840 : Prop :=
  ∀ a b : ℤ, IsCoprime a b → b ≠ 0 →
    aux_sym_4157.ht (((a : 𝓞 ℚ) : ℚ) / ((b : 𝓞 ℚ) : ℚ)) = Real.log (max |(a : ℝ)| |(b : ℝ)|)

def auxDef_1137 : Prop := aux_sym_5167.aux_sym_349.aux_sym_7133 ℚ = 1 ∧ ∀ b : ℤ, b ≠ 0 → (b : 𝓞 ℚ) ≠ 0

end aux_sym_5167.AuxNs6011
