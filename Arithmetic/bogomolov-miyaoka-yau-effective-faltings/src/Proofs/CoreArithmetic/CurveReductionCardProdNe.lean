module
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticNs88

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

def CoreArithmeticNs88.card_prod_ne_zero_lem (g : ℕ) (hg : 2 ≤ g) : CoreArithmeticNs88 g := ⟨4, by simp only [Finset.mem_Icc]; omega⟩

abbrev ArtinGaloisNs502.coreArithmeticDef_560 (s : ArtinGaloisNs502) (c : Fin (coreArithmeticDef_1262 s.σ.g 4)) : CoreArithmeticStruct444 s.σ.g :=
  .inl ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, c⟩

structure CoreArithmeticNs3926 (s : ArtinGaloisNs502) (φ : Type) extends CoreArithmeticStruct222 s φ where
  pivot : Fin (coreArithmeticDef_1262 s.σ.g 4)
  line : φ → Fin (coreArithmeticDef_1262 s.σ.g 4) → s.CoreArithmeticStruct60
  core_arithmetic_eq_lem_3954 : ∀ f l, line f l ∈ lines f
  polynomialRingsDef_1234 : φ → Fin (coreArithmeticDef_1262 s.σ.g 4) → CoreArithmeticStruct444 s.σ.g → Fin s.coreArithmeticDef_822
  deriv_supp_norm_eq_zero_lem : φ → Fin (coreArithmeticDef_1262 s.σ.g 4) → Fin (coreArithmeticDef_1262 s.σ.g 4) → CoreArithmeticStruct444 s.σ.g → Fin s.coreArithmeticDef_822
  prop_fld_1144 : ∀ f l c i, (deriv_supp_norm_eq_zero_lem f l c i : ℕ) = polynomialRingsDef_1234 f l i + if i = s.coreArithmeticDef_560 c then 1 else 0
  index : φ → Fin (coreArithmeticDef_1262 s.σ.g 4) → ℕ

structure CoreArithmeticNs970 (s : ArtinGaloisNs502) (φ : Type) (R : Type) [CommRing R] where
  base : CoreArithmeticNs1012 s R
  classes : CoreArithmeticNs3828 s φ R
  θ : φ → Fin (coreArithmeticDef_1262 s.σ.g 4) → R
  M : φ → Fin (coreArithmeticDef_1262 s.σ.g 4) → R

namespace CoreArithmeticNs970

variable {s : ArtinGaloisNs502} {φ R S : Type} [CommRing R] [CommRing S] (t : CoreArithmeticNs970 s φ R)

def schemesCurvesDef_528 (f : R →+* S) : CoreArithmeticNs970 s φ S where
  base := t.base.schemesCurvesDef_528 f
  classes := t.classes.schemesCurvesDef_528 f
  θ c i := f (t.θ c i)
  M c i := f (t.M c i)

structure ArtinGaloisNs2492 (c : CoreArithmeticNs3926 s φ) : Prop where
  base : t.base.ArtinGaloisNs2492
  classes : t.classes.ArtinGaloisNs2492 c.toCoreArithmeticStruct222 t.base
  prop_fld_1154 : ∀ f, t.classes.scale f (.inr true) = 1
  prop_fld_794 : ∀ f a, t.θ f a * t.classes.scale f (s.coreArithmeticDef_560 a) = t.base.abs_eq_lem_636 ^ (8 * c.ε f)
  prop_fld_1216 : ∀ f (i : CoreArithmeticStruct508 s.σ.g), 6 ≤ i.1.1 → i.1.1 ≤ 9 →
    t.classes.scale f (.inl i) = t.base.abs_eq_lem_636 ^ (c.A * c.ε f)
  dual : ∀ f a, ∑ l, t.M f l * ((t.classes.table f (c.line f l)).τ (c.deriv_supp_norm_eq_zero_lem f l a)).coeff (c.index f l) =
    if a = c.pivot then t.base.U * t.base.q ^ (8 * c.ε f) * t.classes.scale f (s.coreArithmeticDef_560 a) else 0

def core_arithmetic_le_lem_12 (c : CoreArithmeticNs3926 s φ) (f : φ) : Set R :=
  t.classes.core_arithmetic_le_lem_12 c.toCoreArithmeticStruct222 t.base f ∪ Set.range (t.θ f) ∪ Set.range (t.M f)

def sumDef_10 (c : CoreArithmeticNs3926 s φ) (f : φ) : R := t.base.prop_fld_1488 * t.base.abs_eq_lem_636 ^ c.ε f

end CoreArithmeticNs970

end Arithmetic2.CurveReduction
