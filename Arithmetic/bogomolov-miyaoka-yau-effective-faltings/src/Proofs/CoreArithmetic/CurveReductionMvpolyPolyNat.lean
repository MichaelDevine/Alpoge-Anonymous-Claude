module
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticNs88

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

def CoreArithmeticNs88.mvpoly_poly_nat_deg_le_lem (g : ℕ) (hg : 2 ≤ g) : CoreArithmeticNs88 g := ⟨4 * (8 * g - 8), by simp only [Finset.mem_Icc]; omega⟩

structure CoreArithmeticNs2900 (s : ArtinGaloisNs502) (ψ φ : Type) extends CoreArithmeticStruct222 s φ where
  pivot : Fin (coreArithmeticDef_1262 s.σ.g (4 * (8 * s.σ.g - 8)))
  first : ψ → s.σ.Γ
  second : ψ → s.σ.Γ
  power : ℕ
  power_pos : 0 < power
  val_fld_848 : φ → Set (CoreArithmeticNs2110 (Fin s.β.r))
  root : Fin s.β.r
  core_arithmetic_prop_of_prime_lem_8 : ∀ f, WittSubspaceNs32.ArtinGaloisNs2378 (val_fld_848 f) Finset.univ root
  ne_of_mem : ∀ f, ∀ q ∈ val_fld_848 f, q.2.2.1 ≠ q.2.2.2
  prop_fld_2130 : ∀ f v, IsCoreArithmeticEqPred1034 (val_fld_848 f) v → .inr v ∈ lines f
  raise : φ → Fin s.β.r → Fin s.β.r → ℕ
  lower : φ → Fin s.β.r → Fin s.β.r → ℕ

abbrev CoreArithmeticNs2900.coreArithmeticDef_946 {s : ArtinGaloisNs502} {ψ φ : Type} (c : CoreArithmeticNs2900 s ψ φ) : CoreArithmeticStruct508 s.σ.g :=
  ⟨CoreArithmeticNs88.mvpoly_poly_nat_deg_le_lem s.σ.g s.σ.two_le, c.pivot⟩

structure CoreArithmeticNs244 (R : Type) [CommRing R] where
  num : R[X][Y]
  den : R[X][Y]
  prop_fld_1980 : R[X][Y]
  prop_fld_684 : R[X][Y]
  n : R[X]
  prop_fld_1234 : R[X]
  prop_fld_352 : ℕ
  a : R[X]
  χ : R[X][Y]
  lcInv : R

namespace CoreArithmeticNs244

variable {R S : Type} [CommRing R] [CommRing S] (P : CoreArithmeticNs244 R)

def schemesCurvesDef_528 (f : R →+* S) : CoreArithmeticNs244 S where
  num := P.num.map (mapRingHom f)
  den := P.den.map (mapRingHom f)
  prop_fld_1980 := P.prop_fld_1980.map (mapRingHom f)
  prop_fld_684 := P.prop_fld_684.map (mapRingHom f)
  n := P.n.map f
  prop_fld_1234 := P.prop_fld_1234.map f
  prop_fld_352 := P.prop_fld_352
  a := P.a.map f
  χ := P.χ.map (mapRingHom f)
  lcInv := f P.lcInv

def coeffDef_66 : R[X] := C P.lcInv * P.χ.coeff 0

variable {s : ArtinGaloisNs502} (b : CoreArithmeticNs1012 s R) (A B : s.σ.Γ) (e : ℕ)

structure ArtinGaloisNs2492 : Prop where
  fraction : b.mvpolyPolyDef_636 A ∣ b.coreArithmeticDef_472 A (s.σ.s B 1) * P.den - b.coreArithmeticDef_472 A (s.σ.s B 0) * P.num
  nonzero : CoreArithmeticNs3932 P.prop_fld_352 P.prop_fld_1234 P.n
  polar : b.mvpolyPolyDef_636 A ∣ derivative (b.mvpolyPolyDef_636 A) ^ s.σ.coreArithmeticDef_362 * P.prop_fld_1980 - C P.n
  wronskian : b.mvpolyPolyDef_636 A ∣
    polynomial_rings_eq_lem_1032 (b.mvpolyPolyDef_636 A) P.den P.num * P.prop_fld_684 - C (P.n * P.coeffDef_66 ^ e)
  val_fld_6388 : CoreArithmeticNs3424 s.σ.coreArithmeticDef_362 P.χ
  coeff_nat_deg_le_fld : ∀ j, (P.χ.coeff j).natDegree ≤ (s.σ.coreArithmeticDef_362 - j) * s.σ.coreArithmeticDef_362
  eqn : b.mvpolyPolyDef_636 A ∣ ∑ j ∈ Finset.range (s.σ.coreArithmeticDef_362 + 1), C (P.χ.coeff j) *
    (b.coreArithmeticDef_472 A (s.σ.s B 0) * s.σ.derivDef_90 b.mvpolyPolyDef_636 (b.coreArithmeticDef_472 A) B) ^ j *
      b.coreArithmeticDef_472 A (s.σ.s A 0) ^ (s.σ.coreArithmeticDef_362 * (s.σ.coreArithmeticDef_362 - j))
  detDef_34 : CoreArithmeticNs3424 (s.σ.coreArithmeticDef_362 * s.σ.coreArithmeticDef_362) P.coeffDef_66
  artin_galois_eq_lem_1140 : P.coeffDef_66 ^ e ∣ 1 - P.a * P.n

def core_arithmetic_le_lem_12 : Set R :=
  insert b.U (coeffDef_48 (b.mvpolyPolyDef_636 A) ∪ coeffDef_48 P.num ∪ coeffDef_48 P.den ∪ coeffDef_48 P.prop_fld_1980 ∪
    coeffDef_48 P.prop_fld_684 ∪ mvpolyPolyDef_422 P.n ∪ mvpolyPolyDef_422 P.a ∪ mvpolyPolyDef_422 (P.coeffDef_66 ^ e) ∪
      ⋃ i, coeffDef_48 (b.coreArithmeticDef_472 A (s.basis i) %ₘ b.mvpolyPolyDef_636 A))

end CoreArithmeticNs244

structure CoreArithmeticNs2456 (s : ArtinGaloisNs502) (ψ φ : Type) (R : Type) [CommRing R] where
  base : CoreArithmeticNs1012 s R
  classes : CoreArithmeticNs3828 s φ R
  pair : ψ → CoreArithmeticNs244 R
  part : φ → Fin s.β.r → Fin s.β.r → R
  prop_fld_1516 : φ → Fin s.β.r → Fin s.β.r → R

namespace CoreArithmeticNs2456

variable {s : ArtinGaloisNs502} {ψ φ R S : Type} [CommRing R] [CommRing S] (t : CoreArithmeticNs2456 s ψ φ R)

def schemesCurvesDef_528 (f : R →+* S) : CoreArithmeticNs2456 s ψ φ S where
  base := t.base.schemesCurvesDef_528 f
  classes := t.classes.schemesCurvesDef_528 f
  pair c := (t.pair c).schemesCurvesDef_528 f
  part c i j := f (t.part c i j)
  prop_fld_1516 c i j := f (t.prop_fld_1516 c i j)

variable (c : CoreArithmeticNs2900 s ψ φ)

def small (f : φ) : R := if c.ε f = 0 then t.base.U else t.base.prop_fld_1488

def coreArithmeticDef_1140 (f : φ) : R := if c.ε f = 0 then t.base.prop_fld_1488 else t.base.U

structure ArtinGaloisNs2492 : Prop where
  base : t.base.ArtinGaloisNs2492
  classes : t.classes.ArtinGaloisNs2492 c.toCoreArithmeticStruct222 t.base
  pair : ∀ f, (t.pair f).ArtinGaloisNs2492 t.base (c.first f) (c.second f) c.power
  matrix_linear_prop_of_matrix_det_lem_18 : ∀ f, t.classes.scale f (.inl c.coreArithmeticDef_946) = t.base.q ^ (8 * (8 * s.σ.g - 8) * c.ε f)
  prop_fld_1216 : ∀ f (i : CoreArithmeticStruct508 s.σ.g), 4 * (8 * s.σ.g - 8) < i.1.1 →
    t.classes.scale f (.inl i) = t.base.abs_eq_lem_636 ^ (c.A * c.ε f)
  part : ∀ f i j, i ≠ j → (t.base.value_2 j - t.base.value_2 i) * t.small c f ^ c.raise f i j =
    t.small c f ^ c.lower f i j * t.part f i j
  prop_fld_1516 : ∀ f i j, i ≠ j → t.part f i j * t.prop_fld_1516 f i j = t.small c f

def core_arithmetic_le_lem_12 : ψ ⊕ φ → Set R
  | .inl f => (t.pair f).core_arithmetic_le_lem_12 t.base (c.first f) c.power
  | .inr f => insert (t.small c f) (t.classes.core_arithmetic_le_lem_12 c.toCoreArithmeticStruct222 t.base f ∪ t.base.artin_galois_eq_lem_56 '' c.val_fld_848 f ∪
      Set.range (fun mvpolyPolyAbsDef_78 : Fin s.β.r × Fin s.β.r => t.part f mvpolyPolyAbsDef_78.1 mvpolyPolyAbsDef_78.2) ∪
      Set.range fun mvpolyPolyAbsDef_78 : Fin s.β.r × Fin s.β.r => t.prop_fld_1516 f mvpolyPolyAbsDef_78.1 mvpolyPolyAbsDef_78.2)

def sumDef_10 : ψ ⊕ φ → R
  | .inl _ => t.base.prop_fld_1488
  | .inr f => t.coreArithmeticDef_1140 c f * t.base.abs_eq_lem_636 ^ c.ε f

end CoreArithmeticNs2456

end Arithmetic2.CurveReduction
