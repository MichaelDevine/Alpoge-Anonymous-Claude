module
public import Proofs.CoreArithmetic.CurveReductionMapCoreArithmetic2662

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {R S : Type} [CommRing R] [CommRing S] {ν : IsSubadditiveTensorNorm R} {n : ℕ} {s : ArtinGaloisNs502} {ψ φ : Type}

theorem CoreArithmeticNs704.CoreArithmeticNs3446.core_arithmetic_prop_lem_476 {κ : Type} {N : ℕ} {t : CoreArithmeticNs704 κ N R} (h : t.CoreArithmeticNs3446 ν n) (f : R →+* S) :
    (t.schemesCurvesDef_528 f).CoreArithmeticNs3446 (coreArithmeticDef_2662 S) n :=
  ⟨fun c => (core_arithmetic_le_lem_6204 ν f (t.χ c)).trans (h.eqn c),
    fun γ => (core_arithmetic_le_lem_4576 ν f (t.τ γ)).trans (h.trace γ)⟩

theorem CoreArithmeticNs1012.CoreArithmeticNs3446.core_arithmetic_prop_lem_476 {t : CoreArithmeticNs1012 s R} (h : t.CoreArithmeticNs3446 ν n) (f : R →+* S) :
    (t.schemesCurvesDef_528 f).CoreArithmeticNs3446 (coreArithmeticDef_2662 S) n :=
  ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _, fun _ _ _ => Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
    Nat.zero_le _, Nat.zero_le _, fun η => (core_arithmetic_le_lem_6204 ν f (t.mvpolyPolyMvpolyDef_354 η)).trans (h.mvpolyPolyMvpolyDef_354 η),
    fun η => (core_arithmetic_le_lem_4576 ν f (t.denom η)).trans (h.denom η),
    fun η => (core_arithmetic_le_lem_4576 ν f (t.prop_fld_1540 η)).trans (h.prop_fld_1540 η), h.prop_fld_352⟩

theorem CoreArithmeticNs3828.CoreArithmeticNs3446.core_arithmetic_prop_lem_476 {t : CoreArithmeticNs3828 s φ R} (h : t.CoreArithmeticNs3446 ν n) (f : R →+* S) :
    (t.schemesCurvesDef_528 f).CoreArithmeticNs3446 (coreArithmeticDef_2662 S) n :=
  ⟨fun _ _ => Nat.zero_le _, fun c η => (h.table c η).core_arithmetic_prop_lem_476 f⟩

theorem CoreArithmeticNs244.CoreArithmeticNs3446.core_arithmetic_prop_lem_476 {t : CoreArithmeticNs244 R} (h : t.CoreArithmeticNs3446 ν n) (f : R →+* S) :
    (t.schemesCurvesDef_528 f).CoreArithmeticNs3446 (coreArithmeticDef_2662 S) n :=
  ⟨(core_arithmetic_le_lem_6204 ν f t.num).trans h.num, (core_arithmetic_le_lem_6204 ν f t.den).trans h.den,
    (core_arithmetic_le_lem_6204 ν f t.prop_fld_1980).trans h.prop_fld_1980,
    (core_arithmetic_le_lem_6204 ν f t.prop_fld_684).trans h.prop_fld_684,
    (core_arithmetic_le_lem_4576 ν f t.n).trans h.poly, (core_arithmetic_le_lem_4576 ν f t.prop_fld_1234).trans h.prop_fld_1234,
    h.prop_fld_352, (core_arithmetic_le_lem_4576 ν f t.a).trans h.inverse, (core_arithmetic_le_lem_6204 ν f t.χ).trans h.eqn,
    Nat.zero_le _⟩

theorem CoreArithmeticNs970.CoreArithmeticNs3446.core_arithmetic_prop_lem_476 {t : CoreArithmeticNs970 s φ R} (h : t.CoreArithmeticNs3446 ν n) (f : R →+* S) :
    (t.schemesCurvesDef_528 f).CoreArithmeticNs3446 (coreArithmeticDef_2662 S) n :=
  ⟨h.base.core_arithmetic_prop_lem_476 f, h.classes.core_arithmetic_prop_lem_476 f, fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _⟩

theorem CoreArithmeticNs2456.CoreArithmeticNs3446.core_arithmetic_prop_lem_476 {t : CoreArithmeticNs2456 s ψ φ R} (h : t.CoreArithmeticNs3446 ν n) (f : R →+* S) :
    (t.schemesCurvesDef_528 f).CoreArithmeticNs3446 (coreArithmeticDef_2662 S) n :=
  ⟨h.base.core_arithmetic_prop_lem_476 f, h.classes.core_arithmetic_prop_lem_476 f, fun c => (h.pair c).core_arithmetic_prop_lem_476 f,
    fun _ _ _ => Nat.zero_le _, fun _ _ _ => Nat.zero_le _⟩

end Arithmetic2.CurveReduction
