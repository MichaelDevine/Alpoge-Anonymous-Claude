module
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

namespace Arithmetic2.PolynomialRingsNs260



def CoreArithmeticNs1350 (A : Type) [CommRing A] : Type := FractionRing A

variable (k A : Type) [CommRing k] [CommRing A] [IsDomain A] [Algebra k A]

noncomputable instance : Field (CoreArithmeticNs1350 A) := inferInstanceAs (Field (FractionRing A))

noncomputable instance : Algebra A (CoreArithmeticNs1350 A) := inferInstanceAs (Algebra A (FractionRing A))

instance : IsFractionRing A (CoreArithmeticNs1350 A) := inferInstanceAs (IsFractionRing A (FractionRing A))

noncomputable abbrev CoreArithmeticNs1350.coreArithmeticDef_92 : Algebra k (CoreArithmeticNs1350 A) :=
  ((algebraMap A (CoreArithmeticNs1350 A)).comp (algebraMap k A)).toAlgebra

end Arithmetic2.PolynomialRingsNs260
