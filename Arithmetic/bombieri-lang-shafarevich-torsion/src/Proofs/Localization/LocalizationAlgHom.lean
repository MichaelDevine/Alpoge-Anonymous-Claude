module
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

namespace aux_sym_5167.AuxStruct51



def AuxNs2370 (A : Type) [CommRing A] : Type := FractionRing A

variable (k A : Type) [CommRing k] [CommRing A] [IsDomain A] [Algebra k A]

noncomputable instance : Field (AuxNs2370 A) := inferInstanceAs (Field (FractionRing A))

noncomputable instance : Algebra A (AuxNs2370 A) := inferInstanceAs (Algebra A (FractionRing A))

instance : IsFractionRing A (AuxNs2370 A) := inferInstanceAs (IsFractionRing A (FractionRing A))

noncomputable abbrev AuxNs2370.algHomDef_11 : Algebra k (AuxNs2370 A) :=
  ((algebraMap A (AuxNs2370 A)).comp (algebraMap k A)).toAlgebra

end aux_sym_5167.AuxStruct51
