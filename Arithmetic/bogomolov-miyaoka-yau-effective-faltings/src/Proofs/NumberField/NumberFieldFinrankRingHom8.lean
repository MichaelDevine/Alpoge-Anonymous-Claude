import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Proofs.Scheme.SchemeGaloisIntermediateField4
import Proofs.Computability.ComputableListOption5

open aux_sym_4781.AuxNs326
namespace AuxNs4304

open NumberField in
def numberFieldFinrankRingHomDef (b n : ℕ) (P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop) : Prop :=
  ∀ (K : intermediateFieldDef_13) [NumberField K] (A : SchemeStruct7 K) (σ : K →+* ℂ) (U : _)
    (t : Fin (auxDef_10826 A) → _) (u : _ →+ AuxNs3789 A σ),
    Module.finrank ℚ K ≤ b → auxDef_10826 A ≤ b → Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n →
    (∀ (w : auxDef_10727 K) (E : aux_decl_879 w), n < E.p → auxDef_2373 A w) →
      RingHomComplexDerivStruct2 (U := U) t u → P u.ker

end AuxNs4304
