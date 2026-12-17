import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Proofs.Scheme.SchemeGaloisIntermediateField4
import Proofs.Computability.ComputableListOption5

open aux_sym_4781.AuxNs326
namespace AuxNs4304

open NumberField CategoryTheory

def AuxNs6453 {K : intermediateFieldDef_13} (A B : SchemeStruct7 K) : Prop :=
  ∃ (f : A.X ≅ B.X) (φ : algHomDef_172 A →+ algHomDef_172 B), ∀ P,
    (φ P).aux_sym_4280 = P.aux_sym_4280 ≫ f.hom

def AuxNs4185 (g d n N : ℕ) : Prop :=
  ∀ (K : intermediateFieldDef_13) [NumberField K] (A : Fin (N + 1) → SchemeStruct7 K),
  Module.finrank ℚ K ≤ d → (discr K).natAbs ≤ n → (∀ i, auxDef_10826 (A i) = g) →
  (∀ i (w : auxDef_10727 K) (E : aux_decl_879 w), n < E.p → auxDef_2373 (A i) w) → ∃ a b, a ≠ b ∧
    AuxNs6453 (A a) (A b)

end AuxNs4304
