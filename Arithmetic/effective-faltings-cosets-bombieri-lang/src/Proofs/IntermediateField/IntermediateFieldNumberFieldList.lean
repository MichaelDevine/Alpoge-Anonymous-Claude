import Proofs.Scheme.SchemeNumberFieldMvpolyDefs2

open aux_sym_4781.AuxNs326
namespace AuxNs4304

open NumberField IntermediateField

abbrev listDef_93 : Type := List aux_sym_7787 × List (List (aux_sym_7787 × List ℕ))

def AuxNs5676 {K : intermediateFieldDef_13} (x : listDef_93) (A : SchemeStruct7 K) : Prop :=
  (∀ a ∈ x.1, a ∈ K) ∧ (∀ Q ∈ x.2, ∀ t ∈ Q, t.1 ∈ K) ∧
  ∃ c : AuxNs6103 A.X (Fin x.1.length), c.AuxNs2941 (0 : algHomDef_172 A).schemeRingHomDef x.1.get ∧
    ∀ y : Fin x.1.length → aux_sym_7787, (∃ P : algHomDef_172 A, c.AuxNs2941 P.schemeRingHomDef y) ↔
      y ≠ 0 ∧ ∀ Q ∈ x.2, (Q.map fun t => t.1 * (t.2.map ((List.ofFn y).getD · 0)).prod).sum = 0

def auxDef_3244 (b n : ℕ) {K : intermediateFieldDef_13} (A : SchemeStruct7 K) : Prop :=
  auxDef_10826 A ≤ b ∧ ∀ (w : auxDef_10727 K) (E : aux_decl_879 w), n < E.p → auxDef_2373 A w

end AuxNs4304
