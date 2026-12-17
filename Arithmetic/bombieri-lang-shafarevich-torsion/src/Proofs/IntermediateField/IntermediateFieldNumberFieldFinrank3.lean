import Proofs.Scheme.SchemeNumberFieldMvpolyDefs

namespace AuxNs4304

open SchemeGaloisNs NumberField IntermediateField

abbrev listDef_93 : Type := List aux_sym_4014 × List (List (aux_sym_4014 × List ℕ))

def AuxNs5676 {K : AuxStruct297} (x : listDef_93) (A : AuxNs4256 K) : Prop := (∀ a ∈ x.1, a ∈ K) ∧ (∀ Q ∈ x.2, ∀ t ∈ Q, t.1 ∈ K) ∧
  ∃ c : AuxNs6103 A.X (Fin x.1.length), c.AuxNs2941 (0 : AuxStruct92 A).aux_decl_92 x.1.get ∧
    ∀ y : Fin x.1.length → aux_sym_4014, (∃ P : AuxStruct92 A, c.AuxNs2941 P.aux_decl_92 y) ↔
      y ≠ 0 ∧ ∀ Q ∈ x.2, (Q.map fun t => t.1 * (t.2.map ((List.ofFn y).getD · 0)).prod).sum = 0

def auxDef_3244 (b n : ℕ) {K : AuxStruct297} (A : AuxNs4256 K) : Prop := dim A ≤ b ∧ ∀ (w : AuxNs5604 K) (E : AuxNs79 w), n < E.p → AuxNs6688 A w

def listDef_20 [Primcodable aux_sym_4014] (β : ℕ → ℕ) : Prop := ∃ R : aux_sym_4014 × ℕ → List listDef_93, Computable R ∧
  ∀ (α : aux_sym_4014) (n : ℕ) [NumberField ℚ⟮α⟯], 2 ≤ n → Module.finrank ℚ ℚ⟮α⟯ ≤ min (β n) n → (discr ℚ⟮α⟯).natAbs ≤ n →
    (∀ x ∈ R (α, n), ∃ A : AuxNs4256 ℚ⟮α⟯, auxDef_3244 (β n) n A ∧ AuxNs5676 x A) ∧
      ∀ A : AuxNs4256 ℚ⟮α⟯, auxDef_3244 (β n) n A → ∃ x ∈ R (α, n), AuxNs5676 x A

def computableDef_38 [Primcodable aux_sym_4014] : Prop := (Computable₂ fun a b : aux_sym_4014 => a + b) ∧ Computable₂ fun a b : aux_sym_4014 => a * b

def auxDef_13059 : Prop := (∃ _ : Primcodable aux_sym_4014, computableDef_38) ∧ ∀ [Primcodable aux_sym_4014], computableDef_38 →
  (AuxNs2565.AuxNs417 → ∀ b, listDef_20 fun _ => b) ∧ (AuxNs2565.computableDef_110 → listDef_20 id)

end AuxNs4304
