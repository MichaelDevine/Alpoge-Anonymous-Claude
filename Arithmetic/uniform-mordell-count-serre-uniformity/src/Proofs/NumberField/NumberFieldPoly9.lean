module
public import Proofs.General.AuxLemmas993

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420.aux_sym_8946
open NumberField Module Polynomial aux_sym_4157 AuxNs3019.AuxNs6255

def AuxNs5532 : Prop := ∀ n, ∃ c : ℕ, ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
  (G : k[X][X]) (t y : K), AuxNs699 k K → AuxNs6188 G t y → auxDef_682 G n →
    (aux_decl_252 k K).encard ≤ c * ((Prod.fst '' {p : k × k | G.evalEval p.1 p.2 = 0}).encard + 1) ∧
      (G.IsPrimitive → {p : k × k | G.evalEval p.1 p.2 = 0}.encard ≤ (aux_decl_252 k K).encard + c) ∧ aux_sym_2928 k K ≤ c

def auxDef_3001 : Prop := AuxNs5532 → AuxNs4628 → ∀ n, auxDef_520 n →
  (∀ d, AuxNs6177 {d} fun C L => C * (1 + L)) → (∀ d, numberFieldFinrankAlgHomDef_30 n {d} fun C L => C * (1 + L)) → numberFieldDef_7

def auxDef_4137 : Prop := AuxNs5532 → ∀ n, auxDef_520 n →
  (AuxNs6177 Set.univ fun C L => C * (1 + L)) → (numberFieldFinrankAlgHomDef_30 n Set.univ fun C L => C * (1 + L)) → numberFieldPolyFinrankDef_18

def auxDef_6180 : Prop := AuxNs5532 → AuxNs4628 → ∀ n, auxDef_520 n →
  (∀ d, AuxNs6177 {d} fun C L => L + C) → (∀ d, numberFieldFinrankAlgHomDef_30 n {d} fun C L => L + C) → auxDef_4572

def auxDef_4556 : Prop := AuxNs5532 → auxDef_4572 → numberFieldPolyFinrankDef_62

end aux_sym_5167.aux_sym_9420.aux_sym_8946
