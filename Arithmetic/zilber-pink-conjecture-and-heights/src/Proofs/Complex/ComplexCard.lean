import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly15
import Proofs.Polynomial.PolyMatrixTrace9

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_7725
open aux_sym_6671 aux_sym_6671.aux_sym_3199

def auxDef_1665 (P : ∀ {n : ℕ} (_ : MatrixSumStruct n) (ι : Type) [Fintype ι] [DecidableEq ι], ℕ → ℕ → Prop) : Prop :=
  ∀ n (L : MatrixSumStruct n) (ι : Type) [Fintype ι] [DecidableEq ι] (c₀ R : ℕ), aux_sym_6058 R → n ≤ R → (∀ i j k, |L.c i j k| ≤ R) →
    Fintype.card ι ≤ R → c₀ ≤ R → P L ι c₀ R
def AuxNs488 (F : ℕ → ℕ) : Prop := auxDef_1665 fun L ι _ _ c₀ R => (aux_sym_8060 L).Nonempty → ∃ c ≤ F R,
  ∀ (O : ValuationSubring ℂ) β U (d : Loc L ι c₀ O β U), d.AuxNs4273 → AuxNs882 L O ((c.factorial * β) ^ c) U
def auxDef_11151 (F : ℕ → ℕ) : Prop := auxDef_1665 fun L ι _ _ c₀ R => aux_sym_5796 (F R) (AuxNs5395 c₀ L ι)

end aux_sym_4729.aux_sym_7725
