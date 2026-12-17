module

public import Proofs.Matrix.MatrixTendstoNhds3
public import Proofs.Finset.FinsetIff3
import Proofs.Integration.IntegralFinset2

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs65

variable {I : Finset auxDef_9505} {E : Finset ℝ}

theorem aux_lem_15804 {x : aux_sym_1917 auxDef_9505} (hx : aux_sym_141 I E x) {g : Equiv.Perm (auxDef_77 auxDef_9505)}
    (hg : Renaming g I) : aux_sym_141 I E (x.move g) := by
  obtain ⟨hc, hi⟩ := AuxNs6898.aux_lem_3909 ⟨hx.1, hx.2.1⟩ hg
  refine ⟨hc, hi, hx.2.2.1, fun s t hs hst hE => ?_⟩
  simp only [aux_sym_1917.move, hx.2.2.2 s t hs hst hE]

theorem aux_lem_18312 {x x' : aux_sym_1917 auxDef_9505} (hx : aux_sym_141 I E x) (hx' : aux_sym_141 I E x') :
    aux_sym_141 I E (x.add x') := by
  obtain ⟨hc, hi⟩ := Finset.union_self I ▸ AuxNs6898.aux_lem_10582 ⟨hx.1, hx.2.1⟩ ⟨hx'.1, hx'.2.1⟩
  refine ⟨hc, hi, hx.2.2.1, fun s t hs hst hE => ?_⟩
  simp only [aux_sym_1917.add, not_le.mpr hs, not_le.mpr (hs.trans_le hst), ↓reduceIte,
    hx.2.2.2 s t hs hst hE, hx'.2.2.2 s t hs hst hE]

end aux_sym_4249.AuxNs65
