module
public import Proofs.General.AuxLemmas259

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.Dual.AuxNs6686

open Module Polynomial
open scoped NNReal

def valuationAlgHomNnrealDef_6 : Prop := auxDef_7897 fun E F _ _ _ _ _ _ => ∀ (s : aux_sym_3292) (v : Valuation F ℝ≥0) (p : ℕ) (y : F)
  (β : ℕ → aux_sym_7787) (u : E), 0 < p → AuxNs3083 s (v.comap (algebraMap E F)) →
  y ^ p + ∑ j ∈ Finset.range p, algebraMap aux_sym_7787 F (β j) * y ^ j = algebraMap E F u →
  (∀ x : F, ∃ a : Fin p → E, x = ∑ j, algebraMap E F (a j) * y ^ (j : ℕ)) →
  (∀ a : Fin p → E, v (∑ j, algebraMap E F (a j) * y ^ (j : ℕ)) =
    Finset.univ.sup fun j => v (algebraMap E F (a j))) →
  AuxNs3083 s v

def AuxNs6140 : Prop := auxDef_7897 fun E F _ _ _ _ _ _ => ∀ (v : Valuation F ℝ≥0) (g p : ℕ) (T : Fin g → E)
  (i : Fin g) (y : F) (β : ℕ → aux_sym_7787), AuxNs1400 → FiniteDimensional E F →
  AuxNs564 (v.comap (algebraMap E F)) T → v y ≤ 1 → (∀ j < p, v (algebraMap aux_sym_7787 F (β j)) ≤ 1) →
  y ^ p + ∑ j ∈ Finset.range p, algebraMap aux_sym_7787 F (β j) * y ^ j = algebraMap E F (T i) →
  (∀ x : F, v x ≤ 1 → ∃ a : Fin p → E, x = ∑ j, algebraMap E F (a j) * y ^ (j : ℕ) ∧
    ∀ j, v (algebraMap E F (a j)) ≤ 1) →
  AuxNs564 v (Function.update (algebraMap E F ∘ T) i y)

end aux_sym_5167.aux_sym_6953.Dual.AuxNs6686
