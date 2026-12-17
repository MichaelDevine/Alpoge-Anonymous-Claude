import Proofs.Metric.ZmodPrimeDist9
import Proofs.ZMod.ZmodPrimeNnreal3

open scoped NNReal
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p}

private theorem of_zmod_lem_65 {j : ℕ} {L : aux_sym_1797 → ZMod (p ^ (j + 1))} (hL : AuxNs2909 L) :
    AuxNs2909 (aux_sym_1611 p 0 ∘ L) ∧ AuxNs2909 (aux_sym_5456 p j ∘ L) ∧ Indep (aux_sym_1611 p 0 ∘ L) (aux_sym_5456 p j ∘ L) :=
  aux_sym_3104.1 (aux_sym_4366.aux_lem_29502 hL (zmod_bijective_lem_7 j))

private theorem eq_of_zmod_lem_226 {j : ℕ} {L : aux_sym_1797 → ZMod (p ^ (j + 1))} (hL : AuxNs2909 L) :
    aux_sym_9505 W L = aux_sym_9505 W (aux_sym_1611 p 0 ∘ L) ⊞₂ aux_sym_9505 W (aux_sym_5456 p j ∘ L) := by
  rw [← (aux_sym_9780 (of_zmod_lem_65 hL).2.2).1]
  exact aux_eq_lem_12077 (fun _ _ e => (zmod_bijective_lem_7 j).1 e) fun _ _ e => by simp only [aux_sym_352, Function.comp, e]

private theorem zmod_eq_lem_228 {D : AuxNs413 W} {η l : ℝ} (L : AuxNs896 D η l) :
    ∀ j (E : aux_sym_1797 → ZMod (p ^ j)), AuxNs2909 E → aux_decl_293 L j j E = aux_sym_9505 W E
  | 0, E, _ => by
    have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    rw [show aux_decl_293 L 0 0 = L.G 0 from rfl, L.zero]
    exact ((aux_eq_lem_12077 (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl).trans (aux_eq_zero_lem_579 ())).symm
  | j + 1, E, hE => by
    rw [eq_of_zmod_lem_226 hE, ← zmod_eq_lem_228 L j _ (of_zmod_lem_65 hE).2.1]
    rfl

theorem aux_lem_942 : zmodPrimeNnrealDef_7 := by
  intro p _ _ W _ j l η D L E hE
  exact zmod_eq_lem_228 L j E hE

end aux_sym_5167.E.AuxNs6906
