module

public import Proofs.Measure.MeasurableMeasureZmodExists3
public import Proofs.Measure.MeasureIntegralPrime14

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W} {η l : ℝ}

def auxDef_6286 (D : AuxNs413 W) (η l : ℝ) {j : ℕ} (G : aux_sym_6687 W j) (G' q : aux_sym_6687 W (j + 1)) : Prop :=
  ∃ O : AuxNs5555 D η l G, O.Lift 1 (aux_sym_6937 η l) G' ∧ O.Lift (aux_sym_5292 η l) (aux_sym_18 η l) q ∧
    ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ L, AuxNs2909 L →
    dist (aux_decl_243 W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ

variable [W.IsDense]
theorem aux_lem_2432 (h : aux_sym_5591 p η l) {j : ℕ} {G : aux_sym_6687 W j} (hG : aux_sym_8606 D η l j G) :
    ∃ G' q, aux_sym_8606 D η l (j + 1) G' ∧ auxDef_6286 D η l G G' q := by
  obtain ⟨O⟩ := aux_nonempty_lem_86 h hG
  have hx : O.Lift l.toNNReal (Set.univ.indicator fun _ => l.toNNReal)
      (fun E => l.toNNReal • auxDef_6216 G E) := by
    simpa [Set.indicator_univ, Pi.smul_def] using (O.aux_lem_468 h hG).smul h hG l.toNNReal
  obtain ⟨q, hq, -⟩ := O.zmod_exists_of_measurable_indicator_lem h hG MeasurableSet.univ (Set.subset_univ _) hx
  have ⟨G', hG', hd⟩ := O.dist_nnreal_le_lem_2 h hG hq
  exact ⟨_, q, hG'.aux_decl_173 h hG, O, hG', hq, hd⟩
structure AuxNs896 (D : AuxNs413 W) (η l : ℝ) where
  G : ∀ j, aux_sym_6687 W j
  q : ∀ j, aux_sym_6687 W (j + 1)
  zero : G 0 = fun _ => 0
  good : ∀ j, aux_sym_8606 D η l j (G j)
  step : ∀ j, auxDef_6286 D η l (G j) (G (j + 1)) (q j)

theorem aux_lem_16527 (h : aux_sym_5591 p η l) : Nonempty (AuxNs896 D η l) := by
  choose aux_sym_8270 q hg hs using fun j G (hG : aux_sym_8606 D η l j G) => aux_lem_2432 h hG
  let T : ∀ j, {G : aux_sym_6687 W j // aux_sym_8606 D η l j G} := fun j =>
    Nat.rec ⟨_, aux_lem_3329 h⟩ (fun j G => ⟨_, hg j _ G.2⟩) j
  exact ⟨⟨fun j => (T j).1, fun j => q j _ (T j).2, rfl, fun j => (T j).2, fun j => hs j _ (T j).2⟩⟩
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
