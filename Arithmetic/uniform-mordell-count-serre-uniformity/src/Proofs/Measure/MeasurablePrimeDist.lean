module

public import Proofs.Measure.MeasurableMeasureZmodExists
public import Proofs.Measure.MeasurePrimeFilter5

@[expose] public section

open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_1256
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W} {η l : ℝ}

def auxDef_6286 (D : AuxNs413 W) (η l : ℝ) {j : ℕ} (G : aux_sym_6687 W j) (G' q : aux_sym_6687 W (j + 1)) : Prop :=
  ∃ O : AuxNs5555 D η l G, O.Lift 1 (aux_sym_6937 η l) G' ∧ O.Lift (aux_sym_5292 η l) (aux_sym_18 η l) q ∧ ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ L, AuxNs2909 L →
    dist (aux_decl_243 W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ

variable [W.IsDense]
theorem aux_lem_2432 (h : aux_sym_5591 p η l) {j : ℕ} {G : aux_sym_6687 W j} (hG : aux_sym_8606 D η l j G) :
    ∃ G' q, aux_sym_8606 D η l (j + 1) G' ∧ auxDef_6286 D η l G G' q := by
  obtain ⟨O⟩ := aux_nonempty_lem_86 h hG
  have hf : O.Lift l.toNNReal (Set.univ.indicator fun _ => l.toNNReal) fun E => l.toNNReal • auxDef_6216 G E := by
    have := (O.aux_lem_468 h hG).smul h hG l.toNNReal
    convert this using 1
    · simp
    · funext μ; simp
  obtain ⟨q, hq, -⟩ := O.zmod_exists_of_measurable_indicator_lem h hG MeasurableSet.univ (Set.subset_univ _) hf
  obtain ⟨G', hG', hρ⟩ := O.dist_nnreal_le_lem_2 h hG hq
  exact ⟨G', q, hG'.aux_decl_173 h hG, O, hG', hq, hρ⟩

structure AuxNs896 (D : AuxNs413 W) (η l : ℝ) where
  G : ∀ j, aux_sym_6687 W j
  q : ∀ j, aux_sym_6687 W (j + 1)
  zero : G 0 = fun _ => 0
  good : ∀ j, aux_sym_8606 D η l j (G j)
  step : ∀ j, auxDef_6286 D η l (G j) (G (j + 1)) (q j)

theorem aux_lem_16527 (h : aux_sym_5591 p η l) : Nonempty (AuxNs896 D η l) := by
  choose aux_sym_8270 q hg hs using fun (j : ℕ) (G : {G : aux_sym_6687 W j // aux_sym_8606 D η l j G}) => aux_lem_2432 h G.2
  let S : ∀ j, {G : aux_sym_6687 W j // aux_sym_8606 D η l j G} := fun j =>
    Nat.rec ⟨fun _ => 0, aux_lem_3329 h⟩ (fun j G => ⟨aux_sym_8270 j G, hg j G⟩) j
  exact ⟨⟨fun j => (S j).1, fun j => q j (S j), rfl, fun j => (S j).2, fun j => hs j (S j)⟩⟩

end aux_sym_4249.aux_sym_1256
