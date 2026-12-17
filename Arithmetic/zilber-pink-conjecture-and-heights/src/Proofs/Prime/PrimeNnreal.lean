import Proofs.Topology.ZmodPrimeFilter5
import Proofs.Measure.MeasureMatrixZmod19
import Proofs.Measure.MeasureZmodPrime131

open scoped NNReal
noncomputable section
namespace aux_sym_5167.E.AuxNs6720
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_4249.aux_sym_1256.AuxNs4037

namespace AuxNs162
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} {η l : ℝ}

theorem aux_sym_302 (h : aux_sym_5591 p η l) (L : AuxNs896 D η l) (j : ℕ) :
    Le ((L.G j).up (j + 1)) (L.G (j + 1)) ∧ AuxStruct273 (fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) ∧
      Le (fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E := by
  obtain ⟨O, hG', -⟩ := L.step j
  have hG := L.good j
  have hb := AuxNs5555.Lift.box (O := O) h hG hG' (O.aux_lem_27726 h hG)
  exact ⟨(O.aux_lem_27726 h hG).mono h hG hG' le_rfl fun _ _ => zero_le, hb.aux_sym_2841,
    hb.mono h hG hb le_rfl fun _ _ => le_rfl⟩

end AuxNs162

theorem aux_lem_5643 : AuxNs162 := by
  intro p _ _ aux_sym_1473 n j η l S h ⟨D, L, hL⟩ hj
  have hj' : j + 1 ≤ n := Nat.succ_le_of_lt hj
  obtain ⟨le, aux_sym_2841, flat⟩ := AuxNs162.aux_sym_302 h L j
  have key : (L.G j).up n = ((L.G j).up (j + 1)).up n := (aux_lem_7278 j.le_succ hj' (L.G j)).symm
  rw [hL j, hL (j + 1), key]
  refine ⟨aux_lem_32471 hj' le, ?_, ?_⟩
  · exact aux_lem_33210 (x := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) hj' aux_sym_2841
  · exact aux_lem_32471 (x := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E)
      (y := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) hj' flat

end aux_sym_5167.E.AuxNs6720
