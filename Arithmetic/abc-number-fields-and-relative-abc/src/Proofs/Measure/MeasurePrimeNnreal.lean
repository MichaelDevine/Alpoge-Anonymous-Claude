module
public import Proofs.Measure.MeasureZmodPrime14
import Proofs.General.Nnreal5
import Proofs.Measure.MeasurableZmodPrime

@[expose] public section
open MeasureTheory
open scoped NNReal
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_1256
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W} {η l η' l' : ℝ} [W.IsDense]

theorem aux_sym_266 (h : aux_sym_1256.aux_sym_5591 p η l) (h' : aux_sym_1256.aux_sym_5591 p η' l') (sub : aux_sym_3054 η' l' ⊆ aux_sym_3054 η l) (L : AuxNs896 D η l)
    (L' : AuxNs896 D η' l') (j : ℕ) : Le (L'.G j) (L.G j) := by
  induction j with
  | zero =>
    rw [L.zero, L'.zero]
    exact fun _ _ _ => rfl
  | succ j ih => exact AuxNs148.aux_lem_27545 h h' (L.good j) (L'.good j) ih sub (L.good (j + 1)) (L.step j) (L'.step j)

end aux_sym_4249.AuxNs4096
