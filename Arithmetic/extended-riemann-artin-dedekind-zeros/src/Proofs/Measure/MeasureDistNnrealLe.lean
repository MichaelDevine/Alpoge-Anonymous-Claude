module
public import Proofs.Measure.MeasureExpLogDefs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs6849.AuxNs682

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem le_of_dist_lem_32 {w : aux_sym_9833.AuxNs1686} (a b s p : w.A.M.F) {δ ε : ℝ}
    (hd : dist (a ⊞₂ p) (b ⊞₂ p) ≤ δ) (he : dist (a ⊞₂ s) (a ⊞₂ b) ≤ ε)
    (h1 : aux_sym_6129 (a ⊞₂ p) (a ⊞₂ s) = aux_sym_2804 a ^ 2 + aux_sym_6129 p s) (h2 : aux_sym_6129 (a ⊞₂ p) a = aux_sym_2804 a ^ 2)
    (h3 : aux_sym_6129 (b ⊞₂ p) b = aux_sym_2804 b ^ 2) (hab : aux_sym_2804 b = aux_sym_2804 a) :
    aux_sym_2804 a ^ 2 - aux_sym_2804 a * δ - aux_sym_2804 (a ⊞₂ p) * ε ≤ aux_sym_6129 p s := by
  have aux_sym_7635 := aux_lem_27896 (a ⊞₂ p) a b
  have aux_sym_4725 := aux_le_lem_3977 b (a ⊞₂ p) (b ⊞₂ p)
  have aux_sym_5959 := aux_le_lem_3977 (a ⊞₂ p) (a ⊞₂ s) (a ⊞₂ b)
  rw [aux_sym_876 b (a ⊞₂ p), aux_sym_876 b (b ⊞₂ p), h3, hab] at aux_sym_4725
  have aux_sym_989 := aux_sym_6881 a
  have hδ : aux_sym_2804 a * dist (a ⊞₂ p) (b ⊞₂ p) ≤ aux_sym_2804 a * δ := mul_le_mul_of_nonneg_left hd aux_sym_989
  have hε : aux_sym_2804 (a ⊞₂ p) * dist (a ⊞₂ s) (a ⊞₂ b) ≤ aux_sym_2804 (a ⊞₂ p) * ε :=
    mul_le_mul_of_nonneg_left he (aux_sym_6881 _)
  have a2 := abs_le.1 aux_sym_4725
  have a3 := abs_le.1 aux_sym_5959
  rw [h1] at a3
  linarith [a2.1, a2.2, a3.1, a3.2]

end aux_sym_10207.AuxNs200.AuxNs6849.AuxNs682
