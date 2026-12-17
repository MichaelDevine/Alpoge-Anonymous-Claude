import Proofs.Metric.ZmodPrimeDist9
import Proofs.Measure.MeasureZmodPrime19

open scoped NNReal
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_10020

namespace AuxNs5809

theorem dist_le_lem_383 {K : Type} [Field K] {W : AuxStruct53 K} {u v : W.M.F} {d : ℝ}
    (h : aux_sym_2804 v ^ 2 - d * aux_sym_2804 v ≤ aux_sym_6129 v u) : dist u v ^ 2 ≤ aux_sym_2804 u ^ 2 - aux_sym_2804 v ^ 2 + 2 * d * aux_sym_2804 v := by
  rw [aux_sym_6129, dist_comm] at h
  linarith

end AuxNs5809

open AuxNs5809 in
theorem aux_lem_20450 : AuxNs5809 := by
  intro p _ _ W _ j l d η η' ν D L L' y h h' hw hw' hy hlo aux_sym_10764 hν E hE
  set a := aux_sym_2804 (L.G j E)
  set b := aux_sym_2804 (L'.G j E)
  have ha : a ^ 2 = j * aux_sym_197 η := (L.good j).aux_sym_9005 h hE
  have hb : b ^ 2 = j * aux_sym_197 η' := (L'.good j).aux_sym_9005 h' hE
  have ha0 : 0 ≤ a := dist_nonneg
  have aux_sym_989 : 0 ≤ b := dist_nonneg
  have aux_sym_4153 : a ≤ 1 := by nlinarith
  have hb1 : b ≤ 1 := by nlinarith
  have hl : (0 : ℝ) ≤ l := l.2
  have hn := aux_le_lem_7037 hy (AuxNs2796.of_nnreal_lem_113 (L.good j).aux_sym_2841 l) aux_sym_10764 hE
  rw [aux_eq_lem_14871] at hn
  have hp0 : aux_sym_2804 (aux_sym_10645 (y E)) ≤ ν := hν E hE
  have aux_sym_1930 : 0 ≤ aux_sym_2804 (y E) := dist_nonneg
  have hp1 : 0 ≤ aux_sym_2804 (aux_sym_10645 (y E)) := dist_nonneg
  have hip := le_of_nnreal_lem_94 (AuxNs2796.of_nnreal_lem_113 (L'.good j).aux_sym_2841 l) (((L'.good j).aux_sym_10656 h').smul l) hE.1
    (f := id) hE (hy.aux_sym_35 hE) (aux_iff_lem_910.1 hlo E hE)
  have hd : dist (y E) (l • L'.G j E) ^ 2 ≤ aux_sym_2804 (y E) ^ 2 - (l * b) ^ 2 + 2 * d * (l * b) := by
    simpa only [Function.id_comp, aux_eq_lem_14871] using dist_le_lem_383 hip
  obtain ⟨E', h_step_42058, ind⟩ := aux_lem_9289 (ZMod (p ^ j)) hE.1
  have aux_sym_6653 : 0 ≤ d := dist_nonneg.trans (hlo E' E (aux_sym_3104.2 ⟨h_step_42058, hE, ind⟩))
  have hsq : aux_sym_2804 (y E) ^ 2 ≤ (l * a + ν + d) ^ 2 := pow_le_pow_left₀ aux_sym_1930 (by linarith) 2
  have aux_sym_5336 : 0 ≤ l * (d + ν) * (1 - a) := mul_nonneg (mul_nonneg hl (by linarith)) (by linarith)
  have aux_sym_5555 : 0 ≤ l * d * (1 - b) := mul_nonneg (mul_nonneg hl aux_sym_6653) (by linarith)
  have aux_sym_3657 : 0 ≤ l * ν := mul_nonneg hl (by linarith)
  rw [mul_sub, ← ha, ← hb]
  nlinarith

end aux_sym_5167.E.AuxNs6906
