module
public import Proofs.Measure.MeasurableMeasureIntegral124

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone.MeasureZmodNs46
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355

theorem of_nnreal_lem_328 {n n' : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (h : n ≤ n') : AuxNs5949 n' a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun m hm => ha.2.2.2 m (h.trans hm)⟩

theorem nnreal_eq_lem_17 (x y : ℝ≥0) :
    ((x : ℝ) - ((min x ((x + y) / 2) : ℝ≥0) : ℝ)) ^ 2 = ((x - y : ℝ≥0) : ℝ) ^ 2 / 4 := by
  rw [NNReal.coe_min, NNReal.coe_sub_def]
  simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]
  rcases le_total (x : ℝ) y with h | h
  · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    ring

theorem nnreal_eq_lem_54 (x y : ℝ≥0) :
    ((y : ℝ) - ((max y ((x + y) / 2) : ℝ≥0) : ℝ)) ^ 2 = ((x - y : ℝ≥0) : ℝ) ^ 2 / 4 := by
  rw [NNReal.coe_max, NNReal.coe_sub_def]
  simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]
  rcases le_total (x : ℝ) y with h | h
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring

theorem eq_of_dist_lem_2 {X : Type*} [MetricSpace X] [AuxNs355 X] {x x' z : X} {g : ℝ} (h₁ : dist x z ^ 2 = g / 2)
    (h₂ : dist x' z ^ 2 = g / 2) (h₃ : 2 * g ≤ dist x x' ^ 2) : mid x x' = z := by
  have aux_sym_7077 := dist_le_lem_306 x x' z (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [dist_comm z x, dist_comm z x', h₁, h₂] at aux_sym_7077
  have hsq : dist z (aux_sym_3431 x x' (1 / 2)) ^ 2 ≤ 0 := by nlinarith
  have h0 : dist z (aux_sym_3431 x x' (1 / 2)) = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hsq (sq_nonneg _))
  exact (dist_eq_zero.1 h0).symm

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}

theorem dist_of_zmod_nnreal_lem {a a' c c' : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (ha' : AuxNs5949 n a') (hc : AuxNs5949 n c)
    (hc' : AuxNs5949 n c') {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) :
    dist (zmodPrimeNnrealDef_6 S n a E₁ ⊞₂ zmodPrimeNnrealDef_6 S n c E₂) (zmodPrimeNnrealDef_6 S n a' E₁ ⊞₂ zmodPrimeNnrealDef_6 S n c' E₂) ^ 2 =
      aux_sym_6029 p n a a' + aux_sym_6029 p n c c' := by
  have h₁ : AuxNs2909 E₁ := hE.aux_decl_90
  have h₂ : AuxNs2909 E₂ := hE.snd
  have f₁ := S.aux_lem_5543 (n := n) h₁
  have f₂ := S.aux_lem_5543 (n := n) h₂
  have m₁ := aux_sym_6999 S (E := E₁) ha
  have m₁' := aux_sym_6999 S (E := E₁) ha'
  have m₂ := aux_sym_6999 S (E := E₂) hc
  have m₂' := aux_sym_6999 S (E := E₂) hc'
  obtain ⟨d, -, -⟩ := dist_eq_lem_155 (AuxNs2909.aux_lem_150 hE) (f₁.2 _ m₁).1 (f₁.2 _ m₁').1 (f₁.2 _ (f₁.1.box _ m₁ _ m₁')).1
    (f₁.2 _ m₁).2 (f₁.2 _ m₁').2 (f₂.2 _ m₂).2 (f₂.2 _ m₂').2
  rw [d, dist_eq_lem_91 S ha ha' h₁, dist_eq_lem_91 S hc hc' h₂]

end aux_sym_9833.Cone.MeasureZmodNs46
