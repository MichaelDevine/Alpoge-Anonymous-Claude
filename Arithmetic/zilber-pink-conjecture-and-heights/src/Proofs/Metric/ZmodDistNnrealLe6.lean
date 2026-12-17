module

public import Proofs.Measure.MeasureIntegrableIntegralLe82
public import Proofs.Measure.MeasureIntegrableIntegralLe85
import Proofs.Measure.MeasurableMeasureIntegrableEq43

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_10033

variable {A : aux_sym_279} (P : Nat.Primes)

theorem aux_lem_9884 {k : ℕ} (D : aux_sym_10033.AuxStruct29 A.M k) {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi) {θ : ℝ} (hθ : 0 < θ)
    (h_step_37396 : θ ≤ 1) (h_step_28292 : (hi / lo : ℝ) ≤ ((P : ℕ) : ℝ) * (1 - θ)) {T₀ h_step_15948 F₁ : A.M.F} (F₂ : ZMod P → A.M.F)
    (u : ZMod P → ℤ) (hu : ∀ v, ((u v : ℤ) : ZMod P) = v) (hT : A.auxDef_6224 P T₀ ⊞₂ A.auxDef_6224 P h_step_15948 = 0)
    (hF : ∀ v, A.auxDef_6224 P F₁ ⊞₂ A.auxDef_6224 P (F₂ v) = A.auxDef_6224 P T₀) {R q : ℕ} (hq : 2 * R ≤ q) {y : A.M.F}
    (x : ZMod P → A.M.F) (hy : AuxNs2652 y R) (hx : ∀ v, AuxNs2652 (x v) R) {δ : ℝ} (h_step_33282 : dist y (hi • F₁) ≤ δ)
    (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ) {α₁ α₂ b r : ℝ}
    (h₁ : α₁ ≤ D.aux_sym_228.matrixDef_241 (aux_sym_439 OnePoint.infty) y R - D.aux_sym_228.aux_sym_92)
    (h₂ : ∀ v, α₂ ≤ D.aux_sym_228.matrixDef_241 (aux_sym_3825 (u v)) (x v) R) (hb : -b ≤ ∑ w, aux_sym_6129 (D.z w) h_step_15948)
    (hr : aux_sym_2804 (D.aux_sym_228.aux_sym_347 (0, 1)) ≤ r) (v : ZMod P) :
    aux_sym_83 P D.aux_sym_228 v q ≤
      (1 + 1 / θ) * max ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) 0 := by
  classical
  set κ : ℝ := (hi / lo : ℝ) with h_step_34691
  have h_step_50089 : (0 : ℝ) < lo := by exact_mod_cast hlo
  have h_step_18868 : 0 ≤ κ := div_nonneg (NNReal.coe_nonneg hi) h_step_50089.le
  have h_step_11201 : κ * lo = hi := by rw [h_step_34691]; field_simp
  have hδ : 0 ≤ δ := le_trans dist_nonneg h_step_33282
  have hr0 : 0 ≤ r := le_trans (aux_sym_10020.aux_sym_6881 _) hr
  set o' : ℝ := (hi : ℝ) * b - α₁ - κ * α₂ + (1 + κ) * δ * r with ho'
  have key : ∀ v' : ZMod P, ∑ w, aux_sym_83 P D.aux_sym_228 w q ≤ κ * aux_sym_83 P D.aux_sym_228 v' q + o' := by
    intro v'
    set p : aux_sym_7243 P × aux_sym_7243 P := (aux_sym_4640 P v', 1) with h_step_493
    have hp : p ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
    set H := aux_sym_6016 P D.aux_sym_228 p with hH
    have hp' : ((0 : ℚ), (1 : ℚ)) ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
    have h_step_38948 : aux_sym_2804 H ≤ r := by
      have h_step_25479 := aux_eq_lem_7280 P D.aux_sym_228 hp hp'
      have h1 : aux_sym_2804 H ^ 2 = aux_sym_2804 (D.aux_sym_228.aux_sym_347 (0, 1)) ^ 2 := by
        rw [aux_sym_6440.integral_eq_lem_94, aux_sym_6440.integral_eq_lem_94, hH, h_step_25479]
      have ha := aux_sym_10020.aux_sym_6881 H
      have hb' := aux_sym_10020.aux_sym_6881 (D.aux_sym_228.aux_sym_347 (0, 1))
      nlinarith
    have hI := zmod_sum_le_lem_2 P D.aux_sym_228 hy q hp
    have h_step_41930 := zmod_le_lem_18 P D.aux_sym_228 (u v') (hx v') hq
    rw [hu v'] at h_step_41930
    have hpos := sum_le_lem_154 P D hp h_step_15948
    have h_step_12530 := aux_sym_10020.aux_lem_27896 H (A.auxDef_6224 P T₀) (A.auxDef_6224 P h_step_15948)
    rw [hT, aux_sym_10020.aux_eq_zero_lem_235] at h_step_12530
    have h_step_30878 := aux_sym_10020.aux_lem_27896 H (A.auxDef_6224 P F₁) (A.auxDef_6224 P (F₂ v'))
    rw [hF v'] at h_step_30878
    have hy1 : |aux_sym_6129 H (A.auxDef_6224 P y) - aux_sym_6129 H (A.auxDef_6224 P (hi • F₁))| ≤ aux_sym_2804 H * dist (A.auxDef_6224 P y) (A.auxDef_6224 P (hi • F₁)) :=
      aux_sym_10020.aux_le_lem_3977 _ _ _
    have hx1 : |aux_sym_6129 H (A.auxDef_6224 P (x v')) - aux_sym_6129 H (A.auxDef_6224 P (lo • F₂ v'))| ≤
        aux_sym_2804 H * dist (A.auxDef_6224 P (x v')) (A.auxDef_6224 P (lo • F₂ v')) := aux_sym_10020.aux_le_lem_3977 _ _ _
    have hdy : dist (A.auxDef_6224 P y) (A.auxDef_6224 P (hi • F₁)) ≤ δ := le_trans (aux_sym_4249.aux_sym_1256.aux_lem_20003 P _ _) h_step_33282
    have hdx : dist (A.auxDef_6224 P (x v')) (A.auxDef_6224 P (lo • F₂ v')) ≤ δ := le_trans (aux_sym_4249.aux_sym_1256.aux_lem_20003 P _ _) (hxd v')
    rw [aux_sym_279.eq_of_nnreal_lem_449, aux_sym_10020.eq_of_nnreal_lem_359] at hy1
    rw [aux_sym_279.eq_of_nnreal_lem_449] at hdy
    rw [aux_sym_279.eq_of_nnreal_lem_449, aux_sym_10020.eq_of_nnreal_lem_359] at hx1
    rw [aux_sym_279.eq_of_nnreal_lem_449] at hdx
    have hny : aux_sym_2804 H * dist (A.auxDef_6224 P y) (hi • A.auxDef_6224 P F₁) ≤ r * δ :=
      mul_le_mul h_step_38948 hdy dist_nonneg hr0
    have hnx : aux_sym_2804 H * dist (A.auxDef_6224 P (x v')) (lo • A.auxDef_6224 P (F₂ v')) ≤ r * δ :=
      mul_le_mul h_step_38948 hdx dist_nonneg hr0
    have hy2 := (abs_le.1 hy1).2
    have hx2 := (abs_le.1 hx1).2
    have hc : (lo : ℝ) * aux_sym_6129 H (A.auxDef_6224 P (F₂ v')) ≥ α₂ - aux_sym_83 P D.aux_sym_228 v' q - r * δ := by
      have := h₂ v'; linarith
    have hc' : (hi : ℝ) * aux_sym_6129 H (A.auxDef_6224 P (F₂ v')) ≥ κ * (α₂ - aux_sym_83 P D.aux_sym_228 v' q - r * δ) := by
      have := mul_le_mul_of_nonneg_left hc h_step_18868
      rw [← h_step_11201]; nlinarith [this]
    have hbt : aux_sym_6129 H (A.auxDef_6224 P T₀) ≤ b := by linarith
    have ha : (hi : ℝ) * aux_sym_6129 H (A.auxDef_6224 P F₁) ≤ (hi : ℝ) * (b - aux_sym_6129 H (A.auxDef_6224 P (F₂ v'))) :=
      mul_le_mul_of_nonneg_left (by linarith) (NNReal.coe_nonneg hi)
    rw [ho']
    nlinarith [h₁, hI, h_step_41930, hy2, hny, hc', ha]
  obtain ⟨aux_sym_4233, -, aux_sym_2099⟩ := Finset.exists_min_image Finset.univ (fun w => aux_sym_83 P D.aux_sym_228 w q) Finset.univ_nonempty
  set m := aux_sym_83 P D.aux_sym_228 aux_sym_4233 q with hm
  have hm0 : 0 ≤ m := aux_le_lem_9833 P D.aux_sym_228 aux_sym_4233 q
  have hsum : ((P : ℕ) : ℝ) * m ≤ ∑ w, aux_sym_83 P D.aux_sym_228 w q := by
    have := Finset.sum_le_sum fun w (hw : w ∈ Finset.univ) => aux_sym_2099 w hw
    rwa [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at this
  have aux_sym_6589 : aux_sym_83 P D.aux_sym_228 v q ≤ ∑ w, aux_sym_83 P D.aux_sym_228 w q :=
    Finset.single_le_sum (fun w _ => aux_le_lem_9833 P D.aux_sym_228 w q) (Finset.mem_univ v)
  have hk := key aux_sym_4233
  have h_step_24126 : κ * m ≤ ((P : ℕ) : ℝ) * (1 - θ) * m := mul_le_mul_of_nonneg_right h_step_28292 hm0
  set M := max o' 0 with hM
  have h_step_40889 : o' ≤ M := le_max_left _ _
  have aux_sym_7333 : 0 ≤ M := le_max_right _ _
  have h_step_1672 : ((P : ℕ) : ℝ) * m * θ ≤ M := by nlinarith
  have h_step_1237 : ((P : ℕ) : ℝ) * m ≤ M / θ := by rw [le_div_iff₀ hθ]; linarith
  have hP0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_step_21054 : ((P : ℕ) : ℝ) * (1 - θ) * m ≤ ((P : ℕ) : ℝ) * m := by
    nlinarith [mul_nonneg (mul_nonneg hP0 hθ.le) hm0]
  have : (1 + 1 / θ) * M = M / θ + M := by field_simp; ring
  rw [this]
  linarith

end aux_sym_9833
