module

public import Proofs.Metric.DistNnreal6

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
open Filter Topology
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 AuxNs355

variable {𝔏 : Type} [aux_sym_7861 𝔏] (v : aux_sym_9762 𝔏)

theorem dist_le_of_nnreal_lem_2 {x u : aux_sym_6440 𝔏} (hx : x.aux_sym_181 = 0) (hu : u.aux_sym_181 = 0) (hu0 : u ≠ 0)
    (h : aux_sym_3781 v u x = 0) {T : ℝ≥0} (aux_sym_4786 : 0 < T) (hT : aux_sym_2804 x ≤ T * aux_sym_2804 u) :
    dist x (T • u) ^ 2 - dist (v.aux_sym_344 x) (v.aux_sym_344 (T • u)) ^ 2 ≤ aux_sym_2804 x ^ 2 := by
  have h_step_73 : (T • u).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_sym_1080, hu, mul_zero]
  have hn : 0 < aux_sym_2804 u := lt_of_le_of_ne (aux_sym_6881 u) (fun h0 => hu0 (aux_iff_lem_479.mp h0.symm))
  have h_step_41466 : (0 : ℝ) < T := aux_sym_4786
  have h_step_6004 : v.b u (v.aux_sym_344 (T • u)) = T * aux_sym_2804 u ^ 2 := by
    have h1 := v.aux_sym_1544 T 0 u (v.aux_sym_344 (T • u))
    rw [aux_sym_6440.aux_eq_lem_6083, aux_eq_lem_13013 v h_step_73, aux_eq_lem_14871] at h1
    have h2 : (T : ℝ) * v.b u (v.aux_sym_344 (T • u)) = (T : ℝ) * (T * aux_sym_2804 u ^ 2) := by rw [← h1]; ring
    exact mul_left_cancel₀ h_step_41466.ne' h2
  have hbx : v.b u (v.aux_sym_344 x) = aux_sym_6129 u x := by unfold aux_sym_3781 at h; linarith
  have hl := dist_le_lem_36 v hu (v.dist_nnreal_eq_zero_lem x x).2.1 (v.dist_nnreal_eq_zero_lem (T • u) (T • u)).2.1
  rw [hbx, h_step_6004] at hl
  have hA := (abs_le.mp hl).1
  have hcs : aux_sym_6129 u x ≤ aux_sym_2804 u * aux_sym_2804 x := le_trans (le_abs_self _) (aux_le_lem_2748 u x)
  have hB : 0 ≤ (T : ℝ) * aux_sym_2804 u ^ 2 - aux_sym_6129 u x := by nlinarith [aux_sym_6881 x]
  have hD : dist x (T • u) ^ 2 = aux_sym_2804 x ^ 2 + (T : ℝ) ^ 2 * aux_sym_2804 u ^ 2 - 2 * T * aux_sym_6129 u x := by
    rw [dist_lem, aux_eq_lem_14871, eq_of_nnreal_lem_359, aux_sym_876 x u]; ring
  have hAB : (T : ℝ) * aux_sym_2804 u ^ 2 - aux_sym_6129 u x ≤ aux_sym_2804 u * dist (v.aux_sym_344 x) (v.aux_sym_344 (T • u)) := by linarith
  have hsq := mul_self_le_mul_self hB hAB
  have key : aux_sym_2804 u ^ 2 * ((T : ℝ) ^ 2 * aux_sym_2804 u ^ 2 - 2 * T * aux_sym_6129 u x) ≤
      aux_sym_2804 u ^ 2 * dist (v.aux_sym_344 x) (v.aux_sym_344 (T • u)) ^ 2 := by
    nlinarith [sq_nonneg (aux_sym_6129 u x)]
  have aux_sym_4295 := le_of_mul_le_mul_left key (by positivity)
  rw [hD]
  linarith

theorem dist_le_lem_223 {x u : aux_sym_6440 𝔏} (hx : x.aux_sym_181 = 0) (hu : u.aux_sym_181 = 0) (hu0 : u ≠ 0)
    (h : aux_sym_3781 v u x = 0) {T : ℝ} (aux_sym_9572 : 1 ≤ T) (hT : aux_sym_2804 x ≤ T * aux_sym_2804 u) :
    dist (v.aux_sym_344 (aux_sym_3431 x (T.toNNReal • u) T⁻¹)) (aux_sym_3431 (v.aux_sym_344 x) (v.aux_sym_344 (T.toNNReal • u)) T⁻¹) ^ 2 ≤
      T⁻¹ * aux_sym_2804 x ^ 2 := by
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have h_step_30236 : ((T.toNNReal : ℝ≥0) : ℝ) = T := Real.coe_toNNReal T aux_sym_4786.le
  have hs : T⁻¹ ∈ Set.Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr aux_sym_4786.le, inv_le_one_of_one_le₀ aux_sym_9572⟩
  have h_step_73 : (T.toNNReal • u).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_sym_1080, hu, mul_zero]
  have hg : (aux_sym_3431 x (T.toNNReal • u) T⁻¹).aux_sym_181 = 0 := by
    rw [aux_eq_lem_15348 _ _ hs, aux_sym_6440.aux_eq_lem_2289, aux_sym_6440.aux_sym_1080, aux_sym_6440.aux_sym_1080, hx, h_step_73]; ring
  have aux_sym_7077 := dist_le_lem_306 (v.aux_sym_344 x) (v.aux_sym_344 (T.toNNReal • u)) (v.aux_sym_344 (aux_sym_3431 x (T.toNNReal • u) T⁻¹)) hs
  have h1 : dist (v.aux_sym_344 (aux_sym_3431 x (T.toNNReal • u) T⁻¹)) (v.aux_sym_344 x) ≤ T⁻¹ * dist x (T.toNNReal • u) := by
    have := (v.dist_nnreal_eq_zero_lem (aux_sym_3431 x (T.toNNReal • u) T⁻¹) x).1
    rw [aux_eq_lem_12444 hg, aux_eq_lem_12444 hx, dist_comm (aux_sym_3431 x (T.toNNReal • u) T⁻¹) x,
      dist_eq_lem_81 _ _ hs] at this
    exact this
  have h2 : dist (v.aux_sym_344 (aux_sym_3431 x (T.toNNReal • u) T⁻¹)) (v.aux_sym_344 (T.toNNReal • u)) ≤
      (1 - T⁻¹) * dist x (T.toNNReal • u) := by
    have := (v.dist_nnreal_eq_zero_lem (aux_sym_3431 x (T.toNNReal • u) T⁻¹) (T.toNNReal • u)).1
    rw [aux_eq_lem_12444 hg, aux_eq_lem_12444 h_step_73, dist_eq_lem_7 _ _ hs] at this
    exact this
  have aux_sym_3898 := dist_le_of_nnreal_lem_2 v hx hu hu0 h (T := T.toNNReal) (Real.toNNReal_pos.mpr aux_sym_4786)
    (by rw [h_step_30236]; exact hT)
  have aux_sym_2090 := mul_self_le_mul_self dist_nonneg h1
  have aux_sym_514 := mul_self_le_mul_self dist_nonneg h2
  have hs1 : 0 ≤ 1 - T⁻¹ := sub_nonneg.mpr hs.2
  have hss : 0 ≤ T⁻¹ * (1 - T⁻¹) := mul_nonneg hs.1 hs1
  have h_step_24109 := mul_le_mul_of_nonneg_left aux_sym_3898 hss
  have hA := mul_le_mul_of_nonneg_left aux_sym_2090 hs1
  have hC := mul_le_mul_of_nonneg_left aux_sym_514 hs.1
  have hx2 : 0 ≤ T⁻¹ * T⁻¹ * aux_sym_2804 x ^ 2 := by positivity
  nlinarith

theorem dist_le_lem_54 {p p' u : aux_sym_6440 𝔏} (hp : p.aux_sym_181 = 0) (hp' : p'.aux_sym_181 = 0) (hu : u.aux_sym_181 = 0)
    (h : aux_sym_3781 v u p = 0) (h' : aux_sym_3781 v u p' = 0) :
    dist (v.aux_sym_344 (p ⊞₂ u)) (v.aux_sym_344 (p' ⊞₂ u)) ≤ dist (v.aux_sym_344 p) (v.aux_sym_344 p') := by
  by_cases hu0 : u = 0
  · subst hu0
    rw [aux_sym_4274, aux_sym_4274]
  have hn : 0 < aux_sym_2804 u := lt_of_le_of_ne (aux_sym_6881 u) (fun h0 => hu0 (aux_iff_lem_479.mp h0.symm))
  have hbound : ∀ {x : aux_sym_6440 𝔏}, x.aux_sym_181 = 0 → aux_sym_3781 v u x = 0 → ∀ T : ℝ, 1 ≤ T → aux_sym_2804 x ≤ T * aux_sym_2804 u →
      dist (v.aux_sym_344 (x ⊞₂ u)) (aux_sym_3431 (v.aux_sym_344 x) (v.aux_sym_344 (T.toNNReal • u)) T⁻¹) ≤ (T⁻¹ + √(T⁻¹)) * aux_sym_2804 x := by
    intro x hx hd T aux_sym_9572 hT
    have aux_sym_4786 : (0 : ℝ) < T := by linarith
    have hs : T⁻¹ ∈ Set.Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr aux_sym_4786.le, inv_le_one_of_one_le₀ aux_sym_9572⟩
    have aux_sym_8200 : T⁻¹.toNNReal * T.toNNReal = 1 := by
      apply NNReal.eq
      rw [NNReal.coe_mul, Real.coe_toNNReal _ hs.1, Real.coe_toNNReal _ aux_sym_4786.le, NNReal.coe_one]
      exact inv_mul_cancel₀ aux_sym_4786.ne'
    have h_step_39632 : aux_sym_3431 x (T.toNNReal • u) T⁻¹ = (1 - T⁻¹).toNNReal • x ⊞₂ u := by
      rw [aux_eq_lem_15348 _ _ hs, smul_smul, aux_sym_8200, one_smul]
    have h_step_42453 := dist_le_lem_223 v hx hu hu0 hd aux_sym_9572 hT
    rw [h_step_39632] at h_step_42453
    have hc : ((1 - T⁻¹).toNNReal • x ⊞₂ u).aux_sym_181 = 0 := by
      rw [aux_sym_6440.aux_eq_lem_2289, aux_sym_6440.aux_sym_1080, hx, hu]; ring
    have aux_sym_903 : (x ⊞₂ u).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_eq_lem_2289, hx, hu]; ring
    have h1 : dist (v.aux_sym_344 (x ⊞₂ u)) (v.aux_sym_344 ((1 - T⁻¹).toNNReal • x ⊞₂ u)) ≤ T⁻¹ * aux_sym_2804 x := by
      have := (v.dist_nnreal_eq_zero_lem (x ⊞₂ u) ((1 - T⁻¹).toNNReal • x ⊞₂ u)).1
      rw [aux_eq_lem_12444 aux_sym_903, aux_eq_lem_12444 hc] at this
      refine this.trans ((dist_lem_19 _ _ _ _).trans ?_)
      rw [dist_self, add_zero]
      have hr := aux_sym_10020.dist_nnreal_fld (1 : ℝ≥0) (1 - T⁻¹).toNNReal x
      rw [one_smul, NNReal.coe_one, Real.coe_toNNReal _ (sub_nonneg.mpr hs.2),
        show (1 : ℝ) - (1 - T⁻¹) = T⁻¹ by ring, abs_of_nonneg hs.1] at hr
      rw [hr]
      exact le_rfl
    have h2 : dist (v.aux_sym_344 ((1 - T⁻¹).toNNReal • x ⊞₂ u)) (aux_sym_3431 (v.aux_sym_344 x) (v.aux_sym_344 (T.toNNReal • u)) T⁻¹) ≤
        √(T⁻¹) * aux_sym_2804 x := by
      have := Real.sqrt_le_sqrt h_step_42453
      rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_mul hs.1, Real.sqrt_sq (aux_sym_6881 x)] at this
    calc dist (v.aux_sym_344 (x ⊞₂ u)) (aux_sym_3431 (v.aux_sym_344 x) (v.aux_sym_344 (T.toNNReal • u)) T⁻¹)
        ≤ dist (v.aux_sym_344 (x ⊞₂ u)) (v.aux_sym_344 ((1 - T⁻¹).toNNReal • x ⊞₂ u)) +
          dist (v.aux_sym_344 ((1 - T⁻¹).toNNReal • x ⊞₂ u)) (aux_sym_3431 (v.aux_sym_344 x) (v.aux_sym_344 (T.toNNReal • u)) T⁻¹) :=
          dist_triangle _ _ _
      _ ≤ T⁻¹ * aux_sym_2804 x + √(T⁻¹) * aux_sym_2804 x := add_le_add h1 h2
      _ = (T⁻¹ + √(T⁻¹)) * aux_sym_2804 x := by ring
  have h_step_7688 : ∀ T : ℝ, max 1 (max (aux_sym_2804 p / aux_sym_2804 u) (aux_sym_2804 p' / aux_sym_2804 u)) ≤ T →
      dist (v.aux_sym_344 (p ⊞₂ u)) (v.aux_sym_344 (p' ⊞₂ u)) ≤
        dist (v.aux_sym_344 p) (v.aux_sym_344 p') + (T⁻¹ + √(T⁻¹)) * (aux_sym_2804 p + aux_sym_2804 p') := by
    intro T hT
    have aux_sym_9572 : 1 ≤ T := le_trans (le_max_left _ _) hT
    have aux_sym_4786 : (0 : ℝ) < T := by linarith
    have hs : T⁻¹ ∈ Set.Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr aux_sym_4786.le, inv_le_one_of_one_le₀ aux_sym_9572⟩
    have h_step_18917 : aux_sym_2804 p ≤ T * aux_sym_2804 u := by
      have : aux_sym_2804 p / aux_sym_2804 u ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
      rwa [div_le_iff₀ hn] at this
    have h_step_10232 : aux_sym_2804 p' ≤ T * aux_sym_2804 u := by
      have : aux_sym_2804 p' / aux_sym_2804 u ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
      rwa [div_le_iff₀ hn] at this
    have aux_sym_8407 := hbound hp h T aux_sym_9572 h_step_18917
    have aux_sym_6691 := hbound hp' h' T aux_sym_9572 h_step_10232
    have aux_sym_5404 := dist_le_lem_92 (v.aux_sym_344 p) (v.aux_sym_344 (T.toNNReal • u)) (v.aux_sym_344 p') (v.aux_sym_344 (T.toNNReal • u)) hs
    rw [dist_self, mul_zero, add_zero] at aux_sym_5404
    have aux_sym_6653 := dist_nonneg (x := v.aux_sym_344 p) (y := v.aux_sym_344 p')
    have aux_sym_4289 := mul_nonneg hs.1 aux_sym_6653
    calc dist (v.aux_sym_344 (p ⊞₂ u)) (v.aux_sym_344 (p' ⊞₂ u))
        ≤ dist (v.aux_sym_344 (p ⊞₂ u)) (aux_sym_3431 (v.aux_sym_344 p) (v.aux_sym_344 (T.toNNReal • u)) T⁻¹) +
          dist (aux_sym_3431 (v.aux_sym_344 p) (v.aux_sym_344 (T.toNNReal • u)) T⁻¹) (aux_sym_3431 (v.aux_sym_344 p') (v.aux_sym_344 (T.toNNReal • u)) T⁻¹) +
          dist (aux_sym_3431 (v.aux_sym_344 p') (v.aux_sym_344 (T.toNNReal • u)) T⁻¹) (v.aux_sym_344 (p' ⊞₂ u)) := dist_triangle4 _ _ _ _
      _ ≤ (T⁻¹ + √(T⁻¹)) * aux_sym_2804 p + (1 - T⁻¹) * dist (v.aux_sym_344 p) (v.aux_sym_344 p') +
          (T⁻¹ + √(T⁻¹)) * aux_sym_2804 p' := by
          rw [dist_comm (aux_sym_3431 (v.aux_sym_344 p') (v.aux_sym_344 (T.toNNReal • u)) T⁻¹) (v.aux_sym_344 (p' ⊞₂ u))]
          exact add_le_add (add_le_add aux_sym_8407 aux_sym_5404) aux_sym_6691
      _ ≤ dist (v.aux_sym_344 p) (v.aux_sym_344 p') + (T⁻¹ + √(T⁻¹)) * (aux_sym_2804 p + aux_sym_2804 p') := by nlinarith
  have hlim : Tendsto (fun T : ℝ => dist (v.aux_sym_344 p) (v.aux_sym_344 p') + (T⁻¹ + √(T⁻¹)) * (aux_sym_2804 p + aux_sym_2804 p')) atTop
      (𝓝 (dist (v.aux_sym_344 p) (v.aux_sym_344 p'))) := by
    have h1 : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h2 : Tendsto (fun T : ℝ => √(T⁻¹)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp h1
      simpa [Function.comp_def, Real.sqrt_zero] using this
    have := ((h1.add h2).mul_const (aux_sym_2804 p + aux_sym_2804 p')).const_add (dist (v.aux_sym_344 p) (v.aux_sym_344 p'))
    simpa using this
  exact ge_of_tendsto hlim (eventually_atTop.2 ⟨_, h_step_7688⟩)

end aux_sym_9833
