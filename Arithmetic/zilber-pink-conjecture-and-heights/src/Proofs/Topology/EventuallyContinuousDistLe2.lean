module

public import Proofs.Metric.DistNnreal6

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 AuxNs355

variable {𝔏 : Type} [aux_sym_7861 𝔏] (v : aux_sym_9762 𝔏)

theorem aux_le_lem_7320 {y x u : aux_sym_6440 𝔏} (hy : y.aux_sym_181 = 0) (hx : x.aux_sym_181 = 0) (hu : u.aux_sym_181 = 0) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (1 - s) * v.b y (v.aux_sym_344 x) + aux_sym_6129 y u - aux_sym_2804 y * √(aux_sym_2804 x ^ 2 * s + 2 * aux_sym_3781 v u x) - aux_sym_2804 y * (s * aux_sym_2804 x) ≤
      v.b y (v.aux_sym_344 (x ⊞₂ u)) := by
  have hs : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0.le, hs1⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ≥0, σ = s.toNNReal := ⟨_, rfl⟩
  have h_step_34880 : (σ : ℝ) = s := by rw [hσ]; exact Real.coe_toNNReal s hs0.le
  have h_step_41279 : σ ≠ 0 := by
    intro h
    rw [h, NNReal.coe_zero] at h_step_34880
    linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, t = σ⁻¹ := ⟨_, rfl⟩
  have aux_sym_1270 : (t : ℝ) * s = 1 := by
    rw [ht, NNReal.coe_inv, h_step_34880]
    exact inv_mul_cancel₀ hs0.ne'
  have aux_sym_9449 : (0 : ℝ) ≤ t := t.2
  have h_step_53620 : (t • u).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_sym_1080, hu, mul_zero]
  have hvx : v.aux_sym_10069 (v.aux_sym_344 x) = 0 := (v.dist_nnreal_eq_zero_lem x x).2.1
  have hvt : v.aux_sym_10069 (v.aux_sym_344 (t • u)) = 0 := (v.dist_nnreal_eq_zero_lem (t • u) (t • u)).2.1
  have hbt : v.b u (v.aux_sym_344 (t • u)) = t * aux_sym_2804 u ^ 2 := by
    have h1 := aux_eq_lem_13013 v h_step_53620
    have h2 := v.aux_sym_1544 t 0 u (v.aux_sym_344 (t • u))
    rw [aux_sym_6440.aux_eq_lem_6083] at h2
    rw [h2, aux_eq_lem_14871] at h1
    have h3 : (t : ℝ) * (v.b u (v.aux_sym_344 (t • u)) - t * aux_sym_2804 u ^ 2) = 0 := by rw [mul_sub, h1]; ring
    rcases mul_eq_zero.mp h3 with h | h
    · rw [h, zero_mul] at aux_sym_1270; exact absurd aux_sym_1270 zero_ne_one
    · linarith
  have he0 : 0 ≤ aux_sym_3781 v u x := aux_le_lem_10636 v hu hx
  have aux_sym_8433 : dist x (t • u) ^ 2 = aux_sym_2804 x ^ 2 + (t : ℝ) ^ 2 * aux_sym_2804 u ^ 2 - 2 * t * aux_sym_6129 x u := by
    rw [dist_lem, aux_eq_lem_14871, eq_of_nnreal_lem_359]; ring
  have h_step_44231 : (t : ℝ) * aux_sym_2804 u ^ 2 - (aux_sym_6129 u x + aux_sym_3781 v u x) ≤
      aux_sym_2804 u * dist (v.aux_sym_344 x) (v.aux_sym_344 (t • u)) := by
    have h1 : v.b u (v.aux_sym_344 x) = aux_sym_6129 u x + aux_sym_3781 v u x := by rw [aux_sym_3781]; ring
    have h2 := (abs_le.mp (dist_le_lem_36 v hu hvx hvt)).1
    rw [← h1, ← hbt]
    linarith
  have aux_sym_3898 : dist x (t • u) ^ 2 - dist (v.aux_sym_344 x) (v.aux_sym_344 (t • u)) ^ 2 ≤ aux_sym_2804 x ^ 2 + 2 * t * aux_sym_3781 v u x := by
    have hsq : 0 ≤ (dist (v.aux_sym_344 x) (v.aux_sym_344 (t • u)) - t * aux_sym_2804 u) ^ 2 := sq_nonneg _
    have hm : (t : ℝ) * ((t : ℝ) * aux_sym_2804 u ^ 2 - (aux_sym_6129 u x + aux_sym_3781 v u x)) ≤
        t * (aux_sym_2804 u * dist (v.aux_sym_344 x) (v.aux_sym_344 (t • u))) := mul_le_mul_of_nonneg_left h_step_44231 aux_sym_9449
    rw [aux_sym_8433, aux_sym_876 x u]
    nlinarith [hsq, hm]
  have h_step_48339 := v.aux_sym_1938 y (v.aux_sym_344 x) (v.aux_sym_344 (t • u)) s hs
  have h_step_54295 : (t : ℝ) * aux_sym_6129 y u ≤ v.b y (v.aux_sym_344 (t • u)) := by
    have h := (v.dist_eq_zero_lem_4 y (t • u)).1
    rw [aux_eq_lem_12444 hy, aux_eq_lem_12444 h_step_53620, eq_of_nnreal_lem_359] at h
    exact h
  obtain ⟨w, hw⟩ : ∃ w, w = aux_sym_3431 x (t • u) s := ⟨_, rfl⟩
  have h_step_52580 : w = (1 - s).toNNReal • x ⊞₂ u := by
    rw [hw, aux_eq_lem_15348 x (t • u) hs, smul_smul]
    congr 1
    rw [show s.toNNReal * t = 1 by rw [ht, ← hσ]; exact mul_inv_cancel₀ h_step_41279, one_smul]
  have h_step_31256 : w.aux_sym_181 = 0 := by rw [h_step_52580, aux_sym_6440.aux_eq_lem_2289, aux_sym_6440.aux_sym_1080, hx, hu]; ring
  have h_step_7832 : (x ⊞₂ u).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_eq_lem_2289, hx, hu]; ring
  have hwx : dist x w ^ 2 ≤ s ^ 2 * dist x (t • u) ^ 2 := by
    have h := dist_le_lem_306 x (t • u) x hs
    rw [dist_self, ← hw] at h
    nlinarith [h]
  have hwt : dist (t • u) w ^ 2 ≤ (1 - s) ^ 2 * dist x (t • u) ^ 2 := by
    have h := dist_le_lem_306 x (t • u) (t • u) hs
    rw [dist_self, dist_comm (t • u) x, ← hw] at h
    nlinarith [h]
  have h_step_1947 : dist (v.aux_sym_344 w) (v.aux_sym_344 x) ^ 2 ≤ s ^ 2 * dist x (t • u) ^ 2 := by
    have h := (v.dist_nnreal_eq_zero_lem w x).1
    rw [aux_eq_lem_12444 h_step_31256, aux_eq_lem_12444 hx, dist_comm w x] at h
    have := pow_le_pow_left₀ dist_nonneg h 2
    linarith
  have h_step_3842 : dist (v.aux_sym_344 w) (v.aux_sym_344 (t • u)) ^ 2 ≤ (1 - s) ^ 2 * dist x (t • u) ^ 2 := by
    have h := (v.dist_nnreal_eq_zero_lem w (t • u)).1
    rw [aux_eq_lem_12444 h_step_31256, aux_eq_lem_12444 h_step_53620, dist_comm w (t • u)] at h
    have := pow_le_pow_left₀ dist_nonneg h 2
    linarith
  have hwp : dist (v.aux_sym_344 w) (aux_sym_3431 (v.aux_sym_344 x) (v.aux_sym_344 (t • u)) s) ^ 2 ≤ aux_sym_2804 x ^ 2 * s + 2 * aux_sym_3781 v u x := by
    have h := dist_le_lem_306 (v.aux_sym_344 x) (v.aux_sym_344 (t • u)) (v.aux_sym_344 w) hs
    have h1s : 0 ≤ 1 - s := by linarith
    have aux_sym_5336 := mul_le_mul_of_nonneg_left h_step_1947 h1s
    have aux_sym_5555 := mul_le_mul_of_nonneg_left h_step_3842 hs0.le
    have h1 : 0 ≤ s * (1 - s) := mul_nonneg hs0.le h1s
    have aux_sym_3657 := mul_le_mul_of_nonneg_left aux_sym_3898 h1
    have h3 : 0 ≤ aux_sym_2804 x ^ 2 + 2 * t * aux_sym_3781 v u x := by positivity
    have aux_sym_9236 : 0 ≤ s * s * (aux_sym_2804 x ^ 2 + 2 * t * aux_sym_3781 v u x) := by positivity
    have aux_sym_8526 : s * (aux_sym_2804 x ^ 2 + 2 * t * aux_sym_3781 v u x) = aux_sym_2804 x ^ 2 * s + 2 * aux_sym_3781 v u x := by
      have : s * (2 * t * aux_sym_3781 v u x) = 2 * aux_sym_3781 v u x * (t * s) := by ring
      rw [mul_add, this, aux_sym_1270]; ring
    calc dist (v.aux_sym_344 w) (aux_sym_3431 (v.aux_sym_344 x) (v.aux_sym_344 (t • u)) s) ^ 2
        ≤ (1 - s) * dist (v.aux_sym_344 w) (v.aux_sym_344 x) ^ 2 + s * dist (v.aux_sym_344 w) (v.aux_sym_344 (t • u)) ^ 2 -
            s * (1 - s) * dist (v.aux_sym_344 x) (v.aux_sym_344 (t • u)) ^ 2 := h
      _ ≤ (1 - s) * (s ^ 2 * dist x (t • u) ^ 2) + s * ((1 - s) ^ 2 * dist x (t • u) ^ 2) -
            s * (1 - s) * dist (v.aux_sym_344 x) (v.aux_sym_344 (t • u)) ^ 2 := by linarith
      _ = s * (1 - s) * (dist x (t • u) ^ 2 - dist (v.aux_sym_344 x) (v.aux_sym_344 (t • u)) ^ 2) := by ring
      _ ≤ s * (1 - s) * (aux_sym_2804 x ^ 2 + 2 * t * aux_sym_3781 v u x) := aux_sym_3657
      _ = s * (aux_sym_2804 x ^ 2 + 2 * t * aux_sym_3781 v u x) - s * s * (aux_sym_2804 x ^ 2 + 2 * t * aux_sym_3781 v u x) := by ring
      _ ≤ s * (aux_sym_2804 x ^ 2 + 2 * t * aux_sym_3781 v u x) := by linarith
      _ = aux_sym_2804 x ^ 2 * s + 2 * aux_sym_3781 v u x := aux_sym_8526
  have hvp : v.aux_sym_10069 (aux_sym_3431 (v.aux_sym_344 x) (v.aux_sym_344 (t • u)) s) = 0 :=
    (v.aux_lem_15692.convex (v.aux_sym_344 x) ⟨v.aux_sym_9694 x, hvx⟩ (v.aux_sym_344 (t • u)) ⟨v.aux_sym_9694 (t • u), hvt⟩ s hs).2
  have hvw : v.aux_sym_10069 (v.aux_sym_344 w) = 0 := (v.dist_nnreal_eq_zero_lem w w).2.1
  have h_step_18312 : dist (v.aux_sym_344 w) (aux_sym_3431 (v.aux_sym_344 x) (v.aux_sym_344 (t • u)) s) ≤ √(aux_sym_2804 x ^ 2 * s + 2 * aux_sym_3781 v u x) := by
    rw [← Real.sqrt_sq (dist_nonneg : 0 ≤ dist (v.aux_sym_344 w) (aux_sym_3431 (v.aux_sym_344 x) (v.aux_sym_344 (t • u)) s))]
    exact Real.sqrt_le_sqrt hwp
  have hny : 0 ≤ aux_sym_2804 y := aux_sym_6881 y
  have hbw : v.b y (aux_sym_3431 (v.aux_sym_344 x) (v.aux_sym_344 (t • u)) s) - aux_sym_2804 y * √(aux_sym_2804 x ^ 2 * s + 2 * aux_sym_3781 v u x) ≤
      v.b y (v.aux_sym_344 w) := by
    have h := (abs_le.mp (dist_le_lem_36 v hy hvw hvp)).1
    have := mul_le_mul_of_nonneg_left h_step_18312 hny
    linarith
  have hwu : dist w (x ⊞₂ u) ≤ s * aux_sym_2804 x := by
    rw [h_step_52580]
    refine (dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    have h := aux_sym_10020.dist_nnreal_fld (1 - s).toNNReal 1 x
    rw [one_smul] at h
    rw [h, Real.coe_toNNReal _ (by linarith), NNReal.coe_one,
      show (1 : ℝ) - s - 1 = -s by ring, abs_neg, abs_of_pos hs0]
    exact le_rfl
  have hlast : v.b y (v.aux_sym_344 w) - aux_sym_2804 y * (s * aux_sym_2804 x) ≤ v.b y (v.aux_sym_344 (x ⊞₂ u)) := by
    have aux_sym_3543 : v.aux_sym_10069 (v.aux_sym_344 (x ⊞₂ u)) = 0 := (v.dist_nnreal_eq_zero_lem (x ⊞₂ u) (x ⊞₂ u)).2.1
    have h := (abs_le.mp (dist_le_lem_36 v hy hvw aux_sym_3543)).2
    have h_step_45126 := (v.dist_nnreal_eq_zero_lem w (x ⊞₂ u)).1
    rw [aux_eq_lem_12444 h_step_31256, aux_eq_lem_12444 h_step_7832] at h_step_45126
    have := mul_le_mul_of_nonneg_left (h_step_45126.trans hwu) hny
    linarith
  have h_step_54248 : aux_sym_6129 y u ≤ s * v.b y (v.aux_sym_344 (t • u)) := by
    have h1 : aux_sym_6129 y u = s * (t * aux_sym_6129 y u) := by rw [← mul_assoc, mul_comm s, aux_sym_1270, one_mul]
    rw [h1]
    exact mul_le_mul_of_nonneg_left h_step_54295 hs0.le
  linarith

theorem aux_le_lem_6957 {y x u : aux_sym_6440 𝔏} (hy : y.aux_sym_181 = 0) (hx : x.aux_sym_181 = 0) (hu : u.aux_sym_181 = 0) :
    v.b y (v.aux_sym_344 x) + aux_sym_6129 y u - aux_sym_2804 y * √(2 * aux_sym_3781 v u x) ≤ v.b y (v.aux_sym_344 (x ⊞₂ u)) := by
  have hcont : Continuous fun s : ℝ => (1 - s) * v.b y (v.aux_sym_344 x) + aux_sym_6129 y u -
      aux_sym_2804 y * √(aux_sym_2804 x ^ 2 * s + 2 * aux_sym_3781 v u x) - aux_sym_2804 y * (s * aux_sym_2804 x) := by fun_prop
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have aux_sym_398 : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), (1 - s) * v.b y (v.aux_sym_344 x) + aux_sym_6129 y u -
      aux_sym_2804 y * √(aux_sym_2804 x ^ 2 * s + 2 * aux_sym_3781 v u x) - aux_sym_2804 y * (s * aux_sym_2804 x) ≤ v.b y (v.aux_sym_344 (x ⊞₂ u)) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
    exact aux_le_lem_7320 v hy hx hu hs.1 hs.2.le
  have h := le_of_tendsto hlim aux_sym_398
  have h0 : (1 - 0) * v.b y (v.aux_sym_344 x) + aux_sym_6129 y u - aux_sym_2804 y * √(aux_sym_2804 x ^ 2 * 0 + 2 * aux_sym_3781 v u x) -
      aux_sym_2804 y * (0 * aux_sym_2804 x) = v.b y (v.aux_sym_344 x) + aux_sym_6129 y u - aux_sym_2804 y * √(2 * aux_sym_3781 v u x) := by
    rw [mul_zero, zero_add, zero_mul, mul_zero, sub_zero, sub_zero, one_mul]
  rw [h0] at h
  exact h

end aux_sym_9833
