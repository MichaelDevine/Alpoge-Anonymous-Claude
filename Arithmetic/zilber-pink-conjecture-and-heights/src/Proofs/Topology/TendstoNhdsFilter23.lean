module

public import Proofs.Topology.TendstoNhdsFilterMem3

@[expose] public section

open Filter Topology Set
namespace aux_sym_4249.AuxNs355.AuxNs2922
variable {X : Type*} [MetricSpace X] [AuxNs355 X]

def AuxNs458 (z x y : X) (t : ℝ) : Prop :=
  dist z (aux_sym_3431 x y t) ^ 2 = (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2

theorem AuxNs458.symm {z x y : X} {t : ℝ} (h : AuxNs458 z x y t) (ht : t ∈ Icc (0:ℝ) 1) :
    AuxNs458 z y x (1 - t) := by
  unfold AuxNs458 at *
  rw [← aux_eq_lem_5034 x y ht, h, dist_comm y x]
  ring

theorem AuxNs458.aux_sym_224 {z x y : X} {τ t : ℝ} (h : AuxNs458 z x y τ) (h0 : 0 < τ) (hle : τ ≤ t)
    (h1 : t ≤ 1) : AuxNs458 z x y t := by
  have aux_sym_9449 : 0 < t := h0.trans_le hle
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨aux_sym_9449.le, h1⟩
  obtain ⟨u, hu0, hu1, rfl⟩ : ∃ u, 0 < u ∧ u ≤ 1 ∧ τ = u * t :=
    ⟨τ / t, div_pos h0 aux_sym_9449, (div_le_one aux_sym_9449).2 hle, (div_mul_cancel₀ τ aux_sym_9449.ne').symm⟩
  have hg : aux_sym_3431 x (aux_sym_3431 x y t) u = aux_sym_3431 x y (u * t) := by
    simpa [aux_eq_lem_10902] using aux_eq_lem_13954 x y (r := 0) ⟨le_rfl, zero_le_one⟩ ht ⟨hu0.le, hu1⟩
  have h2 := dist_le_lem_306 x (aux_sym_3431 x y t) z ⟨hu0.le, hu1⟩
  unfold AuxNs458 at *
  rw [hg, dist_eq_lem_81 x y ht, h] at h2
  exact le_antisymm (dist_le_lem_306 x y z ht) (le_of_mul_le_mul_left (by linarith) hu0)

theorem AuxNs458.all {z x y : X} {τ t : ℝ} (h : AuxNs458 z x y τ) (hτ : τ ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : AuxNs458 z x y t := by
  rcases le_total τ t with hle | hle
  · exact h.aux_sym_224 hτ.1 hle ht.2
  · have hs := (h.symm (Ioo_subset_Icc_self hτ)).aux_sym_224 (t := 1 - t) (by linarith [hτ.2])
      (by linarith) (by linarith [ht.1])
    simpa using hs.symm ⟨by linarith [ht.2], by linarith [ht.1]⟩

private lemma aux_le_lem_9470 {N E K : ℝ} (h : ∀ t ∈ Ioc (0:ℝ) 1, N ≤ E + t * K) : N ≤ E := by
  refine ge_of_tendsto (?_ : Tendsto (fun t : ℝ => E + t * K) (𝓝[>] 0) (𝓝 E)) ?_
  · exact ((by fun_prop : Continuous fun t : ℝ => E + t * K).tendsto' 0 E (by simp)).mono_left
      nhdsWithin_le_nhds
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht using h t ht

theorem aux_mem_lem_1594 : (1 / 2 : ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem AuxNs458.aux_lem_35 {z x y : X} (h : AuxNs458 z x y (1 / 2)) : AuxNs458 y z x (1 / 2) := by
  unfold AuxNs458
  refine le_antisymm (dist_le_lem_306 z x y aux_lem_11376) ?_
  apply aux_le_lem_9470 (K := dist y (aux_sym_3431 z x (1 / 2)) * dist x y
    + (dist z y ^ 2 + 3 * dist x y ^ 2 - dist z x ^ 2) / 4)
  intro t ht
  have ht' : t ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self ht
  obtain ⟨p, hp⟩ : ∃ p, p = aux_sym_3431 x y t := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = aux_sym_3431 z p (1 / 2) := ⟨_, rfl⟩
  have hE : dist z p ^ 2
      = (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 :=
    hp ▸ h.all aux_mem_lem_1594 ht'
  have hxp : dist x p = t * dist x y := hp ▸ dist_eq_lem_81 x y ht'
  have hX := dist_le_lem_306 z p x aux_lem_11376
  have hL := dist_le_lem_306 x y r ht'
  have hrp : dist r p = (1 - 1 / 2) * dist z p := hr ▸ dist_eq_lem_7 z p aux_lem_11376
  have hrn : dist r (aux_sym_3431 z x (1 / 2)) ≤ 1 / 2 * dist p x := hr ▸ dist_le_lem_119 z p x aux_lem_11376
  rw [← hp, hrp] at hL
  rw [← hr, hxp, dist_comm x z, dist_comm x r] at hX
  have h_step_43056 : (1 - 1 / 2) * dist z y ^ 2 + 1 / 2 * ((1 - t) * dist x y) ^ 2
      - 1 / 2 * (1 - 1 / 2) * dist z p ^ 2 ≤ dist y r ^ 2 := by
    refine le_of_mul_le_mul_left ?_ ht.1
    rw [dist_comm r y] at hL
    nlinarith [hL, mul_le_mul_of_nonneg_left hX (sub_nonneg.2 ht.2), hE]
  have h_step_35581 : dist y r ≤ dist y (aux_sym_3431 z x (1 / 2)) + 1 / 2 * (t * dist x y) := by
    linarith [dist_triangle y (aux_sym_3431 z x (1 / 2)) r, dist_comm r (aux_sym_3431 z x (1 / 2)), dist_comm p x]
  rw [dist_comm y z, dist_comm y x]
  nlinarith [pow_le_pow_left₀ dist_nonneg h_step_35581 2, h_step_43056, hE]

theorem AuxNs458.aux_decl_301 {z x y : X} {τ t : ℝ} (h : AuxNs458 z x y τ) (hτ : τ ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : AuxNs458 y z x t :=
  (h.all hτ aux_lem_11376).aux_lem_35.all aux_mem_lem_1594 ht

theorem dist_lem_14 {x y z : X} {τ : ℝ} (hτ : τ ∈ Ioo (0:ℝ) 1) (h : AuxNs458 z x y τ) {s t : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) : dist (aux_sym_3431 z x s) (aux_sym_3431 z y t) ^ 2 =
      s ^ 2 * dist z x ^ 2 + t ^ 2 * dist z y ^ 2
        - s * t * (dist z x ^ 2 + dist z y ^ 2 - dist x y ^ 2) := by
  have aux_sym_4074 : s / 2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hg : aux_sym_3431 z (aux_sym_3431 z x s) (1 / 2) = aux_sym_3431 z x (s / 2) := by
    simpa [aux_eq_lem_10902, div_eq_inv_mul] using
      aux_eq_lem_13954 z x (r := 0) ⟨le_rfl, zero_le_one⟩ hs aux_lem_11376
  have e2 : dist y (aux_sym_3431 z x s) ^ 2 = _ := h.aux_decl_301 hτ hs
  have hA : AuxNs458 y z (aux_sym_3431 z x s) (1 / 2) := by
    have e1 : dist y (aux_sym_3431 z x (s / 2)) ^ 2 = _ := h.aux_decl_301 hτ aux_sym_4074
    unfold AuxNs458
    rw [hg, e1, e2, dist_eq_lem_81 z x hs]
    ring
  have hR : dist (aux_sym_3431 z x s) (aux_sym_3431 y z (1 - t)) ^ 2 = _ :=
    hA.aux_decl_301 aux_mem_lem_1594 ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [aux_eq_lem_5034 z y ht, hR, dist_comm (aux_sym_3431 z x s) y, e2, dist_comm (aux_sym_3431 z x s) z,
    dist_eq_lem_81 z x hs, dist_comm y z, dist_comm y x]
  ring

end aux_sym_4249.AuxNs355.AuxNs2922
