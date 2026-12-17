module

public import Proofs.Topology.FilterDistNnreal4
public import Proofs.Measure.MeasureFilterDistEqZero4

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace aux_sym_10207.aux_sym_141.AuxNs3382
open aux_sym_4249 aux_sym_4249.AuxNs355

variable {X : Type*} [MetricSpace X] [AuxNs355 X] [Nonempty X] {ι : Type*}

omit [Nonempty X] in
theorem dist_lem_4 (x : X) {r : ℝ} (hr : 0 ≤ r) : AuxNs2133 (Metric.closedBall x r) where
  closed := Metric.isClosed_closedBall
  convex := by
    intro p hp q hq t ht
    have h := dist_le_lem_306 p q x ht
    rw [Metric.mem_closedBall, dist_comm] at hp hq ⊢
    have hp2 : dist x p ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ dist_nonneg hp 2
    have aux_sym_5010 : dist x q ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ dist_nonneg hq 2
    have aux_sym_9449 : 0 ≤ t := ht.1
    have aux_sym_799 : 0 ≤ 1 - t := by linarith [ht.2]
    have hpq : 0 ≤ t * (1 - t) * dist p q ^ 2 := by positivity
    have h2 : dist x (aux_sym_3431 p q t) ^ 2 ≤ r ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hp2 aux_sym_799, mul_le_mul_of_nonneg_left aux_sym_5010 aux_sym_9449]
    exact (pow_le_pow_iff_left₀ dist_nonneg hr (by norm_num)).1 h2
  ne := ⟨x, Metric.mem_closedBall_self hr⟩

theorem dist_le_of_sqrt_finset_lem_2 {K : Set X} (hK : AuxNs2133 K) {s : Finset ι} (hs : s.Nonempty) {x : ι → X}
    (hx : ∀ k ∈ s, x k ∈ K) {β : ι → X → ℝ} {ρ δ ε A : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 < δ) (hε : 0 ≤ ε) (hA : 0 ≤ A)
    (hlip : ∀ k ∈ s, ∀ p ∈ K, ∀ q ∈ K, |β k p - β k q| ≤ Real.sqrt (ρ + δ) * dist p q)
    (h_step_47938 : ∑ k ∈ s, β k (aux_sym_181 s x) ≤ (s.card : ℝ) * ε) (hβ : ∀ k ∈ s, A * ρ - ε ≤ β k (x k))
    {x' : X} (hx' : x' ∈ K) (hD : ∀ k ∈ s, dist x' (x k) ≤ A * Real.sqrt (ρ + δ)) :
    dist (aux_sym_181 s x) x' ^ 2 ≤ 3 * A ^ 2 * δ + 4 * A * ε := by
  have hpos : 0 < ρ + δ := by linarith
  have hL : 0 < Real.sqrt (ρ + δ) := Real.sqrt_pos.2 hpos
  have h_step_19660 : Real.sqrt (ρ + δ) ^ 2 = ρ + δ := Real.sq_sqrt hpos.le
  rcases le_or_gt (2 * ε) (A * ρ) with ha | ha
  · have h := dist_le_of_finset_card_lem_2 hK hs hx hL hlip h_step_47938 hβ ha hD
    refine h.trans ?_
    rw [mul_pow, h_step_19660, div_pow, h_step_19660]
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hpos]
    nlinarith [mul_nonneg (mul_nonneg hA hA) (mul_nonneg hδ.le hρ), mul_nonneg (mul_nonneg hA hA) (mul_nonneg hδ.le hδ.le),
      mul_nonneg (mul_nonneg hA hε) hδ.le, mul_nonneg hε hε]
  · have hr : 0 ≤ A * Real.sqrt (ρ + δ) := mul_nonneg hA hL.le
    have hB := dist_lem_4 x' hr
    have h_step_41356 : AuxNs2133 (K ∩ Metric.closedBall x' (A * Real.sqrt (ρ + δ))) :=
      hK.aux_lem_4 hB ⟨x', hx', Metric.mem_closedBall_self hr⟩
    have hm := mem_of_finset_lem_106 h_step_41356 hs (fun k hk => ⟨hx k hk, by rw [Metric.mem_closedBall, dist_comm]; exact hD k hk⟩)
    have hd : dist (aux_sym_181 s x) x' ≤ A * Real.sqrt (ρ + δ) := hm.2
    have aux_sym_5488 : dist (aux_sym_181 s x) x' ^ 2 ≤ (A * Real.sqrt (ρ + δ)) ^ 2 := pow_le_pow_left₀ dist_nonneg hd 2
    rw [mul_pow, h_step_19660] at aux_sym_5488
    have : A * (A * ρ) ≤ A * (2 * ε) := mul_le_mul_of_nonneg_left ha.le hA
    nlinarith [mul_nonneg (mul_nonneg hA hA) hδ.le]

theorem dist_le_of_sqrt_finset_lem {𝔏 : Type} [aux_sym_7861 𝔏] (v : aux_sym_9762 𝔏) [Nonempty v.T.toAuxStruct262.X] {s : Finset ι}
    (hs : s.Nonempty) (c : ι → aux_sym_6440 𝔏) (cm : aux_sym_6440 𝔏) (x : ι → v.T.toAuxStruct262.X)
    (hx : ∀ k ∈ s, x k ∈ v.B ∧ v.aux_sym_10069 (x k) = 0) {ρ δ ε A : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hA : 0 ≤ A) (hc : ∀ k ∈ s, dist (c k) cm ≤ Real.sqrt (ρ + δ))
    (h_step_47938 : ∑ k ∈ s, (v.b (c k) (aux_sym_181 s x) - v.b cm (aux_sym_181 s x)) ≤ (s.card : ℝ) * ε)
    (hβ : ∀ k ∈ s, A * ρ - ε ≤ v.b (c k) (x k) - v.b cm (x k))
    {x' : v.T.toAuxStruct262.X} (hx' : x' ∈ v.B ∧ v.aux_sym_10069 x' = 0)
    (hD : ∀ k ∈ s, dist x' (x k) ≤ A * Real.sqrt (ρ + δ)) :
    dist (aux_sym_181 s x) x' ^ 2 ≤ 3 * A ^ 2 * δ + 4 * A * ε := by
  refine dist_le_of_sqrt_finset_lem_2 (K := {n ∈ v.B | v.aux_sym_10069 n = 0}) (β := fun k n => v.b (c k) n - v.b cm n)
    v.aux_lem_15692 hs hx hρ hδ hε hA ?_ h_step_47938 hβ hx' hD
  intro k hk p hp q hq
  have h := (v.dist_nnreal_eq_zero_lem (c k) cm).2.2.2.2 p q hp.2 hq.2
  have h2 : dist (c k).aux_sym_2728 cm.aux_sym_2728 ≤ Real.sqrt (ρ + δ) := (aux_sym_6440.dist_le_lem_184 v.aux_sym_1852 _ _).trans (hc k hk)
  exact h.trans (mul_le_mul_of_nonneg_right h2 dist_nonneg)

end aux_sym_10207.aux_sym_141.AuxNs3382

end
