module
public import Proofs.AbelianHeights.CorollariesMatrixSumPrime

@[expose] public section

namespace Corollaries

open UpperHalfPlane Filter Topology Function Matrix
open scoped MatrixGroups ModularForm

private lemma tendsto_sum_prop_lem (h : ℝ) (hh : 0 < h) (a : ℕ → ℂ)
    (ha : ∀ τ : ℍ, Summable fun m ↦ a m * Periodic.qParam h τ ^ m) :
    Tendsto (fun τ : ℍ ↦ ∑' m, a m * Periodic.qParam h τ ^ m) atImInfty (𝓝 (a 0)) := by
  set r := ‖Periodic.qParam h (UpperHalfPlane.I : ℂ)‖ with hr
  have hr0 : 0 < r := norm_pos_iff.mpr (Periodic.qParam_ne_zero _)
  obtain ⟨C, hC⟩ := ((ha UpperHalfPlane.I).tendsto_atTop_zero.norm).bddAbove_range
  have prop_fld_2190 : ∀ m, ‖a m‖ * r ^ m ≤ C := fun m ↦ by
    have := hC ⟨m, rfl⟩
    simpa [norm_mul, norm_pow, hr] using this
  have hlim : ∑' m, a m * (0 : ℂ) ^ m = a 0 := by
    rw [tsum_eq_single 0]
    · simp
    · intro m hm
      simp [hm]
  rw [← hlim]
  refine tendsto_tsum_of_dominated_convergence (bound := fun m ↦ C * (1 / 2 : ℝ) ^ m) ?_ ?_ ?_
  · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
  · intro m
    exact tendsto_const_nhds.mul
      (((continuous_pow m).tendsto 0).comp (qParam_tendsto_atImInfty hh))
  · have hq := (qParam_tendsto_atImInfty hh).eventually
      (Metric.ball_mem_nhds (0 : ℂ) (half_pos hr0))
    filter_upwards [hq] with τ hτ m
    rw [dist_zero_right] at hτ
    rw [norm_mul, norm_pow]
    calc ‖a m‖ * ‖Periodic.qParam h τ‖ ^ m ≤ ‖a m‖ * (r / 2) ^ m := by gcongr
      _ = ‖a m‖ * r ^ m * (1 / 2) ^ m := by rw [div_eq_mul_one_div r, mul_pow]; ring
      _ ≤ C * (1 / 2) ^ m := by gcongr; exact prop_fld_2190 m

private lemma tendsto_prop_of_has_sum_lem_2 (h : ℝ) (hh : 0 < h) (a : ℕ → ℂ) (F : ℍ → ℂ) (j : ℕ)
    (hF : ∀ τ : ℍ, HasSum (fun m ↦ a m * Periodic.qParam h τ ^ m) (F τ))
    (hz : ∀ m < j, a m = 0) :
    Tendsto (fun τ : ℍ ↦ F τ / Periodic.qParam h τ ^ j) atImInfty (𝓝 (a j)) := by
  have key : ∀ τ : ℍ, HasSum (fun m ↦ a (m + j) * Periodic.qParam h τ ^ m)
      (F τ / Periodic.qParam h τ ^ j) := by
    intro τ
    have hq : Periodic.qParam h τ ^ j ≠ 0 := pow_ne_zero _ (Periodic.qParam_ne_zero _)
    have h1 := (hasSum_nat_add_iff' j).mpr (hF τ)
    have h0 : ∑ i ∈ Finset.range j, a i * Periodic.qParam h τ ^ i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hz i (Finset.mem_range.mp hi), zero_mul]
    rw [h0, sub_zero] at h1
    convert h1.div_const (Periodic.qParam h τ ^ j) using 1
    funext m
    rw [pow_add]
    field_simp
  have := tendsto_sum_prop_lem h hh (fun m ↦ a (m + j)) (fun τ ↦ (key τ).summable)
  simpa using this.congr fun τ ↦ (key τ).tsum_eq

private lemma core_arithmetic_eq_zero_of_tendsto_has_sum_lem (h : ℝ) (hh : 0 < h) (a : ℕ → ℂ) (F : ℍ → ℂ) (t : ℕ) (L : ℂ)
    (hF : ∀ τ : ℍ, HasSum (fun m ↦ a m * Periodic.qParam h τ ^ m) (F τ))
    (hL : Tendsto (fun τ : ℍ ↦ F τ / Periodic.qParam h τ ^ t) atImInfty (𝓝 L)) :
    (∀ m < t, a m = 0) ∧ a t = L := by
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ m < t, a m = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      have h1 := tendsto_prop_of_has_sum_lem_2 h hh a F m hF fun i hi ↦ ih i hi (hi.trans hm)
      have h2 : Tendsto (fun τ : ℍ ↦ Periodic.qParam h τ ^ (t - m) *
          (F τ / Periodic.qParam h τ ^ t)) atImInfty (𝓝 (0 ^ (t - m) * L)) :=
        ((qParam_tendsto_atImInfty hh).pow (t - m)).mul hL
      rw [zero_pow (by omega), zero_mul] at h2
      refine tendsto_nhds_unique h1 (h2.congr fun τ ↦ ?_)
      have hq := Periodic.qParam_ne_zero (h := h) (τ : ℂ)
      have e : Periodic.qParam h τ ^ t =
          Periodic.qParam h τ ^ (t - m) * Periodic.qParam h τ ^ m := by
        rw [← pow_add, Nat.sub_add_cancel hm.le]
      rw [e]
      field_simp
  exact ⟨polynomial_rings_le_of_mvpoly_poly_lem_152, tendsto_nhds_unique (tendsto_prop_of_has_sum_lem_2 h hh a F t hF polynomial_rings_le_of_mvpoly_poly_lem_152) hL⟩

private lemma tendsto_prod_prop_lem :
    Tendsto (fun τ : ℍ ↦ ∏' n : ℕ, (1 - ModularForm.eta_q n τ)) atImInfty (𝓝 1) := by
  have h_prod_ne_zero_hyp_4 : Tendsto (fun q : ℂ ↦ ∏' (n : ℕ), (1 - q ^ (n + 1))) (𝓝 0) (𝓝 1) := by
    have := tendsto_tprod_one_add_of_dominated_convergence (𝓕 := 𝓝 0) (g := 0)
      (f := fun (q : ℂ) (n : ℕ) ↦ -q ^ (n + 1)) (bound := fun n ↦ (1 / 2 : ℝ) ^ (n + 1))
    simp only [Pi.zero_apply, norm_neg, norm_pow, add_zero, tprod_one] at this
    simp_rw [sub_eq_add_neg]
    refine this
      (by simpa only [pow_succ'] using (summable_geometric_of_abs_lt_one (by norm_num)).mul_left _)
      (fun k ↦ by simpa using ((continuous_pow (M := ℂ) (k + 1)).tendsto 0).neg) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with q hq k
    exact pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hq).le _
  exact h_prod_ne_zero_hyp_4.comp (qParam_tendsto_atImInfty zero_lt_one)

private lemma combinatorics_graph_eq_lem_1900 (p n s t : ℕ) (hp : p ≠ 0) (ht : n + p * s = 24 * t) (τ : ℂ) :
    Periodic.qParam (24 * p) τ ^ n * Periodic.qParam 24 τ ^ s = Periodic.qParam p τ ^ t := by
  simp only [Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  have hc : (n : ℂ) + p * s = 24 * t := by exact_mod_cast ht
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  push_cast
  field_simp
  linear_combination τ * hc

theorem prime_eq_lem_26 : IsMatrixHasSumPrimeExistsPred := by
  intro p n s k _ κ ρ S γ absDef_164 hp h_step_hyp_8866 h_step_hyp_63322 h_step_hyp_10330
  have hpp : p.Prime := Fact.out
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  have h_le_hyp_12202 : 24 ∣ n + p * s := by
    obtain ⟨hn, h_dvd_hyp_98, hs⟩ := h_step_hyp_8866
    rcases hs with ⟨h3, rfl, rfl⟩ | ⟨h3, rfl, rfl⟩ <;> omega
  obtain ⟨t, ht⟩ := h_le_hyp_12202
  have h_eq_hyp_9816 : (n + p * s) / 24 = t := by omega
  rw [h_eq_hyp_9816]
  choose a b hab polynomial_rings_eq_lem_496 using (absDef_164 p n s k κ ρ hp h_step_hyp_8866 h_step_hyp_63322 h_step_hyp_10330).2
  have h_step_hyp_40776 : ∀ y, (∀ m < t, (a y m : ℂ) = 0) ∧ (a y t : ℂ) = matrixSumZmodDef_2 n κ y := by
    intro y
    refine core_arithmetic_eq_zero_of_tendsto_has_sum_lem p hp0 (fun m ↦ (a y m : ℂ)) (fun τ ↦ contDef_28 κ s τ y) t _
      (fun τ ↦ (hab y τ).1) ?_
    have hb := tendsto_prop_of_has_sum_lem_2 p hp0 (fun m ↦ (b y m : ℂ))
      (fun τ ↦ matrixDef_484 κ τ y / Periodic.qParam (24 * p) τ ^ n) 0 (fun τ ↦ (hab y τ).2)
      (fun m hm ↦ absurd hm (Nat.not_lt_zero m))
    simp only [pow_zero, div_one] at hb
    have hlim := hb.mul (tendsto_prod_prop_lem.pow s)
    have zmodDef_48 : ((b y 0 : ℤ) : ℂ) * 1 ^ s = ((matrixSumZmodDef_2 n κ y : ℤ) : ℂ) := by
      rw [one_pow, mul_one, polynomial_rings_eq_lem_496 y]
      rfl
    rw [zmodDef_48] at hlim
    refine hlim.congr fun τ ↦ ?_
    have hq := Periodic.qParam_ne_zero (h := (24 * p : ℝ)) (τ : ℂ)
    have hq' := Periodic.qParam_ne_zero (h := (24 : ℝ)) (τ : ℂ)
    rw [contDef_28, ModularForm.eta, ← combinatorics_graph_eq_lem_1900 p n s t hpp.ne_zero ht, mul_pow]
    field_simp
  refine ⟨fun m x ↦ ∑ h ∈ S, ∑ y, (∏ i, ρ (h * γ) (x i) (y i)) * (a y m : ℂ), ?_, ?_, ?_, ?_⟩
  · intro τ x
    have := hasSum_sum fun h (_ : h ∈ S) ↦ hasSum_sum fun y (_ : y ∈ Finset.univ) ↦
      (hab y τ).1.mul_left (∏ i, ρ (h * γ) (x i) (y i))
    unfold matrixZmodDef_28
    convert this using 1
    funext m
    simp only [Finset.sum_mul, mul_assoc]
  · intro m x
    rw [Finset.mul_sum]
    refine Subring.sum_mem _ fun h _ ↦ ?_
    rw [Finset.mul_sum]
    refine Subring.sum_mem _ fun y _ ↦ ?_
    have e : (p : ℂ) ^ 6 * ((∏ i, ρ (h * γ) (x i) (y i)) * (a y m : ℂ)) =
        (∏ i, ((p : ℂ) ^ 2 * ρ (h * γ) (x i) (y i))) * (a y m : ℂ) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    rw [e]
    exact Subring.mul_mem _ (Subring.prod_mem _ fun i _ ↦ h_step_hyp_10330.2.1 _ _ _)
      (intCast_mem _ _)
  · intro m x hm
    exact Finset.sum_eq_zero fun h _ ↦ Finset.sum_eq_zero fun y _ ↦ by
      rw [(h_step_hyp_40776 y).1 m hm, mul_zero]
  · intro x
    exact Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun y _ ↦ by rw [(h_step_hyp_40776 y).2]

end Corollaries
