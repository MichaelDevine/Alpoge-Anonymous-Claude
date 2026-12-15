module

public import Proofs.ConvexMeasure.ConvexMeasureNs374ConvexMeasureLePart2

@[expose] public section

namespace ArtinDedekindLSeries.ConvexMeasureNs374.ConvexMeasureNs214

open MeasureTheory

namespace ConvexMeasureNs1806

theorem convex_measure_le_of_mono_lem_12 {f M₁ M₂ : ℝ → ℝ} {B₁ B₂ : ℝ} (hf : ∀ u, f u = M₁ u - M₂ u)
    (h₁ : Monotone M₁) (h₂ : Monotone M₂) (h_le_hyp_8158 : ∀ u, 0 ≤ M₁ u) (h_le_hyp_11422 : ∀ u, M₁ u ≤ B₁)
    (h_le_hyp_11122 : ∀ u, 0 ≤ M₂ u) (h_le_hyp_6726 : ∀ u, M₂ u ≤ B₂) :
    eVariationOn f Set.univ ≤ ENNReal.ofReal (B₁ + B₂) := by
  unfold eVariationOn
  refine iSup_le fun ⟨n, u, hu, _⟩ => ?_
  have h_eq_hyp_534 : ∀ i, 0 ≤ (M₁ (u (i + 1)) - M₁ (u i)) + (M₂ (u (i + 1)) - M₂ (u i)) := by
    intro i
    have a1 := h₁ (hu (Nat.le_succ i))
    have a2 := h₂ (hu (Nat.le_succ i))
    linarith
  have h_abs_hyp_36 : ∀ i, edist (f (u (i + 1))) (f (u i)) ≤
      ENNReal.ofReal ((M₁ (u (i + 1)) - M₁ (u i)) + (M₂ (u (i + 1)) - M₂ (u i))) := by
    intro i
    have a1 := h₁ (hu (Nat.le_succ i))
    have a2 := h₂ (hu (Nat.le_succ i))
    rw [edist_dist, Real.dist_eq, hf, hf]
    apply ENNReal.ofReal_le_ofReal
    rw [abs_le]
    constructor <;> linarith
  have e1 := Finset.sum_range_sub (fun i => M₁ (u i)) n
  have e2 := Finset.sum_range_sub (fun i => M₂ (u i)) n
  calc ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))
      ≤ ∑ i ∈ Finset.range n,
          ENNReal.ofReal ((M₁ (u (i + 1)) - M₁ (u i)) + (M₂ (u (i + 1)) - M₂ (u i))) :=
        Finset.sum_le_sum fun i _ => h_abs_hyp_36 i
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n,
          ((M₁ (u (i + 1)) - M₁ (u i)) + (M₂ (u (i + 1)) - M₂ (u i)))) :=
        (ENNReal.ofReal_sum_of_nonneg fun i _ => h_eq_hyp_534 i).symm
    _ ≤ ENNReal.ofReal (B₁ + B₂) := by
        apply ENNReal.ofReal_le_ofReal
        rw [Finset.sum_add_distrib, e1, e2]
        linarith [h_le_hyp_8158 (u 0), h_le_hyp_11422 (u n), h_le_hyp_11122 (u 0), h_le_hyp_6726 (u n)]

noncomputable def matrix_linear_eq_lem_192 (T u : ℝ) : ℝ := if T ≤ u then 1 else 0

noncomputable def monoSumDef_2 (η T u : ℝ) : ℝ :=
  if u < T then 0 else if u < T + η then 1 - Real.exp (-((u - T) / 2)) else 1 - Real.exp (-(η / 2))

theorem artin_galois_le_lem_530 (T : ℝ) : Monotone (matrix_linear_eq_lem_192 T) := by
  intro x y hxy
  unfold matrix_linear_eq_lem_192
  split_ifs <;> first | (exfalso; linarith) | norm_num

theorem convex_measure_le_lem_332 (T u : ℝ) : 0 ≤ matrix_linear_eq_lem_192 T u := by
  unfold matrix_linear_eq_lem_192
  split_ifs <;> norm_num

theorem mono_le_lem_100 (T u : ℝ) : matrix_linear_eq_lem_192 T u ≤ 1 := by
  unfold matrix_linear_eq_lem_192
  split_ifs <;> norm_num

theorem exp_mono_le_lem {η : ℝ} (hη : 0 ≤ η) (T : ℝ) : Monotone (monoSumDef_2 η T) := by
  intro x y hxy
  have hq : Real.exp (-(η / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  unfold monoSumDef_2
  split_ifs <;> first
    | linarith
    | (have := Real.exp_le_one_iff.mpr (show -((y - T) / 2) ≤ 0 by linarith); linarith)
    | (have := Real.exp_le_exp.mpr (show -(η / 2) ≤ -((x - T) / 2) by linarith); linarith)
    | (have := Real.exp_le_exp.mpr (show -((y - T) / 2) ≤ -((x - T) / 2) by linarith); linarith)

theorem abs_le_lem_1000 {η : ℝ} (hη : 0 ≤ η) (T u : ℝ) : 0 ≤ monoSumDef_2 η T u := by
  have hq : Real.exp (-(η / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  unfold monoSumDef_2
  split_ifs <;> first
    | linarith
    | (have := Real.exp_le_one_iff.mpr (show -((u - T) / 2) ≤ 0 by linarith); linarith)

theorem convex_measure_le_lem_270 {η : ℝ} (hη : 0 ≤ η) (T u : ℝ) : monoSumDef_2 η T u ≤ 1 - Real.exp (-(η / 2)) := by
  have hq : Real.exp (-(η / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  unfold monoSumDef_2
  split_ifs <;> first
    | linarith
    | (have := Real.exp_le_exp.mpr (show -(η / 2) ≤ -((u - T) / 2) by linarith); linarith)

theorem convex_measure_eq_of_zmod_lem_128 {η : ℝ} (hη : 0 ≤ η) (T u : ℝ) :
    Real.exp (-((u - T) / 2)) * (if T ≤ u ∧ u < T + η then 1 else 0) =
      matrix_linear_eq_lem_192 T u - monoSumDef_2 η T u - Real.exp (-(η / 2)) * matrix_linear_eq_lem_192 (T + η) u := by
  unfold matrix_linear_eq_lem_192 monoSumDef_2
  by_cases h1 : u < T
  · rw [if_neg (fun h => absurd h.1 (not_le.mpr h1)), if_neg (not_le.mpr h1), if_pos h1,
      if_neg (show ¬ T + η ≤ u by intro h; linarith)]
    ring
  · by_cases h2 : u < T + η
    · rw [if_pos ⟨not_lt.mp h1, h2⟩, if_pos (not_lt.mp h1), if_neg h1, if_pos h2,
        if_neg (not_le.mpr h2)]
      ring
    · rw [if_neg (fun h => h2 h.2), if_pos (not_lt.mp h1), if_neg h1, if_neg h2,
        if_pos (not_lt.mp h2)]
      ring

theorem sum_mem_lem_2174 {g : ℕ → ℝ} {m n : ℕ} (h : m ≤ n) :
    ∑ s ∈ Finset.Ico m n, (g s - g (s + 1)) = g m - g n := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ico_succ_top hmn, ih]
    ring

theorem sum_le_lem_688 {η : ℝ} (hη : 0 < η) {ψ : ℕ → ℝ} {N : ℕ} (hN : ∀ k, N ≤ k → ψ k = 0)
    (s : ℕ) (u : ℝ) :
    coreArithmeticDef_2130 η ψ s u = ∑ k ∈ Finset.range N, ψ k *
      (if ((s : ℝ) + k) * η ≤ u ∧ u < ((s : ℝ) + k) * η + η then 1 else 0) := by
  unfold coreArithmeticDef_2130
  by_cases hs : (s : ℝ) * η ≤ u
  · rw [if_pos hs]
    have hx : 0 ≤ (u - s * η) / η := div_nonneg (by linarith) hη.le
    have hiff : ∀ k : ℕ, (((s : ℝ) + k) * η ≤ u ∧ u < ((s : ℝ) + k) * η + η) ↔
        k = ⌊(u - s * η) / η⌋₊ := by
      intro k
      rw [eq_comm, Nat.floor_eq_iff hx, le_div_iff₀ hη, div_lt_iff₀ hη]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    simp only [hiff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hk
    · rfl
    · exact hN _ (not_lt.mp hk)
  · rw [if_neg hs]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [if_neg]
    · ring
    rintro ⟨h1, -⟩
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact hs (le_trans (by nlinarith) h1)

theorem convex_measure_eq_lem_268 {η β a Δ : ℝ} (hη : 0 < η) (h_le_hyp_5230 : η ≤ β) (h_le_hyp_4492 : 4 * β ≤ Δ)
    (ha : 0 ≤ a) :
    IsConvexMeasureLePred52 η β a Δ = Finset.Ico ⌈a / η⌉₊ (⌊(a + Δ - β - η) / η⌋₊ + 1) := by
  have hx : 0 ≤ (a + Δ - β - η) / η := div_nonneg (by linarith) hη.le
  ext s
  simp only [IsConvexMeasureLePred52, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨Nat.ceil_le.mpr ((div_le_iff₀ hη).mpr h1),
      Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ hη).mpr (by linarith)))⟩
  · rintro ⟨h1, h2⟩
    have h_eq_hyp_8490 : a ≤ (s : ℝ) * η := (div_le_iff₀ hη).mp (Nat.ceil_le.mp h1)
    have h2' : (s : ℝ) ≤ (a + Δ - β - η) / η := (Nat.le_floor_iff hx).mp (Nat.lt_succ_iff.mp h2)
    rw [le_div_iff₀ hη] at h2'
    have h3 : (s : ℝ) ≤ (a + Δ) / η := by
      rw [le_div_iff₀ hη]
      linarith
    exact ⟨Nat.lt_succ_of_le (Nat.cast_le.mp (h3.trans (Nat.le_ceil _))), h_eq_hyp_8490, by linarith⟩

end ConvexMeasureNs1806

open ConvexMeasureNs1806 in
theorem convex_measure_le_lem_3370 {η β a Δ : ℝ} (hη : 0 < η) (h_le_hyp_5230 : η ≤ β) (h_le_hyp_4492 : 4 * β ≤ Δ)
    (hΔ : Δ ≤ 1) (ha : 0 ≤ a) {ψ : ℕ → ℝ} (h_ne_zero_hyp_1598 : ∀ k, 0 ≤ ψ k)
    (h_step_hyp_59594 : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → ψ k = 0) :
    eVariationOn (expSumDef_4 η β a Δ ψ) Set.univ ≤ ENNReal.ofReal (4 * sumDef_600 η β ψ) := by
  set N := ⌊β / η⌋₊ + 1 with h_step_hyp_57466
  have hN : ∀ k, N ≤ k → ψ k = 0 := by
    intro k hk
    apply h_step_hyp_59594
    have h1 : β / η < (N : ℝ) := by
      rw [h_step_hyp_57466, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    have h2 : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
    rw [div_lt_iff₀ hη] at h1
    nlinarith
  set s0 := ⌈a / η⌉₊ with hs0
  set s2 := ⌊(a + Δ - β - η) / η⌋₊ + 1 with det_eq_lem_132
  set S := IsConvexMeasureLePred52 η β a Δ with h_step_hyp_43226
  have hS : S = Finset.Ico s0 s2 := convex_measure_eq_lem_268 hη h_le_hyp_5230 h_le_hyp_4492 ha
  have hx : 0 ≤ (a + Δ - β - η) / η := div_nonneg (by linarith) hη.le
  have h_step_hyp_19650 : s0 ≤ s2 := by
    refine (Nat.ceil_le_floor_add_one _).trans (Nat.add_le_add_right (Nat.floor_mono ?_) 1)
    exact div_le_div_of_nonneg_right (by linarith) hη.le
  have h_card_le_hyp_310 : (S.card : ℝ) * η ≤ Δ := by
    rw [hS, Nat.card_Ico, Nat.cast_sub h_step_hyp_19650]
    have e1 : (⌊(a + Δ - β - η) / η⌋₊ : ℝ) * η ≤ a + Δ - β - η := by
      have := Nat.floor_le hx
      rwa [le_div_iff₀ hη] at this
    have e2 : a ≤ (s0 : ℝ) * η := by
      have := Nat.le_ceil (a / η)
      rwa [div_le_iff₀ hη] at this
    rw [det_eq_lem_132, Nat.cast_add, Nat.cast_one]
    nlinarith
  set q := Real.exp (-(η / 2)) with h_step_hyp_4582
  have polynomial_rings_eq_lem_774 : q ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have norm_le_lem_540 : 1 - q ≤ η / 2 := by linarith [Real.add_one_le_exp (-(η / 2))]
  have h_mem_hyp_2486 : (1 - q) * S.card ≤ 1 := by
    have hc0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    nlinarith
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, ∀ k, c k = ψ k * Real.exp (-((k : ℝ) * η / 2)) := ⟨_, fun _ => rfl⟩
  have hc0 : ∀ k, 0 ≤ c k := fun k => by rw [hc]; exact mul_nonneg (h_ne_zero_hyp_1598 k) (Real.exp_pos _).le
  have h_step_hyp_39234 : ∀ k, c k ≤ ψ k := fun k => by
    rw [hc]
    have : Real.exp (-((k : ℝ) * η / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith)
    nlinarith [h_ne_zero_hyp_1598 k]
  obtain ⟨M₁, hM₁⟩ : ∃ M : ℝ → ℝ, ∀ u, M u = ∑ k ∈ Finset.range N, c k *
      (matrix_linear_eq_lem_192 (((s0 : ℝ) + k) * η) u + (1 - q) * ∑ s ∈ S, matrix_linear_eq_lem_192 (((s : ℝ) + k) * η + η) u) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨M₂, hM₂⟩ : ∃ M : ℝ → ℝ, ∀ u, M u = ∑ k ∈ Finset.range N, c k *
      (matrix_linear_eq_lem_192 (((s2 : ℝ) + k) * η) u + ∑ s ∈ S, monoSumDef_2 η (((s : ℝ) + k) * η) u) :=
    ⟨_, fun _ => rfl⟩
  have coreArithmeticDef_2274 : ∀ u, expSumDef_4 η β a Δ ψ u = M₁ u - M₂ u := by
    intro u
    have h1 : expSumDef_4 η β a Δ ψ u = ∑ k ∈ Finset.range N, c k * ∑ s ∈ S,
        (matrix_linear_eq_lem_192 (((s : ℝ) + k) * η) u - monoSumDef_2 η (((s : ℝ) + k) * η) u -
          q * matrix_linear_eq_lem_192 (((s : ℝ) + k) * η + η) u) := by
      rw [expSumDef_4, Finset.mul_sum]
      simp_rw [sum_le_lem_688 hη hN, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [h_step_hyp_4582, ← convex_measure_eq_of_zmod_lem_128 hη.le, hc]
      have e : Real.exp (-(u / 2)) * Real.exp ((s : ℝ) * η / 2) =
          Real.exp (-((k : ℝ) * η / 2)) * Real.exp (-((u - ((s : ℝ) + k) * η) / 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      linear_combination (ψ k * (if ((s : ℝ) + k) * η ≤ u ∧ u < ((s : ℝ) + k) * η + η
        then (1 : ℝ) else 0)) * e
    rw [h1, hM₁, hM₂, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_sub]
    congr 1
    have ht := sum_mem_lem_2174 (g := fun s : ℕ => matrix_linear_eq_lem_192 (((s : ℝ) + k) * η) u) h_step_hyp_19650
    simp only [Nat.cast_add, Nat.cast_one] at ht
    have h_finrank_sum_mem_hyp : ∑ s ∈ S, (matrix_linear_eq_lem_192 (((s : ℝ) + k) * η) u - matrix_linear_eq_lem_192 (((s : ℝ) + k) * η + η) u) =
        matrix_linear_eq_lem_192 (((s0 : ℝ) + k) * η) u - matrix_linear_eq_lem_192 (((s2 : ℝ) + k) * η) u := by
      rw [← ht, hS]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [show ((s : ℝ) + k) * η + η = ((s : ℝ) + 1 + k) * η by ring]
    have e : ∀ s : ℕ, matrix_linear_eq_lem_192 (((s : ℝ) + k) * η) u - monoSumDef_2 η (((s : ℝ) + k) * η) u -
        q * matrix_linear_eq_lem_192 (((s : ℝ) + k) * η + η) u =
        (matrix_linear_eq_lem_192 (((s : ℝ) + k) * η) u - matrix_linear_eq_lem_192 (((s : ℝ) + k) * η + η) u) +
          (1 - q) * matrix_linear_eq_lem_192 (((s : ℝ) + k) * η + η) u - monoSumDef_2 η (((s : ℝ) + k) * η) u :=
      fun s => by ring
    rw [Finset.sum_congr rfl (fun s _ => e s), Finset.sum_sub_distrib, Finset.sum_add_distrib,
      h_finrank_sum_mem_hyp, ← Finset.mul_sum]
    ring
  have h_step_hyp_39458 : ∀ (u : ℝ) (k : ℕ), ∑ s ∈ S, matrix_linear_eq_lem_192 (((s : ℝ) + k) * η + η) u ≤ S.card := fun u k =>
    (Finset.sum_le_sum fun s _ => mono_le_lem_100 _ u).trans (by simp)
  have h_step_hyp_6824 : ∀ (u : ℝ) (k : ℕ), ∑ s ∈ S, monoSumDef_2 η (((s : ℝ) + k) * η) u ≤ (1 - q) * S.card :=
    fun u k => (Finset.sum_le_sum fun s _ => convex_measure_le_lem_270 hη.le _ u).trans
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])
  have hB : ∑ k ∈ Finset.range N, c k * (1 + (1 - q) * S.card) +
      ∑ k ∈ Finset.range N, c k * (1 + (1 - q) * S.card) ≤ 4 * sumDef_600 η β ψ := by
    have hle : ∑ k ∈ Finset.range N, c k * (1 + (1 - q) * S.card) ≤
        ∑ k ∈ Finset.range N, ψ k * 2 :=
      Finset.sum_le_sum fun k _ => mul_le_mul (h_step_hyp_39234 k) (by linarith) (by nlinarith [polynomial_rings_eq_lem_774,
                 (Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card)]) (h_ne_zero_hyp_1598 k)
    rw [← Finset.sum_mul (Finset.range N) ψ 2] at hle
    rw [sumDef_600, ← h_step_hyp_57466]
    linarith
  refine (convex_measure_le_of_mono_lem_12 coreArithmeticDef_2274 ?_ ?_ ?_ ?_ ?_ ?_).trans (ENNReal.ofReal_le_ofReal hB)
  · intro x y hxy
    rw [hM₁, hM₁]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (add_le_add (artin_galois_le_lem_530 _ hxy) (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun s _ => artin_galois_le_lem_530 _ hxy) (by linarith))) (hc0 k)
  · intro x y hxy
    rw [hM₂, hM₂]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (add_le_add (artin_galois_le_lem_530 _ hxy) (Finset.sum_le_sum fun s _ => exp_mono_le_lem hη.le _ hxy)) (hc0 k)
  · intro u
    rw [hM₁]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hc0 k) (add_nonneg (convex_measure_le_lem_332 _ _)
      (mul_nonneg (by linarith) (Finset.sum_nonneg fun s _ => convex_measure_le_lem_332 _ _)))
  · intro u
    rw [hM₁]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (add_le_add (mono_le_lem_100 _ _)
      (mul_le_mul_of_nonneg_left (h_step_hyp_39458 u k) (by linarith))) (hc0 k)
  · intro u
    rw [hM₂]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hc0 k) (add_nonneg (convex_measure_le_lem_332 _ _)
      (Finset.sum_nonneg fun s _ => abs_le_lem_1000 hη.le _ _))
  · intro u
    rw [hM₂]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (add_le_add (mono_le_lem_100 _ _) (h_step_hyp_6824 u k)) (hc0 k)

end ArtinDedekindLSeries.ConvexMeasureNs374.ConvexMeasureNs214
