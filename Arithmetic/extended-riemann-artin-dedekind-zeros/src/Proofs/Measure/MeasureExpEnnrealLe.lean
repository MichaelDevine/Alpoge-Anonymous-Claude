module

public import Proofs.Measure.MeasureIntegralComplex21

@[expose] public section

namespace aux_sym_10207.AuxNs1330.AuxNs911

open MeasureTheory

namespace MeasureExpNs10

theorem ennreal_le_lem_29 {f M₁ M₂ : ℝ → ℝ} {B₁ B₂ : ℝ} (hf : ∀ u, f u = M₁ u - M₂ u)
    (h₁ : Monotone M₁) (h₂ : Monotone M₂) (h_step_29281 : ∀ u, 0 ≤ M₁ u) (h_step_41017 : ∀ u, M₁ u ≤ B₁)
    (h_step_39801 : ∀ u, 0 ≤ M₂ u) (h_step_24128 : ∀ u, M₂ u ≤ B₂) :
    eVariationOn f Set.univ ≤ ENNReal.ofReal (B₁ + B₂) := by
  unfold eVariationOn
  refine iSup_le fun ⟨n, u, hu, _⟩ => ?_
  have h_step_3314 : ∀ i, 0 ≤ (M₁ (u (i + 1)) - M₁ (u i)) + (M₂ (u (i + 1)) - M₂ (u i)) := by
    intro i
    have a1 := h₁ (hu (Nat.le_succ i))
    have a2 := h₂ (hu (Nat.le_succ i))
    linarith
  have h_step_12338 : ∀ i, edist (f (u (i + 1))) (f (u i)) ≤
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
        Finset.sum_le_sum fun i _ => h_step_12338 i
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n,
          ((M₁ (u (i + 1)) - M₁ (u i)) + (M₂ (u (i + 1)) - M₂ (u i)))) :=
        (ENNReal.ofReal_sum_of_nonneg fun i _ => h_step_3314 i).symm
    _ ≤ ENNReal.ofReal (B₁ + B₂) := by
        apply ENNReal.ofReal_le_ofReal
        rw [Finset.sum_add_distrib, e1, e2]
        linarith [h_step_29281 (u 0), h_step_41017 (u n), h_step_39801 (u 0), h_step_24128 (u n)]

noncomputable def aux_sym_302 (T u : ℝ) : ℝ := if T ≤ u then 1 else 0

noncomputable def aux_sym_10216 (η T u : ℝ) : ℝ :=
  if u < T then 0 else if u < T + η then 1 - Real.exp (-((u - T) / 2)) else 1 - Real.exp (-(η / 2))

theorem aux_lem_5204 (T : ℝ) : Monotone (aux_sym_302 T) := by
  intro x y hxy
  unfold aux_sym_302
  split_ifs <;> first | (exfalso; linarith) | norm_num

theorem aux_le_lem_778 (T u : ℝ) : 0 ≤ aux_sym_302 T u := by
  unfold aux_sym_302
  split_ifs <;> norm_num

theorem aux_le_lem_7921 (T u : ℝ) : aux_sym_302 T u ≤ 1 := by
  unfold aux_sym_302
  split_ifs <;> norm_num

theorem aux_mono_lem_90 {η : ℝ} (hη : 0 ≤ η) (T : ℝ) : Monotone (aux_sym_10216 η T) := by
  intro x y hxy
  have hq : Real.exp (-(η / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  unfold aux_sym_10216
  split_ifs <;> first
    | linarith
    | (have := Real.exp_le_one_iff.mpr (show -((y - T) / 2) ≤ 0 by linarith); linarith)
    | (have := Real.exp_le_exp.mpr (show -(η / 2) ≤ -((x - T) / 2) by linarith); linarith)
    | (have := Real.exp_le_exp.mpr (show -((y - T) / 2) ≤ -((x - T) / 2) by linarith); linarith)

theorem aux_le_lem_4470 {η : ℝ} (hη : 0 ≤ η) (T u : ℝ) : 0 ≤ aux_sym_10216 η T u := by
  have hq : Real.exp (-(η / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  unfold aux_sym_10216
  split_ifs <;> first
    | linarith
    | (have := Real.exp_le_one_iff.mpr (show -((u - T) / 2) ≤ 0 by linarith); linarith)

theorem aux_le_lem_612 {η : ℝ} (hη : 0 ≤ η) (T u : ℝ) : aux_sym_10216 η T u ≤ 1 - Real.exp (-(η / 2)) := by
  have hq : Real.exp (-(η / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  unfold aux_sym_10216
  split_ifs <;> first
    | linarith
    | (have := Real.exp_le_exp.mpr (show -(η / 2) ≤ -((u - T) / 2) by linarith); linarith)

theorem aux_lem_6156 {η : ℝ} (hη : 0 ≤ η) (T u : ℝ) :
    Real.exp (-((u - T) / 2)) * (if T ≤ u ∧ u < T + η then 1 else 0) =
      aux_sym_302 T u - aux_sym_10216 η T u - Real.exp (-(η / 2)) * aux_sym_302 (T + η) u := by
  unfold aux_sym_302 aux_sym_10216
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

theorem finset_sum_eq_lem_164 {g : ℕ → ℝ} {m n : ℕ} (h : m ≤ n) :
    ∑ s ∈ Finset.Ico m n, (g s - g (s + 1)) = g m - g n := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ico_succ_top hmn, ih]
    ring

theorem finset_sum_le_lem_54 {η : ℝ} (hη : 0 < η) {ψ : ℕ → ℝ} {N : ℕ} (hN : ∀ k, N ≤ k → ψ k = 0)
    (s : ℕ) (u : ℝ) :
    aux_sym_7892 η ψ s u = ∑ k ∈ Finset.range N, ψ k *
      (if ((s : ℝ) + k) * η ≤ u ∧ u < ((s : ℝ) + k) * η + η then 1 else 0) := by
  unfold aux_sym_7892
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

theorem finset_eq_lem_3 {η β a Δ : ℝ} (hη : 0 < η) (h_step_18742 : η ≤ β) (h_step_16345 : 4 * β ≤ Δ)
    (ha : 0 ≤ a) :
    finsetDef_172 η β a Δ = Finset.Ico ⌈a / η⌉₊ (⌊(a + Δ - β - η) / η⌋₊ + 1) := by
  have hx : 0 ≤ (a + Δ - β - η) / η := div_nonneg (by linarith) hη.le
  ext s
  simp only [finsetDef_172, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨Nat.ceil_le.mpr ((div_le_iff₀ hη).mpr h1),
      Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ hη).mpr (by linarith)))⟩
  · rintro ⟨h1, h2⟩
    have h_step_48525 : a ≤ (s : ℝ) * η := (div_le_iff₀ hη).mp (Nat.ceil_le.mp h1)
    have h2' : (s : ℝ) ≤ (a + Δ - β - η) / η := (Nat.le_floor_iff hx).mp (Nat.lt_succ_iff.mp h2)
    rw [le_div_iff₀ hη] at h2'
    have h3 : (s : ℝ) ≤ (a + Δ) / η := by
      rw [le_div_iff₀ hη]
      linarith
    exact ⟨Nat.lt_succ_of_le (Nat.cast_le.mp (h3.trans (Nat.le_ceil _))), h_step_48525, by linarith⟩

end MeasureExpNs10

open MeasureExpNs10 in
theorem ennreal_le_lem_22 {η β a Δ : ℝ} (hη : 0 < η) (h_step_18742 : η ≤ β) (h_step_16345 : 4 * β ≤ Δ)
    (hΔ : Δ ≤ 1) (ha : 0 ≤ a) {ψ : ℕ → ℝ} (h_step_43690 : ∀ k, 0 ≤ ψ k)
    (h_step_52740 : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → ψ k = 0) :
    eVariationOn (expSumDef_5 η β a Δ ψ) Set.univ ≤ ENNReal.ofReal (4 * finsetSumDef_143 η β ψ) := by
  set N := ⌊β / η⌋₊ + 1 with h_step_50861
  have hN : ∀ k, N ≤ k → ψ k = 0 := by
    intro k hk
    apply h_step_52740
    have h1 : β / η < (N : ℝ) := by
      rw [h_step_50861, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    have h2 : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
    rw [div_lt_iff₀ hη] at h1
    nlinarith
  set s0 := ⌈a / η⌉₊ with hs0
  set s2 := ⌊(a + Δ - β - η) / η⌋₊ + 1 with aux_sym_4074
  set S := finsetDef_172 η β a Δ with h_step_38171
  have hS : S = Finset.Ico s0 s2 := finset_eq_lem_3 hη h_step_18742 h_step_16345 ha
  have hx : 0 ≤ (a + Δ - β - η) / η := div_nonneg (by linarith) hη.le
  have h_step_17401 : s0 ≤ s2 := by
    refine (Nat.ceil_le_floor_add_one _).trans (Nat.add_le_add_right (Nat.floor_mono ?_) 1)
    exact div_le_div_of_nonneg_right (by linarith) hη.le
  have h_step_38311 : (S.card : ℝ) * η ≤ Δ := by
    rw [hS, Nat.card_Ico, Nat.cast_sub h_step_17401]
    have e1 : (⌊(a + Δ - β - η) / η⌋₊ : ℝ) * η ≤ a + Δ - β - η := by
      have := Nat.floor_le hx
      rwa [le_div_iff₀ hη] at this
    have e2 : a ≤ (s0 : ℝ) * η := by
      have := Nat.le_ceil (a / η)
      rwa [div_le_iff₀ hη] at this
    rw [aux_sym_4074, Nat.cast_add, Nat.cast_one]
    nlinarith
  set q := Real.exp (-(η / 2)) with h_step_4024
  have aux_sym_1386 : q ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have aux_sym_5010 : 1 - q ≤ η / 2 := by linarith [Real.add_one_le_exp (-(η / 2))]
  have h_step_32101 : (1 - q) * S.card ≤ 1 := by
    have hc0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    nlinarith
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, ∀ k, c k = ψ k * Real.exp (-((k : ℝ) * η / 2)) := ⟨_, fun _ => rfl⟩
  have hc0 : ∀ k, 0 ≤ c k := fun k => by rw [hc]; exact mul_nonneg (h_step_43690 k) (Real.exp_pos _).le
  have h_step_34678 : ∀ k, c k ≤ ψ k := fun k => by
    rw [hc]
    have : Real.exp (-((k : ℝ) * η / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith)
    nlinarith [h_step_43690 k]
  obtain ⟨M₁, hM₁⟩ : ∃ M : ℝ → ℝ, ∀ u, M u = ∑ k ∈ Finset.range N, c k *
      (aux_sym_302 (((s0 : ℝ) + k) * η) u + (1 - q) * ∑ s ∈ S, aux_sym_302 (((s : ℝ) + k) * η + η) u) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨M₂, hM₂⟩ : ∃ M : ℝ → ℝ, ∀ u, M u = ∑ k ∈ Finset.range N, c k *
      (aux_sym_302 (((s2 : ℝ) + k) * η) u + ∑ s ∈ S, aux_sym_10216 η (((s : ℝ) + k) * η) u) :=
    ⟨_, fun _ => rfl⟩
  have aux_sym_8526 : ∀ u, expSumDef_5 η β a Δ ψ u = M₁ u - M₂ u := by
    intro u
    have h1 : expSumDef_5 η β a Δ ψ u = ∑ k ∈ Finset.range N, c k * ∑ s ∈ S,
        (aux_sym_302 (((s : ℝ) + k) * η) u - aux_sym_10216 η (((s : ℝ) + k) * η) u -
          q * aux_sym_302 (((s : ℝ) + k) * η + η) u) := by
      rw [expSumDef_5, Finset.mul_sum]
      simp_rw [finset_sum_le_lem_54 hη hN, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [h_step_4024, ← aux_lem_6156 hη.le, hc]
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
    have ht := finset_sum_eq_lem_164 (g := fun s : ℕ => aux_sym_302 (((s : ℝ) + k) * η) u) h_step_17401
    simp only [Nat.cast_add, Nat.cast_one] at ht
    have h_step_24092 : ∑ s ∈ S, (aux_sym_302 (((s : ℝ) + k) * η) u - aux_sym_302 (((s : ℝ) + k) * η + η) u) =
        aux_sym_302 (((s0 : ℝ) + k) * η) u - aux_sym_302 (((s2 : ℝ) + k) * η) u := by
      rw [← ht, hS]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [show ((s : ℝ) + k) * η + η = ((s : ℝ) + 1 + k) * η by ring]
    have e : ∀ s : ℕ, aux_sym_302 (((s : ℝ) + k) * η) u - aux_sym_10216 η (((s : ℝ) + k) * η) u -
        q * aux_sym_302 (((s : ℝ) + k) * η + η) u =
        (aux_sym_302 (((s : ℝ) + k) * η) u - aux_sym_302 (((s : ℝ) + k) * η + η) u) +
          (1 - q) * aux_sym_302 (((s : ℝ) + k) * η + η) u - aux_sym_10216 η (((s : ℝ) + k) * η) u :=
      fun s => by ring
    rw [Finset.sum_congr rfl (fun s _ => e s), Finset.sum_sub_distrib, Finset.sum_add_distrib,
      h_step_24092, ← Finset.mul_sum]
    ring
  have h_step_34863 : ∀ (u : ℝ) (k : ℕ), ∑ s ∈ S, aux_sym_302 (((s : ℝ) + k) * η + η) u ≤ S.card := fun u k =>
    (Finset.sum_le_sum fun s _ => aux_le_lem_7921 _ u).trans (by simp)
  have h_step_5963 : ∀ (u : ℝ) (k : ℕ), ∑ s ∈ S, aux_sym_10216 η (((s : ℝ) + k) * η) u ≤ (1 - q) * S.card :=
    fun u k => (Finset.sum_le_sum fun s _ => aux_le_lem_612 hη.le _ u).trans
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])
  have hB : ∑ k ∈ Finset.range N, c k * (1 + (1 - q) * S.card) +
      ∑ k ∈ Finset.range N, c k * (1 + (1 - q) * S.card) ≤ 4 * finsetSumDef_143 η β ψ := by
    have hle : ∑ k ∈ Finset.range N, c k * (1 + (1 - q) * S.card) ≤
        ∑ k ∈ Finset.range N, ψ k * 2 :=
      Finset.sum_le_sum fun k _ => mul_le_mul (h_step_34678 k) (by linarith) (by nlinarith [aux_sym_1386,
        (Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card)]) (h_step_43690 k)
    rw [← Finset.sum_mul (Finset.range N) ψ 2] at hle
    rw [finsetSumDef_143, ← h_step_50861]
    linarith
  refine (ennreal_le_lem_29 aux_sym_8526 ?_ ?_ ?_ ?_ ?_ ?_).trans (ENNReal.ofReal_le_ofReal hB)
  · intro x y hxy
    rw [hM₁, hM₁]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (add_le_add (aux_lem_5204 _ hxy) (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun s _ => aux_lem_5204 _ hxy) (by linarith))) (hc0 k)
  · intro x y hxy
    rw [hM₂, hM₂]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (add_le_add (aux_lem_5204 _ hxy) (Finset.sum_le_sum fun s _ => aux_mono_lem_90 hη.le _ hxy)) (hc0 k)
  · intro u
    rw [hM₁]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hc0 k) (add_nonneg (aux_le_lem_778 _ _)
      (mul_nonneg (by linarith) (Finset.sum_nonneg fun s _ => aux_le_lem_778 _ _)))
  · intro u
    rw [hM₁]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (add_le_add (aux_le_lem_7921 _ _)
      (mul_le_mul_of_nonneg_left (h_step_34863 u k) (by linarith))) (hc0 k)
  · intro u
    rw [hM₂]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hc0 k) (add_nonneg (aux_le_lem_778 _ _)
      (Finset.sum_nonneg fun s _ => aux_le_lem_4470 hη.le _ _))
  · intro u
    rw [hM₂]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (add_le_add (aux_le_lem_7921 _ _) (h_step_5963 u k)) (hc0 k)

end aux_sym_10207.AuxNs1330.AuxNs911
