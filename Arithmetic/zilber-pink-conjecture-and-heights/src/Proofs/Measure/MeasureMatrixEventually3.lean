module
public import Proofs.Measure.MeasureRingHomEventually
public import Proofs.Measure.MeasureMatrixFilterLe7
import Proofs.Finset.LogNnrealFinsetLe4
import Proofs.Prime.PrimeLogFinsetLe16
import Proofs.Measure.MeasureFilterDistEqZero4

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace AuxNs273
open aux_sym_279
variable {A : aux_sym_279} (d : AuxNs273 A) (C : ℝ)

def _root_.aux_sym_4249.logFinsetSumDef_25 (s : Finset Nat.Primes) (u : ℤ) : ℝ := ∑ ℓ ∈ s, padicValInt ℓ u * Real.log ℓ

def logFinsetSumDef_19 : Prop :=
  ∀ {k} (E : AuxNs3693 A k) (p : ℤ × ℤ) (ν : AuxNs3 A) (𝔓 : Fin k → Finset Nat.Primes), IsCoprime p.1 p.2 →
    E.aux_sym_10349 (aux_sym_154 p) → (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) → (∀ v, Disjoint (𝔓 v) ν.supp) →
    (d.logSumDef_23 ν (E.aux_decl_973 (2 * E.aux_sym_5734)) + ht p * (aux_sym_2804 (E.aux_sym_347 (aux_sym_154 p)) ^ 2 - E.aux_sym_5734 ^ 2) +
        (E.aux_sym_5734 + (E.aux_sym_347 (aux_sym_154 p)).aux_sym_181) * ∑ v, (E.R v - (E.z v).aux_sym_181) * logFinsetSumDef_25 (𝔓 v) (E.u v p) -
        C * E.aux_sym_5734 ^ 2 * Real.log (2 * E.aux_sym_5734) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v, A.logNnrealDef ℓ (E.u v p) (E.aux_sym_347 (aux_sym_154 p)) (E.z v) - d.aux_sym_7532 ν (E.aux_sym_347 (aux_sym_154 p))) ∧
    ∀ v₀, E.aux_sym_9587 v₀ = 1 → p.1.natAbs < p.2.natAbs →
      d.logSumDef_23 ν (E.aux_decl_973 (2 * E.aux_sym_5734)) + ht p * (aux_sym_2804 (E.aux_sym_347 (aux_sym_154 p)) ^ 2 - E.aux_sym_5734 ^ 2) +
        (E.aux_sym_5734 + (E.aux_sym_347 (aux_sym_154 p)).aux_sym_181) * (∑ v, (E.R v - (E.z v).aux_sym_181) * logFinsetSumDef_25 (𝔓 v) (E.u v p) +
          (E.R v₀ - (E.z v₀).aux_sym_181) * Real.log |((p.2 / p.1 : ℚ) : ℝ)|) - C * E.aux_sym_5734 ^ 2 * Real.log (2 * E.aux_sym_5734) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v, A.logNnrealDef ℓ (E.u v p) (E.aux_sym_347 (aux_sym_154 p)) (E.z v) +
        d.aux_sym_8246 (E.aux_sym_347 (aux_sym_154 p)) (E.z v₀) E.aux_sym_5734 (E.R v₀) (p.2 / p.1) - d.aux_sym_7532 ν (E.aux_sym_347 (aux_sym_154 p))

private theorem log_le_lem_804 (n : ℕ) : 0 ≤ Real.log (2 * n) := by
  exact_mod_cast Real.log_natCast_nonneg (2 * n)

theorem eventually_filter_lem_35 : ∀ᶠ C in atTop, d.logFinsetSumDef_19 C := by
  filter_upwards [eventually_ge_atTop 200] with C hC
  intro k E p ν 𝔓 hc hp hd hν
  have hm := mul_le_mul_of_nonneg_right hC
    (mul_nonneg (sq_nonneg (E.aux_sym_5734 : ℝ)) (log_le_lem_804 E.aux_sym_5734))
  refine ⟨?_, fun v₀ hv₀ hlt => ?_⟩
  · have h := AuxNs4796.aux_lem_504 d E ν hc hp hd hν (fun _ => 0)
      fun j hj => AuxNs4796.aux_le_lem_6139 d E hc hp hj
    simp only [Finset.sum_const_zero, add_zero] at h
    unfold logFinsetSumDef_25
    linarith
  · have h := AuxNs4796.aux_lem_504 d E ν hc hp hd hν _
      fun j hj => AuxNs4796.log_le_lem_821 d E hp hv₀ hlt hj
    rw [AuxNs4796.log_finset_mem_lem_4 d (AuxNs4796.aux_lem_3719 E hp)] at h
    unfold logFinsetSumDef_25
    linarith

section AuxNs5259
variable {k : ℕ} (E : AuxNs3693 A k) {p : ℤ × ℤ}

private theorem aux_le_lem_6953 (v : Fin k) (i j : Fin 2) : |E.aux_sym_9587 v i j| ≤ E.H := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (Finset.le_sup (f := fun q : Fin 2 × Fin 2 => (E.aux_sym_9587 v q.1 q.2).natAbs)
    (Finset.mem_univ (i, j))).trans (E.bound v)

private theorem aux_sym_5307 : E.aux_sym_5734 = 0 ∨ (1 : ℝ) ≤ E.aux_sym_5734 ∧ (1 : ℝ) ≤ E.H := by
  rcases Nat.eq_zero_or_pos E.aux_sym_5734 with h | h
  · exact Or.inl h
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := E.R) h.ne'
  refine Or.inr ⟨by exact_mod_cast h, Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun hH => ?_)⟩
  have h0 : ∀ i j, E.aux_sym_9587 v i j = 0 := fun i j =>
    abs_nonpos_iff.mp (by have := aux_le_lem_6953 E v i j; omega)
  simpa [Matrix.det_fin_two, h0] using E.one v

private theorem aux_le_lem_3164 {a b c e H N : ℤ} (ha : |a| ≤ H) (hb : |b| ≤ N) (hc : |c| ≤ H) (he : |e| ≤ N) :
    |a * b + c * e| ≤ 2 * H * N := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c, abs_nonneg e]

private theorem log_le_lem_482 (hc : IsCoprime p.1 p.2) (hp : E.aux_sym_10349 (aux_sym_154 p)) (v : Fin k) :
    Real.log |(E.u v p : ℝ)| ≤ ht p + Real.log (2 * E.H) := by
  set N := max p.1.natAbs p.2.natAbs with hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast AuxNs4796.aux_le_lem_10627 hc
  have h1 : |p.1| ≤ (N : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast le_max_left _ _
  have h2 : |p.2| ≤ (N : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast le_max_right _ _
  have hb : |(E.u v p : ℝ)| ≤ 2 * (E.H : ℝ) * N := by
    exact_mod_cast aux_le_lem_3164 (aux_le_lem_6953 E v 0 0) h1 (aux_le_lem_6953 E v 0 1) h2
  have hu : (1 : ℝ) ≤ |(E.u v p : ℝ)| := by
    exact_mod_cast Int.one_le_abs (AuxNs4796.aux_ne_zero_lem_900 E hp v)
  have hH : (0 : ℝ) < 2 * E.H := by nlinarith
  calc Real.log |(E.u v p : ℝ)| ≤ Real.log (2 * E.H * N) := Real.log_le_log (by linarith) hb
    _ = ht p + Real.log (2 * E.H) := by
        rw [Real.log_mul hH.ne' (by positivity), ht, ← hN, add_comm]

private theorem aux_ne_zero_lem_878 (hc : IsCoprime p.1 p.2) : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧
    Real.log |(D : ℝ)| ≤ 2 * Real.log (2 * E.H) ∧ ∀ m, m ∣ E.u v p → m ∣ E.u w p → m ∣ D := by
  intro v w hvw
  set D := E.aux_sym_9587 v 0 0 * E.aux_sym_9587 w 0 1 - E.aux_sym_9587 v 0 1 * E.aux_sym_9587 w 0 0
  have hD : D ≠ 0 := fun h0 => E.aux_sym_6434 hvw (by
    rw [E.cast v, E.cast w]
    simp only [aux_sym_9362, Matrix.map_apply]
    exact_mod_cast sub_eq_zero.mp h0)
  refine ⟨D, hD, ?_, fun m aux_sym_6589 hw => AuxNs4796.aux_lem_20063 hc aux_sym_6589 hw⟩
  have hb : |D| ≤ 2 * (E.H : ℤ) * E.H := by
    have := aux_le_lem_3164 (aux_le_lem_6953 E v 0 0) (aux_le_lem_6953 E w 0 1)
      (by rw [abs_neg]; exact aux_le_lem_6953 E v 0 1) (aux_le_lem_6953 E w 0 0)
    rwa [neg_mul, ← sub_eq_add_neg] at this
  have h_step_42392 : |(D : ℝ)| ≤ (2 * E.H) ^ 2 := by
    have : |(D : ℝ)| ≤ 2 * (E.H : ℝ) * E.H := by exact_mod_cast hb
    nlinarith [sq_nonneg (E.H : ℝ)]
  calc Real.log |(D : ℝ)| ≤ Real.log ((2 * E.H) ^ 2) :=
        Real.log_le_log (abs_pos.mpr (Int.cast_ne_zero.mpr hD)) h_step_42392
    _ = 2 * Real.log (2 * E.H) := by rw [Real.log_pow]; norm_num

end AuxNs5259

variable {d C} in
private theorem AuxNs2041.log_sum_le_lem_31 (h : d.AuxNs2041 C) {k : ℕ} (E : AuxNs3693 A k) (ν : AuxNs3 A) :
    -∑ v, d.aux_sym_7532 ν (E.z v) - 4 * C * (E.aux_sym_5734 ^ 2 * Real.log (2 * E.H) + E.aux_sym_5734 ^ 2 * Real.log (2 * E.aux_sym_5734)) ≤
      d.logSumDef_23 ν (E.aux_decl_973 (2 * E.aux_sym_5734)) := by
  refine le_trans (le_of_eq ?_) (h E ν (2 * E.aux_sym_5734) le_rfl)
  rw [Finset.sum_neg_distrib]; push_cast
  rcases aux_sym_5307 E with h0 | ⟨hR, hH⟩
  · simp [h0]
  · rw [Real.log_mul (x := 2 * (E.H : ℝ)) (y := 2 * (E.aux_sym_5734 : ℝ)) (by positivity) (by positivity)]
    ring

theorem eventually_filter_lem_12 : ∀ᶠ C in atTop, d.logSumDef_9 C := by
  obtain ⟨C₁, hC₁, hg⟩ := ((eventually_ge_atTop 0).and d.eventually_filter_lem_4).exists
  obtain ⟨C₂, hC₂, hpe⟩ := ((eventually_ge_atTop 0).and d.eventually_filter_lem_35).exists
  filter_upwards [eventually_ge_atTop (8 * C₁ + C₂)] with C hC
  intro k E p hc hp
  have h₁ := hg.log_sum_le_lem_31 E (AuxNs3.triv A)
  have h₂ := (hpe E p (AuxNs3.triv A) (fun _ => ∅) hc hp
    (fun _ _ _ => Finset.disjoint_empty_left _) fun _ => Finset.disjoint_empty_left _).1
  simp only [logFinsetSumDef_25, Finset.sum_empty, mul_zero, Finset.sum_const_zero, d.aux_eq_lem_2290,
    d.aux_eq_lem_12969] at h₁ h₂
  have hn : 0 ≤ ht p * aux_sym_2804 (E.aux_sym_347 (aux_sym_154 p)) ^ 2 :=
    mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _)
  have hL : 4 * C₁ * (E.aux_sym_5734 ^ 2 * Real.log (2 * E.H) + E.aux_sym_5734 ^ 2 * Real.log (2 * E.aux_sym_5734)) +
      C₂ * E.aux_sym_5734 ^ 2 * Real.log (2 * E.aux_sym_5734) ≤ C * E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734) := by
    rcases aux_sym_5307 E with h0 | ⟨hR, hH⟩
    · simp [h0]
    have := Real.log_le_log (by positivity) (by nlinarith : 2 * (E.H : ℝ) ≤ 2 * E.H * E.aux_sym_5734)
    have := Real.log_le_log (by positivity) (by nlinarith : 2 * (E.aux_sym_5734 : ℝ) ≤ 2 * E.H * E.aux_sym_5734)
    have := log_le_lem_804 E.aux_sym_5734
    calc _ ≤ 4 * C₁ * (E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734) +
            E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734)) +
          C₂ * E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734) := by gcongr
      _ = (8 * C₁ + C₂) * E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734) := by ring
      _ ≤ _ := by gcongr; exact Real.log_nonneg (by nlinarith)
  nlinarith

private theorem sum_lem_126 {k : ℕ} (E : AuxNs3693 A k) {p : ℤ × ℤ} (hc : IsCoprime p.1 p.2) (hp : E.aux_sym_10349 (aux_sym_154 p)) :
    ∃ 𝔓 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      (∀ ℓ ∈ 𝔓 v, ((ℓ : ℕ) : ℤ) ∣ E.u v p) ∧
      Real.log |(E.u v p : ℝ)| - k * (2 * Real.log (2 * E.H)) ≤ logFinsetSumDef_25 (𝔓 v) (E.u v p) ∧
      ∀ y z, ∑ ℓ ∈ 𝔓 v, A.logNnrealDef ℓ (E.u v p) y z ≤
        A.aux_sym_5421 (E.u v p) y z + k * (2 * Real.log (2 * E.H)) * (aux_sym_2804 z.aux_sym_2728 * aux_sym_2804 y.aux_sym_2728) := by
  have hu := AuxNs4796.aux_ne_zero_lem_900 E hp
  obtain ⟨𝔓, 𝔔, hd, h⟩ :=
    AuxNs4796.sum_lem_126 hu (mul_nonneg zero_le_two (log_le_lem_804 E.H)) (aux_ne_zero_lem_878 E hc)
  refine ⟨𝔓, hd, fun v => ?_⟩
  obtain ⟨hPQ, aux_sym_2075, hQ⟩ := h v
  have hs (ℓ : Nat.Primes) (hℓ : ((ℓ : ℕ) : ℤ) ∣ E.u v p) : ℓ ∈ 𝔓 v ∪ 𝔔 v :=
    Finset.mem_union.2 ((aux_sym_2075 ℓ).1 hℓ)
  refine ⟨fun ℓ hℓ => (aux_sym_2075 ℓ).2 (Or.inl hℓ), ?_, fun y z => ?_⟩
  · have := AuxNs4796.log_sum_eq_of_finset_lem_7 hs
    rw [Finset.sum_union hPQ] at this
    unfold logFinsetSumDef_25
    linarith
  · rw [aux_sym_279.sum_eq_of_finset_lem_24 (hu v) y z _ hs, Finset.sum_union hPQ]
    have : ∑ ℓ ∈ 𝔔 v, -A.logNnrealDef ℓ (E.u v p) y z ≤
        ∑ ℓ ∈ 𝔔 v, padicValInt ℓ (E.u v p) * Real.log ℓ * (aux_sym_2804 z.aux_sym_2728 * aux_sym_2804 y.aux_sym_2728) :=
      Finset.sum_le_sum fun ℓ _ => (neg_le_abs _).trans (AuxNs4796.log_le_lem_25 ℓ _ y z)
    rw [← Finset.sum_mul, Finset.sum_neg_distrib] at this
    nlinarith [mul_le_mul_of_nonneg_right hQ
      (mul_nonneg dist_nonneg dist_nonneg : 0 ≤ aux_sym_2804 z.aux_sym_2728 * aux_sym_2804 y.aux_sym_2728)]

private theorem sum_le_lem_413 {k R : ℕ} (t : ℝ) (mv : Fin k → ℝ) (h_step_27897 : ∀ v, |mv v| ≤ R) (m : ℝ) (hm : m = ∑ v, mv v)
    (hm' : |m| ≤ (k : ℝ) * R) (ln δ : Fin k → ℝ) (hδ : ∀ v, 0 ≤ δ v) (hln : ∀ v, t - δ v ≤ ln v) :
    t * (((k : ℝ) * R) ^ 2 - m ^ 2) - 4 * k * R ^ 2 * ∑ v, δ v ≤
      ((k : ℝ) * R + m) * ∑ v, ((R : ℝ) - mv v) * ln v := by
  have hsum : t * ((k : ℝ) * R - m) - 2 * R * ∑ v, δ v ≤
      ∑ v, ((R : ℝ) - mv v) * ln v := by
    calc _ = ∑ v, (((R : ℝ) - mv v) * t - 2 * R * δ v) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
            Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, hm]
          ring
      _ ≤ _ := Finset.sum_le_sum fun v _ => by
          obtain ⟨h1, h2⟩ := abs_le.1 (h_step_27897 v)
          nlinarith [mul_le_mul_of_nonneg_left (hln v) (by linarith : (0 : ℝ) ≤ R - mv v),
            mul_le_mul_of_nonneg_right (by linarith : (R : ℝ) - mv v ≤ 2 * R) (hδ v)]
  obtain ⟨h1, h2⟩ := abs_le.1 hm'
  have h_step_353 : 0 ≤ 2 * (R : ℝ) * ∑ v, δ v :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ => hδ v)
  nlinarith [mul_le_mul_of_nonneg_left hsum (by linarith : (0 : ℝ) ≤ k * R + m),
    mul_le_mul_of_nonneg_right (by linarith : (k : ℝ) * R + m ≤ 2 * (k * R)) h_step_353]

private theorem log_le_lem_296 {C C₁ C₂ : ℝ} (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (hC : 4 * C₁ + C₂ + 10 ≤ C) (k R H : ℕ) :
    4 * C₁ * (((k : ℝ) * R) ^ 2 * Real.log (2 * H) + ((k : ℝ) * R) ^ 2 * Real.log (2 * ((k : ℝ) * R))) +
        C₂ * ((k : ℝ) * R) ^ 2 * Real.log (2 * ((k : ℝ) * R)) + 10 * (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H) ≤
      logDef_7 C k R H ∧ Real.log (2 * H) * (R * ((k : ℝ) * R)) ≤ logDef_7 C k R H := by
  have hL := log_le_lem_804 H
  have hM : 0 ≤ Real.log (2 * ((k : ℝ) * R)) := by exact_mod_cast log_le_lem_804 (k * R)
  have hk : (k : ℝ) ≤ k ^ 3 ∧ (k : ℝ) ^ 2 ≤ k ^ 3 := by
    norm_cast
    rcases k.eq_zero_or_pos with rfl | hk
    · simp
    exact ⟨Nat.le_self_pow (by norm_num) k, Nat.pow_le_pow_right hk (by norm_num)⟩
  have b : 0 ≤ (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H) := mul_nonneg (by positivity) hL
  have c : 0 ≤ ((k : ℝ) * R) ^ 2 * Real.log (2 * ((k : ℝ) * R)) := mul_nonneg (sq_nonneg _) hM
  have a : ((k : ℝ) * R) ^ 2 * Real.log (2 * H) ≤ (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk.2 (sq_nonneg _)) hL
  have a' : Real.log (2 * H) * (R * ((k : ℝ) * R)) ≤
      (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H) := by
    nlinarith [mul_le_mul_of_nonneg_right hk.1 (mul_nonneg (sq_nonneg (R : ℝ)) hL)]
  unfold logDef_7
  rw [show (2 : ℝ) * k * R = 2 * (k * R) by ring]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hC b, mul_le_mul_of_nonneg_right hC c,
    mul_le_mul_of_nonneg_left a h₁, mul_nonneg h₂ b]

theorem eventually_filter_lem_27 : ∀ᶠ C in atTop, d.logSumDef_27 C := by
  obtain ⟨C₁, hG, hC₁⟩ := (d.eventually_filter_lem_4.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₂, h_step_36498, hC₂⟩ := (d.eventually_filter_lem_35.and (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_ge_atTop (4 * C₁ + C₂ + 10)] with C hC
  intro k E R p ν hR hc hp hν
  have h_step_10213 : E.aux_sym_5734 = k * R := by simp [aux_sym_10033.AuxStruct29.aux_sym_5734, hR]
  have hF := AuxNs4796.aux_lem_3719 E hp
  rw [h_step_10213] at hF
  have h_step_45960 (v) : aux_sym_2804 (E.z v).aux_sym_2728 ≤ R := by simpa [hR v] using AuxNs4796.aux_le_lem_2853 (E.int v)
  have h_step_9658 (v) : |(E.z v).aux_sym_181| ≤ R := by simpa [hR v] using AuxNs4796.aux_le_lem_5372 (E.int v)
  have hFn : aux_sym_2804 (E.aux_sym_347 (aux_sym_154 p)).aux_sym_2728 ≤ (k : ℝ) * R := by exact_mod_cast AuxNs4796.aux_le_lem_2853 hF
  have h_step_6425 : |(E.aux_sym_347 (aux_sym_154 p)).aux_sym_181| ≤ (k : ℝ) * R := by exact_mod_cast AuxNs4796.aux_le_lem_5372 hF
  have hL := log_le_lem_804 E.H
  have h_step_10735 (v) : aux_sym_2804 (E.z v).aux_sym_2728 * aux_sym_2804 (E.aux_sym_347 (aux_sym_154 p)).aux_sym_2728 ≤ R * (k * R) :=
    mul_le_mul (h_step_45960 v) hFn dist_nonneg (by positivity)
  have h_step_46732 := aux_sym_6440.aux_eq_lem_10909 (by exact A.mass) (E.aux_sym_347 (aux_sym_154 p))
  obtain ⟨𝔓, hd, h_step_45126⟩ := sum_lem_126 E hc hp
  have h_step_18114 (v) : Disjoint (𝔓 v) ν.supp :=
    Finset.disjoint_left.2 fun {ℓ} hℓ hs => hν ℓ hs v ((h_step_45126 v).1 ℓ hℓ)
  have hg : ∑ v, ∑ ℓ ∈ 𝔓 v, A.logNnrealDef ℓ (E.u v p) (E.aux_sym_347 (aux_sym_154 p)) (E.z v) ≤
      ∑ v, A.aux_sym_5421 (E.u v p) (E.aux_sym_347 (aux_sym_154 p)) (E.z v) +
        2 * (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * E.H) := by
    calc _ ≤ ∑ v, (A.aux_sym_5421 (E.u v p) (E.aux_sym_347 (aux_sym_154 p)) (E.z v) +
            k * (2 * Real.log (2 * E.H)) * (R * (k * R))) :=
          Finset.sum_le_sum fun v _ => ((h_step_45126 v).2.2 _ _).trans
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h_step_10735 v)
              (mul_nonneg k.cast_nonneg (mul_nonneg zero_le_two hL))))
      _ = _ := by rw [Finset.sum_add_distrib]; simp; ring
  obtain ⟨h_step_20905, aux_sym_7534⟩ := h_step_36498 E p ν 𝔓 hc hp hd h_step_18114
  have h_step_39894 := hG.log_sum_le_lem_31 E ν
  have h_step_4059 := log_le_lem_296 hC₁ hC₂ hC k R E.H
  rw [h_step_10213] at h_step_20905 aux_sym_7534 h_step_39894
  push_cast at h_step_20905 aux_sym_7534 h_step_39894
  simp only [hR] at h_step_20905 aux_sym_7534
  have h_step_47938 := AuxNs4796.sum_eq_lem_765 E hp
  have aux_sym_6035 (v) : 0 ≤ max (ht p - Real.log |(E.u v p : ℝ)|) 0 := le_max_right _ _
  refine ⟨?_, fun v => ?_, fun v₀ hg1 hlt => ?_⟩
  · have hmid := sum_le_lem_413 (ht p) _ h_step_9658 _ h_step_47938 h_step_6425 (fun v => logFinsetSumDef_25 (𝔓 v) (E.u v p))
      (fun v => max (ht p - Real.log |(E.u v p : ℝ)|) 0 + k * (2 * Real.log (2 * E.H)))
      (fun v => by positivity) fun v => by
        have := (h_step_45126 v).2.1
        have := le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0
        linarith
    rw [Finset.sum_add_distrib] at hmid
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hmid
    linear_combination h_step_20905 + hmid + h_step_39894 + hg + h_step_4059.1 + ht p * h_step_46732
  · have h0 : 0 ≤ aux_sym_2804 (E.z v).aux_sym_2728 * aux_sym_2804 (E.aux_sym_347 (aux_sym_154 p)).aux_sym_2728 := mul_nonneg dist_nonneg dist_nonneg
    linear_combination (le_abs_self _).trans
        (aux_sym_279.log_le_lem_790 (AuxNs4796.aux_ne_zero_lem_900 E hp v) (E.aux_sym_347 (aux_sym_154 p)) (E.z v)) +
      mul_le_mul_of_nonneg_right (log_le_lem_482 E hc hp v) h0 +
      mul_le_mul_of_nonneg_left (h_step_10735 v) hL + h_step_4059.2
  · have hu0 : E.u v₀ p = p.1 := by simp [AuxNs3693.u, hg1]
    have hp1 : (p.1 : ℝ) ≠ 0 := by exact_mod_cast hu0 ▸ AuxNs4796.aux_ne_zero_lem_900 E hp v₀
    have hp2 : (p.2 : ℝ) ≠ 0 := by exact_mod_cast (by rintro h0; simp [h0] at hlt : p.2 ≠ 0)
    have hq : Real.log |(p.2 : ℝ) / p.1| = ht p - Real.log |(p.1 : ℝ)| := by
      rw [AuxNs4796.log_eq_lem_105 hlt, abs_div, Real.log_div (abs_ne_zero.2 hp2) (abs_ne_zero.2 hp1)]
    have hmid := sum_le_lem_413 (ht p) _ h_step_9658 _ h_step_47938 h_step_6425
      (fun v => logFinsetSumDef_25 (𝔓 v) (E.u v p) + if v = v₀ then Real.log |(p.2 : ℝ) / p.1| else 0)
      (fun v => (if v ≠ v₀ then max (ht p - Real.log |(E.u v p : ℝ)|) 0 else 0) +
        k * (2 * Real.log (2 * E.H)))
      (fun v => by positivity) fun v => by
        have := (h_step_45126 v).2.1
        have := le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0
        rcases eq_or_ne v v₀ with rfl | aux_sym_6589
        · simp only [hu0, ne_eq, not_true_eq_false, ↓reduceIte] at *
          linarith
        · simp only [aux_sym_6589, ne_eq, not_false_eq_true, ↓reduceIte]
          linarith
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_filter] at hmid
    linear_combination aux_sym_7534 v₀ hg1 hlt + hmid + h_step_39894 + hg + h_step_4059.1 + ht p * h_step_46732

end AuxNs273
end aux_sym_4249
