module

public import Proofs.Measure.MeasureEventuallyFilter10
public import Proofs.Measure.MeasureMatrixFilterLe2
import Proofs.Finset.LogNnrealFinsetLe
import Proofs.Prime.PrimeLogFinsetLe2
import Proofs.Measure.MeasureFilterDistEqZero2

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
  filter_upwards [eventually_ge_atTop 200] with C hC k E p ν 𝔓 hc hp hd hν
  have aux_sym_2476 := mul_le_mul_of_nonneg_right hC (mul_nonneg (sq_nonneg (E.aux_sym_5734 : ℝ)) (log_le_lem_804 E.aux_sym_5734))
  refine ⟨?_, fun v aux_sym_6589 h => ?_⟩
  · have sum := AuxNs4796.aux_lem_504 d E ν hc hp hd hν (fun _ => 0) fun _ => AuxNs4796.aux_le_lem_6139 d E hc hp
    rw [Finset.sum_const_zero] at sum
    simp only [logFinsetSumDef_25]
    linarith
  · have sum := AuxNs4796.aux_lem_504 d E ν hc hp hd hν _ fun _ => AuxNs4796.log_le_lem_821 d E hp aux_sym_6589 h
    rw [AuxNs4796.log_finset_mem_lem_4 d (AuxNs4796.aux_lem_3719 E hp)] at sum
    simp only [logFinsetSumDef_25]
    linarith

section AuxNs5259
variable {k : ℕ} (E : AuxNs3693 A k) {p : ℤ × ℤ}

private theorem aux_le_lem_6953 (v : Fin k) (i j : Fin 2) : |E.aux_sym_9587 v i j| ≤ E.H := by
  rw [← Int.natCast_natAbs, Nat.cast_le]
  exact (Finset.le_sup (f := fun q : Fin 2 × Fin 2 => (E.aux_sym_9587 v q.1 q.2).natAbs) (Finset.mem_univ (i, j))).trans
    (E.bound v)

private theorem aux_sym_6723 (v : Fin k) : 1 ≤ E.H := by
  by_contra h
  have zero : E.aux_sym_9587 v = 0 := by
    ext i j
    exact abs_nonpos_iff.1 ((aux_le_lem_6953 E v i j).trans (by omega))
  simpa [zero] using E.one v

private theorem aux_sym_5307 : E.aux_sym_5734 = 0 ∨ (1 : ℝ) ≤ E.aux_sym_5734 ∧ (1 : ℝ) ≤ E.H := by
  refine E.aux_sym_5734.eq_zero_or_pos.imp_right fun h => ?_
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  exact ⟨by exact_mod_cast h, by exact_mod_cast aux_sym_6723 E v⟩

private theorem aux_le_lem_3164 {a b c e H N : ℤ} (ha : |a| ≤ H) (hb : |b| ≤ N) (hc : |c| ≤ H) (he : |e| ≤ N) :
    |a * b + c * e| ≤ 2 * H * N := by
  have hH := (abs_nonneg a).trans ha
  have h₁ := mul_le_mul ha hb (abs_nonneg _) hH
  have h₂ := mul_le_mul hc he (abs_nonneg _) hH
  have h₃ := abs_add_le (a * b) (c * e)
  rw [abs_mul, abs_mul] at h₃
  linarith

private theorem log_le_lem_482 (hc : IsCoprime p.1 p.2) (hp : E.aux_sym_10349 (aux_sym_154 p)) (v : Fin k) :
    Real.log |(E.u v p : ℝ)| ≤ ht p + Real.log (2 * E.H) := by
  have hN : (0 : ℝ) < (max p.1.natAbs p.2.natAbs : ℕ) := by exact_mod_cast AuxNs4796.aux_le_lem_10627 hc
  have hH : (0 : ℝ) < E.H := by exact_mod_cast aux_sym_6723 E v
  have le : |E.u v p| ≤ 2 * E.H * (max p.1.natAbs p.2.natAbs : ℕ) :=
    aux_le_lem_3164 (aux_le_lem_6953 E v 0 0) (by rw [← Int.natCast_natAbs]; omega) (aux_le_lem_6953 E v 0 1)
      (by rw [← Int.natCast_natAbs]; omega)
  rw [ht, add_comm, ← Real.log_mul (by positivity) hN.ne']
  exact Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 (AuxNs4796.aux_ne_zero_lem_900 E hp v)))
    (by simpa only [Int.cast_abs, Int.cast_mul, Int.cast_natCast, Int.cast_two] using (Int.cast_le (R := ℝ)).2 le)

private theorem aux_ne_zero_lem_878 (hc : IsCoprime p.1 p.2) : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧
    Real.log |(D : ℝ)| ≤ 2 * Real.log (2 * E.H) ∧ ∀ m, m ∣ E.u v p → m ∣ E.u w p → m ∣ D := fun v w h => by
  have ne : E.aux_sym_9587 v 0 0 * E.aux_sym_9587 w 0 1 - E.aux_sym_9587 v 0 1 * E.aux_sym_9587 w 0 0 ≠ 0 := fun e => E.aux_sym_6434 h <| by
    simp only [E.cast, aux_sym_9362, Matrix.map_apply]
    exact_mod_cast sub_eq_zero.1 e
  have le : |E.aux_sym_9587 v 0 0 * E.aux_sym_9587 w 0 1 - E.aux_sym_9587 v 0 1 * E.aux_sym_9587 w 0 0| ≤ (2 * E.H) ^ 2 := by
    have := aux_le_lem_3164 (aux_le_lem_6953 E v 0 0) (aux_le_lem_6953 E w 0 1) (aux_le_lem_6953 E v 0 1)
      ((abs_neg _).trans_le (aux_le_lem_6953 E w 0 0))
    rw [mul_neg, ← sub_eq_add_neg] at this
    nlinarith
  refine ⟨_, ne, ?_, fun m => AuxNs4796.aux_lem_20063 hc⟩
  rw [← Nat.cast_two (R := ℝ), ← Real.log_pow]
  exact Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 ne)) (by exact_mod_cast le)

private theorem sum_lem_126 (hc : IsCoprime p.1 p.2) (hp : E.aux_sym_10349 (aux_sym_154 p)) :
    ∃ 𝔓 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      (∀ ℓ ∈ 𝔓 v, ((ℓ : ℕ) : ℤ) ∣ E.u v p) ∧
      Real.log |(E.u v p : ℝ)| - k * (2 * Real.log (2 * E.H)) ≤ logFinsetSumDef_25 (𝔓 v) (E.u v p) ∧
      ∀ y z, ∑ ℓ ∈ 𝔓 v, A.logNnrealDef ℓ (E.u v p) y z ≤
        A.aux_sym_5421 (E.u v p) y z + k * (2 * Real.log (2 * E.H)) * (aux_sym_2804 z.aux_sym_2728 * aux_sym_2804 y.aux_sym_2728) := by
  classical
  obtain ⟨𝔓, 𝔔, hd, h⟩ := AuxNs4796.sum_lem_126 (AuxNs4796.aux_ne_zero_lem_900 E hp)
    (mul_nonneg zero_le_two (log_le_lem_804 E.H)) (aux_ne_zero_lem_878 E hc)
  refine ⟨𝔓, hd, fun v => ?_⟩
  obtain ⟨aux_sym_9193, mem, aux_sym_5341⟩ := h v
  have all : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ E.u v p → ℓ ∈ 𝔓 v ∪ 𝔔 v := fun ℓ hℓ =>
    Finset.mem_union.2 ((mem ℓ).1 hℓ)
  refine ⟨fun ℓ hℓ => (mem ℓ).2 (.inl hℓ), ?_, fun y z => ?_⟩
  · rw [← AuxNs4796.log_sum_eq_of_finset_lem_7 all, Finset.sum_union aux_sym_9193, logFinsetSumDef_25]
    linarith
  · have low := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ 𝔔 v) => (neg_le_abs _).trans (AuxNs4796.log_le_lem_25 ℓ (E.u v p) y z)
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at low
    rw [sum_eq_of_finset_lem_24 (AuxNs4796.aux_ne_zero_lem_900 E hp v) y z _ all, Finset.sum_union aux_sym_9193]
    linarith [mul_le_mul_of_nonneg_right aux_sym_5341 (mul_nonneg (aux_sym_6881 z.aux_sym_2728) (aux_sym_6881 y.aux_sym_2728))]

variable {d C} in
private theorem AuxNs2041.log_sum_le_lem_31 (h : d.AuxNs2041 C) (ν : AuxNs3 A) :
    -∑ v, d.aux_sym_7532 ν (E.z v) - 4 * C * (E.aux_sym_5734 ^ 2 * Real.log (2 * E.H) + E.aux_sym_5734 ^ 2 * Real.log (2 * E.aux_sym_5734)) ≤
      d.logSumDef_23 ν (E.aux_decl_973 (2 * E.aux_sym_5734)) := by
  refine le_of_eq_of_le ?_ (h E ν _ le_rfl)
  rw [Finset.sum_neg_distrib, Nat.cast_mul, Nat.cast_two]
  rcases aux_sym_5307 E with h₀ | ⟨hR, hH⟩
  · simp [h₀]
  · rw [Real.log_mul (x := 2 * E.H) (by positivity) (by positivity)]
    ring

private theorem sum_le_lem_413 (hp : E.aux_sym_10349 (aux_sym_154 p)) {R : ℕ} (hR : ∀ v, E.R v = R) (t : ℝ) {ln δ : Fin k → ℝ}
    (hδ : ∀ v, 0 ≤ δ v) (h : ∀ v, t - δ v ≤ ln v) :
    t * aux_sym_2804 (E.aux_sym_347 (aux_sym_154 p)).aux_sym_2728 ^ 2 - 4 * k * R ^ 2 * ∑ v, δ v ≤ t * (aux_sym_2804 (E.aux_sym_347 (aux_sym_154 p)) ^ 2 - E.aux_sym_5734 ^ 2) +
      (E.aux_sym_5734 + (E.aux_sym_347 (aux_sym_154 p)).aux_sym_181) * ∑ v, (E.R v - (E.z v).aux_sym_181) * ln v := by
  have aux_sym_5734 : (E.aux_sym_5734 : ℝ) = k * R := by simp [aux_sym_10033.AuxStruct29.aux_sym_5734, hR]
  have inner : t * (E.aux_sym_5734 - (E.aux_sym_347 (aux_sym_154 p)).aux_sym_181) - 2 * R * ∑ v, δ v ≤ ∑ v, (E.R v - (E.z v).aux_sym_181) * ln v := by
    rw [AuxNs4796.sum_eq_lem_765 E hp, aux_sym_10033.AuxStruct29.aux_sym_5734, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    obtain ⟨low, high⟩ := abs_le.1 (AuxNs4796.aux_le_lem_5372 (E.int v))
    have := mul_le_mul_of_nonneg_left (h v) (sub_nonneg.2 high)
    have := mul_le_mul_of_nonneg_right low (hδ v)
    rw [← hR v]
    linarith
  obtain ⟨low, high⟩ := abs_le.1 (AuxNs4796.aux_le_lem_5372 (AuxNs4796.aux_lem_3719 E hp))
  have aux_sym_6262 := mul_le_mul_of_nonneg_left inner (neg_le_iff_add_nonneg'.1 low)
  have range := mul_le_mul_of_nonneg_right high
    (mul_nonneg R.cast_nonneg (Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => hδ v))
  rw [aux_sym_6440.aux_eq_lem_10909 (show aux_sym_127 (A.M.Sub Unit) = 1 from A.mass)]
  rw [aux_sym_5734] at aux_sym_6262 range ⊢
  linarith
end AuxNs5259

theorem eventually_filter_lem_12 : ∀ᶠ C in atTop, d.logSumDef_9 C := by
  obtain ⟨C₁, aux_sym_9676, h₁⟩ := (d.eventually_filter_lem_4.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₂, star, h₂⟩ := (d.eventually_filter_lem_35.and (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_ge_atTop (8 * C₁ + C₂)] with C hC k E p hc hp
  have low := aux_sym_9676.log_sum_le_lem_31 E (AuxNs3.triv A)
  have main := (star E p (AuxNs3.triv A) (fun _ => ∅) hc hp (fun _ _ _ => by simp) fun _ => by simp).1
  have height := mul_nonneg (Real.log_natCast_nonneg (max p.1.natAbs p.2.natAbs)) (sq_nonneg (aux_sym_2804 (E.aux_sym_347 (aux_sym_154 p))))
  simp only [logFinsetSumDef_25, Finset.sum_empty, mul_zero, Finset.sum_const_zero, aux_eq_lem_2290] at low main
  rw [← ht] at height
  rcases aux_sym_5307 E with h₀ | ⟨hR, hH⟩
  · simp only [h₀, Nat.cast_zero] at low main ⊢
    linarith
  have h_step_21347 : Real.log (2 * E.H) ≤ Real.log (2 * E.H * E.aux_sym_5734) := Real.log_le_log (by positivity) (by nlinarith)
  have h_step_23853 : Real.log (2 * E.aux_sym_5734) ≤ Real.log (2 * E.H * E.aux_sym_5734) := Real.log_le_log (by positivity) (by nlinarith)
  have sq := sq_nonneg (E.aux_sym_5734 : ℝ)
  linarith [mul_le_mul_of_nonneg_left h_step_21347 (mul_nonneg h₁ sq), mul_le_mul_of_nonneg_left h_step_23853 (mul_nonneg h₁ sq),
    mul_le_mul_of_nonneg_left h_step_23853 (mul_nonneg h₂ sq),
    mul_le_mul_of_nonneg_right hC (mul_nonneg sq ((log_le_lem_804 E.aux_sym_5734).trans h_step_23853))]

private theorem log_le_lem_296 {C C₁ C₂ : ℝ} (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (hC : 4 * C₁ + C₂ + 10 ≤ C) (k R H : ℕ) :
    4 * C₁ * ((k * R : ℕ) ^ 2 * Real.log (2 * H) + (k * R : ℕ) ^ 2 * Real.log (2 * (k * R : ℕ))) +
      C₂ * (k * R : ℕ) ^ 2 * Real.log (2 * (k * R : ℕ)) + 10 * (k ^ 3 * R ^ 2 * Real.log (2 * H)) ≤ logDef_7 C k R H := by
  have aux_sym_8728 : (k : ℝ) ^ 2 ≤ k ^ 3 := by
    rw [pow_succ _ 2, sq]
    exact_mod_cast Nat.mul_le_mul_right k (Nat.le_mul_self k)
  have X := mul_nonneg (sq_nonneg (R : ℝ)) (log_le_lem_804 H)
  have Y := mul_nonneg (sq_nonneg ((k * R : ℕ) : ℝ)) (log_le_lem_804 (k * R))
  have X' := mul_nonneg (pow_nonneg k.cast_nonneg 3) X
  rw [logDef_7, mul_assoc 2 (k : ℝ)]
  rw [Nat.cast_mul] at Y ⊢
  linarith [mul_le_mul_of_nonneg_right hC X', mul_le_mul_of_nonneg_right hC Y, mul_nonneg h₂ X',
    mul_le_mul_of_nonneg_right aux_sym_8728 (mul_nonneg h₁ X)]

theorem eventually_filter_lem_27 : ∀ᶠ C in atTop, d.logSumDef_27 C := by
  obtain ⟨C₁, aux_sym_9676, h₁⟩ := (d.eventually_filter_lem_4.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₂, star, h₂⟩ := (d.eventually_filter_lem_35.and (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_ge_atTop (4 * C₁ + C₂ + 10)] with C hC k E R p ν hR hc hp hν
  have aux_sym_5734 : E.aux_sym_5734 = k * R := by simp [aux_sym_10033.AuxStruct29.aux_sym_5734, hR]
  obtain ⟨𝔓, hd, share⟩ := sum_lem_126 E hc hp
  obtain ⟨fin, inf⟩ := star E p ν 𝔓 hc hp hd fun v =>
    Finset.disjoint_left.2 fun ℓ hℓ h_step_30142 => hν ℓ h_step_30142 v ((share v).1 ℓ hℓ)
  have low := aux_sym_9676.log_sum_le_lem_31 E ν
  have err := aux_sym_5734 ▸ log_le_lem_296 h₁ h₂ hC k R E.H
  have h_step_21347 := log_le_lem_804 E.H
  have aux_sym_3599 : ∀ v, aux_sym_2804 (E.z v).aux_sym_2728 * aux_sym_2804 (E.aux_sym_347 (aux_sym_154 p)).aux_sym_2728 ≤ k * R ^ 2 := fun v => by
    have := mul_le_mul (AuxNs4796.aux_le_lem_2853 (E.int v)) (AuxNs4796.aux_le_lem_2853 (AuxNs4796.aux_lem_3719 E hp)) (aux_sym_6881 _) (by positivity)
    rw [hR, aux_sym_5734, Nat.cast_mul] at this
    linarith
  have aux_sym_6923 : ∑ v, ∑ ℓ ∈ 𝔓 v, A.logNnrealDef ℓ (E.u v p) (E.aux_sym_347 (aux_sym_154 p)) (E.z v) ≤
      ∑ v, A.aux_sym_5421 (E.u v p) (E.aux_sym_347 (aux_sym_154 p)) (E.z v) + 2 * (k ^ 3 * R ^ 2 * Real.log (2 * E.H)) := by
    refine (Finset.sum_le_sum fun v _ => ((share v).2.2 _ _).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (aux_sym_3599 v) (by positivity)) _)).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have mid : ∀ ln h_step_29011 : Fin k → ℝ, (∀ v, 0 ≤ h_step_29011 v) →
      (∀ v, ht p - h_step_29011 v ≤ Real.log |(E.u v p : ℝ)| + ln v) →
      ht p * aux_sym_2804 (E.aux_sym_347 (aux_sym_154 p)).aux_sym_2728 ^ 2 - 4 * k * R ^ 2 * ∑ v, h_step_29011 v - 8 * (k ^ 3 * R ^ 2 * Real.log (2 * E.H)) ≤
        ht p * (aux_sym_2804 (E.aux_sym_347 (aux_sym_154 p)) ^ 2 - E.aux_sym_5734 ^ 2) + (E.aux_sym_5734 + (E.aux_sym_347 (aux_sym_154 p)).aux_sym_181) *
          (∑ v, (E.R v - (E.z v).aux_sym_181) * logFinsetSumDef_25 (𝔓 v) (E.u v p) + ∑ v, (E.R v - (E.z v).aux_sym_181) * ln v) := by
    intro ln h_step_29011 pos h
    have := sum_le_lem_413 E hp hR (ht p) (ln := fun v => logFinsetSumDef_25 (𝔓 v) (E.u v p) + ln v)
      (δ := fun v => h_step_29011 v + k * (2 * Real.log (2 * E.H))) (fun v => add_nonneg (pos v) (by positivity))
      fun v => by linarith [(share v).2.1, h v]
    simp only [mul_add (E.R _ - _ : ℝ), Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at this
    linarith
  have h_step_29011 : ∀ v, ht p - max (ht p - Real.log |(E.u v p : ℝ)|) 0 ≤ Real.log |(E.u v p : ℝ)| + 0 := fun v => by
    linarith [le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0]
  refine ⟨?_, fun v => ?_, fun v₀ aux_sym_6589 h => ?_⟩
  · have := mid (fun _ => 0) _ (fun v => le_max_right _ 0) h_step_29011
    simp only [mul_zero, Finset.sum_const_zero, add_zero] at this
    linarith
  · have aux_sym_5421 := (le_abs_self _).trans (log_le_lem_790 (AuxNs4796.aux_ne_zero_lem_900 E hp v) (E.aux_sym_347 (aux_sym_154 p)) (E.z v))
    have err := log_le_lem_296 (C := C) le_rfl le_rfl (by linarith) k R E.H
    have aux_sym_8728 : (k : ℝ) ≤ k ^ 3 := by exact_mod_cast Nat.le_self_pow three_ne_zero k
    have X := mul_nonneg (sq_nonneg (R : ℝ)) h_step_21347
    linarith [mul_le_mul_of_nonneg_right (log_le_lem_482 E hc hp v)
        (mul_nonneg (aux_sym_6881 (E.z v).aux_sym_2728) (aux_sym_6881 (E.aux_sym_347 (aux_sym_154 p)).aux_sym_2728)),
      mul_le_mul_of_nonneg_left (aux_sym_3599 v) h_step_21347, mul_le_mul_of_nonneg_right aux_sym_8728 X,
      mul_nonneg (pow_nonneg k.cast_nonneg 3) X]
  ·
    have node : ht p = Real.log |(E.u v₀ p : ℝ)| + Real.log |((p.2 / p.1 : ℚ) : ℝ)| := by
      have u : E.u v₀ p = p.1 := by simp [AuxNs3693.u, aux_sym_6589]
      have h₁ : (p.1 : ℝ) ≠ 0 := Int.cast_ne_zero.2 (u ▸ AuxNs4796.aux_ne_zero_lem_900 E hp v₀)
      have h₂ : (p.2 : ℝ) ≠ 0 := Int.cast_ne_zero.2 (by omega)
      simp [u, AuxNs4796.log_eq_lem_105 h, Real.log_div h₂ h₁]
    have := mid (fun v => if v = v₀ then Real.log |((p.2 / p.1 : ℚ) : ℝ)| else 0)
      (fun v => if v ≠ v₀ then max (ht p - Real.log |(E.u v p : ℝ)|) 0 else 0) (fun v => by positivity) fun v => by
        by_cases e : v = v₀
        · simp [e, node]
        · simpa only [ne_eq, e, not_false_eq_true, ite_true, ite_false] using h_step_29011 v
    have main := inf v₀ aux_sym_6589 h
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_filter] at this
    rw [show d.aux_sym_8246 (E.aux_sym_347 (aux_sym_154 p)) (E.z v₀) (k * R) R = d.aux_sym_8246 _ _ E.aux_sym_5734 (E.R v₀) by rw [aux_sym_5734, hR]]
    linarith

end AuxNs273
end aux_sym_4249
