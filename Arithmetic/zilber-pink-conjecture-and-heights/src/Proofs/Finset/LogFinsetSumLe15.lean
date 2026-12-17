module

public import Proofs.Matrix.MatrixLogLe
public import Proofs.Measure.MeasureMatrixTendsto17

@[expose] public section

noncomputable section
namespace aux_sym_9833.AuxNs263
open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_10020

variable {A : aux_sym_279} {k : ℕ} (E : AuxNs3693 A k) {p : ℤ × ℤ}

theorem log_finset_le_lem_44 (hc : IsCoprime p.1 p.2) (hp : E.aux_sym_10349 (aux_sym_154 p)) :
    ∃ 𝔓 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      (∀ ℓ ∈ 𝔓 v, ((ℓ : ℕ) : ℤ) ∣ E.u v p) ∧
      Real.log |(E.u v p : ℝ)| - k * (2 * Real.log (2 * E.H)) ≤ logFinsetSumDef_25 (𝔓 v) (E.u v p) ∧
      ∀ y z, ∑ ℓ ∈ 𝔓 v, A.logNnrealDef ℓ (E.u v p) y z ≤
        A.aux_sym_5421 (E.u v p) y z + k * (2 * Real.log (2 * E.H)) * (aux_sym_2804 z.aux_sym_2728 * aux_sym_2804 y.aux_sym_2728) := by
  obtain ⟨𝔓, 𝔔, hd, h⟩ := AuxNs4796.sum_lem_126 (u := fun v => E.u v p)
    (fun v => AuxNs4796.aux_ne_zero_lem_900 E hp v) (mul_nonneg (by norm_num) (log_le_lem_535 E.H))
    (aux_ne_zero_lem_878 E hc)
  refine ⟨𝔓, hd, fun v => ?_⟩
  obtain ⟨hPQ, hiff, hQ⟩ := h v
  have hs : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ E.u v p → ℓ ∈ 𝔓 v ∪ 𝔔 v :=
    fun ℓ hl => Finset.mem_union.mpr ((hiff ℓ).mp hl)
  have hu := AuxNs4796.aux_ne_zero_lem_900 E hp v
  refine ⟨fun ℓ hl => (hiff ℓ).mpr (Or.inl hl), ?_, fun y z => ?_⟩
  · have := AuxNs4796.log_sum_eq_of_finset_lem_7 hs
    rw [Finset.sum_union hPQ] at this
    unfold logFinsetSumDef_25
    linarith
  · rw [aux_sym_279.sum_eq_of_finset_lem_24 hu y z _ hs, Finset.sum_union hPQ]
    have hQ' : -∑ ℓ ∈ 𝔔 v, A.logNnrealDef ℓ (E.u v p) y z ≤
        (∑ ℓ ∈ 𝔔 v, padicValInt ℓ (E.u v p) * Real.log ℓ) * (aux_sym_2804 z.aux_sym_2728 * aux_sym_2804 y.aux_sym_2728) := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro ℓ _
      have h1 := AuxNs4796.log_le_lem_25 ℓ (E.u v p) y z
      have h2 := neg_le_abs (A.logNnrealDef ℓ (E.u v p) y z)
      linarith
    have hnn : 0 ≤ aux_sym_2804 z.aux_sym_2728 * aux_sym_2804 y.aux_sym_2728 := mul_nonneg dist_nonneg dist_nonneg
    have := mul_le_mul_of_nonneg_right hQ hnn
    linarith

theorem aux_eq_lem_5929 {R : ℕ} (hR : ∀ v, E.R v = R) : E.aux_sym_5734 = k * R := by
  simp [aux_sym_10033.AuxStruct29.aux_sym_5734, hR]

theorem sum_le_lem_413 (hp : E.aux_sym_10349 (aux_sym_154 p)) {R : ℕ} (hR : ∀ v, E.R v = R) (t : ℝ) {ln δ : Fin k → ℝ}
    (hδ : ∀ v, 0 ≤ δ v) (h : ∀ v, t - δ v ≤ ln v) :
    t * aux_sym_2804 (E.aux_sym_347 (aux_sym_154 p)).aux_sym_2728 ^ 2 - 4 * k * R ^ 2 * ∑ v, δ v ≤ t * (aux_sym_2804 (E.aux_sym_347 (aux_sym_154 p)) ^ 2 - E.aux_sym_5734 ^ 2) +
      (E.aux_sym_5734 + (E.aux_sym_347 (aux_sym_154 p)).aux_sym_181) * ∑ v, (E.R v - (E.z v).aux_sym_181) * ln v := by
  have h_step_46732 := aux_sym_6440.aux_eq_lem_10909 ((aux_sym_3844.aux_sym_10508 (M := A.M)).trans A.mass) (E.aux_sym_347 (aux_sym_154 p))
  have h_step_47938 := AuxNs4796.sum_eq_lem_765 E hp
  have h_step_10213 : (E.aux_sym_5734 : ℝ) = k * R := by exact_mod_cast aux_eq_lem_5929 E hR
  have h_step_43252 : (E.aux_sym_5734 : ℝ) = ∑ v, (E.R v : ℝ) := by simp [aux_sym_10033.AuxStruct29.aux_sym_5734]
  have ha : ∀ v, 0 ≤ (E.R v : ℝ) - (E.z v).aux_sym_181 ∧ (E.R v : ℝ) - (E.z v).aux_sym_181 ≤ 2 * R := by
    intro v
    have := AuxNs4796.aux_le_lem_5372 (E.int v)
    rw [abs_le, hR v] at this
    obtain ⟨h1, h2⟩ := this
    rw [hR v]
    constructor <;> linarith
  have hb : 0 ≤ (E.aux_sym_5734 : ℝ) + (E.aux_sym_347 (aux_sym_154 p)).aux_sym_181 ∧ (E.aux_sym_5734 : ℝ) + (E.aux_sym_347 (aux_sym_154 p)).aux_sym_181 ≤ 2 * E.aux_sym_5734 := by
    have := AuxNs4796.aux_le_lem_5372 (AuxNs4796.aux_lem_3719 E hp)
    rw [abs_le] at this
    obtain ⟨h1, h2⟩ := this
    constructor <;> linarith
  have hsa : ∑ v, ((E.R v : ℝ) - (E.z v).aux_sym_181) = E.aux_sym_5734 - (E.aux_sym_347 (aux_sym_154 p)).aux_sym_181 := by
    rw [Finset.sum_sub_distrib, h_step_47938, h_step_43252]
  have hX : ∑ v, ((E.R v : ℝ) - (E.z v).aux_sym_181) * (t - δ v) ≤ ∑ v, ((E.R v : ℝ) - (E.z v).aux_sym_181) * ln v :=
    Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (ha v).1
  have hX' : ∑ v, ((E.R v : ℝ) - (E.z v).aux_sym_181) * (t - δ v) =
      t * (E.aux_sym_5734 - (E.aux_sym_347 (aux_sym_154 p)).aux_sym_181) - ∑ v, ((E.R v : ℝ) - (E.z v).aux_sym_181) * δ v := by
    rw [← hsa, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hX'] at hX
  have h_step_33655 : 0 ≤ ∑ v, ((E.R v : ℝ) - (E.z v).aux_sym_181) * δ v :=
    Finset.sum_nonneg fun v _ => mul_nonneg (ha v).1 (hδ v)
  have hY : ∑ v, ((E.R v : ℝ) - (E.z v).aux_sym_181) * δ v ≤ 2 * R * ∑ v, δ v := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (ha v).2 (hδ v)
  have e1 := mul_le_mul_of_nonneg_left hX hb.1
  have e2 := mul_le_mul hb.2 hY h_step_33655 (by positivity)
  have aux_sym_7858 : (2 * (E.aux_sym_5734 : ℝ)) * (2 * R * ∑ v, δ v) = 4 * k * R ^ 2 * ∑ v, δ v := by rw [h_step_10213]; ring
  rw [h_step_46732]
  nlinarith

end aux_sym_9833.AuxNs263
