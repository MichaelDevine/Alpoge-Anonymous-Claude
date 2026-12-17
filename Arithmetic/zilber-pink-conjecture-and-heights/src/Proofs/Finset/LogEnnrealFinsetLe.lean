module

public import Proofs.Measure.MeasureRingHomEventually
public import Proofs.Matrix.MatrixLogFinsetLe4
public import Proofs.Measure.MeasureIntegralMatrixEq5
public import Proofs.General.LogLe55

@[expose] public section

noncomputable section
namespace aux_sym_9833.AuxNs263
open aux_sym_4249 aux_sym_4249.aux_sym_279

variable {A : aux_sym_279} (d : AuxNs273 A)

theorem log_le_lem_120 (H m : ℕ) : 0 ≤ (m : ℝ) ^ 2 * Real.log (2 * H * m) := by
  apply mul_nonneg (by positivity)
  simpa using log_le_lem_620 2 H m

theorem sum_le_lem_130 {k : ℕ} (E : AuxNs3693 A k) (hR : 1 ≤ E.aux_sym_5734) {e : ℕ} (he : e ≤ 2 * E.aux_sym_5734 + 1)
    (s : Finset Nat.Primes) :
    ∑ P ∈ s, A.aux_sym_9836 P (AuxNs6798.aux_decl_425 E e) (AuxNs6798.aux_decl_34 E e) * Real.log P ≤
      ∑ v, d.D (E.z v) + 90 * E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734) := by
  have h := AuxNs6798.log_sum_le_of_finset_lem_21 E d hR he s
  have h0 := d.nonpos _ (aux_sym_279.aux_lem_26930 E.toAuxStruct29 E.fin e)
  have hs : ∑ v, -d.D (E.z v) = -∑ v, d.D (E.z v) := by simp
  linarith

theorem aux_lem_24241 {C : ℝ} (hC : 90 ≤ C) : d.logFinsetSumDef_20 C := by
  intro k E e he hR
  have hm := log_le_lem_120 E.H E.aux_sym_5734
  refine ⟨?_, fun P => A.aux_sym_9836 P (AuxNs6798.aux_decl_425 E e) (AuxNs6798.aux_decl_34 E e), fun P => ENNReal.toReal_nonneg,
    fun s => ?_, fun P E' h => AuxNs6798.aux_le_lem_8828 E d h e⟩
  · have h := AuxNs6798.log_sum_le_of_finset_lem_21 E d hR he ∅
    simp only [Finset.sum_empty, add_zero] at h
    nlinarith
  · have h := sum_le_lem_130 d E hR he s
    nlinarith

theorem aux_lem_19760 {C : ℝ} (hC : 90 ≤ C) : d.distLogFinsetDef_6 C := by
  intro k E
  refine ⟨AuxNs6798.aux_sym_3986 E, AuxNs6798.aux_sym_9086 E, fun s => ?_, fun P E' h =>
    ⟨fun p p' hp hp' => AuxNs6798.aux_eq_lem_14687 E h hp hp', fun p hp => AuxNs6798.dist_lem_5 E h hp⟩⟩
  have hm := log_le_lem_120 E.H E.aux_sym_5734
  rcases Nat.eq_zero_or_pos E.aux_sym_5734 with h0 | hR
  · have : ∀ P ∈ s, AuxNs6798.aux_sym_3986 E P * Real.log P ≤ 0 := by
      intro P _
      have h1 := AuxNs6798.aux_lem_3925 E d P
      rw [h0] at h1
      simp only [mul_zero, Finset.range_zero, Finset.sum_empty] at h1
      exact mul_nonpos_of_nonpos_of_nonneg h1 (Real.log_natCast_nonneg _)
    have := Finset.sum_nonpos this
    rw [h0]; simpa using this
  · have hR1 : 1 ≤ E.aux_sym_5734 := hR
    calc ∑ P ∈ s, AuxNs6798.aux_sym_3986 E P * Real.log P
        ≤ ∑ P ∈ s, ∑ j ∈ Finset.range (2 * E.aux_sym_5734),
            A.aux_sym_9836 P (AuxNs6798.aux_decl_425 E (j + 1)) (AuxNs6798.aux_decl_34 E (j + 1)) * Real.log P := by
          apply Finset.sum_le_sum
          intro P _
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (AuxNs6798.aux_lem_3925 E d P) (Real.log_natCast_nonneg _)
      _ = ∑ j ∈ Finset.range (2 * E.aux_sym_5734), ∑ P ∈ s,
            A.aux_sym_9836 P (AuxNs6798.aux_decl_425 E (j + 1)) (AuxNs6798.aux_decl_34 E (j + 1)) * Real.log P :=
          Finset.sum_comm
      _ ≤ ∑ j ∈ Finset.range (2 * E.aux_sym_5734), (∑ v, d.D (E.z v) + 90 * E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734)) := by
          apply Finset.sum_le_sum
          intro j hj
          have hj' : j + 1 ≤ 2 * E.aux_sym_5734 + 1 := by
            have := Finset.mem_range.mp hj; omega
          exact sum_le_lem_130 d E hR1 hj' s
      _ = 2 * E.aux_sym_5734 * (∑ v, d.D (E.z v) + 90 * E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 * E.aux_sym_5734 * (∑ v, d.D (E.z v) + C * E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith

end aux_sym_9833.AuxNs263
