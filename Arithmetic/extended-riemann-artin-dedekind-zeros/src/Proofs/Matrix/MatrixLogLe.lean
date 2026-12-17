module

public import Proofs.Measure.MeasureMatrixEventually3
public import Proofs.Matrix.MatrixDetFinsetEq7
public import Proofs.Matrix.MatrixLogEnnrealLe
public import Proofs.Prime.PrimeLogFinsetLe16
public import Proofs.Matrix.MatrixSubmoduleLogLe2
public import Proofs.Polynomial.PolyMatrixDet40
public import Proofs.Measure.MeasureFilterDistEqZero4
public import Proofs.Finset.LogFinsetSumLe13

@[expose] public section

noncomputable section
namespace aux_sym_9833.AuxNs263
open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_10020

theorem aux_le_lem_3164 {a b c e H N : ℤ} (ha : |a| ≤ H) (hb : |b| ≤ N) (hc : |c| ≤ H) (he : |e| ≤ N) :
    |a * b + c * e| ≤ 2 * H * N := by
  have h0 : 0 ≤ H := le_trans (abs_nonneg _) ha
  calc |a * b + c * e| ≤ |a * b| + |c * e| := abs_add_le _ _
    _ = |a| * |b| + |c| * |e| := by rw [abs_mul, abs_mul]
    _ ≤ H * N + H * N := add_le_add (mul_le_mul ha hb (abs_nonneg _) h0) (mul_le_mul hc he (abs_nonneg _) h0)
    _ = 2 * H * N := by ring

variable {A : aux_sym_279} {k : ℕ} (E : AuxNs3693 A k) {p : ℤ × ℤ}

theorem aux_le_lem_10562 (p : ℤ × ℤ) :
    |p.1| ≤ ((max p.1.natAbs p.2.natAbs : ℕ) : ℤ) ∧ |p.2| ≤ ((max p.1.natAbs p.2.natAbs : ℕ) : ℤ) := by
  constructor
  · rw [Int.abs_eq_natAbs]; exact_mod_cast le_max_left _ _
  · rw [Int.abs_eq_natAbs]; exact_mod_cast le_max_right _ _

theorem log_le_lem_482 (hc : IsCoprime p.1 p.2) (hp : E.aux_sym_10349 (aux_sym_154 p)) (v : Fin k) :
    Real.log |(E.u v p : ℝ)| ≤ ht p + Real.log (2 * E.H) := by
  have hN1 : 1 ≤ max p.1.natAbs p.2.natAbs := AuxNs4796.aux_le_lem_10627 hc
  have hu := aux_le_lem_3164 (AuxNs6798.aux_le_lem_6953 E v 0 0) (aux_le_lem_10562 p).1
    (AuxNs6798.aux_le_lem_6953 E v 0 1) (aux_le_lem_10562 p).2
  have hu' : |(E.u v p : ℝ)| ≤ 2 * (E.H : ℝ) * ((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) := by
    have : |E.u v p| ≤ 2 * (E.H : ℤ) * ((max p.1.natAbs p.2.natAbs : ℕ) : ℤ) := hu
    have h2 : ((|E.u v p| : ℤ) : ℝ) ≤ ((2 * (E.H : ℤ) * ((max p.1.natAbs p.2.natAbs : ℕ) : ℤ) : ℤ) : ℝ) :=
      Int.cast_le.mpr this
    simp only [Int.cast_abs, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at h2
    exact h2
  have hpos : 0 < |(E.u v p : ℝ)| := abs_pos.mpr (by exact_mod_cast AuxNs4796.aux_ne_zero_lem_900 E hp v)
  have hN : (1 : ℝ) ≤ ((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) := by exact_mod_cast hN1
  have hH : (0 : ℝ) < E.H := by
    rcases (Nat.cast_nonneg (α := ℝ) E.H).lt_or_eq with h | h
    · exact h
    · rw [← h] at hu'; linarith
  calc Real.log |(E.u v p : ℝ)| ≤ Real.log (2 * E.H * ((max p.1.natAbs p.2.natAbs : ℕ) : ℝ)) :=
        Real.log_le_log hpos hu'
    _ = Real.log (2 * E.H) + ht p := Real.log_mul (by positivity) (by positivity)
    _ = ht p + Real.log (2 * E.H) := by ring

theorem aux_ne_zero_lem_878 (hc : IsCoprime p.1 p.2) : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧
    Real.log |(D : ℝ)| ≤ 2 * Real.log (2 * E.H) ∧ ∀ m, m ∣ E.u v p → m ∣ E.u w p → m ∣ D := by
  intro v w hvw
  refine ⟨E.aux_sym_9587 v 0 0 * E.aux_sym_9587 w 0 1 - E.aux_sym_9587 v 0 1 * E.aux_sym_9587 w 0 0, ?_, ?_, fun m h h' => AuxNs4796.aux_lem_20063 hc h h'⟩
  · intro h0
    apply E.aux_sym_6434 hvw
    rw [E.cast v, E.cast w]
    simp only [Matrix.map_apply]
    have : ((E.aux_sym_9587 v 0 0 * E.aux_sym_9587 w 0 1 : ℤ) : ℚ) = ((E.aux_sym_9587 v 0 1 * E.aux_sym_9587 w 0 0 : ℤ) : ℚ) := by
      rw [sub_eq_zero] at h0; rw [h0]
    push_cast at this
    exact this
  · have ha := AuxNs6798.aux_le_lem_6953 E v 0 0
    have hb := AuxNs6798.aux_le_lem_6953 E w 0 1
    have hc' := AuxNs6798.aux_le_lem_6953 E v 0 1
    have hd := AuxNs6798.aux_le_lem_6953 E w 0 0
    have hD : |E.aux_sym_9587 v 0 0 * E.aux_sym_9587 w 0 1 - E.aux_sym_9587 v 0 1 * E.aux_sym_9587 w 0 0| ≤ 2 * (E.H : ℤ) * E.H := by
      have := aux_le_lem_3164 ha hb (c := -E.aux_sym_9587 v 0 1) (e := E.aux_sym_9587 w 0 0) (by rwa [abs_neg]) hd
      simpa [sub_eq_add_neg] using this
    have hD' : |((E.aux_sym_9587 v 0 0 * E.aux_sym_9587 w 0 1 - E.aux_sym_9587 v 0 1 * E.aux_sym_9587 w 0 0 : ℤ) : ℝ)| ≤ 2 * (E.H : ℝ) * E.H := by
      have h2 := (Int.cast_le (R := ℝ)).mpr hD
      rw [Int.cast_abs] at h2
      have e : (((2 * (E.H : ℤ) * E.H : ℤ)) : ℝ) = 2 * (E.H : ℝ) * E.H := by push_cast; ring
      rw [e] at h2
      exact h2
    rcases (abs_nonneg ((E.aux_sym_9587 v 0 0 * E.aux_sym_9587 w 0 1 - E.aux_sym_9587 v 0 1 * E.aux_sym_9587 w 0 0 : ℤ) : ℝ)).lt_or_eq with h | h
    · calc Real.log |((E.aux_sym_9587 v 0 0 * E.aux_sym_9587 w 0 1 - E.aux_sym_9587 v 0 1 * E.aux_sym_9587 w 0 0 : ℤ) : ℝ)|
          ≤ Real.log ((2 * (E.H : ℝ)) ^ 2) := Real.log_le_log h (by nlinarith [Nat.cast_nonneg (α := ℝ) E.H])
        _ = 2 * Real.log (2 * E.H) := by rw [Real.log_pow]; norm_num
    · rw [← h, Real.log_zero]
      exact mul_nonneg (by norm_num) (log_le_lem_535 E.H)

end aux_sym_9833.AuxNs263
