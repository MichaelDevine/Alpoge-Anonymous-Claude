module
public import Proofs.NumberField.NumberFieldPlaceDerivation6

@[expose] public section

noncomputable section
namespace AuxNs3019.Integral
open NumberField Height Module Polynomial aux_sym_5167.V aux_sym_4157 AuxNs3019.AuxNs6255
private lemma aux_eq_lem_9136 (x : ℚ) : ht x = logHeight₁ x := by
  simp [ht, Module.finrank_self]
theorem aux_le_lem_4174 {a : ℤ} {H : ℝ} (hH : 1 ≤ H) (ha : |(a : ℝ)| ≤ H) : ht (a : ℚ) ≤ Real.log H := by
  rw [aux_eq_lem_9136, Rat.logHeight₁_eq_log_max, Rat.num_intCast, Rat.den_intCast]
  refine Real.log_le_log (by positivity) ?_
  push_cast
  rw [Nat.cast_natAbs, Int.cast_abs]
  exact max_le ha hH

theorem log_le_lem_770 {a b : ℤ} (hb : b ≠ 0) : ht ((a : ℚ) / b) ≤ Real.log (max |a| |b| : ℝ) := by
  rw [aux_eq_lem_9136, Rat.logHeight₁_eq_log_max, ← Rat.divInt_eq_div]
  have hnum : ((Rat.divInt a b).num.natAbs : ℝ) ≤ |(a : ℝ)| := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · have h := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd a hb))
      rw [← Int.cast_abs, ← Nat.cast_natAbs]
      exact_mod_cast h
  have hden : ((Rat.divInt a b).den : ℝ) ≤ |(b : ℝ)| := by
    have h := Nat.le_of_dvd (Int.natAbs_pos.mpr hb) (Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd a b))
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    simpa using (Nat.cast_le (α := ℝ)).mpr h
  refine Real.log_le_log (by positivity) ?_
  push_cast
  exact max_le_max hnum hden
end AuxNs3019.Integral
