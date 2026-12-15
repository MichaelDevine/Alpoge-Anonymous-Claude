module
public import Proofs.LinearRecurrence.ExplicitInequalitiesLinearRecurrenceNs52

@[expose] public section

namespace Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities

theorem core_arithmetic_le_lem_1140 (hR : CoreArithmeticNs2364) (hO : CombinatoricsGraphNs808) : IsSeparableCoeffNatDegLePred12 := by
  intro f H k hsep IsPolyCoeffNatDegLePred6 hH hk d hd
  have core_arithmetic_eq_lem_3242 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd.ne_zero
  have hρ : (abelianHeightsDef_528 f (d ^ k) : ℝ) ≤
      (coreArithmeticDef_1260 f.natDegree H k : ℝ) * (f.natDegree : ℝ) ^ d.primeFactors.card := by
    exact_mod_cast hR f H k hsep IsPolyCoeffNatDegLePred6 hH hk d hd
  have hω : (f.natDegree : ℝ) ^ d.primeFactors.card ≤
      (coreArithmeticDef_2496 f.natDegree 100 : ℝ) * (d : ℝ) ^ (1 / (100 : ℝ)) := by
    have h := hO f.natDegree 100 d (by norm_num) core_arithmetic_eq_lem_3242
    simpa only [Nat.cast_ofNat] using h
  calc (abelianHeightsDef_528 f (d ^ k) : ℝ)
      ≤ (coreArithmeticDef_1260 f.natDegree H k : ℝ) * (f.natDegree : ℝ) ^ d.primeFactors.card := hρ
    _ ≤ (coreArithmeticDef_1260 f.natDegree H k : ℝ) * ((coreArithmeticDef_2496 f.natDegree 100 : ℝ) * (d : ℝ) ^ (1 / (100 : ℝ))) :=
        mul_le_mul_of_nonneg_left hω (Nat.cast_nonneg _)
    _ = ((coreArithmeticDef_1260 f.natDegree H k * coreArithmeticDef_2496 f.natDegree 100 : ℕ) : ℝ) * (d : ℝ) ^ (1 / (100 : ℝ)) := by
        push_cast; ring

end Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
