import Proofs.CoreArithmetic.CoreArithmeticNs2226CoreArithmeticNs2960

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226
open PlacedTensorLiouville PlacedTensorLiouville.Heights NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace CoreArithmeticNs2960

theorem core_arithmetic_dvd_of_abs_lem {P H : ℕ} {a b : ℤ} (hab : a ≠ b) (ha : |a| ≤ H) (hb : |b| ≤ H) (hP : 2 * H < P) :
    ¬ (P : ℤ) ∣ a - b := by
  intro h
  have hpos : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hab)
  have hle : (P : ℤ) ≤ |a - b| := Int.le_of_dvd hpos ((dvd_abs _ _).2 h)
  have hPz : 2 * (H : ℤ) < P := by exact_mod_cast hP
  linarith [abs_sub a b]

theorem inj_zmod_eq_of_abs_lem_2 {P H k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective N) (hle : ∀ v, |N v| ≤ H)
    (hP : 2 * H < P) : Function.Injective (fun v => (N v : ZMod P)) := by
  intro v w h
  by_contra hvw
  refine core_arithmetic_dvd_of_abs_lem (fun e => hvw (hN e)) (hle v) (hle w) hP ?_
  rw [← CharP.intCast_eq_zero_iff (ZMod P) P]
  push_cast
  exact sub_eq_zero.2 h

end CoreArithmeticNs2960

open CoreArithmeticNs2960 in
theorem core_arithmetic_dvd_lem_170 : CoreArithmeticNs2960 := by
  intro A k R H N z C π hP
  have coeff_ne_zero_of_val_lem : Pairwise fun v w => ¬ ((π.1 : ℕ) : ℤ) ∣ N v - N w := fun v w hvw =>
    core_arithmetic_dvd_of_abs_lem (fun e => hvw (C.inj e)) (C.le v) (C.le w) hP
  refine ⟨⟨⟨fun v => matrixMatrixDef_262 _ (C.E.submoduleZmodDef_2 v), fun v => ?_, fun v w hvw e => coeff_ne_zero_of_val_lem hvw ?_,
    fun v => A.primeDef_126 π (C.E.z v), C.E.R, fun v => A.convex_measure_eq_lem_2164 π (C.E.int v)⟩, fun _ => rfl, fun _ => rfl, rfl⟩,
    inj_zmod_eq_of_abs_lem_2 C.inj C.le hP⟩
  · rw [← Int.cast_det, C.E.one, Int.cast_one]
    exact one_ne_zero
  · rw [← CharP.intCast_eq_zero_iff (PrimeZmodPrimeStruct π.1) (π.1 : ℕ)]
    simp only [matrixMatrixDef_262, Matrix.map_apply, C.submoduleZmodDef_2, CoreArithmeticNs1622.coreArithmeticDef_22] at e
    simp at e
    push_cast
    exact sub_eq_zero.2 e.symm

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226
