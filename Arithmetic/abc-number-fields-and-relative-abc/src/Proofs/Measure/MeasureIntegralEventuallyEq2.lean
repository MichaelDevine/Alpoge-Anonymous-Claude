import Proofs.NumberField.NumberFieldDistLog4

open MeasureTheory
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263
open aux_sym_4249 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs1961

theorem aux_eq_lem_8737 {A : AuxStruct6} {y : A.M.F} {R : ℕ} (hl : aux_sym_10033.AuxNs2652 y R) (l : ℤ) {a : ℝ}
    (ha : a ∈ Set.Ioc ((l : ℝ) - 1) l) : y.step a = y.step l := by
  rw [hl.1 a, Int.ceil_eq_iff.2 ha]

theorem integral_eq_lem_29 {A : AuxStruct6} {y : A.M.F} {R : ℕ} (hl : aux_sym_10033.AuxNs2652 y R) (l : ℤ) :
    ∫ a in Set.Ioc ((l : ℝ) - 1) l, -A.aux_sym_377 (y.step a) = -A.aux_sym_377 (y.step l) := by
  rw [setIntegral_congr_fun measurableSet_Ioc fun a
      ha => by rw [aux_eq_lem_8737 hl l ha], setIntegral_const]
  simp

end AuxNs1961

theorem aux_lem_25050 : AuxNs1961 := by
  intro A y R l hy hl
  have hnn : ∀ a, 0 ≤ -A.aux_sym_377 (y.step a) := fun a => neg_nonneg.2 (A.aux_le_lem_1636 (hy.2 a))
  calc -A.aux_sym_377 (y.step l) = ∫ a in Set.Ioc ((l : ℝ) - 1) l, -A.aux_sym_377 (y.step a) :=
        (AuxNs1961.integral_eq_lem_29 hl l).symm
    _ ≤ ∫ a, -A.aux_sym_377 (y.step a) := setIntegral_le_integral (A.integrable_lem_83 hy).neg
        (Filter.Eventually.of_forall hnn)
    _ = A.D y := by rw [AuxStruct6.D, integral_neg]

end aux_sym_5167.aux_sym_10058.AuxNs263
