import Proofs.NumberField.NumberFieldDistLog4

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs1253

variable (A : AuxStruct6)

theorem aux_eq_lem_1868 (y : A.A₀.M.F) (a : ℝ) : (A.B.auxDef_3681 y).step a = A.B.ext (y.step a) := rfl

theorem aux_lem_5871 {y : A.A₀.M.F} (hy : A.A₀.AuxNs1526 y) : A.AuxNs1526 (A.B.auxDef_3681 y) := by
  refine ⟨(hy.1.image A.B.ext).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨y.step a, ⟨a, rfl⟩, rfl⟩
  · rw [aux_eq_lem_1868]
    exact A.B.fld_1179 _ (hy.2 a)

theorem aux_lem_25467 {y : A.A₀.M.F} {R : ℕ} (h : aux_sym_10033.AuxNs2652 y R) : aux_sym_10033.AuxNs2652 (A.B.auxDef_3681 y) R :=
  ⟨fun a => congrArg A.B.ext (h.1 a), (congrArg A.B.ext h.2.1).trans A.B.ext_top,
    (congrArg A.B.ext h.2.2).trans (aux_sym_6440.aux_eq_lem_5399 A.B.ext A.B.aux_sym_3179)⟩

theorem aux_eq_lem_6973 {y : A.A₀.M.F} (hy : A.A₀.AuxNs1526 y) : A.D (A.B.auxDef_3681 y) = A.d₀.D y := by
  simp only [AuxStruct6.D, AuxNs273.D, AuxStruct6.aux_sym_377, aux_eq_lem_1868]
  congr 1
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun a =>
      A.dg.fld_1886 _ (hy.2 a))

end AuxNs1253

theorem aux_lem_25382 : AuxNs1253 := fun A _ _ hy h =>
  ⟨AuxNs1253.aux_lem_5871 A hy, AuxNs1253.aux_lem_25467 A h, (AuxNs1253.aux_eq_lem_6973 A hy).le⟩

end aux_sym_5167.aux_sym_10058.AuxNs263
