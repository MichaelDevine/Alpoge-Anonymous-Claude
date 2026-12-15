module
public import Proofs.CoreArithmetic.CoreArithmeticNs2462CoreArithmeticLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs228

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.CoreArithmeticPointNs
open AnalyticZeroFree.CoreArithmeticNs2462

variable {e : ℝ} {n : ℕ}

section h_step_hyp_62060

variable {A P : ℝ → ℝ} {W : ℝ → ℕ → ℝ}

theorem measurable_eq_lem_102 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => CoreArithmeticNs2462.T e (A μ) (P μ) (W μ) i := by
  induction i with
  | zero =>
    simp only [CoreArithmeticNs2462.T, CoreArithmeticNs2462.absDef_496]
    exact (measurable_const.min ((measurable_const.sub hA).add hP)).min
      (((hW 0).add_const _).sub_const _)
  | succ i ih =>
    simp only [CoreArithmeticNs2462.T]
    exact measurable_const.max ((ih.min (((hW _).add_const _).sub_const _)).min
      (((ih.add (hW i)).add (hW _)).sub_const _))

theorem measurable_eq_lem_86 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => CoreArithmeticNs2462.ackermannBound e (A μ) (P μ) (W μ) i := by
  have hT : Measurable fun μ => CoreArithmeticNs2462.T e (A μ) (P μ) (W μ) i := measurable_eq_lem_102 hA hP hW i
  unfold CoreArithmeticNs2462.ackermannBound
  exact Measurable.ite (measurableSet_lt (hA.sub hP) hT) hT (hT.min hP)

theorem measurable_eq_lem_142 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => CoreArithmeticNs2462.q e (A μ) (P μ) (W μ) n i := by
  unfold CoreArithmeticNs2462.q
  exact (measurable_eq_lem_86 hA hP hW i).add
    (Finset.measurable_sum _ fun l _ => (measurable_eq_lem_102 hA hP hW l).add (measurable_eq_lem_86 hA hP hW l))

theorem measurable_eq_lem_238 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => CoreArithmeticNs2462.p e (A μ) (P μ) (W μ) n i := by
  unfold CoreArithmeticNs2462.p CoreArithmeticNs2462.tau_2
  exact (measurable_eq_lem_142 hA hP hW i).add ((measurable_eq_lem_102 hA hP hW i).sub (measurable_eq_lem_86 hA hP hW i))

theorem measurable_eq_lem_134 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => CoreArithmeticNs2462.a' e (A μ) (P μ) (W μ) n i := by
  unfold CoreArithmeticNs2462.a'
  exact ((hW i).add_const 1).add (measurable_eq_lem_142 hA hP hW i)

theorem measurable_eq_lem_34 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => CoreArithmeticNs2462.c' e (A μ) (P μ) (W μ) n i := by
  unfold CoreArithmeticNs2462.c'
  exact (hW i).add (measurable_eq_lem_238 hA hP hW i)

theorem measurable_eq_lem_212 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => CoreArithmeticNs2462.absDef_274 e (A μ) (P μ) (W μ) n i := by
  cases i with
  | zero =>
    simp only [CoreArithmeticNs2462.absDef_274]
    exact measurable_eq_lem_134 hA hP hW 0
  | succ i =>
    simp only [CoreArithmeticNs2462.absDef_274, CoreArithmeticNs2462.integrable_integral_eq_of_tendsto_lem]
    exact (measurable_eq_lem_134 hA hP hW _).min (((measurable_eq_lem_134 hA hP hW _).add (measurable_eq_lem_34 hA hP hW i)).div_const 2)

theorem measurable_eq_lem_216 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => CoreArithmeticNs2462.IsConvexMeasureEqPred134 e (A μ) (P μ) (W μ) n i := by
  unfold CoreArithmeticNs2462.IsConvexMeasureEqPred134 CoreArithmeticNs2462.integrable_integral_eq_of_tendsto_lem
  exact (measurable_eq_lem_34 hA hP hW i).max (((measurable_eq_lem_134 hA hP hW _).add (measurable_eq_lem_34 hA hP hW i)).div_const 2)

theorem measurable_eq_lem_52 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => CoreArithmeticNs2462.mvpoly_poly_eq_lem_126 e (A μ) (P μ) (W μ) i := by
  unfold CoreArithmeticNs2462.mvpoly_poly_eq_lem_126 CoreArithmeticNs3406.convexMeasureDef_308 CoreArithmeticNs3406.IsCoreArithmeticIffPred82 CoreArithmeticNs2462.artinGaloisDef_1432
  exact (((((Measurable.ite (MeasurableSet.const (i = 0))
    ((hW 0).add ((((hA.const_mul 2).sub_const 1).sub (hP.const_mul 2)).max measurable_const))
    (hW (i - 1))).add (hW i)).div_const 2).sub_const e).max measurable_const)

theorem measurable_eq_lem_158 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => CoreArithmeticNs2462.coreArithmeticDef_942 e (A μ) (P μ) (W μ) n i := by
  have hb : Measurable fun μ => CoreArithmeticNs2462.mvpoly_poly_eq_lem_126 e (A μ) (P μ) (W μ) i := measurable_eq_lem_52 hA hP hW i
  unfold CoreArithmeticNs2462.coreArithmeticDef_942
  exact ((measurable_eq_lem_238 hA hP hW i).add hb).add (measurable_eq_lem_86 hA hP hW i)

theorem measurable_eq_lem_14 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => CoreArithmeticNs2462.coreArithmeticDef_2510 e (A μ) (P μ) (W μ) n i := by
  have hb : Measurable fun μ => CoreArithmeticNs2462.coreArithmeticDef_1234 e (W μ) i := by
    unfold CoreArithmeticNs2462.coreArithmeticDef_1234 CoreArithmeticNs3406.convexMeasureDef_146
    exact ((((hW i).add (hW (i + 1))).div_const 2).sub_const e).max measurable_const
  unfold CoreArithmeticNs2462.coreArithmeticDef_2510
  exact ((measurable_eq_lem_142 hA hP hW i).add hb).sub (measurable_eq_lem_86 hA hP hW i)

end h_step_hyp_62060

end AnalyticZeroFree.CoreArithmeticPointNs
