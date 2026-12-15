module

public import Proofs.ConvexMeasure.MatrixLinearNs1650CellConvexMeasureCellPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart54
import Proofs.CoreArithmetic.ConvexMeasureNs260CoreArithmeticMemPart2
import Proofs.ConvexMeasure.ConvexMeasureNs260Closed2Part2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

namespace ConvexMeasureCellNs8
variable (m : ConvexMeasureCellNs8 M)
def convexMeasureDef_636 (k : ℕ) : CoreArithmeticNs506 M := (m.convex_measure_eq_lem_7204 two_ne_zero k).choose
def coreArithmeticDef_1254 (k : ℕ) (φ : TensorLiouvilleTellNs M) : TensorLiouvilleTellNs M := ((m.convexMeasureDef_636 k).sum_eq_zero_lem_4 fun i => (m.convexMeasureDef_636 k).π i * φ).choose
def IsCoreArithmeticLePred284 (k : ℕ) (S : M.Sub Unit) : M.Sub Unit := ⨆ i, (S ⊓ (m.convexMeasureDef_636 k).suppSumProdDef i).matrixLinearDef_58 ((m.convexMeasureDef_636 k).π i)
def ConvexMeasureNs76 (φ φ₀ : TensorLiouvilleTellNs M) : Prop :=
  (∀ a, Stab φ (m.up.step a)) ∧ Tendsto (fun k => ConvexMeasureNs826.artinGaloisDef_56 (m.coreArithmeticDef_1254 k φ - φ₀)) atTop (𝓝 0)
def ConvexMeasureNs1876 (x x₀ : M.F) : Prop :=
  ∀ a, Tendsto (fun k => ConvexMeasureNs2062.convexMeasureDef_34 (m.IsCoreArithmeticLePred284 k (x.step a)) (x₀.step a)) atTop (𝓝 0)

variable {m} {φ ψ φ₀ h_eq_hyp_6376 : TensorLiouvilleTellNs M} {x y x₀ y₀ : M.F} {S T : M.Sub Unit} {k : ℕ} {c : ℝ}

private theorem convex_measure_le_lem_1890 (m : ConvexMeasureCellNs8 M) (k : ℕ) (i : ℤ) : (m.convexMeasureDef_636 k).suppSumProdDef i = m.up.step (i / 2 ^ k) := by
  simpa [convexMeasureDef_636] using (m.convex_measure_eq_lem_7204 two_ne_zero k).choose_spec.2.2.1 i
private theorem convex_measure_le_lem_3806 (m : ConvexMeasureCellNs8 M) (k : ℕ) (i : ℤ) :
    (m.convexMeasureDef_636 k).core_arithmetic_le_lem_36 i ≤ m.deriv_norm_integral_le_lem_2.step (-(i / 2 ^ k)) := by
  rw [show (m.convexMeasureDef_636 k).core_arithmetic_le_lem_36 i = _ from (m.convex_measure_eq_lem_7204 two_ne_zero k).choose_spec.2.2.2 i]
  exact iSup₂_le fun b hb => m.deriv_norm_integral_le_lem_2.anti (by push_cast at hb ⊢; exact hb.le)
private theorem convex_measure_eq_lem_4634 (h : ∀ a, Stab φ (m.up.step a)) (k : ℕ) (i : ℤ) :
    Stab φ ((m.convexMeasureDef_636 k).suppSumProdDef i) := by
  rw [convex_measure_le_lem_1890]; exact h _
private theorem convex_measure_eq_lem_1176 (h : m.ConvexMeasureShiftNs2 S) (k : ℕ) (i : ℤ) : Stab ((m.convexMeasureDef_636 k).π i) S := by
  rw [show (m.convexMeasureDef_636 k).π i = _ from (m.convex_measure_eq_lem_7204 two_ne_zero k).choose_spec.1 i]; exact convex_measure_iff_lem_206 h _
private theorem convex_measure_eq_lem_788 (m : ConvexMeasureCellNs8 M) (k : ℕ) (φ : TensorLiouvilleTellNs M) :
    m.coreArithmeticDef_1254 k φ = ConvexMeasureNs260.coreArithmeticDef_1254 (m.convexMeasureDef_636 k) φ := rfl
private theorem convex_measure_le_lem_534 (m : ConvexMeasureCellNs8 M) (k : ℕ) (S : M.Sub Unit) :
    m.IsCoreArithmeticLePred284 k S = ConvexMeasureNs260.IsCoreArithmeticLePred284 (m.convexMeasureDef_636 k) S := rfl

theorem core_arithmetic_le_lem_6040 (h : S ≤ T) : m.IsCoreArithmeticLePred284 k S ≤ m.IsCoreArithmeticLePred284 k T :=
  ConvexMeasureNs260.core_arithmetic_le_lem_6040 _ h

theorem ConvexMeasureNs76.mvpoly_poly_eq_lem : m.ConvexMeasureNs76 1 1 :=
  ⟨fun _ => Stab.mvpoly_poly_eq_lem _, by simp [convex_measure_eq_lem_788, ConvexMeasureNs260.core_arithmetic_eq_zero_lem_142, ConvexMeasureNs826.convex_measure_iff_lem_308]⟩

private theorem ConvexMeasureNs76.mvpoly_poly_eq_lem_20 : m.ConvexMeasureNs76 0 0 :=
  ⟨fun _ => Stab.mvpoly_poly_eq_lem_20 _, by simp [convex_measure_eq_lem_788, ConvexMeasureNs260.core_arithmetic_eq_zero_lem_972, ConvexMeasureNs826.convex_measure_iff_lem_308]⟩

theorem ConvexMeasureNs76.mul (h : m.ConvexMeasureNs76 φ φ₀) (h' : m.ConvexMeasureNs76 ψ h_eq_hyp_6376) : m.ConvexMeasureNs76 (φ * ψ) (φ₀ * h_eq_hyp_6376) := by
  refine ⟨fun a => (h.1 a).mul (h'.1 a), squeeze_zero (fun _ => ConvexMeasureNs826.convex_measure_le_lem_1960 _) (fun k => ?_)
    (by simpa using h.2.add h'.2)⟩
  rw [convex_measure_eq_lem_788, ConvexMeasureNs260.core_arithmetic_eq_lem_16086 (convex_measure_eq_lem_4634 h.1 k) (convex_measure_eq_lem_4634 h'.1 k),
    show ∀ a b c d : TensorLiouvilleTellNs M, a * b - c * d = (a - c) * b + c * (b - d) from fun a b c d => by
      simp only [sub_mul, mul_sub]; abel]
  exact (ConvexMeasureNs826.convex_measure_le_lem_3422 _ _).trans (add_le_add (ConvexMeasureNs826.convex_measure_eq_zero_lem_730 _ _).1 (ConvexMeasureNs826.convex_measure_eq_zero_lem_730 _ _).2)

private theorem ConvexMeasureNs76.add (h : m.ConvexMeasureNs76 φ φ₀) (h' : m.ConvexMeasureNs76 ψ h_eq_hyp_6376) : m.ConvexMeasureNs76 (φ + ψ) (φ₀ + h_eq_hyp_6376) := by
  refine ⟨fun a => (h.1 a).add (h'.1 a), squeeze_zero (fun _ => ConvexMeasureNs826.convex_measure_le_lem_1960 _) (fun k => ?_)
    (by simpa using h.2.add h'.2)⟩
  rw [convex_measure_eq_lem_788, ConvexMeasureNs260.core_arithmetic_eq_lem_4790, add_sub_add_comm]
  exact ConvexMeasureNs826.convex_measure_le_lem_3422 _ _

private theorem ConvexMeasureNs76.smul (c : K) (h : m.ConvexMeasureNs76 φ φ₀) : m.ConvexMeasureNs76 (c • φ) (c • φ₀) := by
  refine ⟨fun a => (h.1 a).smul c, squeeze_zero (fun _ => ConvexMeasureNs826.convex_measure_le_lem_1960 _) (fun k => ?_) h.2⟩
  rw [convex_measure_eq_lem_788, ConvexMeasureNs260.core_arithmetic_eq_zero_lem_996, ← smul_sub]
  exact ConvexMeasureNs260.core_arithmetic_le_lem_1156 _ _

private theorem ConvexMeasureNs76.convex_measure_prop_of_tendsto_lem_14 {a a₀ : ℕ → TensorLiouvilleTellNs M} (h : ∀ n, m.ConvexMeasureNs76 (a n) (a₀ n))
    (hφ : ∀ b, Stab φ (m.up.step b))
    (lim : Tendsto (fun n => ConvexMeasureNs826.artinGaloisDef_56 (a n - φ)) atTop (𝓝 0))
    (h_eq_hyp_2788 : Tendsto (fun n => ConvexMeasureNs826.artinGaloisDef_56 (a₀ n - φ₀)) atTop (𝓝 0)) : m.ConvexMeasureNs76 φ φ₀ := by
  refine ⟨hφ, tendsto_order.2 ⟨fun ε hε => .of_forall fun _ => hε.trans_le (ConvexMeasureNs826.convex_measure_le_lem_1960 _),
    fun ε hε => ?_⟩⟩
  have matrix_linear_eq_lem_9940 : 0 < ε / 3 := by positivity
  obtain ⟨n, hn, hn₀⟩ :=
    ((lim.eventually (gt_mem_nhds matrix_linear_eq_lem_9940)).and (h_eq_hyp_2788.eventually (gt_mem_nhds matrix_linear_eq_lem_9940))).exists
  filter_upwards [(h n).2.eventually (gt_mem_nhds matrix_linear_eq_lem_9940)] with k hk
  have e1 := ConvexMeasureNs260.core_arithmetic_le_lem_2442 (convex_measure_eq_lem_4634 (fun b => (hφ b).core_arithmetic_prop_lem_12 ((h n).1 b)) k)
  rw [ConvexMeasureNs260.core_arithmetic_eq_lem_24406, ConvexMeasureNs260.core_arithmetic_le_lem_5700 φ, ← convex_measure_eq_lem_788, ← convex_measure_eq_lem_788] at e1
  linarith [ConvexMeasureNs260.matrix_linear_le_lem_1882 (m.coreArithmeticDef_1254 k φ) (m.coreArithmeticDef_1254 k (a n)) φ₀,
    ConvexMeasureNs260.matrix_linear_le_lem_1882 (m.coreArithmeticDef_1254 k (a n)) (a₀ n) φ₀]

theorem ConvexMeasureNs1876.convex_measure_le_lem_2492 (h : m.WittSubspacePointsNs4 x) : m.ConvexMeasureNs1876 x x := fun a =>
  (tendsto_congr fun k => by
    rw [convex_measure_le_lem_534, ConvexMeasureNs260.core_arithmetic_eq_lem_21758 (convex_measure_eq_lem_1176 (h a) k), ConvexMeasureNs2062.convex_measure_eq_zero_lem_548]).2 tendsto_const_nhds

private theorem convex_measure_le_lem_2270 (h : m.WittSubspacePointsNs4 x₀) (e : x ⊞₂ m.up = x₀ ⊞₂ m.up) (k : ℕ) (a : ℝ) :
    m.IsCoreArithmeticLePred284 k (x.step a) ≤ x₀.step (a - 1 / 2 ^ k) := by
  have hz : m.WittSubspacePointsNs4 (x₀ ⊞₂ m.up) := m.matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 h m.matrix_linear_eq_lem_3368.convex_measure_eq_lem_3640
  refine iSup_le fun i => ?_
  have h₁ : (x.step a ⊓ (m.convexMeasureDef_636 k).suppSumProdDef i).matrixLinearDef_58 ((m.convexMeasureDef_636 k).π i) ≤ (x₀ ⊞₂ m.up).step (a + i / 2 ^ k) :=
    (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 _ (by rw [convex_measure_le_lem_1890, ← e]; exact FilteredRingGrading.convex_measure_le_lem_2472 _ _ _ _)).trans
      (convex_measure_eq_lem_1176 (hz _) k i)
  have h₂ : (x.step a ⊓ (m.convexMeasureDef_636 k).suppSumProdDef i).matrixLinearDef_58 ((m.convexMeasureDef_636 k).π i) ≤ m.deriv_norm_integral_le_lem_2.step (-((i + 1 : ℤ) / 2 ^ k)) :=
    (convex_measure_le_lem_1290 _ _).trans (((m.convexMeasureDef_636 k).convex_measure_le_lem_3292 (lt_add_one i)).trans (convex_measure_le_lem_3806 m k (i + 1)))
  have h₃ := (le_inf h₁ h₂).trans (FilteredRingGrading.convex_measure_le_lem_2472 _ _ _ _)
  rwa [m.matrix_linear_eq_lem_3368.convex_measure_eq_lem_4070 h,
    show a + (i : ℝ) / 2 ^ k + -(((i + 1 : ℤ) : ℝ) / 2 ^ k) = a - 1 / 2 ^ k by
    push_cast; ring] at h₃

private theorem tendsto_log_eq_lem_14 (x : M.F) (a : ℝ) :
    Tendsto (fun k : ℕ => val (x.step (a - 1 / 2 ^ k))) atTop (𝓝 (val (x.step a))) := by
  have anti : Antitone fun k : ℕ => x.step (a - 1 / 2 ^ k) := fun i j hij =>
    x.anti (by gcongr <;> norm_num)
  have e : ⨅ k : ℕ, x.step (a - 1 / 2 ^ k) = x.step a := by
    refine le_antisymm ?_ (le_iInf fun k => x.anti (by have : (0 : ℝ) < 1 / 2 ^ k := by positivity
                                                       linarith))
    rw [x.left a]
    refine le_iInf₂ fun b hb => ?_
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (sub_pos.2 hb) (by norm_num : (1 / 2 : ℝ) < 1)
    rw [one_div_pow] at hk
    exact (iInf_le _ k).trans (x.anti (by linarith))
  simpa only [e] using CoreArithmeticExtendNs4.tendsto_eq_lem_404 anti

theorem ConvexMeasureNs1876.convex_measure_eq_lem_4642 (h : m.WittSubspacePointsNs4 x₀) (law : x.schemes_curves_eq_lem_2 = x₀.schemes_curves_eq_lem_2) (e : x ⊞₂ m.up = x₀ ⊞₂ m.up) :
    m.ConvexMeasureNs1876 x x₀ := fun a => by
  have core_arithmetic_eq_lem_15176 : val (x.step a) = val (x₀.step a) := by rw [← FilteredRingGrading.convex_measure_eq_lem_1800, ← FilteredRingGrading.convex_measure_eq_lem_1800, law]
  refine squeeze_zero (fun _ => ConvexMeasureNs2062.convex_measure_le_lem_3026 _ _) (fun k => ?_)
    (by simpa only [sub_self, mul_zero] using
      ((tendsto_log_eq_lem_14 x₀ a).sub_const (val (x₀.step a))).const_mul 2)
  have abs_exists_lem_148 : val (m.IsCoreArithmeticLePred284 k (x.step a)) = val (x.step a) := ConvexMeasureNs260.mono_mem_lem_2 _ _
  have le₂ : x₀.step a ≤ x₀.step (a - 1 / 2 ^ k) :=
    x₀.anti (by have : (0 : ℝ) < 1 / 2 ^ k := by positivity
                linarith)
  have t := ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (m.IsCoreArithmeticLePred284 k (x.step a)) (x₀.step (a - 1 / 2 ^ k)) (x₀.step a)
  rw [ConvexMeasureNs2062.convex_measure_eq_lem_1834 (convex_measure_le_lem_2270 h e k a),
    ConvexMeasureNs2062.convex_measure_le_lem_2826 (x₀.step (a - 1 / 2 ^ k)) (x₀.step a),
    ConvexMeasureNs2062.convex_measure_eq_lem_1834 le₂, abs_exists_lem_148, core_arithmetic_eq_lem_15176] at t
  linarith

section h_step_hyp_63006
variable (N : ConvexMeasureCellNs8 M) (a : ℝ)

private theorem convex_measure_eq_lem_4670 :
    N.polynomial_rings_eq_lem_74 ((Set.Ici a).indicator 1) * N.polynomial_rings_eq_lem_74 ((Set.Ici a).indicator 1) =
      N.polynomial_rings_eq_lem_74 ((Set.Ici a).indicator 1) := by
  rw [ConvexMeasureCellNs8.polynomial_rings_eq_lem_74, ← convex_measure_eq_lem_3192 (.convex_measure_prop_of_measurable_lem_4 measurableSet_Ici) (.convex_measure_prop_of_measurable_lem_4 measurableSet_Ici),
    ← Set.inter_indicator_one, Set.inter_self]

private theorem convex_measure_le_lem_988 :
    IsSubmoduleAbsExistsPred2 (1 - N.polynomial_rings_eq_lem_74 ((Set.Ici a).indicator 1)) ≤ N.deriv_norm_integral_le_lem_2.step (-a) := by
  have e : 1 - N.polynomial_rings_eq_lem_74 ((Set.Ici a).indicator 1) =
      N.polynomial_rings_eq_lem_74 ((Set.Iic (- -a)).indicator 1) * N.polynomial_rings_eq_lem_74 ((Set.Iio a).indicator 1) := by
    rw [neg_neg, ConvexMeasureCellNs8.polynomial_rings_eq_lem_74, ConvexMeasureCellNs8.polynomial_rings_eq_lem_74, ConvexMeasureCellNs8.polynomial_rings_eq_lem_74,
      ← convex_measure_eq_lem_3192 (.convex_measure_prop_of_measurable_lem_4 measurableSet_Iic) (.convex_measure_prop_of_measurable_lem_4 measurableSet_Iio),
      ← Set.inter_indicator_one, Set.inter_eq_right.2 Set.Iio_subset_Iic_self, sub_eq_iff_eq_add',
      ← convex_measure_eq_lem_820 (.convex_measure_prop_of_measurable_lem_4 measurableSet_Ici) (.convex_measure_prop_of_measurable_lem_4 measurableSet_Iio), ← Set.compl_Ici,
      Set.indicator_self_add_compl, convex_measure_eq_lem_1424]
  rw [e, ← N.convex_measure_eq_lem_1058]
  exact convex_measure_le_lem_3014 _ _

private theorem convex_measure_eq_lem_5134 (ha : N.up.schemes_curves_eq_lem_2 {a} = 0) :
    IsSubmoduleAbsExistsPred2 (1 - N.polynomial_rings_eq_lem_74 ((Set.Ici a).indicator 1)) = N.deriv_norm_integral_le_lem_2.step (-a) := by
  refine ConvexMeasureNs826.core_arithmetic_le_lem_3452 (convex_measure_le_lem_988 N a) ?_
  have h₁ : ConvexMeasureNs826.matrixLinearDef_900 (IsSubmoduleAbsExistsPred2 (N.polynomial_rings_eq_lem_74 ((Set.Ici a).indicator 1))) +
      ConvexMeasureNs826.matrixLinearDef_900 (IsSubmoduleAbsExistsPred2 (1 - N.polynomial_rings_eq_lem_74 ((Set.Ici a).indicator 1))) = M.mass_2 :=
    ConvexMeasureNs826.tendsto_eventually_lem_20 (CoreArithmeticNs170.Sub.core_arithmetic_prop_lem_2242 (convex_measure_eq_lem_4670 N a))
  have h₂ := ConvexMeasureNs826.tendsto_eventually_lem_20 (N.matrix_linear_eq_lem_3368.convex_measure_prop_lem_14 ha)
  rw [N.convex_measure_eq_lem_898] at h₁
  linarith
end h_step_hyp_63006

private theorem ConvexMeasureNs76.convex_measure_prop_lem_538 {N N₀ : ConvexMeasureCellNs8 M} (h : N.WittSubspacePointsNs4 m.up) (up : m.ConvexMeasureNs1876 N.up N₀.up)
    (deriv_norm_integral_le_lem_2 : m.ConvexMeasureNs1876 N.deriv_norm_integral_le_lem_2 N₀.deriv_norm_integral_le_lem_2)
    {a : ℝ} (ha : N₀.up.schemes_curves_eq_lem_2 {a} = 0) :
    m.ConvexMeasureNs76 (N.polynomial_rings_eq_lem_74 ((Set.Ici a).indicator 1)) (N₀.polynomial_rings_eq_lem_74 ((Set.Ici a).indicator 1)) := by
  have st : ∀ b, Stab (N.polynomial_rings_eq_lem_74 ((Set.Ici a).indicator 1)) (m.up.step b) := fun b => convex_measure_iff_lem_206 (h b) _
  refine ⟨st, squeeze_zero (fun _ => ConvexMeasureNs826.convex_measure_le_lem_1960 _) (fun k => ?_)
    (by simpa using (up a).add (deriv_norm_integral_le_lem_2 (-a)))⟩
  refine (ConvexMeasureNs260.core_arithmetic_le_lem_5460 (convex_measure_eq_lem_4670 N₀ a) _).trans (add_le_add ?_ ?_)
  · rw [N₀.convex_measure_eq_lem_898]
    refine (ConvexMeasureNs2062.convex_measure_le_lem_2076 ?_ _).trans (ConvexMeasureNs260.tendsto_le_lem_20 _ _)
    rw [← N.convex_measure_eq_lem_898 a]
    exact ConvexMeasureNs260.core_arithmetic_le_lem_5010 (convex_measure_eq_lem_4634 st k)
  · rw [convex_measure_eq_lem_5134 N₀ a ha]
    refine (ConvexMeasureNs2062.convex_measure_le_lem_2076 ?_ _).trans (ConvexMeasureNs260.tendsto_le_lem_20 _ _)
    rw [convex_measure_eq_lem_788, ← ConvexMeasureNs260.core_arithmetic_eq_zero_lem_142 (m.convexMeasureDef_636 k), ← ConvexMeasureNs260.core_arithmetic_eq_lem_24406]
    exact (ConvexMeasureNs260.core_arithmetic_le_lem_5010 (convex_measure_eq_lem_4634 (fun b => (Stab.mvpoly_poly_eq_lem _).core_arithmetic_prop_lem_12 (st b)) k)).trans
      (ConvexMeasureNs260.core_arithmetic_le_lem_6040 _ (convex_measure_le_lem_988 N a))

theorem ConvexMeasureNs76.polynomial_rings_eq_lem_74 {N N₀ : ConvexMeasureCellNs8 M} (h : N.WittSubspacePointsNs4 m.up) (up : m.ConvexMeasureNs1876 N.up N₀.up)
    (deriv_norm_integral_le_lem_2 : m.ConvexMeasureNs1876 N.deriv_norm_integral_le_lem_2 N₀.deriv_norm_integral_le_lem_2) (f : ℝ → K) :
    m.ConvexMeasureNs76 (N.polynomial_rings_eq_lem_74 f) (N₀.polynomial_rings_eq_lem_74 f) := by
  by_cases hf : ConvexMeasureCellNs f
  swap
  · have z : ∀ C : ConvexMeasureNs992 ℝ (M.Sub Unit), convexMeasureDef_516 C f = 0 := fun C =>
      (abs_ne_zero_lem_302 C).choose_spec.2.2.2.2 f hf
    rw [ConvexMeasureCellNs8.polynomial_rings_eq_lem_74, ConvexMeasureCellNs8.polynomial_rings_eq_lem_74, z, z]
    exact ConvexMeasureNs76.mvpoly_poly_eq_lem_20
  have cl : ConvexMeasureNs260.Closed2 fun f => m.ConvexMeasureNs76 (N.polynomial_rings_eq_lem_74 f) (N₀.polynomial_rings_eq_lem_74 f) :=
    { one := by rw [ConvexMeasureCellNs8.polynomial_rings_eq_lem_74, ConvexMeasureCellNs8.polynomial_rings_eq_lem_74, convex_measure_eq_lem_1424, convex_measure_eq_lem_1424]; exact ConvexMeasureNs76.mvpoly_poly_eq_lem
      add := fun f g hf hg p q => by simpa only [ConvexMeasureCellNs8.polynomial_rings_eq_lem_74, convex_measure_eq_lem_820 hf hg] using p.add q
      mul := fun f g hf hg p q => by simpa only [ConvexMeasureCellNs8.polynomial_rings_eq_lem_74, convex_measure_eq_lem_3192 hf hg] using p.mul q
      smul := fun c f hf p => by simpa only [ConvexMeasureCellNs8.polynomial_rings_eq_lem_74, abs_ne_zero_lem_56 c hf] using p.smul c
      lim := fun f g hf hg p lim => ConvexMeasureNs76.convex_measure_prop_of_tendsto_lem_14 p (fun b => convex_measure_iff_lem_206 (h b) f)
        (ConvexMeasureNs260.tendsto_eq_lem_106 _ hf hg lim) (ConvexMeasureNs260.tendsto_eq_lem_106 _ hf hg lim) }
  refine cl.convex_measure_prop_lem_176
    ((Measure.countable_meas_level_set_pos (μ := N₀.up.schemes_curves_eq_lem_2) measurable_id).dense_compl ℝ)
    (fun a ha => ConvexMeasureNs76.convex_measure_prop_lem_538 h up deriv_norm_integral_le_lem_2 ?_) hf
  simpa [Set.setOf_eq_eq_singleton] using ha

private theorem ConvexMeasureNs76.tendsto_eq_lem_610 (h : m.ConvexMeasureNs76 φ φ₀) {S₀ : M.Sub Unit}
    (hS : Tendsto (fun k => ConvexMeasureNs2062.convexMeasureDef_34 (m.IsCoreArithmeticLePred284 k S) S₀) atTop (𝓝 0)) :
    Tendsto (fun k => ConvexMeasureNs2062.convexMeasureDef_34 (L := M.Sub Unit) ((m.IsCoreArithmeticLePred284 k S).matrixLinearDef_58 (m.coreArithmeticDef_1254 k φ))
      (S₀.matrixLinearDef_58 φ₀)) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => ConvexMeasureNs2062.convex_measure_le_lem_3026 _ _) (fun k => (ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 _
    ((m.IsCoreArithmeticLePred284 k S).matrixLinearDef_58 φ₀) _).trans (add_le_add (ConvexMeasureNs826.card_le_lem_1120 _ _ _)
    (ConvexMeasureNs260.card_le_lem_1120 _ _ _))) ?_
  simpa using (h.2.const_mul 2).add hS

theorem ConvexMeasureNs1876.tensor_liouville_prop_lem_2 {u u₀ : (TensorLiouvilleTellNs M)ˣ} (h : m.ConvexMeasureNs76 u.1 u₀.1) (h' : m.ConvexMeasureNs76 u⁻¹.1 u₀⁻¹.1)
    (hx : m.ConvexMeasureNs1876 x x₀) :
    m.ConvexMeasureNs1876 (convexMeasureDef_274 u • x) (convexMeasureDef_274 u₀ • x₀) := fun a => by
  simp only [convex_measure_eq_lem_5926]
  refine (h.tendsto_eq_lem_610 (hx a)).congr fun k => ?_
  rw [convex_measure_le_lem_534, convex_measure_eq_lem_788, ConvexMeasureNs260.core_arithmetic_eq_lem_13524 (convex_measure_eq_lem_4634 h.1 k) (convex_measure_eq_lem_4634 h'.1 k)]
  try rfl

theorem convex_measure_prop_lem_970 (h : m.ConvexMeasureNs76 φ φ₀) (hx : m.ConvexMeasureNs1876 x x₀) (hy : m.ConvexMeasureNs1876 y y₀)
    (s : HasHasseSchmidtDerivationKernel φ x y c) :
    HasHasseSchmidtDerivationKernel φ₀ x₀ y₀ c := fun a =>
  ConvexMeasureNs2062.convex_measure_le_of_tendsto_lem_22 (h.tendsto_eq_lem_610 (hx a)) (hy (a - c)) (.of_forall fun k =>
    (ConvexMeasureNs260.core_arithmetic_le_lem_456 (convex_measure_eq_lem_4634 h.1 k) _).trans (core_arithmetic_le_lem_6040 (s a)))

theorem convex_measure_eq_lem_3654 (hx : m.ConvexMeasureNs1876 x x₀) (hy : m.ConvexMeasureNs1876 y y₀) (s : MatrixLinearExpansionNs x y c) : MatrixLinearExpansionNs x₀ y₀ c :=
  ⟨fun a => ConvexMeasureNs2062.convex_measure_le_of_tendsto_lem_22 (hx a) (hy (a - c)) (.of_forall fun _ => core_arithmetic_le_lem_6040 (s.1 a)),
    fun a => ConvexMeasureNs2062.convex_measure_le_of_tendsto_lem_22 (hy a) (hx (a - c)) (.of_forall fun _ => core_arithmetic_le_lem_6040 (s.2 a))⟩
end ConvexMeasureCellNs8

end PlacedTensorLiouville.MatrixLinearNs1650
