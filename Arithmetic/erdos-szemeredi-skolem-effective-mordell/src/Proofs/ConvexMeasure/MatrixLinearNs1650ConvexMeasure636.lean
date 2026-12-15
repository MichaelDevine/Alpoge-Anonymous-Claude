module

public import Proofs.ConvexMeasure.MatrixLinearNs1650CellConvexMeasureCell
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart23
import Proofs.CoreArithmetic.ConvexMeasureNs260CoreArithmeticMem
import Proofs.ConvexMeasure.ConvexMeasureNs260Closed2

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

private theorem convex_measure_eq_lem_2812 (m : ConvexMeasureCellNs8 M) (k : ℕ) (i : ℤ) : (m.convexMeasureDef_636 k).π i = m.card_abs_prod_le_lem 2 k i :=
  (m.convex_measure_eq_lem_7204 two_ne_zero k).choose_spec.1 i
private theorem convex_measure_le_lem_1890 (m : ConvexMeasureCellNs8 M) (k : ℕ) (i : ℤ) : (m.convexMeasureDef_636 k).suppSumProdDef i = m.up.step (i / 2 ^ k) := by
  simpa [convexMeasureDef_636] using (m.convex_measure_eq_lem_7204 two_ne_zero k).choose_spec.2.2.1 i
private theorem convex_measure_le_lem_3806 (m : ConvexMeasureCellNs8 M) (k : ℕ) (i : ℤ) : (m.convexMeasureDef_636 k).core_arithmetic_le_lem_36 i ≤ m.deriv_norm_integral_le_lem_2.step (-(i / 2 ^ k)) := by
  have lt : (m.convexMeasureDef_636 k).core_arithmetic_le_lem_36 i = _ := (m.convex_measure_eq_lem_7204 two_ne_zero k).choose_spec.2.2.2 i
  exact lt.trans_le (iSup₂_le fun b hb => m.deriv_norm_integral_le_lem_2.anti (by simpa using hb.le))
private theorem convex_measure_eq_lem_4634 (h : ∀ a, Stab φ (m.up.step a)) (k : ℕ) (i : ℤ) : Stab φ ((m.convexMeasureDef_636 k).suppSumProdDef i) :=
  convex_measure_le_lem_1890 m k i ▸ h _
private theorem convex_measure_eq_lem_1176 (h : m.ConvexMeasureShiftNs2 S) (k : ℕ) (i : ℤ) : Stab ((m.convexMeasureDef_636 k).π i) S := convex_measure_eq_lem_2812 m k i ▸ convex_measure_iff_lem_206 h _
private theorem convex_measure_eq_lem_788 (m : ConvexMeasureCellNs8 M) (k : ℕ) (φ : TensorLiouvilleTellNs M) : m.coreArithmeticDef_1254 k φ = ConvexMeasureNs260.coreArithmeticDef_1254 (m.convexMeasureDef_636 k) φ := rfl
private theorem convex_measure_le_lem_534 (m : ConvexMeasureCellNs8 M) (k : ℕ) (S : M.Sub Unit) : m.IsCoreArithmeticLePred284 k S = ConvexMeasureNs260.IsCoreArithmeticLePred284 (m.convexMeasureDef_636 k) S := rfl

theorem core_arithmetic_le_lem_6040 (h : S ≤ T) : m.IsCoreArithmeticLePred284 k S ≤ m.IsCoreArithmeticLePred284 k T := ConvexMeasureNs260.core_arithmetic_le_lem_6040 (m.convexMeasureDef_636 k) h
theorem mono_mem_lem_2 (S : M.Sub Unit) : ConvexMeasureNs826.matrixLinearDef_900 (m.IsCoreArithmeticLePred284 k S) = ConvexMeasureNs826.matrixLinearDef_900 S := ConvexMeasureNs260.mono_mem_lem_2 (m.convexMeasureDef_636 k) S
theorem core_arithmetic_eq_lem_21758 (h : m.ConvexMeasureShiftNs2 S) : m.IsCoreArithmeticLePred284 k S = S := ConvexMeasureNs260.core_arithmetic_eq_lem_21758 (convex_measure_eq_lem_1176 h k)
theorem core_arithmetic_eq_lem_16086 (h : ∀ a, Stab φ (m.up.step a)) (h' : ∀ a, Stab ψ (m.up.step a)) :
    m.coreArithmeticDef_1254 k (φ * ψ) = m.coreArithmeticDef_1254 k φ * m.coreArithmeticDef_1254 k ψ := ConvexMeasureNs260.core_arithmetic_eq_lem_16086 (convex_measure_eq_lem_4634 h k) (convex_measure_eq_lem_4634 h' k)
theorem core_arithmetic_le_lem_456 (h : ∀ a, Stab φ (m.up.step a)) (S : M.Sub Unit) :
    (m.IsCoreArithmeticLePred284 k S).matrixLinearDef_58 (m.coreArithmeticDef_1254 k φ) ≤ m.IsCoreArithmeticLePred284 k (S.matrixLinearDef_58 φ) := ConvexMeasureNs260.core_arithmetic_le_lem_456 (convex_measure_eq_lem_4634 h k) S

theorem ConvexMeasureNs76.mvpoly_poly_eq_lem : m.ConvexMeasureNs76 1 1 :=
  ⟨fun _ => Stab.mvpoly_poly_eq_lem _, by simp [convex_measure_eq_lem_788, ConvexMeasureNs260.core_arithmetic_eq_zero_lem_142, ConvexMeasureNs826.convex_measure_iff_lem_308.2 rfl]⟩

private theorem ConvexMeasureNs76.mvpoly_poly_eq_lem_20 : m.ConvexMeasureNs76 0 0 :=
  ⟨fun _ => Stab.mvpoly_poly_eq_lem_20 _, by simp [convex_measure_eq_lem_788, ConvexMeasureNs260.core_arithmetic_eq_zero_lem_972, ConvexMeasureNs826.convex_measure_iff_lem_308.2 rfl]⟩

theorem ConvexMeasureNs76.mul (h : m.ConvexMeasureNs76 φ φ₀) (h' : m.ConvexMeasureNs76 ψ h_eq_hyp_6376) : m.ConvexMeasureNs76 (φ * ψ) (φ₀ * h_eq_hyp_6376) := by
  refine ⟨fun a => (h.1 a).mul (h'.1 a), squeeze_zero (fun _ => ConvexMeasureNs826.convex_measure_le_lem_1960 _) (fun k => ?_)
    (by simpa using h.2.add h'.2)⟩
  have split : m.coreArithmeticDef_1254 k φ * m.coreArithmeticDef_1254 k ψ - φ₀ * h_eq_hyp_6376 = (m.coreArithmeticDef_1254 k φ - φ₀) * m.coreArithmeticDef_1254 k ψ + φ₀ * (m.coreArithmeticDef_1254 k ψ - h_eq_hyp_6376) := by
    noncomm_ring
  rw [core_arithmetic_eq_lem_16086 h.1 h'.1, split]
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

private theorem ConvexMeasureNs76.convex_measure_prop_of_tendsto_lem_14 {a a₀ : ℕ → TensorLiouvilleTellNs M} (h : ∀ n, m.ConvexMeasureNs76 (a n) (a₀ n)) (hφ : ∀ b, Stab φ (m.up.step b))
    (lim : Tendsto (fun n => ConvexMeasureNs826.artinGaloisDef_56 (a n - φ)) atTop (𝓝 0))
    (h_eq_hyp_2788 : Tendsto (fun n => ConvexMeasureNs826.artinGaloisDef_56 (a₀ n - φ₀)) atTop (𝓝 0)) : m.ConvexMeasureNs76 φ φ₀ := by
  refine ⟨hφ, tendsto_order.2 ⟨fun b hb => .of_forall fun _ => hb.trans_le (ConvexMeasureNs826.convex_measure_le_lem_1960 _), fun ε hε => ?_⟩⟩
  have matrix_det_eq_lem_112 : 0 < ε / 3 := by positivity
  obtain ⟨n, h₁, h₂⟩ := ((lim.eventually_lt_const matrix_det_eq_lem_112).and (h_eq_hyp_2788.eventually_lt_const matrix_det_eq_lem_112)).exists
  filter_upwards [(h n).2.eventually_lt_const matrix_det_eq_lem_112] with k hk
  have small : ConvexMeasureNs826.artinGaloisDef_56 (m.coreArithmeticDef_1254 k φ - m.coreArithmeticDef_1254 k (a n)) ≤ ConvexMeasureNs826.artinGaloisDef_56 (a n - φ) := by
    rw [ConvexMeasureNs260.core_arithmetic_le_lem_5700, convex_measure_eq_lem_788, convex_measure_eq_lem_788, ← ConvexMeasureNs260.core_arithmetic_eq_lem_24406]
    exact ConvexMeasureNs260.core_arithmetic_le_lem_2442 (convex_measure_eq_lem_4634 (fun b => ((h n).1 b).core_arithmetic_prop_lem_12 (hφ b)) k)
  linarith [ConvexMeasureNs260.matrix_linear_le_lem_1882 (m.coreArithmeticDef_1254 k φ) (m.coreArithmeticDef_1254 k (a n)) φ₀, ConvexMeasureNs260.matrix_linear_le_lem_1882 (m.coreArithmeticDef_1254 k (a n)) (a₀ n) φ₀]

theorem ConvexMeasureNs1876.convex_measure_le_lem_2492 (h : m.WittSubspacePointsNs4 x) : m.ConvexMeasureNs1876 x x := fun a => by
  simpa only [core_arithmetic_eq_lem_21758 (h a), ConvexMeasureNs2062.convex_measure_eq_zero_lem_548] using tendsto_const_nhds

private theorem convex_measure_le_lem_2270 (h : m.WittSubspacePointsNs4 x₀) (e : x ⊞₂ m.up = x₀ ⊞₂ m.up) (k : ℕ) (a : ℝ) :
    m.IsCoreArithmeticLePred284 k (x.step a) ≤ x₀.step (a - 1 / 2 ^ k) := by
  refine iSup_le fun i => ?_
  have up : x.step a ⊓ (m.convexMeasureDef_636 k).suppSumProdDef i ≤ (x₀ ⊞₂ m.up).step (a + i / 2 ^ k) := by
    rw [convex_measure_le_lem_1890, ← e]
    exact FilteredRingGrading.convex_measure_le_lem_2472 _ _ _ _
  have keep := convex_measure_eq_lem_1176 (m.matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 h m.matrix_linear_eq_lem_3368.convex_measure_eq_lem_3640 (a + i / 2 ^ k)) k i
  have deriv_norm_integral_le_lem_2 := ((m.convexMeasureDef_636 k).convex_measure_le_lem_3292 (lt_add_one i)).trans (convex_measure_le_lem_3806 m k _)
  refine (le_inf ((CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 _ up).trans keep) ((convex_measure_le_lem_1290 _ _).trans deriv_norm_integral_le_lem_2)).trans ?_
  refine (FilteredRingGrading.convex_measure_le_lem_2472 _ _ _ _).trans (le_of_eq ?_)
  rw [m.matrix_linear_eq_lem_3368.convex_measure_eq_lem_4070 h]
  congr 1
  push_cast
  ring

private theorem tendsto_log_eq_lem_14 (x : M.F) (a : ℝ) :
    Tendsto (fun k : ℕ => val (x.step (a - 1 / 2 ^ k))) atTop (𝓝 (val (x.step a))) := by
  have IsConvexMeasureLePred64 : Tendsto (fun k : ℕ => a - 1 / 2 ^ k) atTop (𝓝 a) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_sub a
  have anti : Antitone fun k : ℕ => x.step (a - 1 / 2 ^ k) := fun j k h => x.anti (by gcongr; norm_num)
  have inf : ⨅ k : ℕ, x.step (a - 1 / 2 ^ k) = x.step a := by
    refine le_antisymm ?_ (le_iInf fun k => x.anti (sub_le_self _ (by positivity)))
    rw [x.left a]
    refine le_iInf₂ fun b hb => ?_
    obtain ⟨k, hk⟩ := (IsConvexMeasureLePred64.eventually_const_lt hb).exists
    exact iInf_le_of_le k (x.anti hk.le)
  exact inf ▸ CoreArithmeticExtendNs4.tendsto_eq_lem_404 anti

theorem ConvexMeasureNs1876.convex_measure_eq_lem_4642 (h : m.WittSubspacePointsNs4 x₀) (law : x.schemes_curves_eq_lem_2 = x₀.schemes_curves_eq_lem_2) (e : x ⊞₂ m.up = x₀ ⊞₂ m.up) : m.ConvexMeasureNs1876 x x₀ := by
  intro a
  have lim := ((tendsto_log_eq_lem_14 x₀ a).sub_const (val (x₀.step a))).const_mul 2
  rw [sub_self, mul_zero] at lim
  refine squeeze_zero (fun _ => ConvexMeasureNs2062.convex_measure_le_lem_3026 _ _) (fun k => ?_) lim
  have len : val (m.IsCoreArithmeticLePred284 k (x.step a)) = val (x₀.step a) :=
    (mono_mem_lem_2 _).trans (by rw [← ConvexMeasureNs826.convex_measure_eq_lem_1920, ← FilteredRingGrading.convex_measure_eq_lem_1800, law, FilteredRingGrading.convex_measure_eq_lem_1800])
  have det_eq_lem_342 := ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (m.IsCoreArithmeticLePred284 k (x.step a)) (x₀.step (a - 1 / 2 ^ k)) (x₀.step a)
  rw [ConvexMeasureNs2062.convex_measure_eq_lem_1834 (convex_measure_le_lem_2270 h e k a), ConvexMeasureNs2062.convex_measure_le_lem_2826 (x₀.step (a - _)),
    ConvexMeasureNs2062.convex_measure_eq_lem_1834 (x₀.anti (sub_le_self a (by positivity))), len] at det_eq_lem_342
  linarith

section h_step_hyp_63006
variable (N : ConvexMeasureCellNs8 M) (a : ℝ)
private theorem convex_measure_eq_lem_5798 : ConvexMeasureCellNs ((Set.Ici a).indicator (1 : ℝ → K)) := .convex_measure_prop_of_measurable_lem_4 measurableSet_Ici
private theorem convex_measure_eq_lem_6364 : ConvexMeasureCellNs ((Set.Iio a).indicator (1 : ℝ → K)) := .convex_measure_prop_of_measurable_lem_4 measurableSet_Iio

private theorem convex_measure_eq_lem_4670 :
    N.polynomial_rings_eq_lem_74 ((Set.Ici a).indicator 1) * N.polynomial_rings_eq_lem_74 ((Set.Ici a).indicator 1) = N.polynomial_rings_eq_lem_74 ((Set.Ici a).indicator 1) := by
  rw [polynomial_rings_eq_lem_74, ← convex_measure_eq_lem_3192 (convex_measure_eq_lem_5798 a) (convex_measure_eq_lem_5798 a), ← Set.inter_indicator_one, Set.inter_self]

private theorem convex_measure_le_lem_988 : IsSubmoduleAbsExistsPred2 (1 - N.polynomial_rings_eq_lem_74 ((Set.Ici a).indicator 1)) ≤ N.deriv_norm_integral_le_lem_2.step (-a) := by
  have compl : 1 - N.polynomial_rings_eq_lem_74 ((Set.Ici a).indicator 1) = N.polynomial_rings_eq_lem_74 ((Set.Iio a).indicator 1) := by
    rw [sub_eq_iff_eq_add', polynomial_rings_eq_lem_74, polynomial_rings_eq_lem_74, ← convex_measure_eq_lem_820 (convex_measure_eq_lem_5798 a) (convex_measure_eq_lem_6364 a), ← Set.compl_Ici,
      Set.indicator_self_add_compl, convex_measure_eq_lem_1424]
  rw [compl, ← N.convex_measure_eq_lem_1058, neg_neg, ← Set.inter_eq_right.2 (Set.Iio_subset_Iic_self (a := a)),
    Set.inter_indicator_one, polynomial_rings_eq_lem_74, convex_measure_eq_lem_3192 (.convex_measure_prop_of_measurable_lem_4 measurableSet_Iic) (convex_measure_eq_lem_6364 a)]
  exact convex_measure_le_lem_3014 _ _

private theorem convex_measure_eq_lem_5134 (ha : N.up.schemes_curves_eq_lem_2 {a} = 0) :
    IsSubmoduleAbsExistsPred2 (1 - N.polynomial_rings_eq_lem_74 ((Set.Ici a).indicator 1)) = N.deriv_norm_integral_le_lem_2.step (-a) := by
  refine ConvexMeasureNs826.core_arithmetic_le_lem_3452 (convex_measure_le_lem_988 N a) ?_
  have idem : IsCompl (IsSubmoduleAbsExistsPred2 _) (IsSubmoduleAbsExistsPred2 _) := CoreArithmeticNs170.Sub.core_arithmetic_prop_lem_2242 (convex_measure_eq_lem_4670 N a)
  have add := ConvexMeasureNs826.tendsto_eventually_lem_20 idem
  rw [convex_measure_eq_lem_898] at add
  linarith [ConvexMeasureNs826.tendsto_eventually_lem_20 (N.matrix_linear_eq_lem_3368.convex_measure_prop_lem_14 ha)]
end h_step_hyp_63006

private theorem ConvexMeasureNs76.convex_measure_prop_lem_538 {N N₀ : ConvexMeasureCellNs8 M} (h : N.WittSubspacePointsNs4 m.up) (up : m.ConvexMeasureNs1876 N.up N₀.up) (deriv_norm_integral_le_lem_2 : m.ConvexMeasureNs1876 N.deriv_norm_integral_le_lem_2 N₀.deriv_norm_integral_le_lem_2)
    {a : ℝ} (ha : N₀.up.schemes_curves_eq_lem_2 {a} = 0) :
    m.ConvexMeasureNs76 (N.polynomial_rings_eq_lem_74 ((Set.Ici a).indicator 1)) (N₀.polynomial_rings_eq_lem_74 ((Set.Ici a).indicator 1)) := by
  have artin_galois_exists_of_submodule_lem := fun b => convex_measure_iff_lem_206 (h b) ((Set.Ici a).indicator (1 : ℝ → K))
  refine ⟨artin_galois_exists_of_submodule_lem, squeeze_zero (fun _ => ConvexMeasureNs826.convex_measure_le_lem_1960 _) (fun k => ?_) (by simpa using (up a).add (deriv_norm_integral_le_lem_2 (-a)))⟩
  refine (ConvexMeasureNs260.core_arithmetic_le_lem_5460 (convex_measure_eq_lem_4670 N₀ a) _).trans (add_le_add ?_ ?_)
  · rw [convex_measure_eq_lem_898, ← N.convex_measure_eq_lem_898]
    exact (ConvexMeasureNs2062.convex_measure_le_lem_2076 (ConvexMeasureNs260.core_arithmetic_le_lem_5010 (convex_measure_eq_lem_4634 artin_galois_exists_of_submodule_lem k)) _).trans (ConvexMeasureNs260.tendsto_le_lem_20 _ _)
  · rw [convex_measure_eq_lem_5134 N₀ a ha, convex_measure_eq_lem_788, ← ConvexMeasureNs260.core_arithmetic_eq_zero_lem_142 (m.convexMeasureDef_636 k), ← ConvexMeasureNs260.core_arithmetic_eq_lem_24406]
    refine (ConvexMeasureNs2062.convex_measure_le_lem_2076 ?_ _).trans (ConvexMeasureNs260.tendsto_le_lem_20 _ _)
    exact (ConvexMeasureNs260.core_arithmetic_le_lem_5010 (convex_measure_eq_lem_4634 (fun b => (Stab.mvpoly_poly_eq_lem _).core_arithmetic_prop_lem_12 (artin_galois_exists_of_submodule_lem b)) k)).trans
      (core_arithmetic_le_lem_6040 (convex_measure_le_lem_988 N a))

theorem ConvexMeasureNs76.polynomial_rings_eq_lem_74 {N N₀ : ConvexMeasureCellNs8 M} (h : N.WittSubspacePointsNs4 m.up) (up : m.ConvexMeasureNs1876 N.up N₀.up) (deriv_norm_integral_le_lem_2 : m.ConvexMeasureNs1876 N.deriv_norm_integral_le_lem_2 N₀.deriv_norm_integral_le_lem_2) (f : ℝ → K) :
    m.ConvexMeasureNs76 (N.polynomial_rings_eq_lem_74 f) (N₀.polynomial_rings_eq_lem_74 f) := by
  by_cases hf : ConvexMeasureCellNs f
  · have closed : ConvexMeasureNs260.Closed2 fun f : ℝ → K => m.ConvexMeasureNs76 (convexMeasureDef_516 N.card_le_lem_4 f) (convexMeasureDef_516 N₀.card_le_lem_4 f) :=
      { one := by simpa only [convex_measure_eq_lem_1424] using ConvexMeasureNs76.mvpoly_poly_eq_lem
        add := fun f g hf hg p q => by simpa only [convex_measure_eq_lem_820 hf hg] using p.add q
        mul := fun f g hf hg p q => by simpa only [convex_measure_eq_lem_3192 hf hg] using p.mul q
        smul := fun c f hf p => by simpa only [abs_ne_zero_lem_56 c hf] using p.smul c
        lim := fun f g hf hg p lim => ConvexMeasureNs76.convex_measure_prop_of_tendsto_lem_14 p (fun b => convex_measure_iff_lem_206 (h b) f)
          (ConvexMeasureNs260.tendsto_eq_lem_106 _ hf hg lim) (ConvexMeasureNs260.tendsto_eq_lem_106 _ hf hg lim) }
    have atoms : {a : ℝ | 0 < N₀.up.schemes_curves_eq_lem_2 {a}}.Countable := Measure.countable_meas_level_set_pos measurable_id
    exact closed.convex_measure_prop_lem_176 (atoms.dense_compl ℝ) (fun a ha => ConvexMeasureNs76.convex_measure_prop_lem_538 h up deriv_norm_integral_le_lem_2 (by simpa using ha)) hf
  · have zero : ∀ n : ConvexMeasureCellNs8 M, n.polynomial_rings_eq_lem_74 f = 0 := fun n => (abs_ne_zero_lem_302 n.card_le_lem_4).choose_spec.2.2.2.2 f hf
    rw [zero, zero]
    exact ConvexMeasureNs76.mvpoly_poly_eq_lem_20

private theorem ConvexMeasureNs76.tendsto_eq_lem_610 (h : m.ConvexMeasureNs76 φ φ₀) {S₀ : M.Sub Unit}
    (hS : Tendsto (fun k => ConvexMeasureNs2062.convexMeasureDef_34 (m.IsCoreArithmeticLePred284 k S) S₀) atTop (𝓝 0)) :
    Tendsto (fun k => ConvexMeasureNs2062.convexMeasureDef_34 (L := M.Sub Unit) ((m.IsCoreArithmeticLePred284 k S).matrixLinearDef_58 (m.coreArithmeticDef_1254 k φ)) (S₀.matrixLinearDef_58 φ₀)) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => ConvexMeasureNs2062.convex_measure_le_lem_3026 _ _) (fun k => ?_) (by simpa using (h.2.const_mul 2).add hS)
  refine (ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 _ ((m.IsCoreArithmeticLePred284 k S).matrixLinearDef_58 φ₀) _).trans (add_le_add ?_ (ConvexMeasureNs260.card_le_lem_1120 _ _ _))
  simpa using ConvexMeasureNs826.card_le_lem_1120 (m.coreArithmeticDef_1254 k φ) φ₀ (m.IsCoreArithmeticLePred284 k S)

theorem ConvexMeasureNs1876.tensor_liouville_prop_lem_2 {u u₀ : (TensorLiouvilleTellNs M)ˣ} (h : m.ConvexMeasureNs76 u.1 u₀.1) (h' : m.ConvexMeasureNs76 u⁻¹.1 u₀⁻¹.1) (hx : m.ConvexMeasureNs1876 x x₀) :
    m.ConvexMeasureNs1876 (convexMeasureDef_274 u • x) (convexMeasureDef_274 u₀ • x₀) := fun a =>
  (h.tendsto_eq_lem_610 (hx a)).congr fun k => by
    rw [convex_measure_eq_lem_5926, convex_measure_eq_lem_5926, convex_measure_le_lem_534, convex_measure_le_lem_534, convex_measure_eq_lem_788,
      ConvexMeasureNs260.core_arithmetic_eq_lem_13524 (convex_measure_eq_lem_4634 h.1 k) (convex_measure_eq_lem_4634 h'.1 k)]

theorem convex_measure_prop_lem_970 (h : m.ConvexMeasureNs76 φ φ₀) (hx : m.ConvexMeasureNs1876 x x₀) (hy : m.ConvexMeasureNs1876 y y₀) (s : HasHasseSchmidtDerivationKernel φ x y c) :
    HasHasseSchmidtDerivationKernel φ₀ x₀ y₀ c := fun a =>
  ConvexMeasureNs2062.convex_measure_le_of_tendsto_lem_22 (h.tendsto_eq_lem_610 (hx a)) (hy (a - c))
    (.of_forall fun _ => (core_arithmetic_le_lem_456 h.1 _).trans (core_arithmetic_le_lem_6040 (s a)))

theorem convex_measure_eq_lem_3654 (hx : m.ConvexMeasureNs1876 x x₀) (hy : m.ConvexMeasureNs1876 y y₀) (s : MatrixLinearExpansionNs x y c) : MatrixLinearExpansionNs x₀ y₀ c :=
  ⟨fun a => ConvexMeasureNs2062.convex_measure_le_of_tendsto_lem_22 (hx a) (hy (a - c)) (.of_forall fun _ => core_arithmetic_le_lem_6040 (s.1 a)),
    fun a => ConvexMeasureNs2062.convex_measure_le_of_tendsto_lem_22 (hy a) (hx (a - c)) (.of_forall fun _ => core_arithmetic_le_lem_6040 (s.2 a))⟩
end ConvexMeasureCellNs8

end PlacedTensorLiouville.MatrixLinearNs1650
