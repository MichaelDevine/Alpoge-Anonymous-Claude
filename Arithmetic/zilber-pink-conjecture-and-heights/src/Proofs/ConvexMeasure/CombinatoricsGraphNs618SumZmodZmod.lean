module
public import Proofs.CombinatoricsGraph.ConvexMeasureNs60Push
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Zmod324
public import Proofs.ConvexMeasure.ConvexMeasureNs60LogEqPrime

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.ConvexMeasureNs60
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 Classical

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

def IsSumZmodZmodMemPred (A : ι → ℕ → ℝ → ℝ≥0) (x : ι → OnePoint (ZMod p)) (v : OnePoint (ZMod p)) : ℕ → ℝ → ℝ≥0 :=
  fun m μ => ∑ i, if x i = v then A i m μ else 0

private theorem convex_measure_eq_of_zmod_lem_666 {N : Finset (OnePoint (ZMod p))} {ω ω' : OnePoint (ZMod p) → ℝ≥0}
    (h : ∀ v ∈ N, ω v = ω' v) : zmodZmodDef_106 N ω = zmodZmodDef_106 N ω' := by
  have hl := abs_sum_eq_zero_lem_14 N ω ω'
  have h0 : ∑ v ∈ N, |(ω v : ℝ) - ω' v| = 0 := Finset.sum_eq_zero fun v core_arithmetic_eq_lem_15176 => by simp [h v core_arithmetic_eq_lem_15176]
  rw [h0] at hl
  exact NNReal.coe_injective (sub_eq_zero.mp (abs_nonpos_iff.mp hl))

private theorem zmod_eq_of_cont_lem_4 (N : Finset (OnePoint (ZMod p))) :
    Continuous fun ω : OnePoint (ZMod p) → ℝ≥0 => zmodZmodDef_106 N ω := by
  refine (LipschitzWith.of_dist_le_mul (K := (N.card : ℝ≥0)) fun ω ω' => ?_).continuous
  rw [NNReal.dist_eq]
  calc |(zmodZmodDef_106 N ω : ℝ) - zmodZmodDef_106 N ω'| ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| := abs_sum_eq_zero_lem_14 N ω ω'
    _ ≤ ∑ v ∈ N, dist ω ω' := Finset.sum_le_sum fun v _ => by
        rw [← NNReal.dist_eq]; exact dist_le_pi_dist ω ω' v
    _ = (N.card : ℝ≥0) * dist ω ω' := by simp

private theorem measurable_prop_of_zmod_lem_4 (N : Finset (OnePoint (ZMod p))) (g : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (m : ℕ) (hg : ∀ v, Measurable (g v m)) : Measurable fun μ => AnalyticZeroFree.Cone.zmodZmodDef_270 N g m μ := by
  unfold AnalyticZeroFree.Cone.zmodZmodDef_270
  exact measurable_real_toNNReal.mul ((zmod_eq_of_cont_lem_4 N).measurable.comp
    (measurable_pi_iff.mpr fun v => (hg v).div measurable_real_toNNReal))

private theorem measurable_eq_of_zmod_lem (N : Finset (OnePoint (ZMod p))) (g : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (m : ℕ) (hg : ∀ v, Measurable (g v m)) : Measurable fun μ => AnalyticZeroFree.Cone.sumZmodZmodDef_20 N g m μ := by
  unfold AnalyticZeroFree.Cone.sumZmodZmodDef_20
  refine measurable_real_toNNReal.comp ((Finset.measurable_sum _ fun v _ => ?_).sub
    (measurable_const.mul measurable_id))
  exact (measurable_const.mul ((hg v).coe_nnreal_real.min measurable_id)).sub (hg v).coe_nnreal_real

private theorem sum_eq_of_zmod_lem_34 (d : ι → ℝ≥0) (c : ℝ≥0) (x : ι → OnePoint (ZMod p)) :
    push (fun i => d i / c) x = fun v => (∑ i, if x i = v then d i else 0) / c := by
  funext v
  simp only [push, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

private theorem sum_eq_of_zmod_lem_26 (d : ι → ℝ≥0) {μ : ℝ} (hμ : 0 < μ) (x : ι → OnePoint (ZMod p)) :
    (AnalyticZeroFree.Cone.zmodZmodDef_270 (polynomial_rings_exists_lem_592 x) (fun v _ _ => ∑ i, if x i = v then d i else 0) 0 μ : ℝ) ^ 2 -
        (AnalyticZeroFree.Cone.sumZmodZmodDef_20 (polynomial_rings_exists_lem_592 x) (fun v _ _ => ∑ i, if x i = v then d i else 0) 0 μ : ℝ) ^ 2 =
      μ ^ 2 * IsSumPrimeExistsPred2 (fun i => d i / μ.toNNReal) x := by
  have h_step_hyp_6602 : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ hμ.le
  have h1 : (AnalyticZeroFree.Cone.zmodZmodDef_270 (polynomial_rings_exists_lem_592 x) (fun v _ _ => ∑ i, if x i = v then d i else 0) 0 μ : ℝ) =
      μ * zmodZmodDef_106 (polynomial_rings_exists_lem_592 x) (push (fun i => d i / μ.toNNReal) x) := by
    simp only [AnalyticZeroFree.Cone.zmodZmodDef_270, sum_eq_of_zmod_lem_34, NNReal.coe_mul, h_step_hyp_6602]
  have h2 : (AnalyticZeroFree.Cone.sumZmodZmodDef_20 (polynomial_rings_exists_lem_592 x) (fun v _ _ => ∑ i, if x i = v then d i else 0) 0 μ : ℝ) =
      μ * max (sumZmodZmodDef_14 (polynomial_rings_exists_lem_592 x) (push (fun i => d i / μ.toNNReal) x)) 0 := by
    simp only [AnalyticZeroFree.Cone.sumZmodZmodDef_20, sumZmodZmodDef_14, sum_eq_of_zmod_lem_34, NNReal.coe_div, h_step_hyp_6602, Real.coe_toNNReal']
    rw [mul_max_of_nonneg _ _ hμ.le, mul_zero, mul_sub, Finset.mul_sum]
    congr 2
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [mul_sub, ← mul_assoc, mul_comm μ 2, mul_assoc, mul_comm μ (min _ _), min_mul_of_nonneg _ _ hμ.le,
        div_mul_cancel₀ _ hμ.ne', one_mul, mul_div_cancel₀ _ hμ.ne']
    · ring
  rw [h1, h2, IsSumPrimeExistsPred2]
  ring

private theorem sum_mem_of_zmod_lem_2 (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) :
    ∑ v ∈ polynomial_rings_exists_lem_592 x, push w x v = ∑ i, w i := by
  simp only [push]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq]
  simp [polynomial_rings_exists_lem_592]

private theorem sum_le_of_zmod_lem_20 (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) : IsSumPrimeExistsPred2 w x ≤ (∑ i, (w i : ℝ)) ^ 2 := by
  have hD : (zmodZmodDef_106 (polynomial_rings_exists_lem_592 x) (push w x) : ℝ) ≤ ∑ i, (w i : ℝ) := by
    have h := sum_le_lem_710 (polynomial_rings_exists_lem_592 x) (push w x)
    rw [sum_mem_of_zmod_lem_2] at h
    exact_mod_cast h
  have h0 : (0 : ℝ) ≤ zmodZmodDef_106 (polynomial_rings_exists_lem_592 x) (push w x) := NNReal.coe_nonneg _
  unfold IsSumPrimeExistsPred2
  nlinarith [sq_nonneg (max (sumZmodZmodDef_14 (polynomial_rings_exists_lem_592 x) (push w x)) 0)]

variable {T : ι → Type} [∀ i, Fintype (T i)] (cls : ∀ i, T i → OnePoint (ZMod p)) (π : ∀ i, T i → ℝ≥0)

theorem inj_prod_eq_of_sum_lem (hπ : ∀ i, ∑ t, π i t = 1) {ρ : ℝ}
    (h_lt_hyp_894 : 0 ≤ ρ)
    (hρ : ∀ i v, ∑ t, (if cls i t = v then (π i t : ℝ) else 0) ≤ ρ) (d : ι → ℝ≥0) {μ t l : ℝ} (hμ : 1 ≤ μ)
    (hμp : μ < p) (hd : ∀ i, (d i : ℝ) ≤ t) (hl : ∑ i, (d i : ℝ) ≤ l) (combinatorics_graph_ne_zero_lem_98 : l ≤ 2 * p) :
    ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) *
        (if Function.Injective (fun j => cls j (τ j)) then
          ((AnalyticZeroFree.Cone.zmodZmodDef_270 (polynomial_rings_exists_lem_592 fun j => cls j (τ j))
              (fun v _ _ => ∑ i, if cls i (τ i) = v then d i else 0) 0 μ : ℝ) ^ 2 -
            (AnalyticZeroFree.Cone.sumZmodZmodDef_20 (polynomial_rings_exists_lem_592 fun j => cls j (τ j))
              (fun v _ _ => ∑ i, if cls i (τ i) = v then d i else 0) 0 μ : ℝ) ^ 2) else 0) ≤
      t ^ 2 + (Fintype.card ι : ℝ) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * l ^ 2 := by
  have hμ0 : 0 < μ := by linarith
  have h_step_hyp_6602 : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ hμ0.le
  set w : ι → ℝ≥0 := fun i => d i / μ.toNNReal with hw
  have hwc : ∀ i, (w i : ℝ) = d i / μ := fun i => by simp [hw, h_step_hyp_6602]
  have hsum : ∑ i, (w i : ℝ) = (∑ i, (d i : ℝ)) / μ := by simp only [hwc, Finset.sum_div]
  have hS0 : 0 ≤ ∑ i, (d i : ℝ) := Finset.sum_nonneg fun i _ => (d i).2
  have ha : ∀ i, (w i : ℝ) ≤ t / μ := fun i => by rw [hwc]; exact div_le_div_of_nonneg_right (hd i) hμ0.le
  have h_step_hyp_61992 : ∑ i, (w i : ℝ) ≤ 2 * p := by
    rw [hsum]; exact (div_le_self hS0 hμ).trans (hl.trans combinatorics_graph_ne_zero_lem_98)
  have h_eq_hyp_8354 := card_sum_prod_le_lem_6 w cls π hπ hρ ha h_step_hyp_61992
  have hk : (0 : ℝ) ≤ ((Fintype.card ι : ℝ) ^ 2 + 2) := by positivity
  calc _ ≤ ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) * (μ ^ 2 * IsSumPrimeExistsPred2 w fun j => cls j (τ j)) := by
        refine Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left ?_
          (Finset.prod_nonneg fun j _ => (π j (τ j)).2)
        rw [sum_eq_of_zmod_lem_26 d hμ0]
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (sq_nonneg _) (prime_sum_le_lem_24 w _)
    _ = μ ^ 2 * ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) * IsSumPrimeExistsPred2 w fun j => cls j (τ j) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ => by ring
    _ ≤ μ ^ 2 * ((t / μ) ^ 2 + ((Fintype.card ι : ℝ) / p) ^ 2 +
          ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * (∑ i, (w i : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left h_eq_hyp_8354 (sq_nonneg _)
    _ = t ^ 2 + (μ / p) ^ 2 * (Fintype.card ι : ℝ) ^ 2 +
          ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * (∑ i, (d i : ℝ)) ^ 2 := by
        rw [hsum]; field_simp
    _ ≤ t ^ 2 + 1 * (Fintype.card ι : ℝ) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * l ^ 2 := by
        have hp0 : (0 : ℝ) < p := by linarith
        have h1 : (μ / p) ^ 2 ≤ 1 := by
          rw [div_pow, div_le_one (by positivity)]
          exact pow_le_pow_left₀ hμ0.le hμp.le 2
        have h2 : (∑ i, (d i : ℝ)) ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ hS0 hl 2
        gcongr
    _ = _ := by ring

theorem sum_prop_of_measurable_lem (hπ : ∀ i, ∑ t, π i t = 1) {ρ : ℝ}
    (h_lt_hyp_894 : 0 ≤ ρ)
    (hρ : ∀ i v, ∑ t, (if cls i t = v then (π i t : ℝ) else 0) ≤ ρ) (n : ℕ) (A C : ι → ℕ → ℝ → ℝ≥0)
    (hA : ∀ i m, Measurable (A i m)) (hC : ∀ i m, Measurable (C i m)) (h_step_hyp_47430 : ∀ μ ∈ matrix_linear_eq_lem_80 p, 1 ≤ μ ∧ μ < p)
    {t l : ℝ} (hd : ∀ i m, ∀ μ ∈ matrix_linear_eq_lem_80 p, ((A i m μ - C i m μ : ℝ≥0) : ℝ) ≤ t)
    (hl : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, ∑ i, ((A i m μ - C i m μ : ℝ≥0) : ℝ) ≤ l) (combinatorics_graph_ne_zero_lem_98 : l ≤ 2 * p) :
    ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) *
        (if Function.Injective (fun j => cls j (τ j)) then
          AnalyticZeroFree.Cone.primeZmodDef_24 p n (polynomial_rings_exists_lem_592 fun j => cls j (τ j)) (IsSumZmodZmodMemPred A fun j => cls j (τ j))
            (IsSumZmodZmodMemPred C fun j => cls j (τ j)) else 0) ≤
      (1 / 2) * n * Real.log p * (t ^ 2 + (Fintype.card ι : ℝ) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * l ^ 2) := by
  have h_measurable_hyp_68 : MeasurableSet (matrix_linear_eq_lem_80 p) := (show MeasurableSet (matrix_linear_eq_lem_80 p) from measurableSet_Ioo)
  have hfin : IsFiniteMeasure (zmodDef_38 p) := log_eq_lem_138
  set K := t ^ 2 + (Fintype.card ι : ℝ) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * l ^ 2 with hK
  set F : ℕ → (ι → OnePoint (ZMod p)) → ℝ → ℝ := fun m x μ =>
    (AnalyticZeroFree.Cone.zmodZmodDef_270 (polynomial_rings_exists_lem_592 x) (IsSumZmodZmodMemPred A x - IsSumZmodZmodMemPred C x) m μ : ℝ) ^ 2 -
      (AnalyticZeroFree.Cone.sumZmodZmodDef_20 (polynomial_rings_exists_lem_592 x) (IsSumZmodZmodMemPred A x - IsSumZmodZmodMemPred C x) m μ : ℝ) ^ 2 with h_step_hyp_33128
  have h_step_hyp_39136 : ∀ x, AnalyticZeroFree.Cone.primeZmodDef_24 p n (polynomial_rings_exists_lem_592 x) (IsSumZmodZmodMemPred A x) (IsSumZmodZmodMemPred C x) =
      (1 / 2) * ∑ m ∈ Finset.range n, ∫ μ in matrix_linear_eq_lem_80 p, F m x μ ∂zmodDef_38 p := fun x => rfl
  have hsub : ∀ x : ι → OnePoint (ZMod p), Function.Injective x → ∀ m μ, ∀ v ∈ polynomial_rings_exists_lem_592 x,
      (IsSumZmodZmodMemPred A x - IsSumZmodZmodMemPred C x) v m μ = ∑ i, if x i = v then (A i m μ - C i m μ) else 0 := by
    intro x hx m μ v core_arithmetic_eq_lem_15176
    obtain ⟨i0, -, rfl⟩ := Finset.mem_image.mp core_arithmetic_eq_lem_15176
    have matrix_linear_le_lem_796 : ∀ f : ι → ℝ≥0, (∑ i, if x i = x i0 then f i else 0) = f i0 := fun f => by
      rw [Finset.sum_eq_single i0 (fun b _ hb => by simp [hx.ne hb]) (fun h => absurd (Finset.mem_univ _) h)]
      simp
    simp only [Pi.sub_apply, IsSumZmodZmodMemPred]
    rw [matrix_linear_le_lem_796 (fun i => A i m μ), matrix_linear_le_lem_796 (fun i => C i m μ), matrix_linear_le_lem_796 (fun i => A i m μ - C i m μ)]
  have hgs : ∀ x : ι → OnePoint (ZMod p), Function.Injective x → ∀ m μ,
      AnalyticZeroFree.Cone.zmodZmodDef_270 (polynomial_rings_exists_lem_592 x) (IsSumZmodZmodMemPred A x - IsSumZmodZmodMemPred C x) m μ =
        AnalyticZeroFree.Cone.zmodZmodDef_270 (polynomial_rings_exists_lem_592 x) (fun v _ _ => ∑ i, if x i = v then (A i m μ - C i m μ) else 0) 0 μ := by
    intro x hx m μ
    unfold AnalyticZeroFree.Cone.zmodZmodDef_270
    congr 1
    exact convex_measure_eq_of_zmod_lem_666 fun v core_arithmetic_eq_lem_15176 => by simp only [hsub x hx m μ v core_arithmetic_eq_lem_15176]
  have hgi : ∀ x : ι → OnePoint (ZMod p), Function.Injective x → ∀ m μ,
      AnalyticZeroFree.Cone.sumZmodZmodDef_20 (polynomial_rings_exists_lem_592 x) (IsSumZmodZmodMemPred A x - IsSumZmodZmodMemPred C x) m μ =
        AnalyticZeroFree.Cone.sumZmodZmodDef_20 (polynomial_rings_exists_lem_592 x) (fun v _ _ => ∑ i, if x i = v then (A i m μ - C i m μ) else 0) 0 μ := by
    intro x hx m μ
    unfold AnalyticZeroFree.Cone.sumZmodZmodDef_20
    congr 2
    exact Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => by rw [hsub x hx m μ v core_arithmetic_eq_lem_15176]
  have h_step_hyp_52880 : ∀ (x : ι → OnePoint (ZMod p)) (m : ℕ) (v : OnePoint (ZMod p)), Measurable ((IsSumZmodZmodMemPred A x - IsSumZmodZmodMemPred C x) v m) := by
    intro x m v
    have hP : ∀ B : ι → ℕ → ℝ → ℝ≥0, (∀ i m, Measurable (B i m)) → Measurable (IsSumZmodZmodMemPred B x v m) := by
      intro B hB
      unfold IsSumZmodZmodMemPred
      exact Finset.measurable_sum _ fun i _ => by by_cases h : x i = v <;> simp [h, hB i m]
    exact (hP A hA).sub (hP C hC)
  have h_step_hyp_52694 : ∀ (m : ℕ) (x : ι → OnePoint (ZMod p)), Function.Injective x → Integrable (F m x) ((zmodDef_38 p).restrict (matrix_linear_eq_lem_80 p)) := by
    intro m x hx
    refine (integrable_const (l ^ 2)).mono' ?_ ?_
    · exact (((measurable_prop_of_zmod_lem_4 _ _ m (h_step_hyp_52880 x m)).coe_nnreal_real.pow_const 2).sub
        ((measurable_eq_of_zmod_lem _ _ m (h_step_hyp_52880 x m)).coe_nnreal_real.pow_const 2)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem h_measurable_hyp_68] with μ hμ
      have hμ0 : 0 < μ := by linarith [(h_step_hyp_47430 μ hμ).1]
      have h_step_hyp_6602 : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ hμ0.le
      simp only [h_step_hyp_33128]
      rw [hgs x hx m μ, hgi x hx m μ, sum_eq_of_zmod_lem_26 (fun i => A i m μ - C i m μ) hμ0 x, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (sq_nonneg _) (prime_sum_le_lem_24 _ _))]
      calc
        _ ≤ μ ^ 2 * (∑ i, (((A i m μ - C i m μ) / μ.toNNReal : ℝ≥0) : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_le_of_zmod_lem_20 _ x) (sq_nonneg _)
        _ = (∑ i, ((A i m μ - C i m μ : ℝ≥0) : ℝ)) ^ 2 := by
          simp only [NNReal.coe_div, h_step_hyp_6602, ← Finset.sum_div]
          field_simp
        _ ≤ l ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => NNReal.coe_nonneg _) (hl m μ hμ) 2
  have hInt : ∀ m (τ : ∀ j, T j), Integrable (fun μ => (∏ j, (π j (τ j) : ℝ)) *
      (if Function.Injective (fun j => cls j (τ j)) then F m (fun j => cls j (τ j)) μ else 0))
      ((zmodDef_38 p).restrict (matrix_linear_eq_lem_80 p)) := by
    intro m τ
    by_cases hinj : Function.Injective (fun j => cls j (τ j))
    · simp only [hinj, if_true]
      exact (h_step_hyp_52694 m _ hinj).const_mul _
    · simp only [hinj, if_false, mul_zero]
      exact integrable_zero _ _ _
  have core_arithmetic_prop_lem_2390 : ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) *
        (if Function.Injective (fun j => cls j (τ j)) then
          AnalyticZeroFree.Cone.primeZmodDef_24 p n (polynomial_rings_exists_lem_592 fun j => cls j (τ j)) (IsSumZmodZmodMemPred A fun j => cls j (τ j))
            (IsSumZmodZmodMemPred C fun j => cls j (τ j)) else 0) =
      (1 / 2) * ∑ m ∈ Finset.range n, ∫ μ in matrix_linear_eq_lem_80 p, (∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) *
        (if Function.Injective (fun j => cls j (τ j)) then F m (fun j => cls j (τ j)) μ else 0)) ∂zmodDef_38 p := by
    have e1 : ∀ m ∈ Finset.range n, (∫ μ in matrix_linear_eq_lem_80 p, (∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) *
        (if Function.Injective (fun j => cls j (τ j)) then F m (fun j => cls j (τ j)) μ else 0)) ∂zmodDef_38 p) =
        ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) * (if Function.Injective (fun j => cls j (τ j)) then
          (∫ μ in matrix_linear_eq_lem_80 p, F m (fun j => cls j (τ j)) μ ∂zmodDef_38 p) else 0) := by
      intro m _
      rw [integral_finset_sum _ fun τ _ => hInt m τ]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [integral_const_mul]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl e1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [h_step_hyp_39136]
    split_ifs
    · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    · simp
  have hK0 : 0 ≤ K := by positivity
  have h_sum_hyp_258 : (zmodDef_38 p).real (matrix_linear_eq_lem_80 p) ≤ Real.log p :=
    (measureReal_mono (Set.subset_univ _)).trans_eq log_eq_lem_228
  rw [core_arithmetic_prop_lem_2390]
  calc
    _ ≤ (1 / 2) * ∑ m ∈ Finset.range n, (∫ _ in matrix_linear_eq_lem_80 p, K ∂zmodDef_38 p) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (by norm_num)
      refine integral_mono_ae (integrable_finset_sum _ fun τ _ => hInt m τ) (integrable_const K) ?_
      filter_upwards [ae_restrict_mem h_measurable_hyp_68] with μ hμ
      obtain ⟨h1, h2⟩ := h_step_hyp_47430 μ hμ
      refine le_of_eq_of_le ?_ (inj_prod_eq_of_sum_lem cls π hπ h_lt_hyp_894 hρ (fun i => A i m μ - C i m μ) h1 h2
        (fun i => hd i m μ hμ) (hl m μ hμ) combinatorics_graph_ne_zero_lem_98)
      refine Finset.sum_congr rfl fun τ _ => ?_
      split_ifs with hinj
      · simp only [h_step_hyp_33128]
        rw [hgs _ hinj, hgi _ hinj]
      · rfl
    _ = (1 / 2) * n * ((zmodDef_38 p).real (matrix_linear_eq_lem_80 p) * K) := by
      simp only [setIntegral_const, smul_eq_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    _ ≤ (1 / 2) * n * (Real.log p * K) := by gcongr
    _ = _ := by ring

end AnalyticZeroFree.ConvexMeasureNs60
