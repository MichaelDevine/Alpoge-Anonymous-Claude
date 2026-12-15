import Proofs.CoreArithmetic.CoreArithmeticNs3914PrimeCoreArithmetic50Part4
import Proofs.ConvexMeasure.HeightsSumMemDisjoint
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure14
import Proofs.MatrixLinear.ConvexMeasureNs64MatrixLinearLe

section

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3914
open PlacedTensorLiouville CoreArithmeticNs3666

namespace CoreArithmeticNs3130

variable {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X]

theorem core_arithmetic_eq_lem_9962 (x y : X) :
    4 * dist ((1 / 2 : ℝ≥0) • y) x ^ 2 = 2 * norm_integral_eq_of_measurable_lem x ^ 2 - norm_integral_eq_of_measurable_lem y ^ 2 + 2 * dist y x ^ 2 := by
  have hc : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [abs_le_lem_16, convex_measure_eq_lem_6884, convex_measure_eq_lem_1146, hc, tensorLiouvilleDef_126]
  ring

theorem core_arithmetic_le_lem_5352 (x y : X) (e c : ℝ) (hd : dist y x ≤ e) (hc : 0 < c) (hx : c / 2 + e ≤ norm_integral_eq_of_measurable_lem x) :
    dist ((1 / 2 : ℝ≥0) • y) x ≤ norm_integral_eq_of_measurable_lem x - norm_integral_eq_of_measurable_lem y / 2 + e ^ 2 / c := by
  have h4 := core_arithmetic_eq_lem_9962 x y
  have hr : norm_integral_eq_of_measurable_lem y ≤ norm_integral_eq_of_measurable_lem x + dist y x := by
    have := dist_triangle y x 0
    unfold norm_integral_eq_of_measurable_lem
    linarith
  have core_arithmetic_exists_lem_828 : 0 ≤ dist y x := dist_nonneg
  have hD0 : 0 ≤ dist ((1 / 2 : ℝ≥0) • y) x := dist_nonneg
  have hq : e ^ 2 / c * c = e ^ 2 := div_mul_cancel₀ _ hc.ne'
  have polynomial_rings_eq_lem_1442 : 0 ≤ e ^ 2 / c := div_nonneg (sq_nonneg e) hc.le
  have hA : c / 2 ≤ 2 * norm_integral_eq_of_measurable_lem x - norm_integral_eq_of_measurable_lem y := by linarith
  have h_diff_on_diff_hyp_6 : dist y x ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ core_arithmetic_exists_lem_828 hd 2
  have hsq : 4 * dist ((1 / 2 : ℝ≥0) • y) x ^ 2 ≤ 4 * (norm_integral_eq_of_measurable_lem x - norm_integral_eq_of_measurable_lem y / 2 + e ^ 2 / c) ^ 2 := by
    have key : 2 * e ^ 2 ≤ 4 * ((2 * norm_integral_eq_of_measurable_lem x - norm_integral_eq_of_measurable_lem y) * (e ^ 2 / c)) := by
      nlinarith [mul_le_mul_of_nonneg_right hA polynomial_rings_eq_lem_1442]
    nlinarith [sq_nonneg (norm_integral_eq_of_measurable_lem x - norm_integral_eq_of_measurable_lem y), sq_nonneg (e ^ 2 / c)]
  nlinarith

end CoreArithmeticNs3130

theorem core_arithmetic_eq_lem_20186 : CoreArithmeticNs3130 := fun x y e c hd hc hx => by
  have := CoreArithmeticNs3130.core_arithmetic_le_lem_5352 x y e c hd hc hx
  linarith

end Arithmetic2.E.CoreArithmeticNs3914

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3914
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666
open PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64 (coreArithmeticDef_22)

section CombinatoricsGraphNs822
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {k : ℕ} {c : Fin k → ℤ}

open Classical in
private def combinatoricsGraphDef_554 (K : Type) [Field K] (c : Fin k → ℤ) : Finset (OnePoint K) :=
  Finset.univ.image fun i => ((c i : K) : OnePoint K)

open Classical in
private def IsPrimeExistsPred20 (c : Fin k → ℤ) (z : Fin k → M.F) (v : OnePoint K) : M.F :=
  if h : ∃ i, ((c i : K) : OnePoint K) = v then z h.choose else 0

private theorem combinatorics_graph_eq_of_prime_lem_112 [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    (z : Fin k → M.F)
    (s : ℤ) : IsConvexMeasureExistsPred82 p c z s = convexMeasureDef_844 p (combinatoricsGraphDef_554 K c) (IsPrimeExistsPred20 c z) ((s : K) : OnePoint K) := rfl

private theorem combinatorics_graph_eq_zero_lem_320 {z : Fin k → M.F} (hz : ∀ i, (z i).integrable_integral_eq_of_tendsto_lem = 0) (v : OnePoint K) :
    (IsPrimeExistsPred20 c z v).integrable_integral_eq_of_tendsto_lem = 0 := by
  unfold IsPrimeExistsPred20
  split_ifs
  · exact hz _
  · exact FilteredRingGrading.convex_measure_eq_zero_lem_854

variable (hc : Function.Injective fun i => (c i : K))
include hc

private theorem combinatorics_graph_exists_lem_276 (z : Fin k → M.F) (i : Fin k) :
    IsPrimeExistsPred20 c z ((c i : K) : OnePoint K) = z i := by
  have h : ∃ i', ((c i' : K) : OnePoint K) = ((c i : K) : OnePoint K) := ⟨i, rfl⟩
  rw [IsPrimeExistsPred20, dite_eq_left h, hc (OnePoint.coe_injective h.choose_spec)]

private theorem sum_mem_lem_762 {A : Type} [AddCommMonoid A] (f : OnePoint K → A) :
    ∑ v ∈ combinatoricsGraphDef_554 K c, f v = ∑ i, f ((c i : K) : OnePoint K) := by
  classical
  exact Finset.sum_image fun _ _ _ _ e => hc (OnePoint.coe_injective e)

private theorem card_ne_lem_36 : (combinatoricsGraphDef_554 K c).card = k := by
  classical
  rw [combinatoricsGraphDef_554, Finset.card_image_of_injective _ fun _ _ e => hc (OnePoint.coe_injective e),
      Finset.card_univ,
    Fintype.card_fin]
end CombinatoricsGraphNs822

private theorem combinatorics_graph_ne_lem_52 {K : Type} [Ring K] {p : ℕ} [CharP K p] {a b : ℤ} (h0 : a < b)
    (hp : b - a < p) :
    (a : K) ≠ b := by
  intro e
  have h : ((b - a : ℤ) : K) = 0 := by rw [Int.cast_sub, e, sub_self]
  rw [CharP.intCast_eq_zero_iff K p] at h
  obtain ⟨m, hm⟩ := h
  rcases lt_trichotomy m 0 with hm0 | rfl | hm0
  · nlinarith
  · omega
  · nlinarith

private theorem inj_ne_lem_8 (K : Type) [Field K] {p k h : ℕ} [CharP K p] (hp : h + 1 + k < p) :
    (Function.Injective fun i : Fin k => ((((i : ℕ) : ℤ) + 1 : ℤ) : K)) ∧
      (Function.Injective fun v : Fin (h + 2) => ((coreArithmeticDef_22 (h + 2) v : ℤ) : K)) ∧
      ∀ (i : Fin k) (v : Fin (h + 2)), ((((i : ℕ) : ℤ) + 1 : ℤ) : K) ≠
          ((coreArithmeticDef_22 (h + 2) v : ℤ) : K) := by
  refine ⟨fun i j e => ?_, ConvexMeasureNs64.inj_eq_lem_146 K p (by omega), fun i v e => ?_⟩
  · rcases lt_trichotomy (i : ℕ) j with hij | hij | hij
    · exact absurd e (combinatorics_graph_ne_lem_52 (by omega) (by omega))
    · exact Fin.ext hij
    · exact absurd e.symm (combinatorics_graph_ne_lem_52 (by omega) (by omega))
  · refine combinatorics_graph_ne_lem_52 (p := p) ?_ ?_ e.symm
    · simp only [coreArithmeticDef_22]; omega
    · simp only [coreArithmeticDef_22]; omega

theorem combinatorics_graph_lt_lem_92 : IsPrimeSumExistsPred8 := by
  intro p _ _ V n t η l ν q exp_eventually_lem_18 hν lin_indep_exists_lem
  unfold IsZmodEqZeroPred2 at lin_indep_exists_lem
  have t0 : 0 < t := by linarith [exp_eventually_lem_18.matrix_linear_mem_of_mvpoly_poly_lem_134]
  have t1 : 1 ≤ t := by linarith [exp_eventually_lem_18.matrix_linear_mem_of_mvpoly_poly_lem_134]
  have hl : l ≤ ⌈l⌉₊ := Nat.le_ceil l
  have artin_galois_exists_lem_838 : (⌈l⌉₊ : ℝ) < l + 1 := Nat.ceil_lt_add_one (by linarith [exp_eventually_lem_18.par.sqrtNormIntegralDef])
  have matrix_linear_eq_lem_1684 : t ^ 7 + 3 ≤ l := by
    have a : t ≤ t ^ 7 := le_self_pow₀ t1 (by norm_num)
    have b : t ≤ t ^ 13 := le_self_pow₀ t1 (by norm_num)
    have : t ^ 7 * t ≤ t ^ 7 * t ^ 13 := mul_le_mul_of_nonneg_left b (by positivity)
    nlinarith [exp_eventually_lem_18.pow, pow_add t 7 13, exp_eventually_lem_18.matrix_linear_mem_of_mvpoly_poly_lem_134]
  have hh : (sum_exists_lem_32 t : ℝ) < t ^ 7 + 1 := Nat.ceil_lt_add_one (by positivity)
  generalize hk : ⌈l⌉₊ = k at lin_indep_exists_lem hl artin_galois_exists_lem_838
  generalize hH : sum_exists_lem_32 t = h at hh ⊢
  have hp : h + 1 + k < p := by
    have : (h : ℝ) + 1 + k < p := by linarith [exp_eventually_lem_18.par.lp]
    exact_mod_cast this
  have linear_recurrence_eq_lem_320 : 3 ≤ k := by
    have : (3 : ℝ) ≤ k := by linarith [pow_pos t0 7]
    exact_mod_cast this
  obtain ⟨hc', hc, hd⟩ := inj_ne_lem_8 (AlgebraicClosure (ZMod p)) hp
  have linear_recurrence_eq_lem_476 : (0 : ℝ) < k := by positivity
  set c' : Fin k → ℤ := fun i => ((i : ℕ) : ℤ) + 1
  set z : Fin k → V.M.F := fun i => q (c' i)
  set g : ℤ → V.M.F := IsConvexMeasureExistsPred82 p c' z
  have hz : ∑ i, norm_integral_eq_of_measurable_lem (z i) = k * ν := by simp [z, fun σ => (lin_indep_exists_lem σ).1]
  have h_step_hyp_49920 : ∀ σ, norm_integral_eq_of_measurable_lem (g σ) = norm_integral_eq_of_measurable_lem (g 0) := fun σ => by
    simp only [g, combinatorics_graph_eq_of_prime_lem_112]
    exact convex_measure_le_lem_3820 p _ _ _ _
  refine ⟨fun σ => (k : ℝ≥0)⁻¹ • g σ, (k : ℝ)⁻¹ * norm_integral_eq_of_measurable_lem (g 0), fun σ => ?_⟩
  obtain ⟨hq, -, hg⟩ := lin_indep_exists_lem σ
  obtain ⟨low, sum_ne_zero_of_abs_lem⟩ := hg (g σ) rfl
  have h_step_hyp_16176 : norm_integral_eq_of_measurable_lem ((k : ℝ≥0)⁻¹ • g σ) = (k : ℝ)⁻¹ * norm_integral_eq_of_measurable_lem (g σ) := by rw [convex_measure_eq_lem_6884]; simp
  have hdist : dist ((k : ℝ≥0)⁻¹ • g σ) (q σ) ≤ 3 / t := by
    have e : q σ = (k : ℝ≥0)⁻¹ • ((k : ℝ≥0) • q σ) := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    rw [e, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    calc ((k : ℝ≥0)⁻¹ : ℝ) * dist (g σ) ((k : ℝ≥0) • q σ) ≤ (k : ℝ)⁻¹ * (3 * l / t) := by
          push_cast; gcongr
      _ = 3 / t * (l / k) := by ring
      _ ≤ 3 / t := mul_le_of_le_one_right (by positivity) ((div_le_one linear_recurrence_eq_lem_476).2 hl)
  refine ⟨by rw [h_step_hyp_16176, h_step_hyp_49920], hdist, fun a ha => ?_⟩
  set G := norm_integral_eq_of_measurable_lem (g σ) with hG
  have MatrixLinearNs1222 : 0 ≤ G := convex_measure_eq_zero_lem_728 _
  rw [← h_step_hyp_49920 σ, ← hG]
  have key : k * ν - G ≤ coreArithmeticDef_1446 η l / (ν - 1) := by
    have MatrixLinearNs766 : 0 ≤ k * ν - G := by linarith [(sum_le_lem_174 p hc' z σ).trans_eq hz]
    have mvpoly_poly_val_iff_lem_2 : ν - (k : ℝ)⁻¹ * G ≤ 3 / t := by
      have := ConvexMeasureNs64.abs_le_lem_786 (q σ) ((k : ℝ≥0)⁻¹ • g σ)
      rw [hq, h_step_hyp_16176, dist_comm] at this
      exact (le_abs_self _).trans (this.trans hdist)
    have matrix_linear_le_lem_2088 : 3 / t ≤ 2 := by rw [div_le_iff₀ t0]; linarith [exp_eventually_lem_18.matrix_linear_mem_of_mvpoly_poly_lem_134]
    have h_le_hyp_10348 : k * (ν - 2) ≤ G := by
      have : k * (ν - (k : ℝ)⁻¹ * G) ≤ k * 2 := mul_le_mul_of_nonneg_left (by linarith) linear_recurrence_eq_lem_476.le
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ linear_recurrence_eq_lem_476.ne', one_mul] at this
      linarith
    rw [le_div_iff₀ (by linarith)]
    have : 2 * k * ((k * ν - G) * (ν - 1)) ≤ 2 * k * coreArithmeticDef_1446 η l := by
      nlinarith [mul_le_mul_of_nonneg_left (show 2 * k * (ν - 1) ≤ k * ν + G by linarith) MatrixLinearNs766]
    exact le_of_mul_le_mul_left this (by positivity)
  have lin_indep_submodule_disjoint_exists_lem : Disjoint (combinatoricsGraphDef_554 (AlgebraicClosure (ZMod p)) (coreArithmeticDef_22 (h + 2))) (combinatoricsGraphDef_554 _ c') := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [combinatoricsGraphDef_554, Finset.mem_image, Finset.mem_univ, true_and] at hx hx'
    obtain ⟨v, rfl⟩ := hx
    obtain ⟨i, e⟩ := hx'
    exact hd i v (OnePoint.coe_injective e)
  have test := Heights.sum_mem_of_disjoint_card_lem p V.mass _ _ lin_indep_submodule_disjoint_exists_lem (by rw [card_ne_lem_36 hc']; exact linear_recurrence_eq_lem_320)
      (IsPrimeExistsPred20 (coreArithmeticDef_22 (h + 2)) a)
    (fun _ => 0) (IsPrimeExistsPred20 c' z)
    (fun v => ⟨combinatorics_graph_eq_zero_lem_320 ha v, FilteredRingGrading.convex_measure_eq_zero_lem_854, combinatorics_graph_eq_zero_lem_320 (fun i => (lin_indep_exists_lem _).2.1) v⟩)
        (k : ℝ≥0)
    (by rw [card_ne_lem_36 hc']; simp) ((σ : AlgebraicClosure (ZMod p)) : OnePoint _)
  have hz' : ∑ v ∈ combinatoricsGraphDef_554 _ c', norm_integral_eq_of_measurable_lem (IsPrimeExistsPred20 c' z v) = k * ν := by
    rw [sum_mem_lem_762 hc', ← hz]
    exact Finset.sum_congr rfl fun i _ => congrArg norm_integral_eq_of_measurable_lem (combinatorics_graph_exists_lem_276 hc' z i)
  simp only [convex_measure_eq_lem_2852, convex_measure_eq_zero_lem_128, Finset.sum_const_zero, add_zero, sum_mem_lem_762 hc,
      combinatorics_graph_exists_lem_276 hc, hz',
    ← combinatorics_graph_eq_of_prime_lem_112] at test
  change ∑ v, (G ^ 2 / ((k : ℝ≥0) : ℝ) - dist (a v) ((k : ℝ≥0)⁻¹ • g (coreArithmeticDef_22 (h + 2) v)) * G) - G *
      (k * ν - G) ≤
    tensorLiouvilleDef_126 (IsConvexMeasureExistsPred82 p (coreArithmeticDef_22 (h + 2)) a σ) (g σ) at test
  change _ ≤ tensorLiouvilleDef_126 (IsConvexMeasureExistsPred82 p (coreArithmeticDef_22 (h + 2)) a σ) ((k : ℝ≥0)⁻¹ • g σ)
  rw [convex_measure_eq_lem_5064]
  have e : ∑ v, (G ^ 2 / ((k : ℝ≥0) : ℝ) - dist (a v) ((k : ℝ≥0)⁻¹ • g (coreArithmeticDef_22 (h + 2) v)) * G) =
      G * ∑ v, ((k : ℝ)⁻¹ * G - dist (a v) ((k : ℝ≥0)⁻¹ • g (coreArithmeticDef_22 (h + 2) v))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
  rw [e] at test
  have main : G * (∑ v, ((k : ℝ)⁻¹ * G - dist (a v) ((k : ℝ≥0)⁻¹ • g (coreArithmeticDef_22 (h + 2) v))) - coreArithmeticDef_1446
      η l / (ν - 1))
      ≤ tensorLiouvilleDef_126 (IsConvexMeasureExistsPred82 p (coreArithmeticDef_22 (h + 2)) a σ) (g σ) := by
    nlinarith [mul_le_mul_of_nonneg_left key MatrixLinearNs1222]
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left main (by positivity)

end Arithmetic2.E.CoreArithmeticNs3914

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3914
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666
open PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64 (coreArithmeticDef_22)

namespace CombinatoricsGraphNs304

variable {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X]

theorem combinatorics_graph_le_lem_1850 (x y : X) : norm_integral_eq_of_measurable_lem x ≤ norm_integral_eq_of_measurable_lem y + dist x y := by
  unfold norm_integral_eq_of_measurable_lem
  linarith [dist_triangle x y 0]

theorem combinatorics_graph_le_lem_1292 (x y : X) : tensorLiouvilleDef_126 x y ≤ norm_integral_eq_of_measurable_lem x * norm_integral_eq_of_measurable_lem y := by
  have h₁ := combinatorics_graph_le_lem_1850 x y
  have h₂ := combinatorics_graph_le_lem_1850 y x
  rw [dist_comm] at h₂
  have h₃ : 0 ≤ (dist x y - (norm_integral_eq_of_measurable_lem x - norm_integral_eq_of_measurable_lem y)) * (dist x y + (norm_integral_eq_of_measurable_lem x - norm_integral_eq_of_measurable_lem y)) :=
    mul_nonneg (by linarith) (by linarith)
  unfold tensorLiouvilleDef_126
  nlinarith

end CombinatoricsGraphNs304

open CombinatoricsGraphNs304 in
theorem combinatorics_graph_eq_lem_894 : CombinatoricsGraphNs304 := by
  intro hT hH p _ _ V n t η l ν r e r₀ q y a σ hR hν hq he core_arithmetic_eq_lem_15176
  obtain ⟨γ, μ, hγ⟩ := hT hR (by linarith) hq
  have h_lt_hyp_462 : (0 : ℝ) < t := by linarith [hR.matrix_linear_mem_of_mvpoly_poly_lem_134]
  have h_step_hyp_30752 : 3 / t ≤ 1 := by rw [div_le_one h_lt_hyp_462]; linarith [hR.matrix_linear_mem_of_mvpoly_poly_lem_134]
  have h_le_hyp_8976 : 0 ≤ 3 / t := by positivity
  have hμ : ν - 3 / t ≤ μ := by
    have h := combinatorics_graph_le_lem_1850 (q σ) (γ σ)
    rw [(hq σ).1, (hγ σ).1, dist_comm] at h
    linarith [(hγ σ).2.1]
  have h_lt_hyp_1674 : 0 < μ := by linarith
  have hS : ∑ v, (μ - dist (a v) (γ (coreArithmeticDef_22 _ v))) - coreArithmeticDef_1446 η l / (ν - 1) ≤
      norm_integral_eq_of_measurable_lem (IsConvexMeasureExistsPred82 p (coreArithmeticDef_22 _) a σ) := by
    have h := ((hγ σ).2.2 a fun v => (core_arithmetic_eq_lem_15176 v).2.2.1).trans (combinatorics_graph_le_lem_1292 _ _)
    rw [(hγ σ).1, mul_comm (norm_integral_eq_of_measurable_lem _)] at h
    exact le_of_mul_le_mul_left h h_lt_hyp_1674
  have coreArithmeticDef_2740 : ∀ v, norm_integral_eq_of_measurable_lem (a v) - μ + dist (a v) (γ (coreArithmeticDef_22 _ v)) ≤
      if (v : ℕ) < 2 then 2 * e + 2 * r₀ else e ^ 2 / ν + 2 * r₀ := by
    intro v
    obtain ⟨hy, polynomial_rings_eq_lem_3176, -, ha⟩ := core_arithmetic_eq_lem_15176 v
    obtain ⟨h_sum_lt_hyp, h_step_hyp_6636, -⟩ := hγ (coreArithmeticDef_22 _ v)
    have matrix_linear_lt_lem_254 := (hq (coreArithmeticDef_22 _ v)).1
    have h_step_hyp_11960 : dist (y v) (γ (coreArithmeticDef_22 _ v)) ≤ e - 1 + 3 / t := by
      linarith [dist_triangle (y v) (q (coreArithmeticDef_22 _ v)) (γ (coreArithmeticDef_22 _ v)),
          dist_comm (q (coreArithmeticDef_22 _ v)) (γ (coreArithmeticDef_22 _ v))]
    have hay := combinatorics_graph_le_lem_1850 (a v) (tendstoCardNcardDef v • y v)
    have h_eq_hyp_6114 := dist_triangle (a v) (tendstoCardNcardDef v • y v) (γ (coreArithmeticDef_22 _ v))
    unfold tendstoCardNcardDef at hay h_eq_hyp_6114 ha
    split_ifs at hay h_eq_hyp_6114 ha ⊢ with matrix_linear_eq_lem_4296
    · rw [one_smul] at hay h_eq_hyp_6114 ha
      have hr := combinatorics_graph_le_lem_1850 (y v) (q (coreArithmeticDef_22 _ v))
      rw [hy, matrix_linear_lt_lem_254] at hr
      rw [hy] at hay
      linarith
    · have h_le_hyp_1738 := hH (γ (coreArithmeticDef_22 _ v)) (y v) e ν (by linarith) (by linarith) (by rw [h_sum_lt_hyp]; linarith)
      rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884, hy] at hay
      rw [hy] at h_le_hyp_1738
      push_cast at hay h_le_hyp_1738
      linarith
  have hsum : ∑ v : Fin (sum_exists_lem_32 t + 2), (norm_integral_eq_of_measurable_lem (a v) - μ + dist (a v) (γ (coreArithmeticDef_22 _ v))) ≤
      2 * (2 * e + 2 * r₀) + sum_exists_lem_32 t * (e ^ 2 / ν + 2 * r₀) := by
    refine (Finset.sum_le_sum fun v _ => coreArithmeticDef_2740 v).trans (le_of_eq ?_)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hsplit : ∑ v, norm_integral_eq_of_measurable_lem (a v) - ∑ v, (μ - dist (a v) (γ (coreArithmeticDef_22 _ v))) =
      ∑ v, (norm_integral_eq_of_measurable_lem (a v) - μ + dist (a v) (γ (coreArithmeticDef_22 _ v))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h_step_hyp_22378 : coreArithmeticDef_262 t η l ν e (2 * r₀) =
      coreArithmeticDef_1446 η l / (ν - 1) + (2 * (2 * e + 2 * r₀) + sum_exists_lem_32 t * (e ^ 2 / ν + 2 * r₀)) := by
    unfold coreArithmeticDef_262
    ring
  rw [h_step_hyp_22378]
  linarith

end Arithmetic2.E.CoreArithmeticNs3914

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3914
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666
open PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64 (coreArithmeticDef_22)

namespace CombinatoricsGraphFieldNs6

section Field
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p]

theorem combinatorics_graph_eq_of_inj_lem_14 {k : ℕ} {c : Fin (k + 2) → ℤ} (hc : Function.Injective fun i => (c i : K))
    (z : Fin (k + 2) → M.F) (hz : ∀ v : Fin (k + 2), 2 ≤ (v : ℕ) → z v = 0) (s : ℤ) :
    IsConvexMeasureExistsPred82 p c z s = z 0 ⊞₂ z 1 := by
  classical
  have convexMeasureDef_462 : ∀ i, (if h : ∃ j, ((c j : K) : OnePoint K) =
      ((c i : K) : OnePoint K) then z h.choose else 0) =
      z i := fun i => by
    have h : ∃ j, ((c j : K) : OnePoint K) = ((c i : K) : OnePoint K) := ⟨i, rfl⟩
    simp only [dite_eq_left h]
    rw [hc (OnePoint.coe_injective h.choose_spec)]
  have ne : ((c 0 : K) : OnePoint K) ≠ ((c 1 : K) : OnePoint K) := fun e => by
    have := hc (OnePoint.coe_injective e)
    simp at this
  unfold IsConvexMeasureExistsPred82
  rw [convex_measure_eq_lem_1262 (N := {((c 0 : K) : OnePoint K), ((c 1 : K) : OnePoint K)}) p]
  · refine Eq.trans ?_ (congrArg₂ (· ⊞₂ ·) (convexMeasureDef_462 0) (convexMeasureDef_462 1))
    convert inj_eq_lem_210 p _ _ ne
  · intro v core_arithmetic_eq_lem_15176
    rcases Finset.mem_insert.1 core_arithmetic_eq_lem_15176 with rfl | core_arithmetic_eq_lem_15176
    · exact Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩
    · rw [Finset.mem_singleton.1 core_arithmetic_eq_lem_15176]
      exact Finset.mem_image.2 ⟨1, Finset.mem_univ _, rfl⟩
  · intro v core_arithmetic_eq_lem_15176 hn
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 core_arithmetic_eq_lem_15176
    rw [convexMeasureDef_462]
    refine hz i ?_
    by_contra hi
    have : i = 0 ∨ i = 1 := by
      simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]
      omega
    rcases this with rfl | rfl <;> simp at hn
end Field

end CombinatoricsGraphFieldNs6

open CombinatoricsGraphFieldNs6 in
theorem combinatorics_graph_eq_lem_996 : CombinatoricsGraphFieldNs6 := by
  intro p _ _ V k z r σ hk hz
  have hc := ConvexMeasureNs64.inj_eq_lem_146 (AlgebraicClosure (ZMod p)) p hk
  let z' : Fin (k + 2) → V.M.F := fun v => if 2 ≤ (v : ℕ) then 0 else z v
  have two : IsConvexMeasureExistsPred82 p (coreArithmeticDef_22 _) z' σ = z 0 ⊞₂ z 1 := by
    rw [combinatorics_graph_eq_of_inj_lem_14 p hc z' (fun v core_arithmetic_eq_lem_15176 => ite_eq_left_iff.2 fun h => absurd core_arithmetic_eq_lem_15176 h) σ]
    simp [z']
  rw [← two]
  refine (sum_le_lem_792 p hc z z' σ).trans ?_
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have log_eventually_lem_8 : ∀ i : Fin k, dist (z i.succ.succ) (z' i.succ.succ) ≤ r := fun i => by
    simp only [z', Fin.val_succ, le_add_iff_nonneg_left, zero_le, ite_true]
    exact hz _ (by simp)
  have sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => log_eventually_lem_8 i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  simp only [z', Fin.val_zero, Fin.val_succ]
  simp only [show ¬ 2 ≤ 0 from by omega, show ¬ 2 ≤ 0 + 1 from by omega, ite_false, dist_self,
                                                                    zero_add]
  exact sum

end Arithmetic2.E.CoreArithmeticNs3914

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3914
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

namespace CoreArithmeticNs3340

theorem core_arithmetic_eq_of_sum_lem_70 (k : ℕ) : ∑ v : Fin (k + 2), (tendstoCardNcardDef v : ℝ) = 2 + k / 2 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [tendstoCardNcardDef, Fin.val_succ]
  ring

end CoreArithmeticNs3340

theorem core_arithmetic_eq_lem_19848 : CoreArithmeticNs3340 := by
  intro K A d C n j s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hs hj h_le_hyp_11480 h_le_hyp_440
  have ok := hs.ok
  obtain ⟨C', rfl, prod_prop_lem⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2242 (C₀ := 10) hA le_rfl 1
      (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  have prod_prop_lem := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1798.1 prod_prop_lem s ok
  have hw := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1798.1 Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3912 s ok
  have h_dvd_hyp_98 := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1798.1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3816 8 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))
    (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))) s ok
  obtain ⟨ht, core_arithmetic_prop_lem_1342, h_le_hyp_4776⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1798.1 Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2518 s ok
  rw [pow_one] at h_dvd_hyp_98
  have hlo : 0 ≤ lo (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam := by linarith [hw.convex_measure_le_lem_1784]
  have e : (zmodDef_76 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam : ℝ) = lo (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam :=
      Real.coe_toNNReal _ hlo
  have matrix_eq_zero_lem_168 : 1 ≤ s.J := by linarith
  obtain ⟨w, hw₀, -, h_step_hyp_26672⟩ := prod_prop_lem U.y₁ U.y₂ _ _ _ _ U.val_fld_1484 U.val_fld_2850 (by linarith) (by linarith)
    (by nlinarith) (by nlinarith)
  set c := zmodDef_76 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam
  have hz := hw₀.smul hA c
  set R := ⌈(c : ℝ) * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s + 1 + (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s + 1) + 1) + 2⌉₊
  have round : ∀ v : Fin (sum_exists_lem_32 (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) + 2), ∃ u, A.ConvexMeasureReductionNs2 u ∧ IsConvexMeasureEqPred84 u 1 R ∧
      d.D u ≤ tendstoCardNcardDef v * (c * (D₁ + D₂ + s.lam ^ (3 * 1 + 2))) ∧ dist u (tendstoCardNcardDef v • c • w) ≤
          2 ∧ |u.integrable_integral_eq_of_tendsto_lem| ≤ 2 := by
    intro v
    have core_arithmetic_eq_lem_15176 : (tendstoCardNcardDef v : ℝ) ≤ 1 := by unfold tendstoCardNcardDef; split_ifs <;> norm_num
    obtain ⟨u, fin, IsConvexMeasureLePred64, hD, sum_ne_zero_of_abs_lem, mean⟩ := (hz.smul hA (tendstoCardNcardDef v)).convex_measure_prop_lem hA one_pos
      (R' := R) (by
        refine le_trans ?_ (Nat.le_ceil _)
        have : 0 ≤ (c : ℝ) * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s + 1 + (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s + 1) + 1) := by positivity
        nlinarith [(tendstoCardNcardDef v).2])
    exact ⟨u, fin, IsConvexMeasureLePred64, hD, by simpa using sum_ne_zero_of_abs_lem, by simpa using mean⟩
  choose u fin IsConvexMeasureLePred64 hD sum_ne_zero_of_abs_lem mean using round
  have h_eq_hyp_8354 : ∀ v, (tendstoCardNcardDef v • U.g v • c • w).integrable_integral_eq_of_tendsto_lem = 0 := fun v => by
    rw [FilteredRingGrading.integral_le_lem_12, (convex_measure_eq_lem_924 _ _).2, hz.mean, mul_zero]
  have h_step_hyp_47996 : ∀ v, dist (U.g v • u v) (tendstoCardNcardDef v • U.g v • c • w) ≤ 2 := fun v => by
    rw [← smul_comm (U.g v) (tendstoCardNcardDef v), _root_.dist_smul]
    exact sum_ne_zero_of_abs_lem v
  refine ⟨fun v => U.g v • c • w, fun v => U.g v • u v, R, norm_integral_eq_of_measurable_lem (c • w), ?_, fun v => ⟨(fin v).matrix_linear_eq_lem_120 _,
    convex_measure_iff_lem_166.1 ((convex_measure_prop_lem_1528 (U.g v)).2 (IsConvexMeasureLePred64 v)), by
      rw [(convex_measure_eq_lem_924 _ _).2]; exact mean v, by
        rw [norm_integral_eq_of_measurable_lem, norm_integral_eq_of_measurable_lem, ← _root_.dist_smul (U.g v) (c • w) 0, convex_measure_eq_zero_lem_972], h_step_hyp_47996 v,
    (abs_le_lem_1176 (convex_measure_eq_lem_2252 A) _ (h_eq_hyp_8354 v)).1.trans (h_step_hyp_47996 v)⟩, ?_, ?_⟩
  · have hc : (c : ℝ) ≤ s.lam := e ▸ hw.lo_le
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    nlinarith
  · calc ∑ v, d.D (U.g v • u v) = ∑ v, d.D (u v) := Finset.sum_congr rfl fun v _ => d.convex_measure_eq_lem_2552 _ (fin v)
      _ ≤ ∑ v, (tendstoCardNcardDef v : ℝ) * (c * (D₁ + D₂ + s.lam ^ (3 * 1 + 2))) :=
          Finset.sum_le_sum fun v _ => hD v
      _ = _ := by
        rw [← Finset.sum_mul, CoreArithmeticNs3340.core_arithmetic_eq_of_sum_lem_70, e, matrix_linear_eq_lem_60]
        push_cast
        ring
  · have hti : lo (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam * s.convexMeasureDef_126 1 ≤ 1 := by
      rw [Sc.convexMeasureDef_126, pow_one, ← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw.lo_le
    refine ((U.core_arithmetic_eq_lem_3856.core_arithmetic_eq_lem_264 U.lift₂).core_arithmetic_eq_lem_264 h_step_hyp_26672).mono le_rfl fun p ⟨⟨h₁, h₂⟩, h₃⟩ v => ?_
    rw [convex_measure_eq_lem_3732]
    refine ConvexMeasureNs64.matrix_linear_le_of_zmod_lem (𝒮 p) hj ⟨zero_le_one, le_rfl⟩ U.val_fld_108 U.val_fld_3066 (fun E E' hE h_exp_le_hyp_114 => ?_) _
        (U.hat p v).1
      (U.hat p v).2
    rw [ConvexMeasureNs64.convexMeasureDef_462, ConvexMeasureIncNs.convex_measure_eq_zero_lem_566, ConvexMeasureIncNs.convex_measure_eq_lem_510, MatrixLinearNs110.convex_measure_eq_lem_6320, CoreArithmeticNs3666.convex_measure_eq_zero_lem, e]
    have h₄ := (dist_triangle _ _ _).trans
        (add_le_add h₃ (convex_measure_eq_lem_7224 _ _ ((𝒮 p).convexMeasureDef_4 ((𝒮 p).T.PolynomialRingsNs2238 j 1 E))
      ((𝒮 p).convexMeasureDef_4 ((𝒮 p).T.G j E'))))
    nlinarith [mul_le_mul_of_nonneg_left h₄ hlo, h₁ E hE, h₂ E' h_exp_le_hyp_114]

end Arithmetic2.E.CoreArithmeticNs3914

end

end
