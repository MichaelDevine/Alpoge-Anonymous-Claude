import Proofs.CoreArithmetic.CoreArithmeticNs3914PrimeCoreArithmetic50
import Proofs.ConvexMeasure.HeightsSumMemDisjointPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure14Part2
import Proofs.MatrixLinear.ConvexMeasureNs64MatrixLinearLePart2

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

private theorem combinatorics_graph_eq_of_prime_lem_112 [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (z : Fin k → M.F)
    (s : ℤ) : IsConvexMeasureExistsPred82 p c z s = convexMeasureDef_844 p (combinatoricsGraphDef_554 K c) (IsPrimeExistsPred20 c z) ((s : K) : OnePoint K) := rfl

private theorem combinatorics_graph_eq_zero_lem_320 {z : Fin k → M.F} (hz : ∀ i, (z i).integrable_integral_eq_of_tendsto_lem = 0) (v : OnePoint K) :
    (IsPrimeExistsPred20 c z v).integrable_integral_eq_of_tendsto_lem = 0 := by
  unfold IsPrimeExistsPred20
  split_ifs
  · exact hz _
  · exact FilteredRingGrading.convex_measure_eq_zero_lem_854

variable (hc : Function.Injective fun i => (c i : K))
include hc

private theorem combinatorics_graph_exists_lem_276 (z : Fin k → M.F) (i : Fin k) : IsPrimeExistsPred20 c z ((c i : K) : OnePoint K) = z i := by
  have h : ∃ i', ((c i' : K) : OnePoint K) = ((c i : K) : OnePoint K) := ⟨i, rfl⟩
  rw [IsPrimeExistsPred20, dite_eq_left h, hc (OnePoint.coe_injective h.choose_spec)]

private theorem sum_mem_lem_762 {A : Type} [AddCommMonoid A] (f : OnePoint K → A) :
    ∑ v ∈ combinatoricsGraphDef_554 K c, f v = ∑ i, f ((c i : K) : OnePoint K) := by
  classical
  exact Finset.sum_image fun _ _ _ _ e => hc (OnePoint.coe_injective e)

private theorem card_ne_lem_36 : (combinatoricsGraphDef_554 K c).card = k := by
  classical
  rw [combinatoricsGraphDef_554, Finset.card_image_of_injective _ fun _ _ e => hc (OnePoint.coe_injective e), Finset.card_univ,
    Fintype.card_fin]
end CombinatoricsGraphNs822

private theorem combinatorics_graph_ne_lem_52 {K : Type} [Ring K] {p : ℕ} [CharP K p] {a b : ℤ} (h0 : a < b) (hp : b - a < p) :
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
      ∀ (i : Fin k) (v : Fin (h + 2)), ((((i : ℕ) : ℤ) + 1 : ℤ) : K) ≠ ((coreArithmeticDef_22 (h + 2) v : ℤ) : K) := by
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
  have test := Heights.sum_mem_of_disjoint_card_lem p V.mass _ _ lin_indep_submodule_disjoint_exists_lem (by rw [card_ne_lem_36 hc']; exact linear_recurrence_eq_lem_320) (IsPrimeExistsPred20 (coreArithmeticDef_22 (h + 2)) a)
    (fun _ => 0) (IsPrimeExistsPred20 c' z)
    (fun v => ⟨combinatorics_graph_eq_zero_lem_320 ha v, FilteredRingGrading.convex_measure_eq_zero_lem_854, combinatorics_graph_eq_zero_lem_320 (fun i => (lin_indep_exists_lem _).2.1) v⟩) (k : ℝ≥0)
    (by rw [card_ne_lem_36 hc']; simp) ((σ : AlgebraicClosure (ZMod p)) : OnePoint _)
  have hz' : ∑ v ∈ combinatoricsGraphDef_554 _ c', norm_integral_eq_of_measurable_lem (IsPrimeExistsPred20 c' z v) = k * ν := by
    rw [sum_mem_lem_762 hc', ← hz]
    exact Finset.sum_congr rfl fun i _ => congrArg norm_integral_eq_of_measurable_lem (combinatorics_graph_exists_lem_276 hc' z i)
  simp only [convex_measure_eq_lem_2852, convex_measure_eq_zero_lem_128, Finset.sum_const_zero, add_zero, sum_mem_lem_762 hc, combinatorics_graph_exists_lem_276 hc, hz',
    ← combinatorics_graph_eq_of_prime_lem_112] at test
  change ∑ v, (G ^ 2 / ((k : ℝ≥0) : ℝ) - dist (a v) ((k : ℝ≥0)⁻¹ • g (coreArithmeticDef_22 (h + 2) v)) * G) - G * (k * ν - G) ≤
    tensorLiouvilleDef_126 (IsConvexMeasureExistsPred82 p (coreArithmeticDef_22 (h + 2)) a σ) (g σ) at test
  change _ ≤ tensorLiouvilleDef_126 (IsConvexMeasureExistsPred82 p (coreArithmeticDef_22 (h + 2)) a σ) ((k : ℝ≥0)⁻¹ • g σ)
  rw [convex_measure_eq_lem_5064]
  have e : ∑ v, (G ^ 2 / ((k : ℝ≥0) : ℝ) - dist (a v) ((k : ℝ≥0)⁻¹ • g (coreArithmeticDef_22 (h + 2) v)) * G) =
      G * ∑ v, ((k : ℝ)⁻¹ * G - dist (a v) ((k : ℝ≥0)⁻¹ • g (coreArithmeticDef_22 (h + 2) v))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
  rw [e] at test
  have main : G * (∑ v, ((k : ℝ)⁻¹ * G - dist (a v) ((k : ℝ≥0)⁻¹ • g (coreArithmeticDef_22 (h + 2) v))) - coreArithmeticDef_1446 η l / (ν - 1))
      ≤ tensorLiouvilleDef_126 (IsConvexMeasureExistsPred82 p (coreArithmeticDef_22 (h + 2)) a σ) (g σ) := by
    nlinarith [mul_le_mul_of_nonneg_left key MatrixLinearNs1222]
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left main (by positivity)

end Arithmetic2.E.CoreArithmeticNs3914
