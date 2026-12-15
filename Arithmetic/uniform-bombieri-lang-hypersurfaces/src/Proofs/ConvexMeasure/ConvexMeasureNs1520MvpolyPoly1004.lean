import Mathlib

open Metric Set Complex Real intervalIntegral
open scoped ComplexConjugate

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1032.ComplexAnalyticNs162.ConvexMeasureNs1520

variable {k N : ℕ} {ρ : ℝ}

private def mvpolyPolyDef_1004 (a : Fin (N + 1) → Fin k → ℂ) (w : ℂ) (i : Fin k) : ℂ :=
  ∑ n : Fin (N + 1), w ^ (n : ℕ) * a n i

private lemma cont_eq_lem_102 (a : Fin (N + 1) → Fin k → ℂ) (i : Fin k) :
    Continuous fun w => mvpolyPolyDef_1004 a w i :=
  continuous_finsetSum _ fun _ _ => (continuous_pow _).mul continuous_const

private lemma convex_measure_eq_lem_68 (hρ : 0 < ρ) (θ : ℝ) :
    conj (circleMap 0 ρ θ) = (ρ : ℂ) ^ 2 * (circleMap 0 ρ θ)⁻¹ := by
  have coeff_ne_zero_of_val_lem : circleMap 0 ρ θ ≠ 0 := circleMap_ne_center hρ.ne'
  rw [eq_mul_inv_iff_mul_eq₀ coeff_ne_zero_of_val_lem, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    norm_circleMap_zero, abs_of_pos hρ]
  push_cast; ring

private lemma integral_eq_zero_lem_4 (hρ : 0 < ρ) {l : ℤ} (hl : l ≠ 0) :
    ∫ θ in (0 : ℝ)..2 * π, (circleMap 0 ρ θ) ^ l = 0 := by
  have h := circleIntegral.integral_sub_zpow_of_ne (n := l - 1) (by omega) 0 0 ρ
  simp only [circleIntegral, sub_zero, deriv_circleMap] at h
  have e : ∀ θ : ℝ, (circleMap 0 ρ θ * I) • (circleMap 0 ρ θ) ^ (l - 1) =
      I * (circleMap 0 ρ θ) ^ l := by
    intro θ
    have coeff_ne_zero_of_val_lem : circleMap 0 ρ θ ≠ 0 := circleMap_ne_center hρ.ne'
    rw [smul_eq_mul, zpow_sub_one₀ coeff_ne_zero_of_val_lem]
    field_simp
  simp_rw [e, intervalIntegral.integral_const_mul] at h
  exact (mul_eq_zero.1 h).resolve_left I_ne_zero

private lemma integral_eq_lem_162 (hρ : 0 < ρ) (m n : ℕ) :
    ∫ θ in (0 : ℝ)..2 * π, ((circleMap 0 ρ θ) ^ m)⁻¹ * (circleMap 0 ρ θ) ^ n =
      if n = m then 2 * π else 0 := by
  split_ifs with h
  · subst h
    have : ∀ θ : ℝ, ((circleMap 0 ρ θ) ^ n)⁻¹ * (circleMap 0 ρ θ) ^ n = 1 := fun θ =>
      inv_mul_cancel₀ (pow_ne_zero _ (circleMap_ne_center hρ.ne'))
    simp_rw [this]; simp
  · have e : ∀ θ : ℝ, ((circleMap 0 ρ θ) ^ m)⁻¹ * (circleMap 0 ρ θ) ^ n =
        (circleMap 0 ρ θ) ^ ((n : ℤ) - m) := by
      intro θ
      have coeff_ne_zero_of_val_lem : circleMap 0 ρ θ ≠ 0 := circleMap_ne_center hρ.ne'
      rw [zpow_sub₀ coeff_ne_zero_of_val_lem, zpow_natCast, zpow_natCast]; ring
    simp_rw [e]
    exact integral_eq_zero_lem_4 hρ (by omega)

private lemma sum_integral_prop_of_cont_lem (hρ : 0 < ρ) (a : Fin (N + 1) → Fin k → ℂ)
    (f : ℝ → Fin k → ℂ) (hf : Continuous f) :
    ∫ θ in (0 : ℝ)..2 * π, ∑ i, conj (mvpolyPolyDef_1004 a (circleMap 0 ρ θ) i) * f θ i =
      ∑ m : Fin (N + 1), ∑ i, conj (a m i) * (ρ : ℂ) ^ (2 * (m : ℕ)) *
        ∫ θ in (0 : ℝ)..2 * π, ((circleMap 0 ρ θ) ^ (m : ℕ))⁻¹ * f θ i := by
  have key : ∀ θ : ℝ, ∑ i, conj (mvpolyPolyDef_1004 a (circleMap 0 ρ θ) i) * f θ i =
      ∑ m : Fin (N + 1), ∑ i, conj (a m i) * (ρ : ℂ) ^ (2 * (m : ℕ)) *
        (((circleMap 0 ρ θ) ^ (m : ℕ))⁻¹ * f θ i) := by
    intro θ
    simp only [mvpolyPolyDef_1004, map_sum, map_mul, map_pow, convex_measure_eq_lem_68 hρ, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, ← pow_mul, inv_pow]; ring
  have hc : ∀ (m : ℕ) i, Continuous fun θ => ((circleMap 0 ρ θ) ^ m)⁻¹ * f θ i := fun m i =>
    (((continuous_circleMap 0 ρ).pow m).inv₀ fun θ =>
      pow_ne_zero _ (circleMap_ne_center hρ.ne')).mul ((continuous_apply i).comp hf)
  simp_rw [key]
  rw [intervalIntegral.integral_finsetSum fun m _ => ?_]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [intervalIntegral.integral_finsetSum fun i _ => ?_]
    · exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_const_mul _ _
    · exact (continuous_const.mul (hc m i)).intervalIntegrable _ _
  · exact (continuous_finsetSum _ fun i _ => continuous_const.mul (hc m i)).intervalIntegrable _ _

private lemma integral_eq_lem_292 (hρ : 0 < ρ) (a : Fin (N + 1) → Fin k → ℂ)
    (m : Fin (N + 1)) (i : Fin k) :
    ∫ θ in (0 : ℝ)..2 * π, ((circleMap 0 ρ θ) ^ (m : ℕ))⁻¹ * mvpolyPolyDef_1004 a (circleMap 0 ρ θ) i =
      2 * π * a m i := by
  simp only [mvpolyPolyDef_1004, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum fun n _ => ?_]
  · have : ∀ n : Fin (N + 1), ∫ θ in (0 : ℝ)..2 * π,
        ((circleMap 0 ρ θ) ^ (m : ℕ))⁻¹ * ((circleMap 0 ρ θ) ^ (n : ℕ) * a n i) =
          (if n = m then 2 * π else 0) * a n i := by
      intro n
      simp_rw [← mul_assoc]
      rw [intervalIntegral.integral_mul_const, integral_eq_lem_162 hρ]
      simp [Fin.val_inj]
    rw [Finset.sum_congr rfl fun n _ => this n,
      Finset.sum_eq_single m (fun b _ hb => by simp [hb]) (by simp)]
    simp
  · exact (((((continuous_circleMap 0 ρ).pow _).inv₀ fun θ =>
      pow_ne_zero _ (circleMap_ne_center hρ.ne')).mul
        (((continuous_circleMap 0 ρ).pow _).mul continuous_const))).intervalIntegrable _ _

private lemma norm_sum_le_lem_96 {q : ℝ} (polynomial_rings_eq_lem_1442 : 0 ≤ q) (x y : Fin k → ℂ)
    (h : ∑ i, ‖y i‖ ^ 2 ≤ q ^ 2 * ∑ i, ‖x i‖ ^ 2) :
    ‖∑ i, conj (x i) * y i‖ ≤ q * ∑ i, ‖x i‖ ^ 2 := by
  have hx0 : 0 ≤ ∑ i, ‖x i‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  calc ‖∑ i, conj (x i) * y i‖ ≤ ∑ i, ‖x i‖ * ‖y i‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
        rw [norm_mul, Complex.norm_conj]
    _ ≤ √(∑ i, ‖x i‖ ^ 2) * √(∑ i, ‖y i‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ √(∑ i, ‖x i‖ ^ 2) * (q * √(∑ i, ‖x i‖ ^ 2)) := by
        gcongr
        calc √(∑ i, ‖y i‖ ^ 2) ≤ √(q ^ 2 * ∑ i, ‖x i‖ ^ 2) := Real.sqrt_le_sqrt h
          _ = q * √(∑ i, ‖x i‖ ^ 2) := by rw [Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq polynomial_rings_eq_lem_1442]
    _ = q * ∑ i, ‖x i‖ ^ 2 := by
        rw [mul_left_comm, Real.mul_self_sqrt hx0]

private noncomputable def convexMeasureDef_826 (G : ℂ → Fin k → Fin k → ℂ) (c ρ : ℝ) (a : Fin (N + 1) → Fin k → ℂ) (θ : ℝ)
    (i : Fin k) : ℂ :=
  (c : ℂ) * ∑ j, G (circleMap 0 ρ θ) i j * mvpolyPolyDef_1004 a (circleMap 0 ρ θ) j

private noncomputable def diffHasDerivDerivDef (G : ℂ → Fin k → Fin k → ℂ) (c ρ : ℝ) (a : Fin (N + 1) → Fin k → ℂ)
    (m : Fin (N + 1)) (i : Fin k) : ℂ :=
  ∫ θ in (0 : ℝ)..2 * π, ((circleMap 0 ρ θ) ^ (m : ℕ))⁻¹ * convexMeasureDef_826 G c ρ a θ i

variable {G : ℂ → Fin k → Fin k → ℂ} {c q : ℝ}

private lemma cont_prop_lem_4 (h_cont_hyp_150 : Continuous fun θ => G (circleMap 0 ρ θ))
    (a : Fin (N + 1) → Fin k → ℂ) : Continuous (convexMeasureDef_826 G c ρ a) :=
  continuous_pi fun i => continuous_const.mul (continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp ((continuous_apply i).comp h_cont_hyp_150)).mul
      ((cont_eq_lem_102 a j).comp (continuous_circleMap 0 ρ)))

private lemma cont_eq_lem_98 (hρ : 0 < ρ)
    (h_cont_hyp_150 : Continuous fun θ => G (circleMap 0 ρ θ)) (a : Fin (N + 1) → Fin k → ℂ) (m : ℕ)
    (i : Fin k) : Continuous fun θ => ((circleMap 0 ρ θ) ^ m)⁻¹ * convexMeasureDef_826 G c ρ a θ i :=
  (((continuous_circleMap 0 ρ).pow m).inv₀ fun _ =>
    pow_ne_zero _ (circleMap_ne_center hρ.ne')).mul ((continuous_apply i).comp (cont_prop_lem_4 h_cont_hyp_150 a))

private lemma convex_measure_eq_of_cont_lem_16 (hρ : 0 < ρ) (h_cont_hyp_150 : Continuous fun θ => G (circleMap 0 ρ θ))
    (a b : Fin (N + 1) → Fin k → ℂ) (m : Fin (N + 1)) (i : Fin k) :
    diffHasDerivDerivDef G c ρ (a + b) m i = diffHasDerivDerivDef G c ρ a m i + diffHasDerivDerivDef G c ρ b m i := by
  unfold diffHasDerivDerivDef
  rw [← intervalIntegral.integral_add
    ((cont_eq_lem_98 hρ h_cont_hyp_150 a m i).intervalIntegrable _ _)
    ((cont_eq_lem_98 hρ h_cont_hyp_150 b m i).intervalIntegrable _ _)]
  congr 1; funext θ
  simp only [convexMeasureDef_826, mvpolyPolyDef_1004, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma convex_measure_eq_lem_1780 (s : ℂ) (a : Fin (N + 1) → Fin k → ℂ) (m : Fin (N + 1)) (i : Fin k) :
    diffHasDerivDerivDef G c ρ (s • a) m i = s * diffHasDerivDerivDef G c ρ a m i := by
  unfold diffHasDerivDerivDef
  rw [← intervalIntegral.integral_const_mul]
  congr 1; funext θ
  simp only [convexMeasureDef_826, mvpolyPolyDef_1004, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun n _ => ?_
  ring

private lemma norm_sum_le_of_cont_lem (hρ : 0 < ρ) (polynomial_rings_eq_lem_1442 : 0 ≤ q) (h_cont_hyp_150 : Continuous fun θ => G (circleMap 0 ρ θ))
    (hcon : ∀ z ∈ sphere (0 : ℂ) ρ, ∀ ξ : Fin k → ℂ,
      ∑ i, ‖ξ i - ∑ j, (c : ℂ) * G z i j * ξ j‖ ^ 2 ≤ q ^ 2 * ∑ i, ‖ξ i‖ ^ 2)
    (a : Fin (N + 1) → Fin k → ℂ) :
    (1 - q) * (2 * π * ∑ m : Fin (N + 1), ∑ i, ‖a m i‖ ^ 2 * ρ ^ (2 * (m : ℕ))) ≤
      (∑ m : Fin (N + 1), ∑ i, conj (a m i) * (ρ : ℂ) ^ (2 * (m : ℕ)) *
        diffHasDerivDerivDef G c ρ a m i).re := by
  set S := ∑ m : Fin (N + 1), ∑ i, ‖a m i‖ ^ 2 * ρ ^ (2 * (m : ℕ)) with hS
  set p : ℝ → Fin k → ℂ := fun θ i => mvpolyPolyDef_1004 a (circleMap 0 ρ θ) i with hp
  have hpc : Continuous p :=
    continuous_pi fun i => (cont_eq_lem_102 a i).comp (continuous_circleMap 0 ρ)
  have hFc : Continuous (convexMeasureDef_826 G c ρ a) := cont_prop_lem_4 h_cont_hyp_150 a
  have hP : ∫ θ in (0 : ℝ)..2 * π, ∑ i, conj (p θ i) * p θ i = ((2 * π * S : ℝ) : ℂ) := by
    rw [sum_integral_prop_of_cont_lem hρ a p hpc]
    simp only [hp, integral_eq_lem_292 hρ a]
    rw [hS]; push_cast
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    have := Complex.conj_mul' (a m i)
    linear_combination ((2 : ℂ) * π * (ρ : ℂ) ^ (2 * (m : ℕ))) * this
  have hQ : ∫ θ in (0 : ℝ)..2 * π, ∑ i, conj (p θ i) * convexMeasureDef_826 G c ρ a θ i =
      ∑ m : Fin (N + 1), ∑ i, conj (a m i) * (ρ : ℂ) ^ (2 * (m : ℕ)) * diffHasDerivDerivDef G c ρ a m i :=
    sum_integral_prop_of_cont_lem hρ a _ hFc
  have h_integrable_hyp_90 : Continuous fun θ => ∑ i, conj (p θ i) * p θ i :=
    continuous_finsetSum _ fun i _ =>
      (Complex.continuous_conj.comp ((continuous_apply i).comp hpc)).mul ((continuous_apply i).comp hpc)
  have h_integrable_hyp_38 : Continuous fun θ => ∑ i, conj (p θ i) * convexMeasureDef_826 G c ρ a θ i :=
    continuous_finsetSum _ fun i _ =>
      (Complex.continuous_conj.comp ((continuous_apply i).comp hpc)).mul ((continuous_apply i).comp hFc)
  have hA : ∫ θ in (0 : ℝ)..2 * π, ∑ i, conj (p θ i) * (p θ i - convexMeasureDef_826 G c ρ a θ i) =
      ((2 * π * S : ℝ) : ℂ) - ∑ m : Fin (N + 1), ∑ i, conj (a m i) * (ρ : ℂ) ^ (2 * (m : ℕ)) *
        diffHasDerivDerivDef G c ρ a m i := by
    rw [← hP, ← hQ, ← intervalIntegral.integral_sub (h_integrable_hyp_90.intervalIntegrable _ _)
      (h_integrable_hyp_38.intervalIntegrable _ _)]
    congr 1; funext θ
    simp only [mul_sub, Finset.sum_sub_distrib]
  have matrix_linear_exists_lem_288 : ∀ θ : ℝ, ‖∑ i, conj (p θ i) * (p θ i - convexMeasureDef_826 G c ρ a θ i)‖ ≤
      q * ∑ i, ‖p θ i‖ ^ 2 := by
    intro θ
    refine norm_sum_le_lem_96 polynomial_rings_eq_lem_1442 (p θ) (fun i => p θ i - convexMeasureDef_826 G c ρ a θ i) ?_
    have e : ∀ i, p θ i - convexMeasureDef_826 G c ρ a θ i =
        p θ i - ∑ j, (c : ℂ) * G (circleMap 0 ρ θ) i j * p θ j := fun i => by
      simp only [convexMeasureDef_826, Finset.mul_sum, mul_assoc, hp]
    simp only [e]
    exact hcon _ (circleMap_mem_sphere 0 hρ.le θ) (p θ)
  have h_eq_hyp_6764 : ∫ θ in (0 : ℝ)..2 * π, ∑ i, ‖p θ i‖ ^ 2 = 2 * π * S := by
    apply Complex.ofReal_injective
    rw [← intervalIntegral.integral_ofReal, ← hP]
    congr 1; funext θ
    push_cast
    exact Finset.sum_congr rfl fun i _ => (Complex.conj_mul' (p θ i)).symm
  have h_cont_hyp : Continuous fun θ => ∑ i, ‖p θ i‖ ^ 2 :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hpc).norm.pow 2
  have h_cont_hyp_152 : Continuous fun θ => ‖∑ i, conj (p θ i) * (p θ i - convexMeasureDef_826 G c ρ a θ i)‖ :=
    (continuous_finsetSum _ fun i _ =>
      (Complex.continuous_conj.comp ((continuous_apply i).comp hpc)).mul
        (((continuous_apply i).comp hpc).sub ((continuous_apply i).comp hFc))).norm
  have hnorm : ‖∫ θ in (0 : ℝ)..2 * π, ∑ i, conj (p θ i) * (p θ i - convexMeasureDef_826 G c ρ a θ i)‖ ≤
      q * (2 * π * S) := by
    refine (intervalIntegral.norm_integral_le_integral_norm (by positivity)).trans ?_
    refine (intervalIntegral.integral_mono_on (by positivity) (h_cont_hyp_152.intervalIntegrable _ _)
      ((show Continuous fun θ => q * ∑ i, ‖p θ i‖ ^ 2 from
        continuous_const.mul h_cont_hyp).intervalIntegrable _ _) fun θ _ => matrix_linear_exists_lem_288 θ).trans_eq ?_
    rw [intervalIntegral.integral_const_mul, h_eq_hyp_6764]
  have core_arithmetic_eq_of_has_deriv_lem_2 := Complex.re_le_norm
    (∫ θ in (0 : ℝ)..2 * π, ∑ i, conj (p θ i) * (p θ i - convexMeasureDef_826 G c ρ a θ i))
  rw [hA, Complex.sub_re, Complex.ofReal_re] at core_arithmetic_eq_of_has_deriv_lem_2
  rw [hA] at hnorm
  linarith

theorem norm_sum_le_of_cont_lem_2 {k : ℕ} {G : ℂ → Fin k → Fin k → ℂ} {c ρ q : ℝ} (hρ : 0 < ρ) (polynomial_rings_eq_lem_1442 : 0 ≤ q)
    (hq : q < 1) (hG : ContinuousOn G (sphere 0 ρ))
    (hcon : ∀ z ∈ sphere (0 : ℂ) ρ, ∀ ξ : Fin k → ℂ,
      ∑ i, ‖ξ i - ∑ j, (c : ℂ) * G z i j * ξ j‖ ^ 2 ≤ q ^ 2 * ∑ i, ‖ξ i‖ ^ 2)
    (e : Fin k → ℂ) (N : ℕ) :
    ∃ a : ℕ → Fin k → ℂ,
      (∑ n ∈ Finset.range (N + 1), ∑ i, ‖a n i‖ ^ 2 * ρ ^ (2 * n)) ≤ (∑ i, ‖e i‖ ^ 2) / (1 - q) ^ 2 ∧
      ∀ m ≤ N, (∮ z in C(0, ρ), (z ^ (m + 1))⁻¹ •
        (fun i => (c : ℂ) * ∑ j, G z i j * ∑ n ∈ Finset.range (N + 1), z ^ n * a n j)) =
          if m = 0 then (2 * π * I) • e else 0 := by
  classical
  have h_cont_hyp_150 : Continuous fun θ => G (circleMap 0 ρ θ) :=
    hG.comp_continuous (continuous_circleMap 0 ρ) fun θ => circleMap_mem_sphere 0 hρ.le θ
  let L : (Fin (N + 1) → Fin k → ℂ) →ₗ[ℂ] (Fin (N + 1) → Fin k → ℂ) :=
    { toFun := fun a => diffHasDerivDerivDef G c ρ a
      map_add' := fun a b => by funext m i; exact convex_measure_eq_of_cont_lem_16 hρ h_cont_hyp_150 a b m i
      map_smul' := fun s a => by funext m i; exact convex_measure_eq_lem_1780 s a m i }
  have polynomial_rings_eq_lem_774 : 0 < 1 - q := by linarith
  have hS0 : ∀ a : Fin (N + 1) → Fin k → ℂ,
      0 ≤ ∑ m : Fin (N + 1), ∑ i, ‖a m i‖ ^ 2 * ρ ^ (2 * (m : ℕ)) :=
    fun a => Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun i _ => by positivity
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    have h := norm_sum_le_of_cont_lem hρ polynomial_rings_eq_lem_1442 h_cont_hyp_150 hcon a
    have h0 : diffHasDerivDerivDef G c ρ a = 0 := ha
    simp only [h0, Pi.zero_apply, mul_zero, Finset.sum_const_zero, Complex.zero_re] at h
    have hS : ∑ m : Fin (N + 1), ∑ i, ‖a m i‖ ^ 2 * ρ ^ (2 * (m : ℕ)) = 0 := by
      have := hS0 a
      have hπ := Real.pi_pos
      by_contra coeff_ne_zero_of_val_lem
      have hpos : 0 < ∑ m : Fin (N + 1), ∑ i, ‖a m i‖ ^ 2 * ρ ^ (2 * (m : ℕ)) :=
        lt_of_le_of_ne this (Ne.symm coeff_ne_zero_of_val_lem)
      have : 0 < (1 - q) * (2 * π * ∑ m : Fin (N + 1), ∑ i, ‖a m i‖ ^ 2 * ρ ^ (2 * (m : ℕ))) := by
        positivity
      linarith
    funext m i
    have hm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun m _ => Finset.sum_nonneg fun i _ => by positivity)).1 hS m (Finset.mem_univ _)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 hm i
      (Finset.mem_univ _)
    have h_le_hyp_9262 : 0 < ρ ^ (2 * (m : ℕ)) := by positivity
    have : ‖a m i‖ ^ 2 = 0 := by
      rcases mul_eq_zero.1 hi with h | h
      · exact h
      · exact absurd h h_le_hyp_9262.ne'
    simpa using this
  set E : Fin (N + 1) → Fin k → ℂ :=
    fun m => if (m : ℕ) = 0 then ((2 * π : ℝ) : ℂ) • e else 0 with hE
  obtain ⟨a, ha⟩ := (LinearMap.injective_iff_surjective.1 hinj) E
  have ha' : diffHasDerivDerivDef G c ρ a = E := ha
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ (z : ℂ) (j : Fin k), ∑ n ∈ Finset.range (N + 1),
      z ^ n * (if h : n < N + 1 then a ⟨n, h⟩ j else 0) = mvpolyPolyDef_1004 a z j := by
    intro z j
    rw [Finset.sum_range]
    unfold mvpolyPolyDef_1004
    exact Finset.sum_congr rfl fun x _ => by simp [x.is_lt]
  refine ⟨fun n i => if h : n < N + 1 then a ⟨n, h⟩ i else 0, ?_, ?_⟩
  · rw [Finset.sum_range (fun n => ∑ i, ‖(if h : n < N + 1 then a ⟨n, h⟩ i else 0)‖ ^ 2 * ρ ^ (2 * n))]
    simp only [Fin.is_lt, dite_true, Fin.eta]
    set S := ∑ m : Fin (N + 1), ∑ i, ‖a m i‖ ^ 2 * ρ ^ (2 * (m : ℕ)) with h_step_hyp_43226
    set T := ∑ i, ‖a 0 i‖ ^ 2 with h_step_hyp_60652
    set E2 := ∑ i, ‖e i‖ ^ 2 with h_step_hyp_27428
    have h := norm_sum_le_of_cont_lem hρ polynomial_rings_eq_lem_1442 h_cont_hyp_150 hcon a
    rw [ha'] at h
    have hsum : (∑ m : Fin (N + 1), ∑ i, conj (a m i) * (ρ : ℂ) ^ (2 * (m : ℕ)) * E m i) =
        ∑ i, conj (a 0 i) * (((2 * π : ℝ) : ℂ) * e i) := by
      rw [Finset.sum_eq_single (0 : Fin (N + 1))]
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp [hE]
      · intro b _ hb
        have : (b : ℕ) ≠ 0 := fun h => hb (Fin.ext h)
        simp [hE, hb]
      · simp
    rw [hsum] at h
    have hT : ‖∑ i, conj (a 0 i) * (((2 * π : ℝ) : ℂ) * e i)‖ ≤ 2 * π * (√T * √E2) := by
      calc ‖∑ i, conj (a 0 i) * (((2 * π : ℝ) : ℂ) * e i)‖
          ≤ ∑ i, ‖a 0 i‖ * (2 * π * ‖e i‖) := by
            refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
            rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg
              (by positivity)]
        _ = 2 * π * ∑ i, ‖a 0 i‖ * ‖e i‖ := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ 2 * π * (√T * √E2) := by
            gcongr
            exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    have hTS : T ≤ S := by
      have := Finset.single_le_sum (f := fun m : Fin (N + 1) => ∑ i, ‖a m i‖ ^ 2 * ρ ^ (2 * (m : ℕ)))
        (fun m _ => Finset.sum_nonneg fun i _ => by positivity) (Finset.mem_univ 0)
      simpa using this
    have core_arithmetic_eq_of_has_deriv_lem_2 := Complex.re_le_norm (∑ i, conj (a 0 i) * (((2 * π : ℝ) : ℂ) * e i))
    have h_eq_hyp_1326 : (1 - q) * S ≤ √S * √E2 := by
      have h1 : (1 - q) * (2 * π * S) ≤ 2 * π * (√T * √E2) := by linarith
      have h2 : √T ≤ √S := Real.sqrt_le_sqrt hTS
      have h3 : 0 ≤ √E2 := Real.sqrt_nonneg _
      have hπ := Real.pi_pos
      have h4 : (1 - q) * S ≤ √T * √E2 := by nlinarith
      nlinarith
    have hS : 0 ≤ S := hS0 a
    have val_fld_1674 : 0 ≤ E2 := Finset.sum_nonneg fun i _ => by positivity
    rw [le_div_iff₀ (by positivity)]
    rcases hS.eq_or_lt with h0 | hpos
    · rw [← h0]; simpa using val_fld_1674
    · have hsS := Real.sq_sqrt hS
      have h_le_hyp_566 := Real.sq_sqrt val_fld_1674
      have hx : 0 < √S := Real.sqrt_pos.2 hpos
      have h5 : (1 - q) * √S ≤ √E2 := by
        have : (1 - q) * √S * √S ≤ √E2 * √S := by nlinarith
        exact le_of_mul_le_mul_right this hx
      have core_arithmetic_eq_lem_23628 : ((1 - q) * √S) ^ 2 ≤ (√E2) ^ 2 := by
        have : 0 ≤ (1 - q) * √S := by positivity
        gcongr
      nlinarith
  · intro m hm
    simp_rw [matrix_linear_eq_of_mvpoly_poly_lem_444]
    ext i
    have coeff_ne_zero_of_val_lem : ∀ θ : ℝ, circleMap 0 ρ θ ≠ 0 := fun θ => circleMap_ne_center hρ.ne'
    have hφ : (fun θ : ℝ => deriv (circleMap 0 ρ) θ • ((circleMap 0 ρ θ ^ (m + 1))⁻¹ •
        fun i => (c : ℂ) * ∑ j, G (circleMap 0 ρ θ) i j * mvpolyPolyDef_1004 a (circleMap 0 ρ θ) j)) =
        fun θ i => I * (((circleMap 0 ρ θ) ^ m)⁻¹ * convexMeasureDef_826 G c ρ a θ i) := by
      funext θ i
      simp only [deriv_circleMap, Pi.smul_apply, smul_eq_mul, convexMeasureDef_826]
      rw [pow_succ, mul_inv]
      field_simp [coeff_ne_zero_of_val_lem θ]
    have hcont : Continuous fun θ : ℝ => fun i => I * (((circleMap 0 ρ θ) ^ m)⁻¹ * convexMeasureDef_826 G c ρ a θ i) :=
      continuous_pi fun i => continuous_const.mul (cont_eq_lem_98 hρ h_cont_hyp_150 a m i)
    have hcomp : (∮ z in C(0, ρ), (z ^ (m + 1))⁻¹ •
        fun i => (c : ℂ) * ∑ j, G z i j * mvpolyPolyDef_1004 a z j) i =
        ∫ θ in (0 : ℝ)..2 * π, I * (((circleMap 0 ρ θ) ^ m)⁻¹ * convexMeasureDef_826 G c ρ a θ i) := by
      rw [circleIntegral, hφ]
      exact ((ContinuousLinearMap.proj i : (Fin k → ℂ) →L[ℂ] ℂ).intervalIntegral_comp_comm
        (hcont.intervalIntegrable _ _)).symm
    rw [hcomp, intervalIntegral.integral_const_mul]
    have h_step_hyp_7254 : ∫ θ in (0 : ℝ)..2 * π, ((circleMap 0 ρ θ) ^ m)⁻¹ * convexMeasureDef_826 G c ρ a θ i =
        E ⟨m, by omega⟩ i := by
      rw [← ha']; rfl
    rw [h_step_hyp_7254, hE]
    by_cases h0 : m = 0
    · simp [h0]; ring
    · simp [h0]

end Arithmetic2.Hyperbolic.ConvexMeasureNs1032.ComplexAnalyticNs162.ConvexMeasureNs1520
