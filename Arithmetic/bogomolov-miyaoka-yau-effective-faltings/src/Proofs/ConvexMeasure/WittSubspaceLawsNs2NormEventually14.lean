import Proofs.CoreArithmetic.GenusMatrixLinearLe
import Proofs.LinearRecurrence.WittSubspaceLawsNs2DerivSumEq

noncomputable section

namespace Arithmetic2.MilnorWood.WittSubspaceLawsNs2

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open Genus LinearRecurrenceNs130
open Hyperbolic (Space2 matrixNormSumDef)
open Genus LinearRecurrenceNs130
open Hyperbolic (Space2 matrixNormSumDef)

namespace CoreArithmeticNs902

theorem norm_eventually_lem_14 {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (coeff_ne_zero_of_val_lem : ∀ᶠ s in 𝓝[≠] (0 : ℂ), f s ≠ 0) :
    ∃ m : ℕ, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℂ),
      a * ‖s‖ ^ m ≤ ‖f s‖ ∧ ‖f s‖ ≤ b * ‖s‖ ^ m := by
  have hnz : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), f z = 0 := by
    intro h
    obtain ⟨z, hz⟩ := (coeff_ne_zero_of_val_lem.and (nhdsWithin_le_nhds h)).exists
    exact hz.1 hz.2
  obtain ⟨n, u, hu, hu0, hfu⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnz
  have hpos : 0 < ‖u 0‖ := norm_pos_iff.mpr hu0
  have hc := hu.continuousAt.norm
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖u 0‖ / 2 < ‖u z‖ := hc.eventually (lt_mem_nhds (by linarith))
  have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖u z‖ < 2 * ‖u 0‖ := hc.eventually (gt_mem_nhds (by linarith))
  refine ⟨n, ‖u 0‖ / 2, by positivity, 2 * ‖u 0‖, by positivity, ?_⟩
  filter_upwards [hfu, h1, h2] with z hz matrix_linear_eq_lem_13028 hz2
  rw [hz, sub_zero, smul_eq_mul, norm_mul, norm_pow]
  have := pow_nonneg (norm_nonneg z) n
  constructor <;> nlinarith

theorem matrix_linear_exists_of_poly_lem {N : ℕ} (hN : 0 < N) {P : ℂ → Prop} (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), P (s ^ N)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), P t := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h ⊢
  obtain ⟨ε, hε, hP⟩ := h
  refine ⟨ε ^ N, by positivity, fun t ht matrix_linear_exists_lem_1318 => ?_⟩
  obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq t hN
  refine hP ?_ ?_
  · rw [dist_zero_right] at ht ⊢
    rw [norm_pow] at ht
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le hN.ne').mp ht
  · simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at matrix_linear_exists_lem_1318 ⊢
    rintro rfl
    exact matrix_linear_exists_lem_1318 (zero_pow hN.ne')

theorem core_arithmetic_eq_lem_25832 {q : ℝ} (hq : 0 < q) {N : ℕ} (hN : 0 < N) (w m : ℕ) (e : ℤ) :
    (q ^ N) ^ ((w : ℝ) * ((e : ℝ) / N + (m : ℝ) / N)) = (q ^ (e : ℝ) * q ^ m) ^ w := by
  rw [← Real.rpow_natCast_mul hq.le]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have : (N : ℝ) * ((w : ℝ) * ((e : ℝ) / N + (m : ℝ) / N)) = ((e : ℝ) + (m : ℝ)) * (w : ℕ) := by
    field_simp
  rw [this, Real.rpow_mul_natCast hq.le, Real.rpow_add hq, Real.rpow_natCast]

theorem core_arithmetic_eq_lem_1626 {q : ℝ} (hq : 0 < q) {N : ℕ} (hN : 0 < N) (P m : ℕ) (e : ℤ) :
    (q ^ N) ^ (2 * ((P : ℝ) * ((e : ℝ) / N) - (m : ℝ) / N)) * (q ^ m) ^ 2 =
      (q ^ (e : ℝ)) ^ (2 * P) := by
  rw [← Real.rpow_natCast_mul hq.le, ← Real.rpow_mul_natCast hq.le, ← pow_mul,
    ← Real.rpow_natCast q (m * 2), ← Real.rpow_add hq]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  congr 1
  push_cast
  field_simp
  ring

end CoreArithmeticNs902

theorem CoreArithmeticNs902 : IsLinearRecurrenceEqPred56 := by
  intro h_eq_hyp_9156 h_step_hyp_36174 hNB g N e C C' hg hM hC
  obtain ⟨hN, r, hr, hdiff, zmodDef_48, Φ, hcont, hiso⟩ := hM
  set μ : ℂ → ℂˣ := fun s => if h : s = 0 then 1 else Units.mk0 s h ^ e with hμ
  have h_step_hyp_28162 : ∀ s : ℂ, s ≠ 0 → ‖((μ s : ℂˣ) : ℂ)‖ = ‖s‖ ^ (e : ℝ) := by
    intro s hs
    simp only [hμ, hs, ↓reduceDIte, Units.val_zpow_eq_zpow_val, Units.val_mk0, norm_zpow,
      Real.rpow_intCast]
  have val_fld_5594 : C ((0 : ℂ) ^ N) = C 0 := by rw [zero_pow hN.ne']
  have h_step_hyp_47996 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 ∧ ‖s‖ < r := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hr)]
      with s hs hs'
    exact ⟨hs, by simpa using hs'⟩
  have h_step_hyp_44104 : ∀ s : ℂ, s ≠ 0 → ‖s‖ < r → (C (s ^ N)).MatrixLinearNs62 (C' s) (μ s) (Φ s) := by
    intro s hs hsr
    have := hiso (Units.mk0 s hs) hsr
    simpa [hμ, hs] using this
  have hdisc : IsDiffOnDiffExistsPred C' := ⟨r, hr, hdiff, zmodDef_48⟩
  have val_fld_2310 := fun j w => hNB g (fun s => C (s ^ N)) C' μ j w hg hdisc (by
    filter_upwards [h_step_hyp_47996] with s hs
    refine ⟨(hC _).1, (hC _).2.1, (hC _).2.2.1, ?_, Φ s, h_step_hyp_44104 s hs.1 hs.2⟩
    simp only [val_fld_5594]; exact (hC _).2.2.2.1)
  obtain ⟨han, -⟩ := val_fld_2310 0 0
  obtain ⟨m, a, ha, b, hb, hab⟩ := CoreArithmeticNs902.norm_eventually_lem_14 han (by
    obtain ⟨M, hM⟩ := (val_fld_2310 0 0).2
    exact hM.mono fun s hs => hs.1)
  simp only [val_fld_5594] at hab
  have h_step_hyp_22058 : ∀ s, mvpolyPolyMvpolyDef (C' s) (C (s ^ N)) = mvpolyPolyMvpolyDef (C' s) (C 0) := by
    intro s; simp only [mvpolyPolyMvpolyDef, nat_deg_exists_lem_2, (hC (s ^ N)).2.2.2.1]
  have hpos : ∀ s, ∑ a, nat_deg_exists_lem_2 (C (s ^ N)) a = ∑ a, nat_deg_exists_lem_2 (C 0) a := by
    intro s; simp only [nat_deg_exists_lem_2, (hC (s ^ N)).2.2.2.1]
  refine ⟨(m : ℝ) / N, by positivity, fun j w => ?_, ?_⟩
  · obtain ⟨-, M, hM⟩ := val_fld_2310 j w
    refine ⟨M / a ^ w, CoreArithmeticNs902.matrix_linear_exists_of_poly_lem hN ?_⟩
    filter_upwards [hM, h_step_hyp_47996, nhdsWithin_le_nhds hab] with s hs hs' hab'
    simp only [val_fld_5594] at hs
    have hq : 0 < ‖s‖ := norm_pos_iff.mpr hs'.1
    rw [norm_pow, CoreArithmeticNs902.core_arithmetic_eq_lem_25832 hq hN, le_div_iff₀ (by positivity)]
    calc ‖(C (s ^ N)).c j w‖ * (‖s‖ ^ (e : ℝ) * ‖s‖ ^ m) ^ w * a ^ w
        = ‖(C (s ^ N)).c j w‖ * (‖s‖ ^ (e : ℝ) * (a * ‖s‖ ^ m)) ^ w := by ring
      _ ≤ ‖(C (s ^ N)).c j w‖ * (‖s‖ ^ (e : ℝ) * ‖mvpolyPolyMvpolyDef (C' s) (C 0)‖) ^ w := by
          gcongr; exact hab'.1
      _ = ‖(↑(μ s) * mvpolyPolyMvpolyDef (C' s) (C 0)) ^ w * (C (s ^ N)).c j w‖ := by
          rw [norm_mul, norm_pow, norm_mul, h_step_hyp_28162 s hs'.1]; ring
      _ ≤ M := hs.2
  · obtain ⟨c, hc, h_le_hyp_11060⟩ := h_step_hyp_36174 g C' hg hdisc
    refine ⟨c / b ^ 2, by positivity, CoreArithmeticNs902.matrix_linear_exists_of_poly_lem hN ?_⟩
    obtain ⟨-, M, hM⟩ := val_fld_2310 0 0
    filter_upwards [hM, h_step_hyp_47996, nhdsWithin_le_nhds hab, nhdsWithin_le_nhds h_le_hyp_11060]
      with s hs hs' hab' h_le_hyp_13476 H hH
    simp only [val_fld_5594] at hs
    have hq : 0 < ‖s‖ := norm_pos_iff.mpr hs'.1
    have hsr : s ∈ ball (0 : ℂ) r := mem_ball_zero_iff.mpr hs'.2
    have hint' : IsIntegrallyClosed (C' s).ring := by
      have h1 := (hC (s ^ N)).2.2.2.2
      rw [← (h_step_hyp_44104 s hs'.1 hs'.2).2]
      exact @IsIntegrallyClosed.of_equiv _ _ _ _
        ((Φ s).subalgebraMap (C (s ^ N)).ring).toRingEquiv h1
    obtain ⟨H', h_lt_hyp_1960⟩ := (h_eq_hyp_9156 g (C' s) (zmodDef_48 s hsr).2 hint').1
    have heq := (h_eq_hyp_9156 g (C (s ^ N)) (hC _).1 (hC _).2.2.2.2).2 (C' s) (μ s) (Φ s) H H'
      (hC _).2.1 (zmodDef_48 s hsr).2 (h_step_hyp_44104 s hs'.1 hs'.2) hH h_lt_hyp_1960
    rw [h_step_hyp_22058, hpos, h_step_hyp_28162 s hs'.1] at heq
    have hc' := h_le_hyp_13476 H' h_lt_hyp_1960
    have h_lt_hyp_344 : 0 < ‖mvpolyPolyMvpolyDef (C' s) (C 0)‖ := norm_pos_iff.mpr hs.1
    have key := CoreArithmeticNs902.core_arithmetic_eq_lem_1626 hq hN (∑ a, nat_deg_exists_lem_2 (C 0) a) m e
    rw [norm_pow]
    set X := (‖s‖ ^ N) ^ (2 * (((∑ a, nat_deg_exists_lem_2 (C 0) a : ℕ) : ℝ) * ((e : ℝ) / N) - (m : ℝ) / N))
    set Y := ‖s‖ ^ m
    set A2 := (‖s‖ ^ (e : ℝ)) ^ (2 * ∑ a, nat_deg_exists_lem_2 (C 0) a)
    set polynomial_rings_eq_lem := ‖mvpolyPolyMvpolyDef (C' s) (C 0)‖
    have hA : A2 * c ≤ A2 * H'.det.re := mul_le_mul_of_nonneg_left hc' (by positivity)
    have h_le_hyp_3482 : polynomial_rings_eq_lem ^ 2 ≤ (b * Y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hab'.2 2
    have polynomial_rings_eq_lem_496 : b ≠ 0 := hb.ne'
    refine le_of_mul_le_mul_right ?_ (pow_pos h_lt_hyp_344 2)
    calc c / b ^ 2 * X * polynomial_rings_eq_lem ^ 2 ≤ c / b ^ 2 * X * (b * Y) ^ 2 := by gcongr
      _ = c * (X * Y ^ 2) := by field_simp
      _ = A2 * c := by rw [key]; ring
      _ ≤ A2 * H'.det.re := hA
      _ = H.det.re * polynomial_rings_eq_lem ^ 2 := heq.symm

end Arithmetic2.MilnorWood.WittSubspaceLawsNs2
