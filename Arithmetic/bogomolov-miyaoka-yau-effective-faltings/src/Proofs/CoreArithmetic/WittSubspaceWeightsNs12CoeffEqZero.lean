import Proofs.CoreArithmetic.CoreArithmeticNs588AbelianHeights36

noncomputable section

open scoped LaurentSeries
open Metric Filter Topology

namespace Arithmetic2.MilnorWood.WittSubspaceWeightsNs4.ConvexMeasureNs1032.CoreArithmeticNs1096.WittSubspaceWeightsNs12

open Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.CoreArithmeticNs2700.CoreArithmeticNs588

private lemma coeff_eq_zero_lem_178 (p : PowerSeries ℂ) {n : ℤ} (hn : n < 0) :
    (HahnSeries.ofPowerSeries ℤ ℂ p).coeff n = 0 := by
  rw [HahnSeries.ofPowerSeries_apply]
  refine HahnSeries.embDomain_of_notMem_range ?_
  rintro ⟨m, hm⟩
  have : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  simp only [Nat.castOrderEmbedding_apply] at hm
  omega

private lemma coeff_eq_zero_lem_340 (p : PowerSeries ℂ) (s : ℂ) :
    ∀ n ∉ Set.range ((↑) : ℕ → ℤ), (HahnSeries.ofPowerSeries ℤ ℂ p).coeff n * s ^ n = 0 := by
  intro n hn
  have hneg : n < 0 := by
    by_contra h
    exact hn ⟨n.toNat, Int.toNat_of_nonneg (not_lt.mp h)⟩
  rw [coeff_eq_zero_lem_178 p hneg, zero_mul]

private lemma norm_eq_lem_252 {a : ℕ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (ha : Summable fun n => a n * (ρ : ℂ) ^ n) {z : ℂ} (hz : ‖z‖ < ρ) :
    Summable fun n => ‖a n * z ^ n‖ := by
  obtain ⟨C, hC⟩ := (ha.tendsto_atTop_zero.norm.bddAbove_range)
  have hC' : ∀ n, ‖a n‖ * ρ ^ n ≤ C := fun n => by
    have := hC ⟨n, rfl⟩
    simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ.le] using this
  have hq : 0 ≤ ‖z‖ / ρ := div_nonneg (norm_nonneg _) hρ.le
  have polynomial_rings_eq_lem_774 : ‖z‖ / ρ < 1 := (div_lt_one hρ).mpr hz
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((summable_geometric_of_lt_one hq polynomial_rings_eq_lem_774).mul_left C)
  rw [norm_mul, norm_pow, div_pow, ← mul_div_assoc]
  rw [le_div_iff₀ (pow_pos hρ n)]
  calc ‖a n‖ * ‖z‖ ^ n * ρ ^ n = (‖a n‖ * ρ ^ n) * ‖z‖ ^ n := by ring
    _ ≤ C * ‖z‖ ^ n := mul_le_mul_of_nonneg_right (hC' n) (pow_nonneg (norm_nonneg _) n)

theorem norm_ne_zero_of_diff_on_diff_lem {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) :
    ∃ P : ℂ⸨X⸩, P ∈ coreArithmeticDef_76 ∧ (∀ n < 0, P.coeff n = 0) ∧
      ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → abelianHeightsDef_36 P s = g s := by
  set a : ℕ → ℂ := fun n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0 with ha
  have hsum : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n => a n * z ^ n) (g z) := by
    intro z hz
    have := Complex.hasSum_taylorSeries_on_ball hg (mem_ball_zero_iff.mpr hz)
    convert this using 1
    funext n
    simp only [ha, sub_zero, smul_eq_mul]
    ring
  have habs : ∀ z : ℂ, ‖z‖ < 1 → Summable fun n => ‖a n * z ^ n‖ := by
    intro z hz
    have hρ : 0 < (‖z‖ + 1) / 2 := by positivity
    have h_le_hyp_10326 : (‖z‖ + 1) / 2 < 1 := by linarith
    have h_norm_hyp_176 : ‖(((‖z‖ + 1) / 2 : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hρ.le]
      exact h_le_hyp_10326
    exact norm_eq_lem_252 hρ (hsum _ h_norm_hyp_176).summable (by linarith)
  set P : ℂ⸨X⸩ := HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk a) with hP
  have hcomp : ∀ s : ℂ, ((fun n : ℤ => P.coeff n * s ^ n) ∘ ((↑) : ℕ → ℤ)) = fun n => a n * s ^ n := by
    intro s
    funext n
    simp [hP, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
  have witt_subspace_eq_zero_lem_174 := coeff_eq_zero_lem_340 (PowerSeries.mk a)
  refine ⟨P, fun s _ hs1 => ?_, fun n hn => coeff_eq_zero_lem_178 _ hn, fun s _ hs1 => ?_⟩
  · have hz : ∀ n ∉ Set.range ((↑) : ℕ → ℤ), ‖P.coeff n * s ^ n‖ = 0 := fun n hn => by
      rw [witt_subspace_eq_zero_lem_174 s n hn, norm_zero]
    rw [← Nat.cast_injective.summable_iff hz]
    have : ((fun n : ℤ => ‖P.coeff n * s ^ n‖) ∘ ((↑) : ℕ → ℤ)) = fun n => ‖a n * s ^ n‖ := by
      funext n
      exact congrArg norm (congrFun (hcomp s) n)
    rw [this]
    exact habs s hs1
  · have h := hsum s hs1
    rw [← hcomp s, Nat.cast_injective.hasSum_iff (witt_subspace_eq_zero_lem_174 s)] at h
    exact h.tsum_eq

end Arithmetic2.MilnorWood.WittSubspaceWeightsNs4.ConvexMeasureNs1032.CoreArithmeticNs1096.WittSubspaceWeightsNs12
