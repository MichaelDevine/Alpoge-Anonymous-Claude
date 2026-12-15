module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ArtinGaloisEqPart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MonoPart4
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart29
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurablePart6
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart18

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem CombinatoricsGraphNs232.ConvexMeasureNs74.convex_measure_prop_of_prime_lem_18 {w : CombinatoricsGraphNs232} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hab : ∀ P ∈ ω.S, a P = b P) {q : σ → ℕ} [∀ α, NeZero (q α)] {B e : ℝ} (h : w.ConvexMeasureNs74 ω S n a q B e) :
    w.ConvexMeasureNs74 ω S n b q B e := by
  intro X hX
  obtain ⟨y, f, hy, hf, hfe, hd⟩ := h X hX
  exact ⟨y, f, hy, hf, hfe, fun P hP E hE => by rw [← hab P hP]; exact hd P hP E hE⟩

theorem CombinatoricsGraphNs232.ConvexMeasureNs74.mono' {w : CombinatoricsGraphNs232} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ} (h : w.ConvexMeasureNs74 ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') :
    w.ConvexMeasureNs74 ω S n a q B' e' := fun X hX => (h X hX).mono hB he

theorem convex_measure_eq_lem_4668 (g : ℝ → ℝ≥0) (θ : ℝ≥0) :
    (fun i μ => convexMeasureDef_644 g i μ - θ) = convexMeasureDef_644 fun μ => g μ - θ := by
  funext i μ
  by_cases h : i = 0 <;> simp [convexMeasureDef_644, h]

theorem convex_measure_eq_zero_lem_1088 (c : ℝ≥0) (g : ℝ → ℝ≥0) : c • convexMeasureDef_644 g = convexMeasureDef_644 (c • g) := by
  funext i μ
  by_cases h : i = 0 <;> simp [convexMeasureDef_644, h]

theorem convex_measure_eq_lem_144 {η : ℝ} (hη : 0 < η) (x : ℝ) :
    (1 / η).toNNReal * (η * IsConvexMeasureLePred134 η x).toNNReal = (IsConvexMeasureLePred134 η x).toNNReal := by
  rw [← Real.toNNReal_mul (by positivity)]
  congr 1
  field_simp

private theorem convex_measure_eq_of_measurable_log_lem {ω : ConvexMeasureNs10} {S : ℝ} (hS : 1 ≤ S) (diff_on_diff_exists_lem_8 : ∀ P ∈ ω.S, Real.log P ≤ S)
    {g : Nat.Primes → ℝ → ℝ≥0} (hgm : ∀ P ∈ ω.S, Measurable (g P)) (hgb : ∀ P ∈ ω.S, ∀ μ, (g P μ : ℝ) ≤ S) :
    ConvexMeasureShapesNs ω S 1 (fun P (_ : Unit) => convexMeasureDef_644 (g P)) := by
  refine ⟨fun P hP => ⟨fun _ => convex_measure_prop_of_measurable_lem_30 (hgm P hP) ⟨S.toNNReal, fun μ => ?_⟩, fun _ m μ => ?_⟩,
    ?_, fun P hP => ?_⟩
  · exact (Real.le_toNNReal_iff_coe_le (by linarith)).2 (hgb P hP μ)
  · show ((convexMeasureDef_644 (g P) m μ : ℝ≥0) : ℝ) ≤ S
    by_cases h : m = 0
    · simp only [convexMeasureDef_644, h, if_true]
      exact hgb P hP μ
    · simp only [convexMeasureDef_644, h, if_false, Pi.zero_apply, NNReal.coe_zero]
      linarith
  · simp only [Fintype.card_unit, Nat.cast_one]
    exact hS
  · simpa using diff_on_diff_exists_lem_8 P hP

theorem CombinatoricsGraphNs232.convex_measure_prop_of_measurable_log_lem_8 {w : CombinatoricsGraphNs232} {ω : ConvexMeasureNs10} {S G η l : ℝ} (hreg : ConvexMeasureNs2052 ω S G) (hη : 0 < η)
    (h_le_hyp_12678 : η ≤ 1 / 5) (h_mem_hyp_4296 : 1 / η ≤ S) (diff_on_diff_exists_lem_8 : ∀ P ∈ ω.S, Real.log P ≤ S) {q q₁ : ℕ} [NeZero q] [NeZero q₁] (hq : ArtinGaloisNs1154 ω S 1 (fun _ : Unit => q))
    (hq₁ : ArtinGaloisNs1154 ω S 1 (fun _ : Unit => q₁)) (h_step_hyp_62604 : (q : ℝ) * S ^ 20 ≤ q₁) {f : Nat.Primes → ℝ → ℝ≥0}
    (hfm : ∀ P, Measurable (f P)) (hfb : ∀ P μ, (f P μ : ℝ) ≤ 3)
    (hf : ∀ P ∈ ω.S, ∀ μ, f P μ - (2 - η / 2).toNNReal = (η * IsConvexMeasureLePred134 η (μ / l)).toNNReal)
    {B e : ℝ} (hB : B ≤ G) (hB' : B + 2 * S ^ 30 ≤ G) (he : e ≤ 1) (matrix_linear_eq_zero_lem_1192 : e + 2 / S ≤ 1)
    (hce : (1 / η) * (e + 2 / S) ≤ 1)
    (h : w.ConvexMeasureNs74 ω S 1 (fun P (_ : Unit) => convexMeasureDef_644 (f P)) (fun _ => q₁) B e) :
    w.ConvexMeasureNs74 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 fun μ => (IsConvexMeasureLePred134 η (μ / l)).toNNReal)
      (fun _ => q) ((1 / η) * (B + 2 * S ^ 30)) ((1 / η) * (e + 2 / S) + 1 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1
  set θ : ℝ≥0 := (2 - η / 2).toNNReal with hθ
  have h_mem_hyp_2630 : (θ : ℝ) ≤ S := by
    rw [hθ, Real.coe_toNNReal _ (by linarith)]
    linarith
  have hst : ConvexMeasureShapesNs ω S 1 (fun P (_ : Unit) => convexMeasureDef_644 (f P)) :=
    convex_measure_eq_of_measurable_log_lem (by linarith) diff_on_diff_exists_lem_8 (fun P _ => hfm P) (fun P _ μ => (hfb P μ).trans (by linarith))
  have hσ : 2 * (Fintype.card Unit : ℝ) ≤ S := by simp; linarith
  have h1 := h.core_arithmetic_prop_lem_2 hreg hst hσ hq₁ hq (fun _ => h_step_hyp_62604) h_mem_hyp_2630 hB he
  have sumDef_588 : (fun (P : Nat.Primes) (α : Unit) (i : ℕ) (μ : ℝ) => convexMeasureDef_644 (f P) i μ - θ) =
      fun P (_ : Unit) => convexMeasureDef_644 fun μ => f P μ - θ := by
    funext P α
    exact convex_measure_eq_lem_4668 (f P) θ
  rw [sumDef_588] at h1
  have hgt : ∀ P ∈ ω.S, ∀ μ, ((f P μ - θ : ℝ≥0) : ℝ) ≤ η / 2 := by
    intro P hP μ
    rw [hf P hP μ, Real.coe_toNNReal _ (mul_nonneg hη.le (convex_measure_le_lem_3628 hη _))]
    have := convex_measure_le_lem_2146 hη (μ / l)
    nlinarith
  have hst' : ConvexMeasureShapesNs ω S 1 (fun P (_ : Unit) => convexMeasureDef_644 fun μ => f P μ - θ) :=
    convex_measure_eq_of_measurable_log_lem (by linarith) diff_on_diff_exists_lem_8 (fun P _ => (hfm P).sub measurable_const)
      (fun P hP μ => (hgt P hP μ).trans (by linarith))
  set c : ℝ≥0 := (1 / η).toNNReal with hc
  have h_step_hyp_37286 : (c : ℝ) = 1 / η := by rw [hc, Real.coe_toNNReal _ (by positivity)]
  have h_mem_hyp_1054 : (c : ℝ) ≤ S := by rw [h_step_hyp_37286]; exact h_mem_hyp_4296
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : (c • fun (P : Nat.Primes) (_ : Unit) => convexMeasureDef_644 fun μ => f P μ - θ) =
      fun P (_ : Unit) => convexMeasureDef_644 (c • fun μ => f P μ - θ) := by
    funext P α
    simp only [Pi.smul_apply]
    exact convex_measure_eq_zero_lem_1088 c _
  have h_step_hyp_464 : ConvexMeasureShapesNs ω S 1 (c • fun (P : Nat.Primes) (_ : Unit) => convexMeasureDef_644 fun μ => f P μ - θ) := by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_560]
    refine convex_measure_eq_of_measurable_log_lem (by linarith) diff_on_diff_exists_lem_8 (fun P _ => ((hfm P).sub measurable_const).const_smul c) ?_
    intro P hP μ
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    rw [h_step_hyp_37286]
    have := hgt P hP μ
    have h0 : (0 : ℝ) ≤ ((f P μ - θ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    calc 1 / η * ((f P μ - θ : ℝ≥0) : ℝ) ≤ 1 / η * (η / 2) := by gcongr
      _ = 1 / 2 := by field_simp
      _ ≤ S := by linarith
  have h2 := h1.smul hreg hst' h_mem_hyp_1054 h_step_hyp_464 hq hB' matrix_linear_eq_zero_lem_1192 (by rw [h_step_hyp_37286]; exact hce)
  rw [h_step_hyp_37286] at h2
  refine CombinatoricsGraphNs232.ConvexMeasureNs74.convex_measure_prop_of_prime_lem_18 (fun P hP => ?_) h2
  funext α
  simp only [Pi.smul_apply]
  rw [convex_measure_eq_zero_lem_1088]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hf P hP μ, hc]
  exact convex_measure_eq_lem_144 hη _

end AnalyticZeroFree
