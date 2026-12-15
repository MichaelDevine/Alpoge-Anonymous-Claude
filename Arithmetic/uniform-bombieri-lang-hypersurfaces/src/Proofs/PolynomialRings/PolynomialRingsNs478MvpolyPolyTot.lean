import Proofs.PolynomialRings.MatrixLinearNs116PolynomialArtinGaloisEq
import Proofs.PolynomialRings.PolynomialRingsNs84CompactMvpolyPoly
import Proofs.ConvexMeasure.PolynomialRingsNs478ConvexMeasureDiff

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116.PolynomialRingsNs478
open Hyperbolic (Space2 matrixNormSumDef)

theorem mvpoly_poly_tot_deg_eventually_lem (Δ : MvPolynomial (Fin 1) ℂ) {b : Option ℂ}
    (hb : ∀ c, b = some c → MvPolynomial.eval (fun _ => c) Δ = 0) {e : ℕ} (he : 0 < e) :
    ∃ c : ℝ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖MvPolynomial.eval (fun _ => convexMeasureDef_864 b e s) Δ‖ ≤
      c * ‖s‖ * (1 + ‖convexMeasureDef_864 b e s‖ ^ 2) ^ (Δ.totalDegree + 1) := by
  cases b with
  | none =>
    obtain ⟨C, hC, h⟩ := exp_norm_le_of_mvpoly_poly_lem Δ
    refine ⟨C, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds (0 : ℂ) one_pos)]
      with s hs hs₁
    have hs₀ : 0 < ‖s‖ := norm_pos_iff.2 hs
    have h₁ : 1 ≤ ‖s‖ * ‖convexMeasureDef_864 none e s‖ := by
      change 1 ≤ ‖s‖ * ‖(s ^ e)⁻¹‖
      rw [norm_inv, norm_pow, ← div_eq_mul_inv, one_le_div (pow_pos hs₀ e)]
      exact pow_le_of_le_one hs₀.le (mem_closedBall_zero_iff.1 hs₁) he.ne'
    have h₂ : 1 ≤ ‖s‖ * (1 + ‖convexMeasureDef_864 none e s‖ ^ 2) :=
      h₁.trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖convexMeasureDef_864 none e s‖ - 1)]) hs₀.le)
    have h₃ := h fun _ => convexMeasureDef_864 none e s
    rw [PolynomialRingsNs84.euclid_norm_eq_lem_4] at h₃
    refine h₃.trans ?_
    calc _ = C * (1 + ‖convexMeasureDef_864 none e s‖ ^ 2) ^ Δ.totalDegree * 1 := (mul_one _).symm
      _ ≤ C * (1 + ‖convexMeasureDef_864 none e s‖ ^ 2) ^ Δ.totalDegree * (‖s‖ * (1 + ‖convexMeasureDef_864 none e s‖ ^ 2)) := by gcongr
      _ = _ := by ring
  | some c =>
    have hd : DifferentiableAt ℂ (fun s : ℂ => MvPolynomial.eval (fun _ => c + s ^ e) Δ) 0 :=
      (mvpoly_poly_eq_lem_712 Δ _).comp 0 (f := fun (s : ℂ) (_ : Fin 1) => c + s ^ e) (by fun_prop)
    obtain ⟨C, hC, h⟩ := hd.isBigO_sub.exists_pos
    refine ⟨C, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds h.bound] with s hs
    simp only [zero_pow he.ne', add_zero, hb c rfl, sub_zero] at hs
    refine hs.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ?_))
    exact le_add_of_nonneg_right (by positivity)

theorem polynomial_rings_prop_lem_1292 (sh : IsMvpolyPolyDerivNeZeroPred) {X : Type} [TopologicalSpace X] {C : MatrixLinearNs626 X 1}
    (hC : C.IsMvpolyPolyAbsNeZeroPred2) {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r : ℝ}
    (h : C.IsConvexMeasurePropPred2 β e σ r) {f : X → ℂ} (hf : C.ComplexAnalyticNs154 f) (hm : ∀ i, MeromorphicAt (f ∘ σ i) 0) : C.MatrixLinearNs1264 f := by
  obtain ⟨N, hN⟩ := (eventually_all.2 fun i => norm_eventually_lem_6 (hm i)).exists
  have hp : ContinuousOn C.p C.Ω := (sh 1 X C hC).1
  have hρ : Continuous (artin_galois_eq_lem_56 C.Δ) :=
    (mvpoly_poly_eq_lem_712 C.Δ).continuous.norm.div ((continuous_const.add cont_eq_lem_56).pow _)
      fun ξ => (pow_pos (cont_lt_lem_10 ξ) _).ne'
  have hG : ContinuousOn (fun x => artin_galois_eq_lem_56 C.Δ (C.p x) ^ N * ‖f x‖) C.Ω :=
    ((hρ.comp_continuousOn hp).pow N).mul ((sh 1 X C hC).2.2.2.2.2.1 f hf).norm
  obtain ⟨c, hc⟩ := PolynomialRingsNs84.polynomial_rings_exists_of_cont_lem_2 sh hC h hG fun i => by
    obtain ⟨he, hβ, -⟩ := h.2.2.1 i
    obtain ⟨a, ha⟩ := mvpoly_poly_tot_deg_eventually_lem C.Δ hβ he
    obtain ⟨b, hb⟩ := hN i
    refine ⟨|a| ^ N * b, ?_⟩
    filter_upwards [ha, hb, PolynomialRingsNs84.norm_eventually_lem_4 he h.1] with s hsa finrank_le_lem_260 hs
    have h₁ : artin_galois_eq_lem_56 C.Δ (C.p (σ i s)) ≤ |a| * ‖s‖ := by
      rw [PolynomialRingsNs84.convex_measure_eq_lem_422 h i hs, artin_galois_eq_lem_56, div_le_iff₀ (pow_pos (cont_lt_lem_10 _) _), PolynomialRingsNs84.euclid_norm_eq_lem_4]
      refine hsa.trans ?_
      gcongr
      exact le_abs_self a
    calc _ ≤ (|a| * ‖s‖) ^ N * ‖f (σ i s)‖ := by
          gcongr
          exact mvpoly_poly_iff_lem_110 _ _
      _ = |a| ^ N * (‖s‖ ^ N * ‖(f ∘ σ i) s‖) := by rw [mul_pow, mul_assoc, Function.comp_apply]
      _ ≤ _ := by gcongr
  exact polynomial_rings_prop_of_norm_lem_6 hf hc

end Arithmetic2.MilnorWood.MatrixLinearNs116.PolynomialRingsNs478
