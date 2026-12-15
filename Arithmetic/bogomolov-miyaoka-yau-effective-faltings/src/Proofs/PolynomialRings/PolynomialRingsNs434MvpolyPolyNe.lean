import Proofs.PolynomialRings.PolynomialRingsNs434ExpLe170

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116.PolynomialRingsNs434
open Hyperbolic (Space2 matrixNormSumDef)

variable {X : Type} [TopologicalSpace X] {C : MatrixLinearNs626 X 1}

theorem mvpoly_poly_ne_zero_lem_120 {Δ : MvPolynomial (Fin 1) ℂ} {r : ℝ}
    (hr : ∀ b : ℂ, MvPolynomial.eval (fun _ => b) Δ = 0 → ‖b‖ + r < r⁻¹ ∧
      ∀ b' : ℂ, MvPolynomial.eval (fun _ => b') Δ = 0 → b' ≠ b → 2 * r < ‖b' - b‖)
    {b : Option ℂ} (hb : ∀ c, b = some c → MvPolynomial.eval (fun _ => c) Δ = 0) {t : ℂ} (ht : t ∈ IsNormAbsNeZeroPred2 1 r) :
    MvPolynomial.eval (fun _ => convexMeasureDef_864 b 1 t) Δ ≠ 0 := by
  intro h0
  obtain ⟨matrix_linear_exists_lem_1318, ht⟩ := ht
  rw [pow_one] at ht
  have hpos := norm_pos_iff.2 matrix_linear_exists_lem_1318
  cases b with
  | none =>
    have h1 := (hr _ h0).1
    simp only [convexMeasureDef_864, Option.elim, pow_one, norm_inv] at h1
    have h2 := inv_strictAnti₀ hpos ht
    linarith
  | some c =>
    have h1 := (hr c (hb c rfl)).2 _ h0 (by simpa [convexMeasureDef_864] using matrix_linear_exists_lem_1318)
    simp only [convexMeasureDef_864, Option.elim, pow_one, add_sub_cancel_left] at h1
    linarith

theorem polynomial_rings_mem_of_mvpoly_poly_lem_54 (pd : ComplexAnalyticNs68) (hC : C.IsMvpolyPolyAbsNeZeroPred2) (b : Option ℂ) {r : ℝ} (hr : 0 < r)
    (hΔ : ∀ t ∈ IsNormAbsNeZeroPred2 1 r, MvPolynomial.eval (fun _ => convexMeasureDef_864 b 1 t) C.Δ ≠ 0) :
    ∃ (k : ℕ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X), (∀ i, 0 < e i ∧ ContinuousOn (σ i) (IsNormAbsNeZeroPred2 (e i) r) ∧
      ∀ s ∈ IsNormAbsNeZeroPred2 (e i) r, σ i s ∈ C.Ω ∧ C.p (σ i s) 0 = convexMeasureDef_864 b (e i) s) ∧
      ∀ x ∈ C.Ω, wittSubspaceDef_16 b (C.p x 0) ∈ IsNormAbsNeZeroPred2 1 r →
        ∃! z : Fin k × ℂ, z.2 ∈ IsNormAbsNeZeroPred2 (e z.1) r ∧ σ z.1 z.2 = x := by
  have hd : IsNormAbsNeZeroPred2 1 r = ball 0 r \ {0} := by
    ext t
    simp [IsNormAbsNeZeroPred2, and_comm]
  obtain ⟨k, e, σ, h1, h2⟩ := pd C.Ω (fun x => wittSubspaceDef_16 b (C.p x 0)) r hr (polynomial_rings_eq_of_mvpoly_poly_lem_320 hC b hΔ)
    fun t _ => by
      refine Finite.of_finite_image ((hC.2.2.2 fun _ => convexMeasureDef_864 b 1 t).subset ?_) Subtype.val_injective.injOn
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨x.2, ?_⟩
      rw [mem_preimage, mem_singleton_iff, ← PolynomialRingsNs84.mvpoly_poly_abs_ne_zero_lem_20 (C.p x),
        (abs_iff_lem_72 b 1 _ t).1 (hx.trans (pow_one t).symm)]
  refine ⟨k, e, fun i s => σ i s, fun i => ⟨(h1 i).1, continuous_subtype_val.comp_continuousOn (h1 i).2.1,
    fun s hs => ⟨(σ i s).2, (abs_iff_lem_72 b _ _ s).1 ((h1 i).2.2 s hs)⟩⟩, fun x hx hc => ?_⟩
  simpa only [Subtype.ext_iff] using h2 ⟨x, hx⟩ (hd ▸ hc)

theorem polynomial_rings_prop_lem_2008 {ι κ : Type} {β : ι → Option ℂ} {e : ι → ℕ} {σ : ι → ℂ → X} {r : ℝ}
    (h : C.IsConvexMeasurePropPred2 β e σ r) (ε : κ ≃ ι) : C.IsConvexMeasurePropPred2 (β ∘ ε) (e ∘ ε) (σ ∘ ε) r := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨h0, h1, fun i => h2 (ε i), fun x hx hc => ?_⟩
  exact ((ε.prodCongr (Equiv.refl ℂ)).existsUnique_congr fun _ => Iff.rfl).2 (h3 x hx hc)

end Arithmetic2.MilnorWood.MatrixLinearNs116.PolynomialRingsNs434
