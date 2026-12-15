import Proofs.TensorLiouville.CoreArithmeticNs3214Det6
set_option autoImplicit false

noncomputable section
open Filter Topology Metric Complex
open Matrix hiding vec
open scoped ContDiff
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214

namespace ProjectiveVarieties.CoreArithmeticNs3214
namespace PolynomialRingsNs1568
variable {n : ℕ} {Y Z Y₀ Z₀ : MatrixLinearNs2890 n}

theorem core_arithmetic_iff_lem_574 {Φ : Z₀.M ≃ₜ Z.M} {c : ComplexAnalyticNs64 n Z.M} {x : Z₀.M} : x ∈ (abs_le_of_sum_lem Φ c).source ↔ Φ x ∈ c.source := by
  simp [abs_le_of_sum_lem]
theorem core_arithmetic_eq_lem_6498 (Φ : Z₀.M ≃ₜ Z.M) (c : ComplexAnalyticNs64 n Z.M) (x : Z₀.M) : abs_le_of_sum_lem Φ c x = c (Φ x) := rfl
theorem up {π : Y.M → Z.M} {π₀ : Y₀.M → Z₀.M} {Φ : Z₀.M ≃ₜ Z.M} {Ψ : Y₀.M ≃ₜ Y.M} (h : ∀ y, π (Ψ y) = Φ (π₀ y))
    {c' : ComplexAnalyticNs64 n Y.M} {c : ComplexAnalyticNs64 n Z.M} (u : CoreArithmeticNs3786 π c' c) : CoreArithmeticNs3786 π₀ (abs_le_of_sum_lem Ψ c') (abs_le_of_sum_lem Φ c) := fun y hy => by
  have := u _ (core_arithmetic_iff_lem_574.1 hy)
  rw [h] at this
  exact ⟨core_arithmetic_iff_lem_574.2 this.1, this.2⟩
theorem core_arithmetic_eq_lem_17996 (C : CoreArithmeticNs3562) {a : ℕ} {Γ : Z.M → ℂ} {π : Y.M → Z.M} {Ω : Y.M → ℂ} (IsNormLePred22 : AbelianHeightsNs8 a Z Γ Y π Ω)
    {c' : ComplexAnalyticNs64 n Y.M} {c : ComplexAnalyticNs64 n Z.M} (u : CoreArithmeticNs3786 π c' c) {z : E n} (hz : z ∈ c'.target) : convexMeasureDef_610 Y.g c' z = convexMeasureDef_610 Z.g c z := by
  obtain ⟨-, e, t, -⟩ := ((C n a Z Γ Y π Ω IsNormLePred22).2.2.2.1 c' c u).2.1 z hz
  unfold convexMeasureDef_610
  rw [IsNormLePred22.g, e, t]
theorem tensorLiouvilleDef_76 (C : CoreArithmeticNs3562) {a : ℕ} {Γ : Z.M → ℂ} {π : Y.M → Z.M} {Ω : Y.M → ℂ} (IsNormLePred22 : AbelianHeightsNs8 a Z Γ Y π Ω)
    {c' : ComplexAnalyticNs64 n Y.M} {c : ComplexAnalyticNs64 n Z.M} (u : CoreArithmeticNs3786 π c' c) {y : Y.M} (hy : y ∈ c'.source) {θ : E n → Fin n → ℂ}
    (p : IsConvexMeasureEventuallyPred24 (convexMeasureDef_610 Z.g c) θ (c (π y))) : IsConvexMeasureEventuallyPred24 (convexMeasureDef_610 Y.g c') θ (c' y) := by
  rw [← (u y hy).2] at p
  unfold IsConvexMeasureEventuallyPred24 at p ⊢
  filter_upwards [p, c'.open_target.mem_nhds (c'.map_source hy)] with z core_arithmetic_eq_zero_lem_70 hz
  rw [core_arithmetic_eq_lem_17996 C IsNormLePred22 u hz]
  exact core_arithmetic_eq_zero_lem_70

theorem polynomial_rings_prop_lem_2038 (C : CoreArithmeticNs3562) : IsTensorLiouvilleExistsPred58 := by
  intro n a Z Γ Y π Ω IsNormLePred22 Z₀ Γ₀ Y₀ π₀ Ω₀ Φ Ψ h_step_hyp_9956 h
  obtain ⟨-, -, ex, L, -⟩ := C n a Z Γ Y π Ω IsNormLePred22
  obtain ⟨-, -, h_ne_zero_hyp_126, L₀, -⟩ := C n a Z₀ Γ₀ Y₀ π₀ Ω₀ h_step_hyp_9956
  refine ⟨fun b z => (L₀ _ _ (up h (IsNormLePred22.artin_galois_eq_lem_7100 z))).1 (b (π z)), fun ⟨η, hη⟩ => ⟨η ∘ π₀, fun y => ?_⟩, fun μ μ₀ l y => ?_⟩
  · obtain ⟨c₀, c, val_fld_6330, θ, ψ, h₀, h₁, m₀, m₁, p₀, p₁, ev⟩ := hη (π₀ y)
    rw [← h] at m₁ p₁
    obtain ⟨h_step_hyp_55408, n₀, u₀⟩ := h_ne_zero_hyp_126 c₀ y m₀
    obtain ⟨c', n₁, u₁⟩ := ex c (Ψ y) m₁
    refine ⟨h_step_hyp_55408, c', val_fld_6330, θ, ψ, (L₀ _ _ u₀).1 h₀, (L _ _ u₁).1 h₁, n₀, n₁, tensorLiouvilleDef_76 C h_step_hyp_9956 u₀ n₀ p₀, tensorLiouvilleDef_76 C IsNormLePred22 u₁ n₁ p₁, ?_⟩
    rw [← (u₀ y n₀).2] at ev
    have nb := h_step_hyp_55408.open_target.mem_nhds (h_step_hyp_55408.map_source n₀)
    have t : Tendsto (fun z => Ψ (h_step_hyp_55408.symm z)) (𝓝 (h_step_hyp_55408 y)) (𝓝 (Ψ y)) :=
      (Ψ.continuous.tendsto y).comp (h_step_hyp_55408.tendsto_symm n₀)
    have e : (abs_le_of_sum_lem Ψ c' ∘ h_step_hyp_55408.symm) =ᶠ[𝓝 (h_step_hyp_55408 y)] (abs_le_of_sum_lem Φ c ∘ c₀.symm) := by
      filter_upwards [nb, t.eventually (c'.open_source.mem_nhds n₁)] with z hz hz'
      change c' (Ψ (h_step_hyp_55408.symm z)) = c (Φ (c₀.symm z))
      rw [(u₁ _ hz').2, h, ((L₀ _ _ u₀).2.1 z hz).2.1]
    filter_upwards [ev, nb, e.eventuallyEq_nhds] with z ⟨s, q⟩ hz complexAnalyticDef_58
    obtain ⟨-, e1, e2, -⟩ := (L₀ _ _ u₀).2.1 z hz
    have matrix_linear_eq_lem_9940 : convexMeasureDef_870 (η ∘ π₀) h_step_hyp_55408 z = convexMeasureDef_870 η c₀ z := by
      unfold convexMeasureDef_870
      rw [Function.comp_apply, e1, e2]
    have matrix_linear_eq_lem_662 : c' (Ψ (h_step_hyp_55408.symm z)) = c (Φ (c₀.symm z)) := complexAnalyticDef_58.self_of_nhds
    have matrix_linear_eq_lem_8308 : mvpoly_poly_eq_lem_4 h_step_hyp_55408 (abs_le_of_sum_lem Ψ c') z = mvpoly_poly_eq_lem_4 c₀ (abs_le_of_sum_lem Φ c) z := complexAnalyticDef_58.fderiv_eq
    rw [matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308]
    exact ⟨s, q⟩
  · obtain ⟨c, W, l₁, l₀⟩ := l (π₀ y)
    rw [← h] at l₁
    obtain ⟨c', n₁, u₁⟩ := ex c (Ψ y) l₁.2.1
    exact ⟨c', W, (L _ _ u₁).2.2 μ W _ n₁ l₁, (L₀ _ _ (up h u₁)).2.2 μ₀ W y (core_arithmetic_iff_lem_574.2 n₁) l₀⟩
end PolynomialRingsNs1568

theorem core_arithmetic_eq_lem_20530 : PolynomialRingsNs32 → CoreArithmeticNs3562 → IsTensorLiouvilleExistsPred58 := fun _ C => PolynomialRingsNs1568.polynomial_rings_prop_lem_2038 C

end ProjectiveVarieties.CoreArithmeticNs3214
