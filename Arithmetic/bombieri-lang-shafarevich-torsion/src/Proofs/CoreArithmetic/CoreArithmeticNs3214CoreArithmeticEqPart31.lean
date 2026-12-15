import Proofs.TensorLiouville.CoreArithmeticNs3214Det6
import Proofs.CoreArithmetic.CoreArithmeticNs1616SchemesCurvesMvpoly

set_option autoImplicit false

open Filter Topology Set

namespace ProjectiveVarieties.CoreArithmeticNs3214
namespace CoreArithmeticNs1616
variable {n a : ℕ} {Z : MatrixLinearNs2890 n} {Γ : Z.M → ℂ}

theorem nz (hP : IsDetExistsPred36) (h : IsTensorLiouvilleExistsPred8 a Z Γ) {c : ComplexAnalyticNs64 n Z.M} (hc : IsDiffMemPred c) {x : Z.M} (hx : x ∈ c.source) :
    (matrix_linear_eq_lem_128 (toP c (c x))).det ≠ 0 := fun h0 =>
  ((hP n a Z Γ h).1 c x hc hx).2.1 (by rw [detDef_6, h0, zero_pow h.1.ne', zero_mul])

theorem core_arithmetic_eq_lem_236 (hP : IsDetExistsPred36) (h : IsTensorLiouvilleExistsPred8 a Z Γ) {c : ComplexAnalyticNs64 n Z.M} (hc : IsDiffMemPred c) {x : Z.M} (hx : x ∈ c.source) {ζ : ℂ}
    (hζ : ζ ^ a = Γ x) : ∃ (V : Set Z.M) (s : Z.M → ℂ), IsOpen V ∧ x ∈ V ∧ s x = ζ ∧ (∀ x', s x' ^ a = Γ x') ∧
      (∀ x' ∈ V, ContinuousAt (fun x'' => (matrix_linear_eq_lem_128 (toP (chartAt (E n) x') (chartAt (E n) x' x''))).det * s x'') x') ∧
      IsMatrixLinearEventuallyPred26 (detDef_4 s c) (c x) := by
  classical
  have L := (hP n a Z Γ h).1
  obtain ⟨r, abelianHeightsDef_526, matrixLinearDef_284, IsMvpolyPolyCoeffEventuallyPred⟩ := (L c x hc hx).2.2.2 ((matrix_linear_eq_lem_128 (toP c (c x))).det * ζ)
    (by rw [mul_pow, hζ, detDef_6, c.left_inv hx])
  have rh' : ∀ᶠ z in 𝓝 (c x), DifferentiableAt ℂ r z := matrixLinearDef_284
  have hsrc : ∀ᶠ x' in 𝓝 x, x' ∈ c.source := c.open_source.mem_nhds hx
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ x' in 𝓝 x, x' ∈ c.source ∧ DifferentiableAt ℂ r (c x') ∧ r (c x') ^ a = detDef_6 a Γ c (c x') :=
    hsrc.and ((c.continuousAt hx).eventually (rh'.and IsMvpolyPolyCoeffEventuallyPred))
  obtain ⟨V, hV, hVo, hVx⟩ := eventually_nhds_iff.1 matrix_linear_eq_of_mvpoly_poly_lem_12
  choose ρ hρ using fun x' => IsAlgClosed.exists_pow_nat_eq (Γ x') h.1
  obtain ⟨s, hs1, det_eq_lem_132⟩ : ∃ s : Z.M → ℂ, (∀ x' ∈ V, s x' = r (c x') / (matrix_linear_eq_lem_128 (toP c (c x'))).det) ∧
      ∀ x', x' ∉ V → s x' = ρ x' :=
    ⟨fun x' => if x' ∈ V then r (c x') / (matrix_linear_eq_lem_128 (toP c (c x'))).det else ρ x', fun x' h' => if_pos h',
      fun x' h' => if_neg h'⟩
  have hs : ∀ x' ∈ V, (matrix_linear_eq_lem_128 (toP c (c x'))).det * s x' = r (c x') := fun x' h' => by
    rw [hs1 x' h', mul_comm]; exact div_mul_cancel₀ _ (nz hP h hc (hV x' h').1)
  refine ⟨V, s, hVo, hVx, mul_left_cancel₀ (nz hP h hc hx) ((hs x hVx).trans abelianHeightsDef_526), fun x' => ?_, fun x' h' => ?_, ?_⟩
  · by_cases h' : x' ∈ V
    · refine mul_left_cancel₀ (pow_ne_zero a (nz hP h hc (hV x' h').1)) ?_
      rw [← mul_pow, hs x' h', (hV x' h').2.2, detDef_6, c.left_inv (hV x' h').1]
    · rw [det_eq_lem_132 x' h', hρ]
  · obtain ⟨c', hc', hx', e⟩ : ∃ c' : ComplexAnalyticNs64 n Z.M, IsDiffMemPred c' ∧ x' ∈ c'.source ∧ chartAt (E n) x' = c' :=
      ⟨_, Z.artin_galois_prop_lem_1672 x', mem_chart_source _ x', rfl⟩
    rw [e]
    have h0 : ∀ᶠ z in 𝓝 (c' x'), DifferentiableAt ℂ (fun y => (matrix_linear_eq_lem_128 (mvpoly_poly_eq_lem_4 c' c y)).det) z :=
      ((L c' x' hc' hx').2.2.1 c hc (hV x' h').1).2
    have h1 : ContinuousAt (fun x'' => r (c x'')) x' :=
      ContinuousAt.comp (g := r) (hV x' h').2.1.continuousAt (c.continuousAt (hV x' h').1)
    have h2 : ContinuousAt (fun x'' => (matrix_linear_eq_lem_128 (mvpoly_poly_eq_lem_4 c' c (c' x''))).det) x' :=
      ContinuousAt.comp (g := fun y => (matrix_linear_eq_lem_128 (mvpoly_poly_eq_lem_4 c' c y)).det) h0.self_of_nhds.continuousAt (c'.continuousAt hx')
    have h3 : ContinuousAt (fun x'' => r (c x'') * (matrix_linear_eq_lem_128 (mvpoly_poly_eq_lem_4 c' c (c' x''))).det) x' := h1.mul h2
    refine h3.congr ?_
    filter_upwards [hVo.mem_nhds h', c'.open_source.mem_nhds hx'] with x'' h4 h5
    rw [((L c' x'' hc' h5).2.2.1 c hc (hV x'' h4).1).1, ← hs x'' h4]; ring
  · have h1 : ∀ᶠ z in 𝓝 (c x), detDef_4 s c z = r z := by
      have h0 : V ∈ 𝓝 (c.symm (c x)) := by rw [c.left_inv hx]; exact hVo.mem_nhds hVx
      have h2 : ∀ᶠ z in 𝓝 (c x), c.symm z ∈ V := (c.continuousAt_symm (c.map_source hx)).preimage_mem_nhds h0
      filter_upwards [h2, c.open_target.mem_nhds (c.map_source hx)] with z h3 h4
      have h5 := hs _ h3
      rw [c.right_inv h4] at h5
      exact h5
    show ∀ᶠ z in 𝓝 (c x), DifferentiableAt ℂ (detDef_4 s c) z
    filter_upwards [rh', h1.eventually_nhds] with z h2 h3
    exact h2.congr_of_eventuallyEq h3

theorem artin_galois_exists_lem_20 {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace (E n) Y] (π : Y → Z.M)
    (Ω : Y → ℂ) (e : Y → OpenPartialHomeomorph Y Z.M) (e1 : ∀ y, ⇑(e y) = π) (e2 : ∀ y, y ∈ (e y).source)
    (matrix_linear_eq_lem_9940 : ∀ y x, π ((e y).symm x) = x)
    (matrix_linear_eq_lem_662 : ∀ y, IsMatrixLinearEventuallyPred26 (detDef_4 (Ω ∘ (e y).symm) (chartAt (E n) (π y))) (chartAt (E n) (π y) (π y)))
    (hch : ∀ y : Y, chartAt (E n) y = (e y).trans (chartAt (E n) (π y))) (h : IsTensorLiouvilleExistsPred8 a Z Γ)
    (deriv_coeff_nat_deg_le_lem_6 : ∀ y, Ω y ^ a = Γ (π y)) (hbij : ∀ x ζ, ζ ^ a = Γ x → ∃! y, π y = x ∧ Ω y = ζ) :
    ∃ (Y : MatrixLinearNs2890 n) (π : Y.M → Z.M) (Ω : Y.M → ℂ), AbelianHeightsNs8 a Z Γ Y π Ω := by
  have hap : ∀ y (c : ComplexAnalyticNs64 n Z.M) y', (e y).trans c y' = c (π y') := fun y c y' => by
    show c (e y y') = c (π y')
    rw [e1]
  have hsrc : ∀ y (c : ComplexAnalyticNs64 n Z.M) y', y' ∈ ((e y).trans c).source ↔ y' ∈ (e y).source ∧ π y' ∈ c.source :=
    fun y c y' => by rw [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage, e1]
  have hsy : ∀ y (c : ComplexAnalyticNs64 n Z.M) z, π (((e y).trans c).symm z) = c.symm z := fun y c z => matrix_linear_eq_lem_9940 y (c.symm z)
  have hcomp : ∀ y y' (c c' : ComplexAnalyticNs64 n Z.M), ⇑((e y').trans c') ∘ ⇑((e y).trans c).symm = ⇑c' ∘ ⇑c.symm :=
    fun y y' c c' => funext fun z => by rw [Function.comp_apply, hap, hsy, Function.comp_apply]
  have h_step_hyp_59558 : ∀ y (c : ComplexAnalyticNs64 n Z.M) z, toP ((e y).trans c : ComplexAnalyticNs64 n Y) z = toP c z := fun y c z => by
    unfold toP mvpoly_poly_eq_lem_4
    rw [hch, hcomp, hsy]
  have h_step_hyp_59684 : ∀ y (c : ComplexAnalyticNs64 n Z.M), IsDiffMemPred c → IsDiffMemPred ((e y).trans c : ComplexAnalyticNs64 n Y) := fun y c hc sumDef_200 y' hy' => by
    rw [hch] at hy' ⊢
    rw [hcomp, hcomp, hap, hap]
    exact hc (π sumDef_200) (π y') ⟨((hsrc _ _ _).1 hy'.1).2, ((hsrc _ _ _).1 hy'.2).2⟩
  have artin_galois_prop_lem_1672 : ∀ y : Y, IsDiffMemPred (chartAt (E n) y) := fun y => by rw [hch]; exact h_step_hyp_59684 y _ (Z.artin_galois_prop_lem_1672 (π y))
  have tensorLiouvilleDef_76 : ∀ y : Y, ∃ (c : ComplexAnalyticNs64 n Y) (θ : E n → Fin n → ℂ), IsDiffMemPred c ∧ y ∈ c.source ∧
      IsConvexMeasureEventuallyPred24 (convexMeasureDef_610 (fun y => Z.g (π y)) c) θ (c y) := fun y => by
    obtain ⟨c, θ, h1, h2, h3⟩ := Z.tensorLiouvilleDef_76 (π y)
    refine ⟨(e y).trans c, θ, h_step_hyp_59684 y c h1, (hsrc _ _ _).2 ⟨e2 y, h2⟩, ?_⟩
    have h4 : convexMeasureDef_610 (fun y => Z.g (π y)) ((e y).trans c : ComplexAnalyticNs64 n Y) = convexMeasureDef_610 Z.g c := funext fun z => by
      unfold convexMeasureDef_610
      rw [h_step_hyp_59558]
      exact congrArg (fun x => pull (toP c z) (Z.g x)) (hsy y c z)
    rw [h4, hap]; exact h3
  have top : CoreArithmeticNs54 (n := n) Ω := fun y => by
    refine ⟨(e y).trans (chartAt (E n) (π y)), h_step_hyp_59684 y _ (Z.artin_galois_prop_lem_1672 (π y)), (hsrc _ _ _).2 ⟨e2 y, mem_chart_source _ _⟩, ?_⟩
    have h4 : detDef_4 Ω ((e y).trans (chartAt (E n) (π y)) : ComplexAnalyticNs64 n Y) =
        detDef_4 (Ω ∘ (e y).symm) (chartAt (E n) (π y)) := funext fun z => by
      unfold detDef_4
      rw [h_step_hyp_59558]
      rfl
    rw [h4, hap]; exact matrix_linear_eq_lem_662 y
  have up : ∀ y y' : Y, y' ∈ (chartAt (E n) y).source →
      π y' ∈ (chartAt (E n) (π y)).source ∧ chartAt (E n) y y' = chartAt (E n) (π y) (π y') := fun y y' hy' => by
    rw [hch] at hy' ⊢
    exact ⟨((hsrc _ _ _).1 hy').2, hap _ _ _⟩
  exact ⟨{ M := Y, artin_galois_prop_lem_1672 := artin_galois_prop_lem_1672, g := fun y => Z.g (π y), pos := fun y => Z.pos _, tensorLiouvilleDef_76 := tensorLiouvilleDef_76 }, π, Ω,
    ⟨h, up, fun _ => rfl, top, deriv_coeff_nat_deg_le_lem_6, hbij⟩⟩

end CoreArithmeticNs1616

theorem core_arithmetic_eq_lem_1912 : PolynomialRingsNs32 → IsDetExistsPred36 → IsTensorLiouvilleExistsPred := by
  intro _ hP n a Z Γ h
  obtain ⟨Y, t, π, Ω, h2, hc, deriv_coeff_nat_deg_le_lem_6, hbij, he⟩ := CoreArithmeticNs1616.InjMvpolyPolyStruct h.1 Γ (fun x => (h.2 x).1)
    (fun x x' => (matrix_linear_eq_lem_128 (toP (chartAt (E n) x) (chartAt (E n) x x'))).det)
    (fun x => Eventually.mono (chart_source_mem_nhds (E n) x) fun x' hx' => CoreArithmeticNs1616.nz hP h (Z.artin_galois_prop_lem_1672 x) hx')
    (fun x s => IsMatrixLinearEventuallyPred26 (detDef_4 s (chartAt (E n) x)) (chartAt (E n) x x))
    (fun x ζ hζ => CoreArithmeticNs1616.core_arithmetic_eq_lem_236 hP h (Z.artin_galois_prop_lem_1672 x) (mem_chart_source _ x) hζ)
  choose e e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 using he
  letI ch : ChartedSpace (E n) Y :=
    { atlas := range fun y => (e y).trans (chartAt (E n) (π y))
      chartAt := fun y => (e y).trans (chartAt (E n) (π y))
      mem_chart_source := fun y => by
        rw [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage, e1]
        exact ⟨e2 y, mem_chart_source _ _⟩
      chart_mem_atlas := fun y => mem_range_self y }
  exact CoreArithmeticNs1616.artin_galois_exists_lem_20 π Ω e e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 (fun _ => rfl) h deriv_coeff_nat_deg_le_lem_6 hbij

end ProjectiveVarieties.CoreArithmeticNs3214
