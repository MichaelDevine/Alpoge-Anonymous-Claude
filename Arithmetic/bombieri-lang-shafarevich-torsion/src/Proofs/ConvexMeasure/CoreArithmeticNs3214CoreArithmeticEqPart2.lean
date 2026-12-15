import Proofs.ConvexMeasure.CoreArithmeticNs3214DiffSumEventually
import Proofs.ConvexMeasure.BinaryPolynomialIntegralEqMeasurable

set_option autoImplicit false

noncomputable section

open Filter Topology MeasureTheory
open scoped ContDiff

namespace ProjectiveVarieties.CoreArithmeticNs3214
namespace BinaryPolynomial
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {Z₀ Z : MatrixLinearNs2890 n}

theorem core_arithmetic_eq_lem_6498 (Φ : Z₀.M ≃ₜ Z.M) (c : ComplexAnalyticNs64 n Z.M) (x : Z₀.M) : abs_le_of_sum_lem Φ c x = c (Φ x) := rfl

theorem convex_measure_iff_lem_264 {Φ : Z₀.M ≃ₜ Z.M} {c : ComplexAnalyticNs64 n Z.M} {x : Z₀.M} : x ∈ (abs_le_of_sum_lem Φ c).source ↔ Φ x ∈ c.source := by
  simp [abs_le_of_sum_lem]

theorem convex_measure_eq_lem_5976 (Φ : Z₀.M ≃ₜ Z.M) (c : ComplexAnalyticNs64 n Z.M) : (abs_le_of_sum_lem Φ c).target = c.target := by
  simp [abs_le_of_sum_lem]

theorem convex_measure_eq_lem_2610 (Φ : Z₀.M ≃ₜ Z.M) (c c' : ComplexAnalyticNs64 n Z.M) (y : E n) : mvpoly_poly_eq_lem_4 (abs_le_of_sum_lem Φ c) (abs_le_of_sum_lem Φ c') y = mvpoly_poly_eq_lem_4 c c' y := by
  have e : (abs_le_of_sum_lem Φ c') ∘ (abs_le_of_sum_lem Φ c).symm = c' ∘ c.symm := by
    funext z
    change c' (Φ (Φ.symm (c.symm z))) = c' (c.symm z)
    rw [Φ.apply_symm_apply]
  unfold mvpoly_poly_eq_lem_4
  rw [e]

theorem convex_measure_eq_lem_5154 (Φ : Z₀.M ≃ₜ Z.M) (c : ComplexAnalyticNs64 n Z.M) (B : Set Z.M) : abs_le_of_sum_lem Φ c '' (Φ ⁻¹' B) = c '' B := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Φ x, hx, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨Φ.symm z, ?_, ?_⟩
    · rw [Set.mem_preimage, Φ.apply_symm_apply]
      exact hz
    · rw [core_arithmetic_eq_lem_6498, Φ.apply_symm_apply]

def mvpoly_poly_coeff_ne_zero_lem (G : ConvexMeasureNs1070 n V) (Φ : Z₀.M ≃ₜ Z.M) (u : Z.M → V) (x : Z₀.M) : V :=
  G.Γ (convexMeasureDef_260 (abs_le_of_sum_lem Φ (chartAt (E n) (Φ x))) (abs_le_of_sum_lem Φ (chartAt (E n) (Φ x)) x)) (u (Φ x))

theorem SchemesCurvesNs32 (H : PolynomialRingsNs32) (Z : MatrixLinearNs2890 n) : ∃ (m : ℕ) (c : Fin m → ComplexAnalyticNs64 n Z.M) (A : Fin m → Set (E n)),
    (∀ l, IsDetLtPred (c l) ∧ IsCompact (A l) ∧ A l ⊆ (c l).target) ∧ ∀ x, ∃ l, x ∈ (c l).source ∧ c l x ∈ A l := by
  obtain ⟨m, c, A, χ, hp⟩ : ∃ (m : ℕ) (c : Fin m → ComplexAnalyticNs64 n Z.M) (A : Fin m → Set (E n)) (χ : Fin m → E n → ℝ),
      ArtinGaloisSpreadNs4 Z c A χ := by
    obtain ⟨m, x, A, χ, hp, -⟩ := H.CoreArithmeticNs3312.1 n Z (fun x => chartAt (E n) x) (fun _ => Set.univ)
      fun x => ⟨Z.artin_galois_prop_lem_1672 x, mem_chart_source _ _, univ_mem⟩
    exact ⟨m, _, A, χ, hp⟩
  refine ⟨m, c, A, fun l => ⟨((H.D1 n Z).1 _ (hp.artin_galois_prop_lem_1672 l)).1, (hp.test l).1, hp.sub l⟩, fun z => ?_⟩
  by_contra hn
  have e : ∑ l, (c l).source.indicator (fun x => χ l (c l x) ^ 2) z = 0 := by
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hz : z ∈ (c l).source
    · have h0 : χ l (c l z) = 0 := (hp.test l).2.2 _ fun hA => hn ⟨l, hz, hA⟩
      rw [Set.indicator_of_mem hz, h0]
      norm_num
    · exact Set.indicator_of_notMem hz _
  exact zero_ne_one (e.symm.trans (hp.sum z))

variable [FiniteDimensional ℂ V]

theorem convex_measure_eq_lem_7486 (H : PolynomialRingsNs32) (G : ConvexMeasureNs1070 n V) {Φ : Z₀.M ≃ₜ Z.M} (hΦ : IsConvexMeasureEqPred210 Φ) (u : Z.M → V) {c : ComplexAnalyticNs64 n Z.M} (hc : IsDetLtPred c)
    {y : E n} (hy : y ∈ c.target) : G.rep (mvpoly_poly_coeff_ne_zero_lem G Φ u) (abs_le_of_sum_lem Φ c) y = G.rep u c y := by
  obtain ⟨x, hx, rfl⟩ : ∃ x, Φ x ∈ c.source ∧ y = c (Φ x) :=
    ⟨Φ.symm (c.symm y), by rw [Φ.apply_symm_apply]; exact c.map_target hy, by rw [Φ.apply_symm_apply, c.right_inv hy]⟩
  have h1 : IsDetLtPred (chartAt (E n) (Φ x)) := ((H.D1 n Z).1 _ (Z.artin_galois_prop_lem_1672 (Φ x))).1
  have b := ((H.PolynomialRingsNs244 n Z₀ Z Φ).1 hΦ).2
  have m1 : x ∈ (abs_le_of_sum_lem Φ (chartAt (E n) (Φ x))).source := convex_measure_iff_lem_264.2 (mem_chart_source _ _)
  have e1 := (((H.D2 n V G Z₀).1 (mvpoly_poly_coeff_ne_zero_lem G Φ u) x).2 _ (b c hc) (convex_measure_iff_lem_264.2 hx)).2 _ (hΦ (Φ x)) m1
  have e2 := (((H.D2 n V G Z).1 u (Φ x)).2 c hc hx).2 _ h1 (mem_chart_source _ _)
  have matrix_linear_eq_lem_9940 : G.rep (mvpoly_poly_coeff_ne_zero_lem G Φ u) (abs_le_of_sum_lem Φ (chartAt (E n) (Φ x))) (abs_le_of_sum_lem Φ (chartAt (E n) (Φ x)) x) = u (Φ x) := by
    have i := ((H.D1 n Z₀).2.2.1 _ (hΦ (Φ x)) _ ((abs_le_of_sum_lem Φ (chartAt (E n) (Φ x))).map_source m1)).2.1
    have g := H.G2 n V G
    unfold ConvexMeasureNs1070.rep
    rw [(abs_le_of_sum_lem Φ (chartAt (E n) (Φ x))).left_inv m1]
    unfold mvpoly_poly_coeff_ne_zero_lem
    change (G.Γ _ * G.Γ _) (u (Φ x)) = _
    rw [← g.2.1, i, g.1]
    rfl
  rw [matrix_linear_eq_lem_9940, convex_measure_eq_lem_2610, core_arithmetic_eq_lem_6498] at e1
  rw [e1, e2, ((H.D2 n V G Z).1 u (Φ x)).1]

theorem convex_measure_prop_lem_822 (H : PolynomialRingsNs32) (G : ConvexMeasureNs1070 n V) {Φ : Z₀.M ≃ₜ Z.M} (hΦ : IsConvexMeasureEqPred210 Φ) {u : Z.M → V} (hu : IsConvexMeasureEventuallyPred26 (G.rep u)) :
    IsConvexMeasureEventuallyPred26 (G.rep (mvpoly_poly_coeff_ne_zero_lem G Φ u)) := by
  refine (H.D2 n V G Z₀).2.1 _ fun x => ⟨abs_le_of_sum_lem Φ (chartAt (E n) (Φ x)), hΦ _, convex_measure_iff_lem_264.2 (mem_chart_source _ _), ?_⟩
  have h1 : IsDetLtPred (chartAt (E n) (Φ x)) := ((H.D1 n Z).1 _ (Z.artin_galois_prop_lem_1672 (Φ x))).1
  have hy : chartAt (E n) (Φ x) (Φ x) ∈ (chartAt (E n) (Φ x)).target := mem_chart_target _ _
  rw [core_arithmetic_eq_lem_6498]
  refine (((H.D2 n V G Z).2.2.1 u hu).2 _ h1 _ hy).1.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (E n) (Φ x)).open_target.mem_nhds hy] with y hy' using convex_measure_eq_lem_7486 H G hΦ u h1 hy'

theorem ideal_exists_of_prime_lem (H : PolynomialRingsNs32) (G : ConvexMeasureNs1070 n V) (K₀ : ArtinGaloisNs80 G Z₀) (K : ArtinGaloisNs80 G Z) (Φ : Z₀.M ≃ₜ Z.M) (hΦ : IsConvexMeasureEqPred210 Φ) :
    ∃ e, IsConvexMeasureMemPred8 K₀ K Φ e ∧ ∀ u v, K₀.P.Q (e u) (e v) = K.P.Q u v := by
  have matrix_linear_le_lem_2338 : ∀ s, IsConvexMeasureEventuallyPred26 (G.rep (K.ι s)) := fun s => (K.range _).1 ⟨s, rfl⟩
  have h_step_hyp_56458 : ∀ s, IsConvexMeasureEventuallyPred26 (G.rep (K₀.ι s)) := fun s => (K₀.range _).1 ⟨s, rfl⟩
  have b := ((H.PolynomialRingsNs244 n Z₀ Z Φ).1 hΦ).2
  choose f hf using fun s => (K₀.range _).2 (convex_measure_prop_lem_822 H G hΦ (matrix_linear_le_lem_2338 s))
  have r : ∀ s (c : ComplexAnalyticNs64 n Z.M), IsDetLtPred c → ∀ y ∈ c.target, G.rep (K₀.ι (f s)) (abs_le_of_sum_lem Φ c) y = G.rep (K.ι s) c y :=
    fun s c hc y hy => by rw [hf]; exact convex_measure_eq_lem_7486 H G hΦ _ hc hy
  have fa : ∀ s t, f (s + t) = f s + f t := fun s t => K₀.inj (by
    rw [map_add K₀.ι, hf, hf, hf, map_add K.ι]
    funext x
    simp only [mvpoly_poly_coeff_ne_zero_lem, Pi.add_apply, map_add])
  have fs : ∀ (a : ℂ) s, f (a • s) = a • f s := fun a s => K₀.inj (by
    rw [map_smul K₀.ι, hf, hf, map_smul K.ι]
    funext x
    simp only [mvpoly_poly_coeff_ne_zero_lem, Pi.smul_apply, map_smul])
  obtain ⟨m, c, A, hA, polynomial_rings_iff_lem_290⟩ := SchemesCurvesNs32 H Z
  obtain ⟨C, hC⟩ := (H.ConvexMeasureNs358 n V G Z₀ K₀).2.2.2.1 m (fun l => abs_le_of_sum_lem Φ (c l)) A
    (fun l => ⟨b _ (hA l).1, (hA l).2.1, (hA l).2.2.trans (convex_measure_eq_lem_5976 Φ (c l)).ge⟩)
    fun x => (polynomial_rings_iff_lem_290 (Φ x)).imp fun l h => ⟨convex_measure_iff_lem_264.2 h.1, h.2⟩
  choose D CoreArithmeticNs646 hD using fun l => (H.ConvexMeasureNs358 n V G Z K).2.2.1 (c l) (A l) (hA l).1 (hA l).2.1 (hA l).2.2
  have IsMvpolyPolyCardExistsPred10 : ∀ s, ‖f s‖ ≤ Real.sqrt (|C| * ∑ l, D l) * ‖s‖ := fun s => by
    refine core_arithmetic_lt_lem_330 (norm_nonneg s) (fun l => integral_nonneg fun y => sq_nonneg _) CoreArithmeticNs646 (hC (f s)) fun l => ?_
    refine le_of_eq_of_le (integral_eq_of_measurable_lem_16 (c l).open_target (hA l).2.2 fun y hy => ?_) (hD l s).1
    exact congrArg (fun w => ‖w‖ ^ 2) (r s (c l) (hA l).1 y hy)
  refine ⟨LinearMap.mkContinuous ⟨⟨f, fa⟩, fs⟩ _ IsMvpolyPolyCardExistsPred10, fun c hc s y hy => r s c hc y hy, fun u v => ?_⟩
  change K₀.P.Q (f u) (f v) = K.P.Q u v
  have p₀ := (H.CoreArithmeticNs3264 n V G Z₀).1 _ _ (h_step_hyp_56458 (f u)) (h_step_hyp_56458 (f v))
  have p := (H.CoreArithmeticNs3264 n V G Z).1 _ _ (matrix_linear_le_lem_2338 u) (matrix_linear_le_lem_2338 v)
  have v₀ := K₀.convex_measure_eq_lem_7024.1
  have v₁ := K.convex_measure_eq_lem_7024.1
  refine ((H.CoreArithmeticNs2762 n V G Z₀ K₀).2.2.2.2.2.2.2.1 _ _).trans (Eq.trans ?_ ((H.CoreArithmeticNs2762 n V G Z K).2.2.2.2.2.2.2.1 _ _).symm)
  refine convexMeasureDef_460 K₀.μ K.μ Φ Φ.continuous (fun l => (c l).source) (fun l => (c l).open_source)
    (fun z => (polynomial_rings_iff_lem_290 z).imp fun l h => h.1) p₀.1 p.1 fun l B hB coreArithmeticDef_2210 => ?_
  refine (p₀.2 _ K₀.convex_measure_eq_lem_7024 (abs_le_of_sum_lem Φ (c l)) (b _ (hA l).1) (Φ ⁻¹' B) (fun x hx => convex_measure_iff_lem_264.2 (hB hx)) (Φ.continuous.measurable coreArithmeticDef_2210)).trans
    (Eq.trans ?_ (p.2 _ K.convex_measure_eq_lem_7024 (c l) (hA l).1 B hB coreArithmeticDef_2210).symm)
  rw [convex_measure_eq_lem_5154]
  refine integral_eq_of_measurable_lem_16 (c l).open_target ?_ fun y hy => ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact (c l).map_source (hB hz)
  · rw [r u _ (hA l).1 y hy, r v _ (hA l).1 y hy]

end BinaryPolynomial

theorem convex_measure_eq_lem_3886 : PolynomialRingsNs32 → IsConvexMeasureExistsPred68 := fun H _ _ _ _ _ G _ K _ K₀ Φ hΦ => BinaryPolynomial.ideal_exists_of_prime_lem H G K₀ K Φ hΦ

end ProjectiveVarieties.CoreArithmeticNs3214
