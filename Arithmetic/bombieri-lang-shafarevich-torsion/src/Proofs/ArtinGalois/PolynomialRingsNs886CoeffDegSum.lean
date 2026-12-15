import Proofs.PolynomialRings.UniformPoints2PolynomialRingsNs2010
import Proofs.PolynomialRings.PolynomialRingsNs886CoreArithmetic12

set_option autoImplicit false
namespace UniformPoints2.PolynomialRingsNs886
open MvPolynomial IntermediateField Set
open Filter hiding map
theorem coeff_deg_sum_mem_lem (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (matrix_linear_mem_of_mvpoly_poly_lem_134 : UniformBounds.IsFinrankExistsPred134) (artin_galois_eq_lem_1482 : UniformPoints2.IsPolynomialRingsEventuallyPred26) (artin_galois_eq_lem_7980 : UniformPoints2.IsSubmoduleExistsPred106) (norm_lt_of_prime_lem : UniformPoints2.IsValIffPred16) (abelianHeightsDef_160 : UniformPoints2.IsMvpolyPolyTotDegEventuallyPred) (polynomial_rings_eq_lem_4184 : UniformPoints2.IsPolynomialRingsEventuallyPred) : UniformPoints2.IsPolynomialRingsExistsPred166 := by
  intro E R kl m C N s r κ e ξ η f ⟨abelianHeightsDef_526, m0, linear_recurrence_eq_lem_96, hη, hf⟩
  by_contra no
  replace no := not_exists.1 no
  obtain ⟨Ω, F, L, _, _, _, _, _, _, _, _, _, _, φ, e, κ, ξ, rfl, rfl, rfl, core_arithmetic_eq_lem_17194, polynomial_rings_le_lem_80, h_step_hyp_10866⟩ := tow κ e ξ
  obtain ⟨W, χ, η, f, rfl, rfl, h_eq_hyp_5004, hχ⟩ := artin_galois_exists_lem_806 φ κ ξ (fun o => (hη o).2) hf
  have h1 : ∀ c, φ.comp (algebraMap F L) c = χ (algebraMap F W c) := fun c => by rw [hχ]; rfl
  have cf : ∀ (σ : Type) [Fintype σ] (Q : MvPolynomial σ F), ∀ᶠ n in atTop, MatrixLinearNs730 n (Sum.elim (φ ∘ algebraMap F L ∘ κ) (pre (φ ∘ algebraMap F L ∘ algebraMap Ω F ∘ e) n))
      (map (φ.comp (algebraMap F L)) Q) := fun σ _ => ((abelianHeightsDef_160 F L φ _ κ).2 σ).2 _ polynomial_rings_le_lem_80
  have lang : Lang Ω E := by_contra fun q => by
    obtain ⟨b, hb⟩ := (artin_galois_eq_lem_1482 E Ω ℂ ((φ.comp (algebraMap F L)).comp (algebraMap Ω F)) e).2 core_arithmetic_eq_lem_17194 q
    obtain ⟨n, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := (hb.and ((kl.2 b).2.and (eventually_ge_atTop b))).exists
    exact no n (.inr (.inr (.inr ⟨b, convexMeasureDef_106, by omega, by rw [polynomial_rings_not_lem_24]; exact n1⟩)))
  have ind : AlgebraicIndependent F fun i => f (some i) / f none := algebraicIndependent_iff.2 fun A q => by_contra fun u => (cf _ A).exists.elim fun n c =>
    no n (.inl ⟨_, fun z => u (MvPolynomial.map_injective _ (RingHom.injective _) (z.trans (map_zero _).symm)), c, (mvpoly_poly_coeff_mem_lem χ h1 _ (fun i => (map_div₀ χ _ _).symm) A).2 q⟩)
  have gt : GT.GeneralType F W := polynomial_rings_prop_lem_400 matrixLinearDef_1116 matrix_linear_mem_of_mvpoly_poly_lem_134 h_eq_hyp_5004 (fun o => mvpoly_poly_exists_of_ideal_prime_lem χ (Sum.forall.2 ⟨fun i => ⟨algebraMap F _ (κ i), (h1 _).symm⟩, fun i => ⟨⟨_, subset_adjoin F _ ⟨i, rfl⟩⟩, rfl⟩⟩) (hη o).1)
    ((_root_.map_ne_zero χ).1 linear_recurrence_eq_lem_96) ind m0 fun fg D polynomial_rings_iff_lem_218 o => by_contra fun q => by
      obtain ⟨n, hn⟩ := (polynomial_rings_eq_lem_4184 F W χ _ κ s r η m (f o) _ h_eq_hyp_5004 polynomial_rings_le_lem_80 (norm_lt_of_prime_lem F W fg _ _ D polynomial_rings_iff_lem_218 inferInstance m m0 _ q)).exists
      subst hχ
      exact no n (.inr (.inl ⟨o, hn⟩))
  have polynomialRingsDef_452 : ∀ i j, IsConvexMeasureExistsPred2 N (φ ∘ algebraMap F L ∘ κ) (φ ∘ algebraMap F L ∘ algebraMap Ω F ∘ e) i j = φ.comp (algebraMap F L) (IsConvexMeasureExistsPred2 N κ (algebraMap Ω F ∘ e) i j) := fun i j => by
    simp only [IsConvexMeasureExistsPred2, map_sum, map_mul]
    rfl
  have e1 := fun i => mvpoly_poly_coeff_mem_lem (k := F) (φ.comp (algebraMap F L)) (ψ := φ.comp (algebraMap F L)) (fun _ => rfl) _ (polynomialRingsDef_452 i)
  have e2 := mvpoly_poly_coeff_mem_lem φ (ψ := φ.comp (algebraMap F L)) (fun _ => rfl) ξ (z := φ ∘ ξ) fun _ => rfl
  have w := artin_galois_eq_lem_7980 E Ω F L inferInstance lang (Submodule.span Ω (range κ)) (Submodule.fg_span (finite_range κ)) _ ξ h_step_hyp_10866 (fun P p => by
    obtain ⟨n, c⟩ := (cf _ P).exists
    obtain ⟨i, hi⟩ : ∃ i, ¬ aeval (IsConvexMeasureExistsPred2 N κ (algebraMap Ω F ∘ e) i) P = 0 := not_forall.1 fun q => no n (.inr (.inr (.inl ⟨_, c, .inr ⟨mt (e2 P).1 p, fun i _ => (e1 i P).2 (q i)⟩⟩)))
    refine ⟨_, fun j => Submodule.sum_mem _ fun l _ => ?_, fun Q q => by_contra fun u => ?_, hi⟩
    · rw [mul_comm, Function.comp_apply, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    · obtain ⟨n, c, l⟩ := ((cf _ Q).and (eventually_ge_atTop i)).exists
      exact no n (.inr (.inr (.inl ⟨_, c, .inl ⟨(e2 Q).2 q, i, l, mt (e1 i Q).1 u⟩⟩)))) W gt
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 (w.le (f (some ⟨0, abelianHeightsDef_526⟩) / f none).2)
  have : algebraMap F W c = f (some ⟨0, abelianHeightsDef_526⟩) / f none := Subtype.ext hc
  exact ind.transcendental ⟨0, abelianHeightsDef_526⟩ (this ▸ isAlgebraic_algebraMap c : IsAlgebraic F (f (some ⟨0, abelianHeightsDef_526⟩) / f none))
end UniformPoints2.PolynomialRingsNs886
