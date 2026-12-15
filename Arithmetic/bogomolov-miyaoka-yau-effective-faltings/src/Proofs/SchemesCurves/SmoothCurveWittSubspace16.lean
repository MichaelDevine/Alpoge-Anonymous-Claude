import Proofs.SchemesCurves.SchemesCurvesNs12SchemesCurvesEqPart2
import Proofs.SchemesCurves.SchemesCurvesNs12SchemesCurvesNe
import Proofs.AbelianHeights.SmoothCurveAbelianHeightsStruct198

noncomputable section
namespace Arithmetic2.SmoothCurve
open CategoryTheory AlgebraicGeometry IntermediateField AbelianHeightsStateNs SmoothCurve.SchemesCurvesNs12 SmoothCurve.SchemesCurvesNs12.ConvexMeasureNs34

namespace SchemesCurvesNs2
variable {E : Type} [Field E] [NumberField E]

theorem wittSubspaceDef_16 (b : CoreArithmeticStruct526) {C : SmoothCurve E} (g : C.genus = 0) {W} (w : SchemesCurvesNs112 (C := C) W) (y : Fin 3 → C.CoreArithmeticNs62)
    (hy : Function.Injective y) : ∃ v, Transcendental E v ∧ E⟮v⟯ = ⊤ ∧
      ∀ k, (W (y k).polynomial_rings_prop_lem_22).valuation (primeCardDef v k) < 1 := by
  obtain ⟨u, f, hu, pole, -⟩ : ∃ (u : C.field) (f : Polynomial E), E⟮u⟯ = ⊤ ∧ u ∉ localRing (y 2).polynomial_rings_prop_lem_22 ∧ _ :=
    ((b.core_arithmetic_eq_lem_11450 E).1 ⟨C, y 2, ∅, by simp, by simp⟩).1.1 g
  replace pole := mt (w.mem _ _).2 pole
  have ne : ∀ j k, W (y j).polynomial_rings_prop_lem_22 = W (y k).polynomial_rings_prop_lem_22 → j = k := fun j k e => hy (w.centre _ _ (w.inj e))
  have val : ∀ k ≠ 2, ∃ a, (W (y k).polynomial_rings_prop_lem_22).valuation (u - algebraMap E _ a) < 1 := fun k hk => by
    have m : u ∈ W (y k).polynomial_rings_prop_lem_22 := by_contra fun n =>
      hk (ne _ _ (convex_measure_mem_lem_14 (val_exists_lem_136 hu) (w.base _) (w.base _) (core_arithmetic_iff_lem_744 n) (core_arithmetic_iff_lem_744 pole)))
    obtain ⟨a, ha⟩ := schemes_curves_exists_lem_34 (p := (y k).1) ((w.mem _ _).2 m)
    have m' := (w.mem _ _).2 (sub_mem m (w.base _ a))
    exact ⟨a, (w.core_arithmetic_le_lem_36 m').2 fun h =>
      (((b.val_fld_3774 C.X).1 _).2.2 _ m').1 h (((b.val_fld_1456 E C).2.2 (y k) u a).1 ha)⟩
  obtain ⟨α, hα⟩ := val 0 (by decide)
  obtain ⟨β, hβ⟩ := val 1 (by decide)
  have n : β - α ≠ 0 := fun e => by
    obtain rfl := sub_eq_zero.1 e
    exact absurd (ne _ _ (convex_measure_mem_lem_14 (abelian_heights_prop_lem_472 hu β) (w.base _) (w.base _) hα hβ)) (by decide)
  have n' : algebraMap E C.field (β - α) ≠ 0 := (map_ne_zero _).2 n
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v, v = (u - algebraMap E _ α) / algebraMap E _ (β - α) := ⟨_, rfl⟩
  have e : u = algebraMap E _ (β - α) * v + algebraMap E _ α := by
    rw [core_arithmetic_eq_lem_15176, mul_div_cancel₀ _ n', sub_add_cancel]
  have h_step_hyp_61218 : v ∉ W (y 2).polynomial_rings_prop_lem_22 := fun h => pole (e ▸ add_mem (mul_mem (w.base _ _) h) (w.base _ _))
  refine ⟨v, fun h => ?_, ?_, fun k => ?_⟩
  · obtain ⟨c, rfl⟩ := b.val_fld_628 E C v h
    exact h_step_hyp_61218 (w.base _ _)
  · rw [eq_top_iff, ← hu, adjoin_simple_le_iff, e]
    exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self E v))
      (IntermediateField.algebraMap_mem _ _)
  · fin_cases k
    · change (W (y 0).polynomial_rings_prop_lem_22).valuation v < 1
      rwa [core_arithmetic_eq_lem_15176, map_div₀, val_iff_lem_102 (w.base _) n, div_one]
    · change (W (y 1).polynomial_rings_prop_lem_22).valuation (v - 1) < 1
      rwa [core_arithmetic_eq_lem_15176, div_sub_one n', map_div₀, val_iff_lem_102 (w.base _) n, div_one, map_sub (algebraMap E _), sub_sub, add_sub_cancel]
    · exact core_arithmetic_iff_lem_744 h_step_hyp_61218

theorem absDef_28 {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L] {u : K} {v : L}
    (core_arithmetic_eq_lem_19620 : Transcendental F u) (absMeasurableDef : Transcendental F v) (hu : F⟮u⟯ = ⊤) (core_arithmetic_eq_lem_15176 : F⟮v⟯ = ⊤) :
    ∃ e : K ≃ₐ[F] L, e u = v := by
  let a := ((RatFunc.algEquivOfTranscendental u core_arithmetic_eq_lem_19620).trans (equivOfEq hu)).trans topEquiv
  let c := ((RatFunc.algEquivOfTranscendental v absMeasurableDef).trans (equivOfEq core_arithmetic_eq_lem_15176)).trans topEquiv
  have ha : a RatFunc.X = u := RatFunc.algEquivOfTranscendental_X u core_arithmetic_eq_lem_19620
  have hc : c RatFunc.X = v := RatFunc.algEquivOfTranscendental_X v absMeasurableDef
  exact ⟨a.symm.trans c, by rw [← hc, AlgEquiv.trans_apply, (AlgEquiv.symm_apply_eq a).2 ha.symm]⟩

theorem prime_spectrum_ideal_norm_ideal_le_lem_2 (b : CoreArithmeticStruct526) (c : CombinatoricsGraphNs26) {C C' : SmoothCurve E} (g : C.genus = 0) (g' : C'.genus = 0)
    (y : Fin 3 → C.CoreArithmeticNs62) (y' : Fin 3 → C'.CoreArithmeticNs62) (hy : Function.Injective y) (hy' : Function.Injective y') :
    ∃ f : C.X ≅ C'.X, f.hom ≫ C'.hom = C.hom ∧ ∀ k, (y k).1 ≫ f.hom = (y' k).1 := by
  obtain ⟨W, w⟩ := ConvexMeasureNs34.IsFinPlaceAbsSchemeExistsPred b.toCoreArithmeticStruct36 C
  obtain ⟨W', w'⟩ := ConvexMeasureNs34.IsFinPlaceAbsSchemeExistsPred b.toCoreArithmeticStruct36 C'
  obtain ⟨v, t, top, h⟩ := wittSubspaceDef_16 b g w y hy
  obtain ⟨v', t', top', h'⟩ := wittSubspaceDef_16 b g' w' y' hy'
  obtain ⟨e, rfl⟩ := absDef_28 t' t top' top
  obtain ⟨f, h₁, h₂⟩ := c E C C' e
  refine ⟨f, h₁, fun k => h₂ _ _ fun a => ?_⟩
  have eq : e (primeCardDef v' k) = primeCardDef (e v') k := by fin_cases k <;> simp [primeCardDef]
  have : (W (y k).polynomial_rings_prop_lem_22).comap (e : C'.field →+* C.field) = W' (y' k).polynomial_rings_prop_lem_22 := by
    refine convex_measure_mem_lem_14 (val_ne_zero_lem_104 top' k) (fun a => ?_) (w'.base _) ?_ (h' k)
    · change e (algebraMap E _ a) ∈ W _
      rw [e.commutes]
      exact w.base _ _
    · rcases eq_or_ne (primeCardDef v' k) 0 with z | z
      · rw [z, map_zero]
        exact one_pos
      · rw [← inv_inv (primeCardDef v' k)]
        refine core_arithmetic_iff_lem_744 fun m => val_lt_lem_272 (u := e (primeCardDef v' k)⁻¹) (by simpa using z) m ?_
        rw [map_inv₀ e, inv_inv, eq]
        exact h k
  rw [w.mem, w'.mem, ← this]
  rfl

theorem change (b : CoreArithmeticStruct526) (c : CombinatoricsGraphNs26) {F : Type} [Field F] [NumberField F] [Algebra F E] {C₀ : SmoothCurve F}
    {C : SmoothCurve E} (g₀ : C₀.genus = 0) (g : C.genus = 0) (y₀ : Fin 3 → C₀.CoreArithmeticNs62) (y : Fin 3 → C.CoreArithmeticNs62)
    (hy₀ : Function.Injective y₀) (hy : Function.Injective y) : ∃ p : C.X ⟶ C₀.X, IsSchemesCurvesEqPred p ∧
      p ⁻¹' (Set.range fun k => (y₀ k).polynomial_rings_prop_lem_22) = Set.range fun k => (y k).polynomial_rings_prop_lem_22 := by
  obtain ⟨⟨C', p, hp⟩, H⟩ := b.core_arithmetic_eq_lem_21906 F E C₀
  obtain ⟨g', e, he, -⟩ := H C' p hp
  obtain ⟨W, w⟩ := ConvexMeasureNs34.IsFinPlaceAbsSchemeExistsPred b.toCoreArithmeticStruct36 C₀
  have core_arithmetic_eq_lem_4396 : ∀ x, p (e x).polynomial_rings_prop_lem_22 = x.polynomial_rings_prop_lem_22 := fun x => (he x).ge rfl
  obtain ⟨f, h₁, h₂⟩ := prime_spectrum_ideal_norm_ideal_le_lem_2 b c g (g'.trans g₀) y (e ∘ y₀) hy fun j k h =>
    hy₀ (w.centre _ _ (by rw [← core_arithmetic_eq_lem_4396, ← core_arithmetic_eq_lem_4396 (y₀ k)]; exact congrArg (fun x : C'.CoreArithmeticNs62 => p x.polynomial_rings_prop_lem_22) h))
  have h₃ : ∀ k, f.hom (y k).polynomial_rings_prop_lem_22 = (e (y₀ k)).polynomial_rings_prop_lem_22 := fun k =>
    congrArg (fun q : Spec (.of E) ⟶ C'.X => q (IsLocalRing.closedPoint E)) (h₂ k)
  refine ⟨f.hom ≫ p, ?_, Set.ext fun x => exists_congr fun k => ⟨fun h => ?_, ?_⟩⟩
  · have : IsPullback f.hom C.hom C'.hom (𝟙 _) := .of_horiz_isIso ⟨by rw [h₁, Category.comp_id]⟩
    simpa [IsSchemesCurvesEqPred] using this.paste_horiz hp
  · refine f.hom.isOpenEmbedding.injective ((h₃ k).trans (Eq.symm ((he (y₀ k)).le ?_)))
    exact h.symm
  · rintro rfl
    exact ((congrArg p (h₃ k)).trans (core_arithmetic_eq_lem_4396 _)).symm

end SchemesCurvesNs2

theorem schemes_curves_eq_lem_3298 (b : CoreArithmeticStruct526) (c : CombinatoricsGraphNs26) (split : SchemesCurvesStruct204) (convexMeasureDef_638 : IsSchemesCurvesExistsPred104) : PsiFibre := by
  classical
  obtain ⟨Φ, s, core_arithmetic_eq_lem_17060, absDef_170, val_exists_of_deriv_coeff_lem, H⟩ := convexMeasureDef_638
  obtain ⟨P₀, σ₀, t, i, g₀, hi, hz, -⟩ := H 2 (by norm_num) (by norm_num)
  have g₁ := (((b.core_arithmetic_eq_lem_21906 _ _ P₀.C).2 _ _ σ₀.change).1).trans g₀
  have key : ∀ (F : Type) [Field F] [NumberField F] (P : Pair F), ∃ w, P.C.genus = 0 → P.degree_2 = 3 →
      Φ.IsAbelianHeightsPropPred18 s ![1] 1 3 P w := fun F _ _ P => by
    by_cases h : P.C.genus = 0 ∧ P.degree_2 = 3
    swap
    · exact ⟨0, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ h⟩
    obtain ⟨E, _, _, _, -, -, hσ⟩ := (split F P F).2
    rw [h.2] at hσ
    obtain ⟨σ⟩ := hσ
    obtain ⟨p, hp, hy⟩ := SchemesCurvesNs2.change b c g₁ ((((b.core_arithmetic_eq_lem_21906 _ _ P.C).2 _ _ σ.change).1).trans h.1) σ₀.y σ.y
      σ₀.injective σ.injective
    obtain ⟨u, h₁, h₂⟩ := val_exists_of_deriv_coeff_lem ((σ.x.1 ≫ p ≫ i) (IsLocalRing.closedPoint E))
    obtain ⟨a, ha⟩ := (b.val_fld_2616 _ E _ _ _).1.2 ⟨_, h₁⟩
    obtain ⟨a', ha'⟩ := (b.val_fld_2616 _ E _ _ _).1.2 ⟨_, h₂⟩
    refine ⟨_, fun _ _ => ⟨E, _, inferInstance, _, σ, _, p ≫ i, a, a', hp.paste_horiz hi, ?_, ha, ha', rfl⟩⟩
    rw [σ.divisor, ← hy, ← σ₀.divisor, ← hz]
    rfl
  choose h hh using key
  exact ⟨h, Φ, _, _, s, ![1], 1, 0, core_arithmetic_eq_lem_17060, absDef_170, one_pos, val_exists_of_deriv_coeff_lem, fun F _ _ P h₁ h₂ => ⟨_, hh F P h₁ h₂, by simp⟩⟩

theorem schemes_curves_eq_lem_2240 (b : CoreArithmeticStruct36) (S : AbelianHeightsStateNs.WittSubspaceNs1034) (split : SchemesCurvesStruct204) : PsiFibre :=
  schemes_curves_eq_lem_3298 (core_arithmetic_eq_lem_13762 S b) (ArtinGaloisNs676 (core_arithmetic_eq_lem_13762 S b)) split (schemes_curves_eq_lem_3124 b S)

end Arithmetic2.SmoothCurve
