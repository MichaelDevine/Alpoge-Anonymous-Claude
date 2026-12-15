import Proofs.CoreArithmetic.SmoothCurvePolynomialRingsStruct232

noncomputable section

namespace Arithmetic2.SmoothCurve



namespace SchemesCurvesNs240
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MilnorWood
open scoped LaurentSeries

theorem artin_galois_eq_lem_7680 {k K : Type} [Field k] [Field K] [Algebra k K] {g g' : ℕ}
    (h : IsFinrankEventuallyPred k K g) (h' : IsFinrankEventuallyPred k K g') : g = g' := by
  obtain ⟨⟨φ, hφ⟩, hh⟩ := h
  obtain ⟨-, hh'⟩ := h'
  obtain ⟨m, hm, hm'⟩ := ((hh φ hφ).2.2.and (hh' φ hφ).2.2).exists
  omega

theorem matrix_linear_eq_lem_478 (F E : Type) [Field F] [Field E] [Algebra F E] (C : SmoothCurve F) :
    ∃ (C' : SmoothCurve E) (p : C'.X ⟶ C.X), IsSchemesCurvesEqPred p := by
  let g : Spec (.of E) ⟶ Spec (.of F) := Spec.map (CommRingCat.ofHom (algebraMap F E))
  have : SmoothOfRelativeDimension 1 (pullback.snd C.hom g) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback C.hom g) C.smooth
  exact ⟨⟨pullback C.hom g, pullback.snd C.hom g⟩, pullback.fst C.hom g,
    IsPullback.of_hasPullback _ _⟩

section
variable {F E : Type} [Field F] [Field E] [Algebra F E] {C : SmoothCurve F} {C' : SmoothCurve E}
  {p : C'.X ⟶ C.X}

def schemesCurvesDef_132
    (hp : IsPullback p C'.hom C.hom (Spec.map (CommRingCat.ofHom (algebraMap F E))))
    (x : C.CoreArithmeticNs62) : C'.CoreArithmeticNs62 :=
  ⟨hp.lift (Spec.map (CommRingCat.ofHom (algebraMap F E)) ≫ x.1) (𝟙 _) (by simp [x.2]),
    hp.lift_snd _ _ _⟩

theorem schemes_curves_eq_lem_756 (q : Spec (.of E) ⟶ C'.X) (x0 : Spec (.of F) ⟶ C.X)
    (h : q ≫ p = Spec.map (CommRingCat.ofHom (algebraMap F E)) ≫ x0) (z : Spec (.of E))
    (w : Spec (.of F)) : p (q z) = x0 w := by
  have h2 := congrArg (fun f : Spec (.of E) ⟶ C.X => f z) h
  simp only [Scheme.Hom.comp_apply] at h2
  rw [h2]
  congr 1
  exact (show Subsingleton (PrimeSpectrum F) by infer_instance).elim _ _

theorem schemes_curves_eq_lem_2812
    (hp : IsPullback p C'.hom C.hom (Spec.map (CommRingCat.ofHom (algebraMap F E)))) (x : C.CoreArithmeticNs62) :
    p (schemesCurvesDef_132 hp x).polynomial_rings_prop_lem_22 = x.polynomial_rings_prop_lem_22 :=
  schemes_curves_eq_lem_756 _ x.1 (hp.lift_fst _ _ _) _ _

end

theorem witt_subspace_eq_lem_2570 {F E : Type} [Field F] [Field E] [Algebra F E] (a : F⸨X⸩) (ha : a ≠ 0) :
    (a.map (algebraMap F E)).order = a.order := by
  have hinj := (algebraMap F E).injective
  have h1 : (a.map (algebraMap F E)).coeff a.order ≠ 0 := by
    rw [HahnSeries.map_coeff]
    exact (map_ne_zero_iff _ hinj).2 (mt HahnSeries.coeff_order_eq_zero.1 ha)
  have hb : a.map (algebraMap F E) ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero h1
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h1)
    (HahnSeries.order_le_of_coeff_ne_zero ?_)
  intro h0
  apply mt HahnSeries.coeff_order_eq_zero.1 hb
  rw [HahnSeries.map_coeff, h0, map_zero]

theorem matrix_linear_exists_lem_970 {F K : Type} [Field F] [Field K] [Algebra F K] (j : K →ₐ[F] F⸨X⸩)
    (c : F⸨X⸩) (hc : c ∈ regularOff j) : ∃ f, j f = c := by
  unfold regularOff at hc
  induction hc using Algebra.adjoin_induction with
  | mem c hc => obtain ⟨f, -, rfl⟩ := hc; exact ⟨f, rfl⟩
  | algebraMap r => exact ⟨algebraMap F K r, j.commutes r⟩
  | add _ _ _ _ ih1 ih2 =>
    obtain ⟨f1, rfl⟩ := ih1; obtain ⟨f2, rfl⟩ := ih2; exact ⟨f1 + f2, map_add j _ _⟩
  | mul _ _ _ _ ih1 ih2 =>
    obtain ⟨f1, rfl⟩ := ih1; obtain ⟨f2, rfl⟩ := ih2; exact ⟨f1 * f2, map_mul j _ _⟩

theorem schemes_curves_eq_zero_of_val_lem {E K : Type} [Field E] [Field K] [Algebra E K] (W : ValuationSubring K)
    (hW : ∀ d : E, algebraMap E K d ∈ W) (d : E) (h : W.valuation (algebraMap E K d) < 1) :
    d = 0 := by
  by_contra hd
  have ha : algebraMap E K d ≠ 0 := (map_ne_zero _).2 hd
  have h4 : W.valuation (algebraMap E K d)⁻¹ ≤ 1 := by
    rw [← map_inv₀]; exact (W.valuation_le_one_iff _).2 (hW _)
  have h7 := map_mul W.valuation (algebraMap E K d) (algebraMap E K d)⁻¹
  rw [mul_inv_cancel₀ ha, map_one] at h7
  exact absurd (h7.trans_le (mul_le_of_le_one_right' h4)) (not_le.2 h)

theorem schemes_curves_prop_of_val_lem_2 {F E K K' : Type} [Field F] [Field E] [Field K] [Field K'] [Algebra F E]
    [Algebra F K] [Algebra E K'] (i : K →+* K') (j : K →ₐ[F] LaurentSeries F)
    (j' : K' →ₐ[E] LaurentSeries E) (h1 : ∀ f, j' (i f) = (j f).map (algebraMap F E))
    (h2 : regularOff j' = extend_2 (regularOff j) E) (W : ValuationSubring K')
    (hW : ∀ d : E, algebraMap E K' d ∈ W) (χ : regularOff j →ₐ[F] F) (χ' : regularOff j' →ₐ[E] E)
    (gen : ∀ f (c : regularOff j), j f = c.1 →
      W.valuation (i f - algebraMap E K' (algebraMap F E (χ c))) < 1) :
    (∀ f' (a : regularOff j'), j' f' = a.1 → W.valuation (f' - algebraMap E K' (χ' a)) < 1) ↔
      ∀ (c : regularOff j) (c' : regularOff j'), c'.1 = c.1.map (algebraMap F E) →
        χ' c' = algebraMap F E (χ c) := by
  have hle : ∀ d : E, W.valuation (algebraMap E K' d) ≤ 1 :=
    fun d => (W.valuation_le_one_iff _).2 (hW d)
  have hinj : Function.Injective j' := j'.toRingHom.injective
  constructor
  · intro hχ' c c' hcc
    obtain ⟨f, hf⟩ := matrix_linear_exists_lem_970 j c.1 c.2
    have e1 := gen f c hf
    have e2 : W.valuation (i f - algebraMap E K' (χ' c')) < 1 :=
      hχ' (i f) c' (by rw [h1, hf, hcc])
    have matrix_linear_eq_lem_9940 : W.valuation (algebraMap E K' (χ' c' - algebraMap F E (χ c))) < 1 := by
      have : algebraMap E K' (χ' c' - algebraMap F E (χ c)) =
          (i f - algebraMap E K' (algebraMap F E (χ c))) - (i f - algebraMap E K' (χ' c')) := by
        rw [map_sub]; ring
      rw [this]; exact Valuation.map_sub_lt _ e1 e2
    exact sub_eq_zero.1 (schemes_curves_eq_zero_of_val_lem W hW _ matrix_linear_eq_lem_9940)
  · intro h_diff_on_diff_eventually_hyp f' a matrix_eq_lem_2288
    have mem : ∀ {b}, b ∈ Algebra.adjoin E ((fun z : LaurentSeries F => z.map (algebraMap F E)) ''
        (regularOff j : Set (LaurentSeries F))) → b ∈ regularOff j' :=
      fun hb => by rw [h2]; exact hb
    have key : ∀ b (hb : b ∈ Algebra.adjoin E ((fun z : LaurentSeries F =>
        z.map (algebraMap F E)) '' (regularOff j : Set (LaurentSeries F)))),
        ∃ f', j' f' = b ∧ W.valuation (f' - algebraMap E K' (χ' ⟨b, mem hb⟩)) < 1 := by
      intro b hb
      induction hb using Algebra.adjoin_induction with
      | mem b hb =>
        obtain ⟨c, hc, rfl⟩ := hb
        obtain ⟨f, hf⟩ := matrix_linear_exists_lem_970 j c hc
        refine ⟨i f, by rw [h1, hf], ?_⟩
        rw [h_diff_on_diff_eventually_hyp ⟨c, hc⟩ _ rfl]
        exact gen f ⟨c, hc⟩ hf
      | algebraMap r =>
        refine ⟨algebraMap E _ r, j'.commutes r, ?_⟩
        rw [show χ' ⟨_, _⟩ = r from χ'.commutes r, sub_self, map_zero]
        exact zero_lt_one
      | add mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 hb1 hb2 ih1 ih2 =>
        obtain ⟨f1, rfl, v1⟩ := ih1
        obtain ⟨f2, rfl, v2⟩ := ih2
        refine ⟨f1 + f2, map_add j' _ _, ?_⟩
        have e : ∀ h, χ' ⟨j' f1 + j' f2, h⟩ = χ' ⟨j' f1, mem hb1⟩ + χ' ⟨j' f2, mem hb2⟩ :=
          fun h => by rw [← map_add χ']; rfl
        rw [e, map_add, add_sub_add_comm]
        exact Valuation.map_add_lt _ v1 v2
      | mul mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 hb1 hb2 ih1 ih2 =>
        obtain ⟨f1, rfl, v1⟩ := ih1
        obtain ⟨f2, rfl, v2⟩ := ih2
        refine ⟨f1 * f2, map_mul j' _ _, ?_⟩
        have e : ∀ h, χ' ⟨j' f1 * j' f2, h⟩ = χ' ⟨j' f1, mem hb1⟩ * χ' ⟨j' f2, mem hb2⟩ :=
          fun h => by rw [← map_mul χ']; rfl
        rw [e, map_mul]
        have hA1 := hle (χ' ⟨j' f1, mem hb1⟩)
        generalize algebraMap E K' (χ' ⟨j' f1, mem hb1⟩) = A1 at v1 hA1 ⊢
        have hA2 := hle (χ' ⟨j' f2, mem hb2⟩)
        generalize algebraMap E K' (χ' ⟨j' f2, mem hb2⟩) = A2 at v2 hA2 ⊢
        have hf2 : W.valuation f2 ≤ 1 := by
          have : f2 = (f2 - A2) + A2 := by ring
          rw [this]; exact Valuation.map_add_le _ v2.le hA2
        have : f1 * f2 - A1 * A2 = (f1 - A1) * f2 + A1 * (f2 - A2) := by ring
        rw [this]
        refine Valuation.map_add_lt _ ?_ ?_
        · rw [map_mul]; exact (mul_le_of_le_one_right' hf2).trans_lt v1
        · rw [map_mul, mul_comm]; exact (mul_le_of_le_one_right' hA1).trans_lt v2
    have ha : a.1 ∈ Algebra.adjoin E ((fun z : LaurentSeries F => z.map (algebraMap F E)) ''
        (regularOff j : Set (LaurentSeries F))) := by
      have h3 : ∀ b, b ∈ regularOff j' → b ∈ extend_2 (regularOff j) E :=
        fun b hb => by rw [h2] at hb; exact hb
      exact h3 _ a.2
    obtain ⟨f'', hf'', hv''⟩ := key a.1 ha
    obtain rfl := hinj (hf''.trans matrix_eq_lem_2288.symm)
    exact hv''

end SchemesCurvesNs240

theorem SchemesCurvesNs240 : IsCoreArithmeticEqPred2908 := by
  intro hG h_log_sum_mem_hyp_16 hCF h_step_hyp_63160 F E _ _ _ _ _ C
  refine ⟨SchemesCurvesNs240.matrix_linear_eq_lem_478 F E C, ?_⟩
  intro C' p hp
  have : PerfectField E := Algebra.IsAlgebraic.perfectField F
  obtain ⟨i, h_step_hyp_22842, schemes_curves_le_lem_436, h_step_hyp_56160⟩ := hCF F E C C' p hp
  let h_step_hyp_42638 : Algebra C.field C'.field := i.toAlgebra
  let h_step_hyp_5930 : Algebra F C'.field := ((algebraMap E C'.field).comp (algebraMap F E)).toAlgebra
  have : IsScalarTower F E C'.field := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F C.field C'.field :=
    IsScalarTower.of_algebraMap_eq fun a => (h_step_hyp_22842 a).symm
  obtain ⟨h_step_hyp_46376, -, hgen, -⟩ := hG.words' F C
  obtain ⟨-, -, h_step_hyp_46490, -⟩ := hG.words' E C'
  have htop : IntermediateField.adjoin E (Set.range (algebraMap C.field C'.field)) = ⊤ := schemes_curves_le_lem_436
  refine ⟨SchemesCurvesNs240.artin_galois_eq_lem_7680 h_step_hyp_46490
    (hG.val_fld_4650 F C.field E C'.field h_step_hyp_46376 inferInstance htop _ hgen),
    SchemesCurvesNs240.schemesCurvesDef_132 hp, ?_⟩
  obtain ⟨-, eL, h_mem_hyp_3708⟩ := hG.val_fld_5968 E C'
  have fibre : ∀ (x : C.CoreArithmeticNs62) (j : C.field →ₐ[F] LaurentSeries F), IsArtinGaloisIffPred116 x j →
      ∃ j' : C'.field →ₐ[E] LaurentSeries E, (∀ f, j' (i f) = (j f).map (algebraMap F E)) ∧
        MilnorWood.regularOff j' = MilnorWood.extend_2 (MilnorWood.regularOff j) E ∧
        ∀ y, p y = x.polynomial_rings_prop_lem_22 → ∀ f, f ∈ (eL y).1 ↔ 0 ≤ (j' f).order := by
    intro x j hj
    obtain ⟨j', h1, h2, h3⟩ := h_log_sum_mem_hyp_16 F C.field E C'.field h_step_hyp_46376 inferInstance htop j hj.1
    refine ⟨j', h1, h2, fun y hy => h3 _ fun f => ?_⟩
    show i f ∈ (eL y).1.toSubring ↔ _
    rw [(h_mem_hyp_3708 y).1, (h_step_hyp_56160 y f).1, hy, hj.2]
  refine ⟨fun x => ?_, fun x j hj => ?_⟩
  · obtain ⟨j, hj⟩ := (hG.val_fld_3682 F C).1 x
    obtain ⟨j', -, -, h3⟩ := fibre x j hj
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hy
      apply eL.injective
      apply Subtype.ext
      ext f
      rw [h3 y hy, h3 _ (SchemesCurvesNs240.schemes_curves_eq_lem_2812 hp x)]
    · rintro rfl
      exact SchemesCurvesNs240.schemes_curves_eq_lem_2812 hp x
  · obtain ⟨j', h1, h2, h3⟩ := fibre x j hj
    have hinj : Function.Injective j' := j'.toRingHom.injective
    refine ⟨j', ⟨?_, fun f => ?_⟩, h2, ?_⟩
    · obtain ⟨t, ht⟩ := hj.1
      refine ⟨i t, ?_⟩
      have matrix_linear_exists_lem_1318 : j t ≠ 0 := by
        rintro h0
        rw [h0, HahnSeries.order_zero] at ht
        exact zero_ne_one ht
      rw [h1, SchemesCurvesNs240.witt_subspace_eq_lem_2570 _ matrix_linear_exists_lem_1318, ht]
    · rw [← h3 _ (SchemesCurvesNs240.schemes_curves_eq_lem_2812 hp x),
        ← (h_mem_hyp_3708 (SchemesCurvesNs240.schemesCurvesDef_132 hp x).polynomial_rings_prop_lem_22).1]
      exact Iff.rfl
    · intro y χ χ' core_arithmetic_eq_lem_15176
      have hyc := SchemesCurvesNs240.schemes_curves_eq_lem_2812 hp y
      set y' := (SchemesCurvesNs240.schemesCurvesDef_132 hp y).polynomial_rings_prop_lem_22 with hy'
      have h_mem_hyp_1406 : ∀ f, VanishesAt y' f ↔ (eL y').1.valuation f < 1 :=
        (hG.polynomial_rings_le_lem_78 E C' y' (eL y').1 (h_mem_hyp_3708 y').1).1
      have hle : ∀ d : E, (eL y').1.valuation (algebraMap E C'.field d) ≤ 1 :=
        fun d => ((eL y').1.valuation_le_one_iff _).2 ((eL y').2 d)
      have gen : ∀ f (c : MilnorWood.regularOff j), j f = c.1 →
          (eL y').1.valuation (i f - algebraMap E C'.field (algebraMap F E (χ c))) < 1 := by
        intro f c hfc
        rw [← h_mem_hyp_1406, ← h_step_hyp_22842, ← map_sub, (h_step_hyp_56160 y' _).2, hyc]
        exact core_arithmetic_eq_lem_15176 f c hfc
      have := SchemesCurvesNs240.schemes_curves_prop_of_val_lem_2 i j j' h1 h2 (eL y').1 (eL y').2 χ χ' gen
      rw [← this]
      exact forall₂_congr fun f' a => imp_congr_right fun _ => h_mem_hyp_1406 _


end Arithmetic2.SmoothCurve
