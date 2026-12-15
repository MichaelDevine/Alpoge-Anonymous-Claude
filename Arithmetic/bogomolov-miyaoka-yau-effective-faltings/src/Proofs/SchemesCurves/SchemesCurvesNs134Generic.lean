import Proofs.SchemesCurves.SchemesCurvesNs134SchemesCurvesEq
import Proofs.ArtinGalois.SchemesCurvesNs134Ring

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs134
open ArtinGaloisNs1868.V Polynomial IntermediateField TensorProduct CategoryTheory AlgebraicGeometry SmoothCurve Limits
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {Q : Fin m → CoreArithmeticNs226 K L} {d : Derivation K L L} {k : ℕ}
  {A : MatrixLinearNs52 Q d k} (S : Space2 A)

theorem generic : spec S.X.ι ≫ S.X.X.fromSpecStalk (genericPoint S.X.X) ≫ S.π =
    spec (algebraMap K L) ≫ spec S.T.ι ≫ S.T.X.fromSpecStalk (genericPoint S.T.X) := by
  rw [← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Scheme.SpecMap_stalkSpecializes_fromSpecStalk
    ((genericPoint_spec S.T.X).specializes (y := S.π (genericPoint S.X.X)) trivial)]
  simp only [← Category.assoc, ← Spec.map_comp]
  congr 2
  ext a
  have := S.compat (genericPoint S.X.X) a
  simpa [RingHom.algebraMap_toAlgebra] using this

theorem schemes_curves_iff_lem_12 {O : Subring L} {x y : L} (h : IsMatrixLinearNeZeroPred60 O (x / y)) : IsMatrixLinearNeZeroPred60 O x ↔ IsMatrixLinearNeZeroPred60 O y := by
  obtain ⟨x0, sumDef_200⟩ := div_ne_zero_iff.1 h.1
  refine ⟨fun u => ⟨sumDef_200, ?_, ?_⟩, fun u => ⟨x0, ?_, ?_⟩⟩
  · convert mul_mem h.2.2 u.2.1 using 1; field_simp
  · convert mul_mem h.2.1 u.2.2 using 1; field_simp
  · convert mul_mem h.2.1 u.2.1 using 1; field_simp
  · convert mul_mem h.2.2 u.2.2 using 1; field_simp

section
variable {Δ : SchemesCurvesNs262 K L m} {R : Subring K} {E : Type} [Field E]

theorem schemes_curves_prop_of_scheme_lem_320 {M : Type} [Field M] [Algebra E M] {P : Set (ValuationSubring M)} (φ : CoreArithmeticNs1128 Δ R Q E P)
    (g : Δ.CoreArithmeticNs3170 R Q d k) {Z T : Scheme.{0}} [Z.IsSeparated] (π : Z ⟶ T) (a : Spec (.of R) ⟶ T) [Mono a]
    (u : ∀ b, Spec (.of (Δ.ring R b)) ⟶ Z) (uo : ∀ b, IsOpenImmersion (u b))
    (complexAnalyticDef_138 : ∀ b b', spec (Subring.subtype _) ≫ u b = spec (Subring.subtype _) ≫ u b')
    (sq : ∀ b, u b ≫ π = spec (algebraMap _ _) ≫ a) (cover : ∀ y, π y ∈ Set.range a → ∃ b q, u b q = y) :
    ∃ w : ∀ b, Spec (.of (ring φ b)) ⟶ pullback π (spec φ.ψ ≫ a), CoreArithmeticNs1474 _ w ∧
      (∀ b, w b ≫ pullback.fst _ _ = spec (tensor_liouville_le_lem_2 φ b) ≫ u b) ∧ ∀ b, w b ≫ pullback.snd _ _ = spec (convex_measure_le_lem_46 φ b) := by
  let t := spec φ.ψ ≫ a
  have pb : ∀ b, IsPullback (spec (convex_measure_le_lem_46 φ b)) (spec (tensor_liouville_le_lem_2 φ b)) t (u b ≫ π) := fun b => by
    rw [sq]
    simpa only [Category.comp_id] using (isPullback_SpecMap_of_isPushout _ _ _ _ (schemes_curves_prop_lem φ b)).paste_vert
      (.of_vert_isIso_mono (f := a) ⟨(Category.id_comp _).symm⟩)
  have ex : ∀ b, ∃ w : Spec (.of (ring φ b)) ⟶ pullback π t, w ≫ pullback.fst _ _ = spec (tensor_liouville_le_lem_2 φ b) ≫ u b ∧
      w ≫ pullback.snd _ _ = spec (convex_measure_le_lem_46 φ b) := fun b => ⟨pullback.lift (spec (tensor_liouville_le_lem_2 φ b) ≫ u b) (spec (convex_measure_le_lem_46 φ b))
        (by rw [Category.assoc, (pb b).w]), pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  choose w abelianHeightsDef_260 complexAnalyticDef_38 using ex
  have tensorPower : ∀ b, IsPullback (w b) (spec (tensor_liouville_le_lem_2 φ b)) (pullback.fst π t) (u b) := fun b =>
    .of_right (by rw [complexAnalyticDef_38]; exact pb b) (abelianHeightsDef_260 b) (IsPullback.of_hasPullback π t).flip
  obtain ⟨D, i, inj, hi⟩ := MvpolyPolyStruct6 φ g
  have agree : ∀ b b', spec (i b) ≫ u b = spec (i b') ≫ u b' := fun b b' => inj_eq_of_mvpoly_poly_lem _ inj (by
    have : ∀ b, ((RingHom.fst _ _).comp D.subtype).comp (i b) = Subring.subtype _ := fun b =>
      RingHom.ext fun y => congrArg Prod.fst (hi b y)
    rw [← Category.assoc, ← Category.assoc, schemes_curves_eq_of_scheme_lem_720, schemes_curves_eq_of_scheme_lem_720, this, this, complexAnalyticDef_138 b b'])
  have polynomial_rings_iff_lem_290 : CoreArithmeticNs1474 (pullback π t) w := by
    refine ⟨fun b => MorphismProperty.of_isPullback (P := @IsOpenImmersion) (tensorPower b).flip (uo b), fun y => ?_,
      fun b b' => pullback.hom_ext ?_ ?_⟩
    · obtain ⟨b, q, hq⟩ := cover (pullback.fst π t y) (by
        rw [← Scheme.Hom.comp_apply, pullback.condition]
        exact ⟨(pullback.snd π t ≫ spec φ.ψ) y, by rw [← Scheme.Hom.comp_apply, Category.assoc]⟩)
      obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback (tensorPower b) y q hq.symm
      exact ⟨b, z, hz⟩
    · have : ∀ b, (ring φ b).subtype.comp (tensor_liouville_le_lem_2 φ b) = ((RingHom.snd _ _).comp D.subtype).comp (i b) := fun b =>
        RingHom.ext fun y => (congrArg Prod.snd (hi b y)).symm
      rw [Category.assoc, Category.assoc, abelianHeightsDef_260, abelianHeightsDef_260, ← Category.assoc, ← Category.assoc, schemes_curves_eq_of_scheme_lem_720, schemes_curves_eq_of_scheme_lem_720, this, this,
        ← schemes_curves_eq_of_scheme_lem_720 (i b), ← schemes_curves_eq_of_scheme_lem_720 (i b'), Category.assoc, Category.assoc, agree b b']
    · rw [Category.assoc, Category.assoc, complexAnalyticDef_38, complexAnalyticDef_38, schemes_curves_eq_of_scheme_lem_720, schemes_curves_eq_of_scheme_lem_720, artin_galois_eq_lem_8304, artin_galois_eq_lem_8304]
  exact ⟨w, polynomial_rings_iff_lem_290, abelianHeightsDef_260, complexAnalyticDef_38⟩

theorem IsCoreArithmeticEqPred2836 {C : SmoothCurve E} {P : Set (ValuationSubring C.field)} (φ : CoreArithmeticNs1128 Δ R Q E P) (b : Bool)
    (c : Spec (.of (ring φ b)) ⟶ C.X) [IsOpenImmersion c]
    (cg : C.X.fromSpecStalk (genericPoint C.X) = spec (Subring.subtype _) ≫ c) (q : PrimeSpectrum (ring φ b))
    {ch : ComplexAnalyticNs64 K L m} (hch : ch ∈ Δ.artin_galois_iff_of_mvpoly_poly_lem_72 b) (h z : Δ.ring R b) (hh : h.1 = ch.val ch.h) (hz : z.1 = ch.coeff_tot_deg_le_of_abs_lem Q)
    (hr : tensor_liouville_le_lem_2 φ b h ∉ q.asIdeal) : tensor_liouville_le_lem_2 φ b z ∈ q.asIdeal ↔ ∃ O ∈ P, O.toSubring = localRing (c q) := by
  obtain ⟨-, l, hl⟩ := core_arithmetic_eq_lem_1570.val_fld_5968 E C
  have val := SchemesCurvesNs638.ideal_val_iff_of_prime_scheme_lem _ c (𝟙 _) (by rw [Category.comp_id, cg]) (c q) q rfl _ (hl (c q)).1
  have hx : ∀ y : C.field, y ∈ tendsto_eq_lem_112 (⊤ : Subring E) y := fun y =>
    core_arithmetic_iff_lem_894.2 (isIntegral_algebraMap (x := (⟨y, witt_subspace_mem_lem_370 rfl⟩ : gen (⊤ : Subring E) {y})))
  have mk := φ.marks b ch hch h z (l (c q)).1 hh hz (l (c q)).2 (val ⟨_, hx _⟩).1
    (le_antisymm ((ValuationSubring.valuation_le_one_iff _ _).2 (val (tensor_liouville_le_lem_2 φ b h)).1)
      (not_lt.1 fun n => hr ((val (tensor_liouville_le_lem_2 φ b h)).2.2 n)))
  refine ((val (tensor_liouville_le_lem_2 φ b z)).2.trans mk).trans ⟨fun o => ⟨_, o, (hl _).1⟩, fun ⟨O, o, e⟩ => ?_⟩
  rwa [ValuationSubring.toSubring_injective ((hl _).1.trans e.symm)]

end

end SchemesCurvesNs134
open SchemesCurvesNs134 CategoryTheory AlgebraicGeometry SmoothCurve Limits

theorem schemes_curves_eq_lem_1276 (_ : CoreArithmeticStruct394) : IsSchemesCurvesIffPred36 := by
  intro K L _ _ _ _ _ _ m Q d k A S _ _ j hj E _ _ C P f φ hf
  obtain ⟨hV, hU, hπ⟩ := S.artin_galois_eq_lem_7100 j hj
  obtain ⟨a, combinatoricsGraphDef_350, ar, complex_analytic_eq_lem_432, -⟩ := ideal_prime_iff_lem_10 S.T hV
  choose u uo galois_mem_lem complexAnalyticDef_138 sumDef_606 using fun b => ideal_prime_iff_lem_10 S.X (hU b)
  have := matrix_linear_eq_lem_202 S.T.b
  have := matrix_linear_eq_lem_202 S.X.b
  have := matrix_linear_eq_lem_202 C.hom
  let t := spec φ.ψ ≫ a
  have := matrix_linear_eq_lem_202 (pullback.snd S.π t)
  have sq : ∀ b, u b ≫ S.π = spec (algebraMap _ _) ≫ a := fun b =>
    inj_eq_of_mvpoly_poly_lem (Subring.subtype _) Subtype.val_injective (by
      rw [reassoc_of% complexAnalyticDef_138, generic, ← complex_analytic_eq_lem_432, ← Category.assoc, ← Category.assoc, schemes_curves_eq_of_scheme_lem_720, schemes_curves_eq_of_scheme_lem_720]; rfl)
  obtain ⟨w, polynomial_rings_iff_lem_290, abelianHeightsDef_260, complexAnalyticDef_38⟩ := schemes_curves_prop_of_scheme_lem_320 φ (A.good j hj) S.π a u uo (fun b b' => (complexAnalyticDef_138 b).trans (complexAnalyticDef_138 b').symm) sq
    fun y h => by
      have : y ∈ S.π ⁻¹ᵁ S.V j := ar.le h
      rw [hπ] at this
      exact this.elim (fun h => ⟨false, (galois_mem_lem false).ge h⟩) fun h => ⟨true, (galois_mem_lem true).ge h⟩
  obtain ⟨c, hc, cg⟩ := schemes_curves_eq_lem_1308 C φ.x φ.tr
  obtain ⟨e, he⟩ := hc.prime_spectrum_ideal_norm_ideal_le_lem_2 polynomial_rings_iff_lem_290
  refine ⟨t, e.hom ≫ pullback.fst _ _, ?_, fun p => ?_⟩
  · have : e.hom ≫ pullback.snd _ _ = C.hom := hc.ext fun b => inj_eq_of_mvpoly_poly_lem (Subring.subtype _) Subtype.val_injective (by
      rw [reassoc_of% he, complexAnalyticDef_38, ← reassoc_of% cg, SchemesCurvesNs666.schemes_curves_eq_of_scheme_lem_1180, schemes_curves_eq_of_scheme_lem_720, artin_galois_eq_lem_8304])
    exact .of_iso_pullback ⟨by rw [← this, Category.assoc, Category.assoc, pullback.condition]⟩ e rfl this
  obtain ⟨b, q, rfl⟩ := hc.cover p
  have := hc.isOpen b
  have e1 : (e.hom ≫ pullback.fst _ _) (c b q) = u b (PrimeSpectrum.comap (tensor_liouville_le_lem_2 φ b) q) := by
    rw [← Scheme.Hom.comp_apply, reassoc_of% he, abelianHeightsDef_260]; rfl
  obtain ⟨ch, hch, h, z, hh, hz, hr, le⟩ := convex_measure_exists_lem_112 (A.good j hj) b _ (PrimeSpectrum.comap (tensor_liouville_le_lem_2 φ b) q).2.ne_top
  have un := hf j hj b ch hch _ (le _ (((hU b).2.2.2 _).1 ((galois_mem_lem b).le ⟨_, rfl⟩)) ((sumDef_606 b _ h).2 hr).2.2)
  rw [one_mul] at un
  rw [e1, ← mvpoly_poly_tot_deg_iff_lem_10, schemes_curves_iff_lem_12 (y := ch.coeff_tot_deg_le_of_abs_lem Q) un, ← hz, sumDef_606, not_not]
  exact IsCoreArithmeticEqPred2836 φ b (c b) (cg b) q hch h z hh hz hr

end Arithmetic2.CoreArithmeticNs50
