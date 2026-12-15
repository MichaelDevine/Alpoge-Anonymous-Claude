import Proofs.SchemesCurves.CoreArithmeticNs50Map
import Proofs.SchemesCurves.AbelianHeightsNs112AbsExists108
import Proofs.SchemesCurves.ConvexMeasureNs34WittSubspaceEq
import Proofs.SchemesCurves.SchemeSettingPolynomialRingsExists
import Proofs.SchemesCurves.SchemeSettingIdealEq108
import Proofs.SchemesCurves.SchemesCurvesNs762SchemesCurvesNs30

noncomputable section
namespace Arithmetic2.Parshin.SchemeSetting.SchemesCurvesNs762
open CategoryTheory SmoothCurve AlgebraicGeometry ConvexMeasureNs34 KaehlerDifferential
open AbelianHeightsNs112 (abs_exists_lem_108)
open CoreArithmeticNs50 (schemes_curves_mem_lem_408)
open scoped TensorProduct
variable {F K O : Type} [Field K] [CommRing O] [Algebra O K]

theorem artin_galois_eq_lem_84 (hK : Scheme.SchemesCurvesStruct36) {𝒳 : Scheme.{0}} [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) [IsProper t] {x : K}
    (j : Spec (.of (convex_measure_eq_lem_122 O x)) ⟶ 𝒳) [IsOpenImmersion j] {ι : convex_measure_eq_lem_122 O x →+* 𝒳.functionField}
    (g : genericPoint 𝒳 ∈ j.opensRange) (h : spec ι ≫ j = 𝒳.fromSpecStalk (genericPoint 𝒳)) {z : 𝒳} {m}
    (h1 : ι ⟨x, m⟩ ^ 2 ∈ localRing z) (h2 : ∀ a, ι (algebraMap O _ a) ∈ localRing z) : z ∈ j.opensRange := by
  refine schemes_curves_mem_lem_408 hK t (isAffineOpen_opensRange j) g fun W hW => ?_
  have int : ∀ f, _root_.IsIntegral W f → f ∈ W := fun f hf => by
    obtain ⟨w, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hf
    exact w.2
  have h3 := int _ (IsIntegral.of_pow two_pos (isIntegral_algebraMap (x := (⟨_, hW _ h1⟩ : W))))
  let χ : integralClosure (Algebra.adjoin O {x}) K →+* 𝒳.functionField := ι
  let χ' := χ.comp (algebraMap (Algebra.adjoin O {x}) _)
  let φ : Algebra.adjoin O {x} →+* W := χ'.codRestrict W
    fun ⟨a, ha⟩ => by
      induction ha using Algebra.adjoin_induction with
      | mem y hy => obtain rfl : y = x := hy; exact h3
      | algebraMap a => exact hW _ (h2 a)
      | add y w h h' hy hw => exact (congrArg (· ∈ W) (map_add χ' ⟨y, h⟩ ⟨w, h'⟩)).mpr (add_mem hy hw)
      | mul y w h h' hy hw => exact (congrArg (· ∈ W) (map_mul χ' ⟨y, h⟩ ⟨w, h'⟩)).mpr (mul_mem hy hw)
  rintro _ ⟨g, a, rfl⟩
  have le : ⊤ ≤ j ⁻¹ᵁ j.opensRange := fun q _ => ⟨q, rfl⟩
  have e : j.appLE _ _ le ≫ (Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom ι = 𝒳.presheaf.germ _ _ g := by
    have e1 : ∀ f : Spec _ ⟶ 𝒳, f = 𝒳.fromSpecStalk (genericPoint 𝒳) → ∀ h', f.appLE j.opensRange ⊤ h' ≫
        (Scheme.ΓSpecIso _).hom = 𝒳.presheaf.germ _ _ g := by
      rintro _ rfl h'
      rw [Scheme.Hom.appLE, Scheme.fromSpecStalk_app g, Category.assoc, Category.assoc, Category.assoc,
        ← Functor.map_comp_assoc, Subsingleton.elim (_ ≫ _ : _ ⟶ Opposite.op ⊤) (𝟙 _)]
      simp
    rw [← e1 _ h fun q _ => ⟨_, rfl⟩, ← Scheme.ΓSpecIso_naturality, ← Category.assoc, Scheme.Hom.appTop,
      Scheme.Hom.app_eq_appLE]
    exact congrArg (· ≫ _) (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _)
  rw [← e]
  exact int _ ((integralClosure.isIntegral _).map_of_comp_eq φ χ rfl)

def ArtinGaloisNs20 (O : Type) [CommRing O] [Algebra O K] (x y : K) : Prop :=
  Module.Finite (Algebra.adjoin O {x}) (integralClosure (Algebra.adjoin O {x}) K) ∧
    (∀ (k : Type) [Field k] [Algebra O k], _root_.IsReduced (k ⊗[O] convex_measure_eq_lem_122 O x)) ∧
    ∃ (δ : Derivation O (convex_measure_eq_lem_122 O x) (convex_measure_eq_lem_122 O x)) (m : x ∈ convex_measure_eq_lem_122 O x), (δ ⟨x, m⟩ : K) = -y ∧ IsDualising δ ∧
      IsNodal δ

theorem flat [IsDedekindDomain O] (inj : Function.Injective (algebraMap O K)) {x : K} (G : CoreArithmeticNs3992 O x) : Flat G.t := by
  have := G.val_fld_5124
  have := G.val_fld_4572
  have H : ∀ (S : Subalgebra O K) (j : Spec (.of S) ⟶ G.X) [IsOpenImmersion j], j ≫ G.t = spec (algebraMap O S) →
      Flat (j.opensRange.ι ≫ G.t) := fun S j _ h => by
    have : Module.IsTorsionFree O S := Module.isTorsionFree_iff_algebraMap_injective.mpr fun a b e =>
      inj (congrArg Subtype.val e)
    have : Flat (spec (algebraMap O S)) := by
      rw [HasRingHomProperty.Spec_iff (P := @Flat)]
      exact RingHom.flat_algebraMap_iff.2 inferInstance
    rw [← j.isoOpensRange_inv_comp, Category.assoc, h]
    infer_instance
  have : IsZariskiLocalAtSource @Flat.{0} := HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @Flat.{0})
    (fun b : Bool => cond b G.a.opensRange G.b.opensRange)
    (top_le_iff.mp fun y _ => TopologicalSpace.Opens.mem_iSup.mpr ?_) ?_
  · rcases G.cover.ge (Set.mem_univ y) with h | h
    exacts [⟨true, h⟩, ⟨false, h⟩]
  · rintro (_ | _)
    exacts [H _ _ G.prop_fld_1838, H _ _ G.abs_le_lem_908]

theorem logDef (matrix_linear_eq_lem_7804 : ArtinGaloisNs206) (hB : CoreArithmeticStruct334) (hC : AbelianHeightsStateNs.MatrixLinearNs724) [Field F] [NumberField F] [IsDedekindDomain O]
    [Algebra O F] [IsFractionRing O F] [Algebra F K] [IsScalarTower O F K] {x y : K} (hK : IsFunctionField F K)
    (hx : Transcendental F x) (hy : y ≠ 0) (h1 : ArtinGaloisNs20 O x y) (h2 : ArtinGaloisNs20 O x⁻¹ (y / x ^ 4)) :
    ∃ (C : SmoothCurve F) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳),
      Nonempty (C.field ≃ₐ[F] K) ∧ IsStable C f i := by
  have hk := matrix_linear_eq_lem_7804.toSchemesCurvesStruct36
  classical
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx isAlgebraic_zero
  obtain ⟨G⟩ := hB.val_fld_762 O K x hx0
  obtain ⟨G', i, hi⟩ := abs_le_lem_6 (F := F) hB.val_fld_5770 G hx0
  obtain ⟨C, e, he, ⟨eK⟩, -⟩ := hB.val_fld_3902 F K x G' hK hx
  have hI := SchemesCurvesNs570.witt_subspace_eq_lem_48 O K x G
  have h_step_hyp_2004 : IsProper G.t := (hB.val_fld_2732 O K x G hx0).1 (by
    rintro ψ (rfl | rfl)
    exacts [h1.1, h2.1])
  have h_step_hyp_26672 : GeometricallyReduced G.t := SchemesCurvesNs570.schemes_curves_prop_lem_778 O K x G (by
    rintro ψ (rfl | rfl) k _ _
    exacts [h1.2.1 k, h2.2.1 k])
  have hpb : IsPullback (e.hom ≫ i) C.hom G.t (Spec.map (CommRingCat.ofHom (algebraMap O F))) := by
    have h0 : IsPullback e.hom C.hom G'.t (𝟙 _) := IsPullback.of_horiz_isIso ⟨by simp [he]⟩
    simpa using h0.paste_horiz hi
  have := G.val_fld_5124
  have := G.val_fld_4572
  obtain ⟨δ, m, d, hD, hN⟩ := h1.2.2
  obtain ⟨δ', m', d', hD', hN'⟩ := h2.2.2
  have d0 : δ ⟨x, m⟩ ≠ 0 := fun h => hy (neg_eq_zero.1 (d.symm.trans (congrArg Subtype.val h)))
  have mvpoly_poly_det_exists_lem_2 : (δ' ⟨x⁻¹, m'⟩ : K) * x ^ 4 = δ ⟨x, m⟩ := by rw [d, d']; field_simp
  have h0 : δ ≠ 0 := fun h => d0 (by simp [h])
  obtain ⟨θ, ι, c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, -⟩ := abs_exists_lem_108 hC G.t G.a δ G.abs_le_lem_908 h0 hD hN
  obtain ⟨θ', ι', h_eq_hyp_2988, -, h_eq_hyp_6766, h_step_hyp_322, -⟩ := abs_exists_lem_108 hC G.t G.b δ' G.prop_fld_1838
    (fun h => d0 (Subtype.ext (by simp [← mvpoly_poly_det_exists_lem_2, h]))) hD' hN'
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (G.meet.lift _ _ (matrix_linear_eq_lem_12938.trans h_eq_hyp_6766.symm))
  have polynomial_rings_eq_lem_7434 := G.meet.lift_fst _ _ (matrix_linear_eq_lem_12938.trans h_eq_hyp_6766.symm)
  have norm_abs_exists_lem_14 := G.meet.lift_snd _ _ (matrix_linear_eq_lem_12938.trans h_eq_hyp_6766.symm)
  rw [← hψ, ← Spec.map_comp, Spec.map_inj] at polynomial_rings_eq_lem_7434 norm_abs_exists_lem_14
  replace polynomial_rings_eq_lem_7434 : ∀ b, ι b = ψ.hom (Subalgebra.inclusion le_sup_left b) := fun b => (congrArg (·.hom b) polynomial_rings_eq_lem_7434).symm
  replace norm_abs_exists_lem_14 : ∀ b, ι' b = ψ.hom (Subalgebra.inclusion le_sup_right b) := fun b => (congrArg (·.hom b) norm_abs_exists_lem_14).symm
  have e1 : ι' ⟨x⁻¹, m'⟩ * ι ⟨x, m⟩ = 1 := by
    rw [polynomial_rings_eq_lem_7434, norm_abs_exists_lem_14, ← map_mul, ← map_one ψ.hom]
    exact congrArg _ (Subtype.ext (inv_mul_cancel₀ hx0))
  have e2 : ι' (δ' ⟨x⁻¹, m'⟩) * ι ⟨x, m⟩ ^ 4 = ι (δ ⟨x, m⟩) := by
    rw [polynomial_rings_eq_lem_7434, polynomial_rings_eq_lem_7434, norm_abs_exists_lem_14, ← map_pow, ← map_mul]
    exact congrArg _ (Subtype.ext mvpoly_poly_det_exists_lem_2)
  have matrix_linear_eq_lem_9940 : θ' = -ι ⟨x, m⟩ ^ 2 • θ := by
    have h := congrArg (D (Base G.t) _) e1
    rw [Derivation.leibniz, (combinatoricsGraphDef_634 _).2, (h_step_hyp_322 _).2, Derivation.map_one_eq_zero, smul_smul, smul_smul,
      add_eq_zero_iff_neg_eq] at h
    refine smul_right_injective _ ((map_ne_zero_iff ι c2).2 d0) ?_
    calc ι (δ ⟨x, m⟩) • θ' = ι ⟨x, m⟩ ^ 3 • (ι ⟨x, m⟩ * ι' (δ' ⟨x⁻¹, m'⟩)) • θ' := by
          rw [smul_smul, ← e2]; congr 1; ring
      _ = ι (δ ⟨x, m⟩) • -ι ⟨x, m⟩ ^ 2 • θ := by
          rw [← h, ← neg_smul, smul_smul, smul_smul]
          congr 1
          linear_combination -(ι ⟨x, m⟩ ^ 2 * ι (δ ⟨x, m⟩)) * e1
  have ga := Scheme.SchemesCurvesNs682.matrix_linear_eventually_of_ideal_lem c1
  have gb := Scheme.SchemesCurvesNs682.matrix_linear_eventually_of_ideal_lem h_eq_hyp_2988
  have la : ∀ z ∈ G.a.opensRange, ∀ b, ι b ∈ localRing z := fun z hz b =>
    ((hk.sections O _ G.t _ ga).2.1 _).1 (combinatoricsGraphDef_634 b).1 z hz
  have lb : ∀ z ∈ G.b.opensRange, ∀ b, ι' b ∈ localRing z := fun z hz b =>
    ((hk.sections O _ G.t _ gb).2.1 _).1 (h_step_hyp_322 b).1 z hz
  have polynomial_rings_iff_lem_290 : ∀ z ∉ G.a.opensRange, z ∈ G.b.opensRange := fun z => (G.cover.ge (Set.mem_univ z)).resolve_left
  have cc : ∀ a, ι' (algebraMap O _ a) = ι (algebraMap O _ a) := fun a => by
    rw [polynomial_rings_eq_lem_7434, norm_abs_exists_lem_14, AlgHom.commutes, AlgHom.commutes]
  obtain ⟨u, hu⟩ : ∃ u, u = -ι ⟨x, m⟩ ^ 2 := ⟨_, rfl⟩
  have u0 : u ≠ 0 := hu ▸ neg_ne_zero.2 (pow_ne_zero 2 (right_ne_zero_of_mul_eq_one e1))
  have u1 : u⁻¹ = -ι' ⟨x⁻¹, m'⟩ ^ 2 := by rw [hu, eq_inv_of_mul_eq_one_left e1, inv_neg, inv_pow]
  have matrixLinearDef_96 : ∀ z, z ∈ G.a.opensRange ↔ u ∈ localRing z := fun z => ⟨fun h => hu ▸ neg_mem (pow_mem (la z h _) 2),
    fun h => by_contra fun hz => hz (artin_galois_eq_lem_84 hk G.t G.a ga matrix_linear_eq_lem_12938 (neg_mem_iff.1 (hu ▸ h)) fun a =>
      cc a ▸ lb z (polynomial_rings_iff_lem_290 z hz) _)⟩
  have ub : ∀ z, z ∈ G.b.opensRange ↔ u⁻¹ ∈ localRing z := fun z => ⟨fun h => u1 ▸ neg_mem (pow_mem (lb z h _) 2),
    fun h => by_contra fun hz => hz (artin_galois_eq_lem_84 hk G.t G.b gb h_eq_hyp_6766 (neg_mem_iff.1 (u1 ▸ h)) fun a =>
      cc a ▸ la z (by_contra fun h' => hz (polynomial_rings_iff_lem_290 z h')) _)⟩
  have one : ∀ z : G.X, IsUnitAt z 1 := fun z => ⟨one_ne_zero, one_mem _, by simp⟩
  rw [← hu] at matrix_linear_eq_lem_9940
  obtain ⟨c, matrix_deriv_coeff_eq_lem, IsCoreArithmeticLtPred24⟩ : ∃ c : G.X → G.X.functionField, (∀ z ∈ G.a.opensRange, c z = 1) ∧ ∀ z ∉ G.a.opensRange, c z = u :=
    ⟨fun z => if z ∈ G.a.opensRange then 1 else u, fun z h => if_pos h, fun z h => if_neg h⟩
  have card_le_lem_296 : IsAmple c := fun y => by
    by_cases hy : y ∈ G.a.opensRange
    · refine ⟨1, one_pos, 1, _, hy, isAffineOpen_opensRange _, fun z => ?_⟩
      by_cases hz : z ∈ G.a.opensRange
      · rw [matrix_deriv_coeff_eq_lem z hz, one_pow, div_one]
        exact ⟨one_mem _, iff_of_true hz (one z)⟩
      · rw [IsCoreArithmeticLtPred24 z hz, pow_one, one_div]
        exact ⟨(ub z).1 (polynomial_rings_iff_lem_290 z hz), iff_of_false hz fun h => hz ((matrixLinearDef_96 z).2 (inv_inv u ▸ h.2.2))⟩
    · refine ⟨1, one_pos, u, _, polynomial_rings_iff_lem_290 y hy, isAffineOpen_opensRange _, fun z => ?_⟩
      by_cases hz : z ∈ G.a.opensRange
      · rw [matrix_deriv_coeff_eq_lem z hz, one_pow, div_one, ub]
        exact ⟨(matrixLinearDef_96 z).1 hz, fun h => ⟨u0, (matrixLinearDef_96 z).1 hz, h⟩, fun h => h.2.2⟩
      · rw [IsCoreArithmeticLtPred24 z hz, pow_one, div_self u0]
        exact ⟨one_mem _, iff_of_true (polynomial_rings_iff_lem_290 z hz) (one z)⟩
  obtain ⟨U, hU⟩ : ∃ U : G.X → G.X.Opens, ∀ y, y ∈ U y ∧ IsNodalChart G.t (U y) (c y • θ) := by
    refine ⟨fun z => if z ∈ G.a.opensRange then G.a.opensRange else G.b.opensRange, fun y => ?_⟩
    dsimp only
    split_ifs with hy
    · rw [matrix_deriv_coeff_eq_lem y hy, one_smul]
      exact ⟨hy, c1⟩
    · rw [IsCoreArithmeticLtPred24 y hy, ← matrix_linear_eq_lem_9940]
      exact ⟨polynomial_rings_iff_lem_290 y hy, h_eq_hyp_2988⟩
  have hM : IsModel C G.t (e.hom ≫ i) := by
    refine ⟨hpb, h_step_hyp_2004, flat ?_ G, h_step_hyp_26672, fun y => ?_⟩
    · rw [IsScalarTower.algebraMap_eq O F K]
      exact (algebraMap F K).injective.comp (IsFractionRing.injective O F)
    · obtain ⟨hy, V, h, g, hU, hV, δ, hD, hn, -⟩ := hU y
      exact ⟨U y, δ, hy, V, h, hU, hV, δ, fun _ => rfl, hD, hn⟩
  let : Algebra O C.field := ((algebraMap F C.field).comp (algebraMap O F)).toAlgebra
  have : IsScalarTower O F C.field := .of_algebraMap_eq fun _ => rfl
  exact ⟨C, G.X, G.t, _, ⟨eK⟩, (SchemesCurvesNs518.core_arithmetic_eq_lem_17060 matrix_linear_eq_lem_7804 (SchemesCurvesNs218 matrix_linear_eq_lem_7804) (SchemesCurvesNs962 matrix_linear_eq_lem_7804) hM hU).1 card_le_lem_296⟩

end Arithmetic2.Parshin.SchemeSetting.SchemesCurvesNs762
