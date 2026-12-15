import Proofs.SchemesCurves.ParshinSchemeExistsPred12
import Proofs.SchemesCurves.CoreArithmeticNs50Map
import Proofs.ArtinGalois.AbelianHeightsNs112ArtinGalois3012

noncomputable section

namespace Arithmetic2.Parshin.CoreArithmeticNs50

open CategoryTheory SmoothCurve AlgebraicGeometry Polynomial IntermediateField ConvexMeasureNs34 IsLocalRing KaehlerDifferential
open AbelianHeightsNs112 (IsIdealPrimeExistsPred2 abs_exists_lem_108)

variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}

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

theorem logDef (hk : Scheme.SchemesCurvesStruct36) (hB : CoreArithmeticStruct334) (hS : IsArtinGaloisIffPred110) (hC : AbelianHeightsStateNs.MatrixLinearNs724) [PerfectField F] {x y : K}
    {a a' : O[X]} {n : ℕ}
    (hK : IsFunctionField F K) (hx : Transcendental F x) (hy : 2 * y ≠ 0) (h1 : SchemesCurvesStruct196 O x a)
    (h2 : SchemesCurvesStruct196 O x⁻¹ a') (hc : IsCoprime a' a'.derivative) (h3 : IsIdealPrimeExistsPred2 O x y n)
    (h4 : IsIdealPrimeExistsPred2 O x⁻¹ (y / x ^ 4) 0) (a0 : a.coeff 0 ∈ maximalIdeal O) (a1 : a.coeff 1 = 0)
    (H : ∀ (k : Type) [Field k] [Algebra O k], {c : k | aeval c a = 0 ∧ aeval c a.derivative = 0}.encard ≤ 1) :
    ∃ C : SmoothCurve F, Nonempty (C.field ≃ₐ[F] K) ∧ IsSchemeExistsPred12 C O n ∧ IsSchemeExistsPred10 C O n := by
  classical
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx isAlgebraic_zero
  obtain ⟨G⟩ := hB.val_fld_762 O K x hx0
  obtain ⟨G', i, hi⟩ := hB.val_fld_6742 F K O x G hx0
  obtain ⟨C, e, he, ⟨eK⟩, -⟩ := hB.val_fld_3902 F K x G' hK hx
  have hI := SchemesCurvesNs570.witt_subspace_eq_lem_48 O K x G
  have h_step_hyp_2004 : IsProper G.t := (hB.val_fld_2732 O K x G hx0).1 (by
    rintro ψ (rfl | rfl)
    exacts [h1.fin, h2.fin])
  have h_step_hyp_26672 : GeometricallyReduced G.t := SchemesCurvesNs570.schemes_curves_prop_lem_778 O K x G (by
    rintro ψ (rfl | rfl) k _ _
    exacts [h1.red k, h2.red k])
  have hpb : IsPullback (e.hom ≫ i) C.hom G.t (Spec.map (CommRingCat.ofHom O.subtype)) := by
    have h0 : IsPullback e.hom C.hom G'.t (𝟙 _) := IsPullback.of_horiz_isIso ⟨by simp [he]⟩
    simpa using h0.paste_horiz hi
  have hM : IsSchemePropPred10 C O 1 G.t (e.hom ≫ i) := by
    refine ⟨h_step_hyp_2004, h_step_hyp_26672, hpb, SchemesCurvesNs570.artin_galois_iff_of_mvpoly_poly_lem_72 F K O x a a' (SchemesCurvesNs678 hC) h1 h2 G, fun k _ s => ?_⟩
    obtain ⟨φ, rfl⟩ := Spec.map_surjective s
    let := φ.hom.toAlgebra
    exact (SchemesCurvesNs570.count_2 F K O x a a' hS h1 h2 hc G k).trans_le (H k)
  have := G.val_fld_5124
  have := G.val_fld_4572
  obtain ⟨δ, m, d, hD, hN, h3⟩ := h3
  obtain ⟨δ', m', d', hD', hN', -⟩ := h4
  have d0 : δ ⟨x, m⟩ ≠ 0 := fun h => hy (neg_eq_zero.1 (d.symm.trans (congrArg Subtype.val h)))
  have mvpoly_poly_det_exists_lem_2 : (δ' ⟨x⁻¹, m'⟩ : K) * x ^ 4 = δ ⟨x, m⟩ := by rw [d, d']; field_simp
  have h0 : δ ≠ 0 := fun h => d0 (by simp [h])
  obtain ⟨θ, ι, c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, combinatoricsGraphDef_290⟩ := abs_exists_lem_108 hC G.t G.a δ G.abs_le_lem_908 h0 hD hN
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
  obtain ⟨δ₀, linear_recurrence_eq_lem_96, mvpolyPolyDerivDef_68, -, matrix_linear_le_lem_842⟩ := h1.deriv_sum_eq_of_coeff_lem
  obtain ⟨E⟩ := matrix_linear_le_lem_842 (ResidueField O)
  obtain ⟨φ, hφ⟩ := E.symm ⟨0, by rw [← coeff_zero_eq_aeval_zero']; exact (residue_eq_zero_iff _).2 a0, by
    rw [← coeff_zero_eq_aeval_zero', coeff_derivative, zero_add, a1, zero_mul, map_zero]⟩
  obtain ⟨q, hq⟩ : ∃ q : PrimeSpectrum (convex_measure_eq_lem_122 O x), q = .comap φ.toRingHom (closedPoint _) := ⟨_, rfl⟩
  have witt_subspace_eq_lem_336 : (spec φ.toRingHom ≫ G.a) (closedPoint _) = G.a q := by rw [hq]; rfl
  have core_arithmetic_exists_lem_182 : ¬(G.t.stalkMap (G.a q)).hom.FormallySmooth := by
    rw [SchemesCurvesNs570.ideal_prime_iff_of_scheme_lem G.t G.a G.abs_le_lem_908 q, hS _ _ δ₀ mvpolyPolyDerivDef_68 linear_recurrence_eq_lem_96 q.asIdeal]
    rintro ⟨b, hb⟩
    refine hb ?_
    rw [hq]
    exact Ideal.mem_comap.2 ((hφ b).symm ▸ zero_mem _ : φ (δ₀ b) ∈ _)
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
  obtain ⟨U, hU⟩ : ∃ U : G.X → G.X.Opens, ∀ y, y ∈ U y ∧ IsNodalChart G.t (U y) (c y • θ) ∧ ∀ z ∈ U y,
      IsUnitAt z (c y / c z) ∧ (¬(G.t.stalkMap z).hom.FormallySmooth → CombinatoricsGraphChainNs G.t (U y) (c y • θ) z n) := by
    refine ⟨fun z => if z ∈ G.a.opensRange then G.a.opensRange else G.b.opensRange, fun y => ?_⟩
    dsimp only
    split_ifs with hy
    · rw [matrix_deriv_coeff_eq_lem y hy, one_smul]
      refine ⟨hy, c1, fun z hz => ⟨by rw [matrix_deriv_coeff_eq_lem z hz, div_one]; exact one z, fun h => .inr fun b hb => ?_⟩⟩
      obtain ⟨r : PrimeSpectrum (convex_measure_eq_lem_122 O x), rfl⟩ := hz
      rw [SchemesCurvesNs570.ideal_prime_iff_of_scheme_lem G.t G.a G.abs_le_lem_908 r, hS _ _ δ hD h0 r.asIdeal] at h
      obtain ⟨s, hs, h5⟩ := combinatoricsGraphDef_290 r b hb
      exact h3 r (by simpa using h) s hs b h5
    · rw [IsCoreArithmeticLtPred24 y hy, ← matrix_linear_eq_lem_9940]
      refine ⟨polynomial_rings_iff_lem_290 y hy, h_eq_hyp_2988, fun z hz => ⟨?_, fun h => ?_⟩⟩
      · by_cases h : z ∈ G.a.opensRange
        · rw [matrix_deriv_coeff_eq_lem z h, div_one]
          exact ⟨u0, (matrixLinearDef_96 z).1 h, (ub z).1 hz⟩
        · rw [IsCoreArithmeticLtPred24 z h, div_self u0]
          exact one z
      · obtain ⟨r : PrimeSpectrum (convex_measure_eq_lem_122 O x⁻¹), rfl⟩ := hz
        obtain ⟨δ₁, matrixLinearDef_936, coreArithmeticDef_2922, -, mvpoly_poly_eq_zero_of_prime_val_lem⟩ := h2.deriv_sum_eq_of_coeff_lem
        rw [SchemesCurvesNs570.ideal_prime_iff_of_scheme_lem G.t G.b G.prop_fld_1838 r, hS _ _ δ₁ coreArithmeticDef_2922 matrixLinearDef_936 r.asIdeal] at h
        obtain ⟨E'⟩ := mvpoly_poly_eq_zero_of_prime_val_lem r.asIdeal.ResidueField
        obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := E' ⟨IsScalarTower.toAlgHom O _ _, fun b =>
          Ideal.algebraMap_residueField_eq_zero.mpr (by_contra fun hb => h ⟨b, hb⟩)⟩
        obtain ⟨v, v', core_arithmetic_eq_lem_15176⟩ := hc
        simpa [abelianHeightsDef_260, complexAnalyticDef_38] using congrArg (aeval w) core_arithmetic_eq_lem_15176
  refine ⟨C, ⟨eK⟩, ⟨1, G.X, hI, G.t, _, U, θ, c, hM, card_le_lem_296, hU⟩, 1, G.X, hI, G.t, _,
    fun z => if (G.t.stalkMap z).hom.FormallySmooth then 1 else n, U, θ, c, hM, fun y => ⟨(hU y).1, (hU y).2.1, ?_,
      fun z hz => ((hU y).2.2 z hz).1⟩, card_le_lem_296, ResidueField O, _, spec (algebraMap O _), {spec φ.toRingHom ≫ G.a},
    fun p hp => Finset.mem_singleton.1 hp ▸ ⟨?_, witt_subspace_eq_lem_336 ▸ core_arithmetic_exists_lem_182⟩, ?_⟩
  · dsimp only
    split_ifs with h
    exacts [.inl rfl, ((hU y).2.2 y (hU y).1).2 h]
  · rw [Category.assoc, G.abs_le_lem_908, ← Spec.map_comp]
    exact congrArg spec φ.comp_algebraMap
  · rw [Finset.sum_singleton, witt_subspace_eq_lem_336]
    exact (if_neg core_arithmetic_exists_lem_182).ge

open NumberField DynamicalSetting AbelianHeightsNs112.LinearRecurrenceNs34 in
open ConvexMeasureNs34.SchemesCurvesNs424 (ConvexMeasureNs174 core_arithmetic_prop_of_prime_lem_32 ideal_prime_eq_lem_46 schemes_curves_eq_lem_562 schemes_curves_prop_of_coeff_lem) in
theorem core_arithmetic_eq_lem_17024 (g : WittSubspaceLawsNs2.PolynomialRingsStruct232) (derivDef_58 : CoreArithmeticNs3662.ArtinGaloisNs3152.ArtinGaloisStruct266) (hb : CoreArithmeticStruct334) (hj : AbelianHeightsStateNs.WittSubspaceStruct26)
    (hr : AbelianHeightsStateNs.ConvexMeasureNs60) (hc : AbelianHeightsStateNs.MatrixLinearNs724) (hs : AbelianHeightsStateNs.IsIdealPrimeExistsPred) : IsPrimeSpectrumValExistsPred8 := by
  intro m m0
  obtain ⟨c, hm⟩ : ∃ c : ℕ, c = 5 ^ m := ⟨_, rfl⟩
  have c0 : c ≠ 0 := hm ▸ pow_ne_zero m (by norm_num)
  obtain ⟨linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486, core_arithmetic_eq_lem_17608, core_arithmetic_eq_lem_2572⟩ := coeff_nat_deg_eq_zero_lem_28 (c : ConvexMeasureNs174)
  have a1 : (c : ConvexMeasureNs174) ∈ maximalIdeal ConvexMeasureNs174 ^ m := by
    rw [hm, Nat.cast_pow, Nat.cast_ofNat]
    exact Ideal.pow_mem_pow schemes_curves_eq_lem_562 m
  have a2 := Ideal.pow_le_self m0.ne' a1
  have u : IsUnit (6 * (1 - (c : ConvexMeasureNs174) ^ 3) ^ 2) := .mul (by simpa using ideal_prime_eq_lem_46 6 (by norm_num))
    ((isUnit_one_sub_self_of_mem_nonunits _ (Ideal.pow_mem_of_mem _ a2 3 three_pos)).pow 2)
  have q0 : ConvexMeasureNs174.subtype c ≠ 0 := by
    rw [map_natCast]
    exact Nat.cast_ne_zero.mpr c0
  have sep : Squarefree ((A (c : ConvexMeasureNs174)).map ConvexMeasureNs174.subtype) := by
    rw [separable_eq_lem_10]
    exact (separable_eq_lem_2 (by simpa only [map_mul, map_pow, map_sub, map_one, map_ofNat] using u.map ConvexMeasureNs174.subtype)
      q0.isUnit).squarefree
  obtain ⟨K, _, _, x, y, hd, hdr, hK, hli, hreg⟩ := SchemesCurvesNs902 hb _ sep (by rw [separable_eq_lem_10, deg_nat_deg_eq_lem_20])
  have : CharZero K := algebraRat.charZero K
  have sumDef_200 : y ≠ 0 := fun h => hd.2.2.2 (h ▸ zero_mem _)
  have core_arithmetic_eq_of_prime_lem_4 := deriv_coprime_eq_lem_2 u
  have h_step_hyp_22606 : IsUnit ((A (c : ConvexMeasureNs174)).coeff 8) := core_arithmetic_eq_lem_17608 ▸ isUnit_one
  have sq := schemes_curves_prop_of_coeff_lem _ 8 h_step_hyp_22606 sep
  rw [schemes_curves_eq_of_inj_lem_6 (f := ConvexMeasureNs174.subtype) Subtype.val_injective, poly_deriv_eq_lem_90] at hdr
  obtain ⟨C, ⟨e⟩, hT, hD⟩ := logDef g.scheme_eq_lem_210 hb (schemes_curves_eq_lem_2738 hr hc hs) hc hK hd.1 (mul_ne_zero two_ne_zero sumDef_200)
    (SchemesCurvesAdjoinNs hj SchemesCurvesNs548 ℚ K ConvexMeasureNs174 x y _ core_arithmetic_prop_of_prime_lem_32 hd sq ⟨8, h_step_hyp_22606⟩ (discr_log_prime_le_lem u))
    (SchemesCurvesAdjoinNs hj SchemesCurvesNs548 ℚ K ConvexMeasureNs174 x⁻¹ (y / x ^ 4) _ core_arithmetic_prop_of_prime_lem_32 hdr (Separable.squarefree core_arithmetic_eq_of_prime_lem_4)
      ⟨0, core_arithmetic_eq_lem_2572 ▸ isUnit_one⟩ (ideal_deriv_prop_of_coprime_lem _ core_arithmetic_eq_of_prime_lem_4)) core_arithmetic_eq_of_prime_lem_4
    (AbelianHeightsNs112.schemes_curves_prop_of_ideal_deriv_lem (n := m) hj SchemesCurvesNs548 core_arithmetic_prop_of_prime_lem_32 hd sq (discr_log_prime_le_lem u)
      (.inr ⟨mvpoly_poly_mem_lem_184 u, fun h => q0 (by rw [← linear_recurrence_eq_lem_476, h, map_zero]), by rwa [linear_recurrence_eq_lem_476], linear_recurrence_eq_lem_486⟩))
    (AbelianHeightsNs112.schemes_curves_prop_of_ideal_deriv_lem hj SchemesCurvesNs548 core_arithmetic_prop_of_prime_lem_32 hdr (Separable.squarefree core_arithmetic_eq_of_prime_lem_4) (ideal_deriv_prop_of_coprime_lem _ core_arithmetic_eq_of_prime_lem_4) (.inl rfl))
    (by rwa [linear_recurrence_eq_lem_476]) linear_recurrence_eq_lem_486 fun k _ _ => Set.encard_le_one_iff.mpr fun a d h h' =>
      (InjMvpolyPolyStruct u k a h.1 h.2).trans (InjMvpolyPolyStruct u k d h'.1 h'.2).symm
  obtain ⟨l, core_arithmetic_le_lem_6338, hl⟩ := ArtinGaloisNs2700.zmod_exists_lem_60 g.place
  have h3 := schemes_curves_le_of_lin_indep_lem hb C K e hK _ hli hreg
  have h0 : ¬IsSchemeExistsPred8 C (l.maximalIdeal.valuation ℚ).valuationSubring 0 := fun h => by
    obtain ⟨n, z, G, hG⟩ := WittSubspaceLawsNs2.ArtinGaloisNs1980 g.scheme_eq_lem_210 ℚ C
    obtain ⟨K', _, _, _, _, j, P, abs_exists_lem_148, gen, -, -, rat⟩ :=
      WittSubspaceLawsNs2.SchemesCurvesNs60 g.scheme_eq_lem_210 g.val_fld_6100 g.galois_finrank_exists_lem_2 g.val_fld_4454 g.val_fld_5400 g.tower ℚ C n z G hG
    let ι : K →+* K' := j.comp e.symm.toRingEquiv.toRingHom
    have e2 : ι y ^ 2 = ι x ^ 8 - c * ι x ^ 6 - ι x ^ 2 + c := by
      rw [← map_pow, hd.2.2.1, separable_eq_lem_10, map_natCast]
      simp [A]
    have top : adjoin ArtinGaloisStruct462 {ι x, ι y} = ⊤ := by
      refine top_le_iff.mp (abs_exists_lem_148.2.ge.trans (adjoin_le_iff.mpr ?_))
      rintro _ ⟨a, rfl⟩
      have h1 : Subfield.closure (Set.range (algebraMap ℚ K) ∪ {x, y}) ≤
          (adjoin ArtinGaloisStruct462 {ι x, ι y}).toSubfield.comap ι := Subfield.closure_le.mpr (by
        rintro _ (⟨q, rfl⟩ | rfl | rfl)
        · simp
        · exact subset_adjoin ArtinGaloisStruct462 {ι _, ι y} (by simp)
        · exact subset_adjoin ArtinGaloisStruct462 {ι x, ι _} (by simp))
      rw [show j a = ι (e a) by simp [ι]]
      exact h1 (hd.2.1.ge (IntermediateField.mem_top (x := e a)))
    obtain ⟨D, hD⟩ := g.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_2444 ArtinGaloisStruct462 K' (ι x) fun b hc => by
      obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq (b ^ 8 - c * b ^ 6 - b ^ 2 + c) two_pos
      have h1 : ι y ^ 2 = algebraMap ArtinGaloisStruct462 K' c' ^ 2 := by
        rw [e2, ← map_pow _ c', hc', hc]
        simp
      obtain ⟨w, hw, -⟩ := CoreArithmeticNs3662.MatrixLinearNs232.prime_spectrum_abs_mem_lem (k := ArtinGaloisStruct462) (F := K')
      have h2 : adjoin ArtinGaloisStruct462 {ι x, ι y} ≤ ⊥ := adjoin_le_iff.mpr (by
        rintro _ (rfl | rfl)
        · exact hc ▸ IntermediateField.algebraMap_mem _ b
        · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h | h <;> rw [h]
          exacts [IntermediateField.algebraMap_mem _ c', neg_mem (IntermediateField.algebraMap_mem ⊥ c')])
      obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp (h2 (top.ge (IntermediateField.mem_top (x := w))))
      exact hw (isAlgebraic_algebraMap a)
    have convexMeasureDef_866 : P.WittSubspaceNs42 ℚ (ι x) := (rat _).mpr ⟨_, rfl⟩
    exact artin_galois_not_of_fin_place_lem g.polynomial_rings_mem_of_has_deriv_deriv_lem derivDef_58 g.val g.place P ⟨ι x, D, hD⟩ l top
      ((map_ne_zero ι).mpr sumDef_200) c0 (hm ▸ dvd_pow_self 5 m0.ne') e2 convexMeasureDef_866 core_arithmetic_le_lem_6338
      (WittSubspaceLawsNs2.artin_galois_eq_lem_9734 g.polynomial_rings_mem_of_has_deriv_deriv_lem g.scheme_eq_lem_210 g.val_fld_6100 g.artin_galois_iff_of_mvpoly_poly_lem_72 g.val_fld_5884 ℚ K' C j abs_exists_lem_148 n P _ l 0 (by omega) rat convexMeasureDef_866 h)
  refine ⟨C, l.maximalIdeal, h3, Order.one_le_iff_ne_zero.mp (le_iInf₂ fun ν hν => ?_), hl ▸ hT, hl ▸ hD⟩
  exact Nat.one_le_cast.mpr (Nat.pos_of_ne_zero fun h => h0 (h ▸ hν))

theorem convexMeasureDef_638 (h : IsPrimeSpectrumValExistsPred8) : IsPrimeSpectrumValExistsPred16 :=
  have ⟨C, l, h1, _, _, h2⟩ := h 2 two_pos
  ⟨C, l, h1, h2⟩

end Arithmetic2.Parshin.CoreArithmeticNs50
