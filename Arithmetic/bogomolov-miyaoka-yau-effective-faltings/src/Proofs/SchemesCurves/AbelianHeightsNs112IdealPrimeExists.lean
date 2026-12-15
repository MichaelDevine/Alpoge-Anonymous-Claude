import Proofs.SchemesCurves.ParshinSchemeExistsPred6
import Proofs.SchemesCurves.AbelianHeightsNs112AbsExists108
import Proofs.ArtinGalois.ArtinGaloisNs512Done

noncomputable section

namespace Arithmetic2.Parshin.AbelianHeightsNs112

open CategoryTheory SmoothCurve AlgebraicGeometry Polynomial IntermediateField ConvexMeasureNs34 IsLocalRing KaehlerDifferential

variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}

def IsIdealPrimeExistsPred2 (O : ValuationSubring F) (x y : K) (n : ℕ) : Prop := ∃ (δ : Derivation O (convex_measure_eq_lem_122 O x) (convex_measure_eq_lem_122 O x))
  (h : x ∈ convex_measure_eq_lem_122 O x), (δ ⟨x, h⟩ : K) = -(2 * y) ∧ IsDualising δ ∧ IsNodal δ ∧ ∀ q : PrimeSpectrum (convex_measure_eq_lem_122 O x),
    (∀ b, δ b ∈ q.asIdeal) → ∀ s ∉ q.asIdeal,
      ∀ c : O, s * algebraMap O _ c ∈ Ideal.span (Set.range δ) → c ∈ maximalIdeal O ^ n

open SchemesCurvesAdjoinNs in
theorem schemes_curves_prop_of_ideal_deriv_lem (matrix_eq_zero_lem_168 : AbelianHeightsStateNs.WittSubspaceStruct26) (hR : SchemesCurvesStruct216) [IsDiscreteValuationRing O] {x y : K} {a : O[X]}
    {n : ℕ} (h2 : IsUnit (2 : O)) (hd : IsSchemesCurvesEqPred150 x y (a.map O.subtype)) (hsq : Squarefree a)
    (hU : Algebra.FormallyUnramified O (O[X] ⧸ Ideal.span {a, a.derivative}))
    (H : n = 0 ∨ .X ∈ Ideal.span {a, a.derivative} ∧ a.coeff 0 ≠ 0 ∧ a.coeff 0 ∈ maximalIdeal O ^ n ∧ a.coeff 1 = 0) :
    IsIdealPrimeExistsPred2 O x y n := by
  have hrep := fun z => hR F K O x y a h2 hd hsq z
  obtain ⟨hx, -, hy2, hy⟩ := hd
  obtain ⟨δ, hδ⟩ := matrix_eq_zero_lem_168 O (convex_measure_eq_lem_122 O x) 1 (val_exists_of_deriv_coeff_lem hrep hx hy hy2)
  have hs := witt_subspace_le_lem_2 (a := a) hrep hδ h2
  have core_arithmetic_le_lem_1694 : schemesCurvesDef_10 hrep ∈ Ideal.span (Set.range δ) := hs ▸ Ideal.subset_span (by simp)
  have y2 : aeval (schemesCurvesDef_798 hrep) a.derivative ∈ Ideal.span (Set.range δ) := hs ▸ Ideal.subset_span (by simp)
  refine ⟨δ, (schemesCurvesDef_798 hrep).2, congrArg Subtype.val (schemes_curves_eq_lem_1624 (a := a) hrep hδ), ⟨1, _, hδ⟩, ?_, fun q hq s hsq c hc => ?_⟩
  · unfold IsNodal
    rw [hs]
    exact deriv_eq_lem_12 hrep hx hy hy2 hU
  obtain rfl | ⟨hX, a0, a1, a2⟩ := H
  · simp
  have le : Ideal.span (Set.range δ) ≤ q.asIdeal := Ideal.span_le.mpr (by rintro _ ⟨b, rfl⟩; exact hq b)
  have witt_subspace_eq_lem_336 : aeval (schemesCurvesDef_798 hrep) a ∈ q.asIdeal := schemes_curves_eq_lem_2782 hrep hy2 ▸ Ideal.pow_mem_of_mem _ (le core_arithmetic_le_lem_1694) 2 two_pos
  have core_arithmetic_exists_lem_182 : schemesCurvesDef_798 hrep ∈ q.asIdeal := by
    obtain ⟨u, v, e⟩ := Ideal.mem_span_pair.mp hX
    rw [← aeval_X (R := O) (schemesCurvesDef_798 hrep), ← e, map_add, map_mul, map_mul]
    exact add_mem (Ideal.mul_mem_left _ _ witt_subspace_eq_lem_336) (Ideal.mul_mem_left _ _ (le y2))
  have matrix_linear_ne_zero_lem_334 (p : O[X]) : aeval (schemesCurvesDef_798 hrep) p ∈ q.asIdeal ↔ p.coeff 0 ∈ q.asIdeal.comap (algebraMap O _) := by
    conv_lhs => rw [← p.X_mul_divX_add, map_add, map_mul, aeval_X, aeval_C]
    exact Ideal.add_mem_iff_right _ (Ideal.mul_mem_right _ _ core_arithmetic_exists_lem_182)
  have core_arithmetic_exists_lem_1208 : q.asIdeal.comap (algebraMap O _) = maximalIdeal O :=
    eq_maximalIdeal (Ideal.IsPrime.isMaximal inferInstance fun h => a0 (h.le ((matrix_linear_ne_zero_lem_334 a).mp witt_subspace_eq_lem_336)))
  have hφ : (MvPolynomial.aeval 0 : MvPolynomial (Fin 2) O →ₐ[O] O ⧸ maximalIdeal O ^ n) (rel a) = 0 := by
    rw [rel, map_sub, map_pow, ← aeval_algHom_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X, Pi.zero_apply,
      Pi.zero_apply, ← coeff_zero_eq_aeval_zero', Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr a1]
    simp
  have h_mvpoly_poly_hyp_26 : mvpolyPolyDef_818 hrep hx hy hy2 _ hφ (schemesCurvesDef_10 hrep) = 0 := by rw [mvpoly_poly_eq_lem_1400 hrep, mvpoly_poly_eq_lem_388, MvPolynomial.aeval_X]; rfl
  have h_mem_hyp_3796 : mvpolyPolyDef_818 hrep hx hy hy2 _ hφ (schemesCurvesDef_798 hrep) = 0 := by rw [mvpoly_poly_iff_lem_32 hrep, mvpoly_poly_eq_lem_388, MvPolynomial.aeval_X]; rfl
  generalize mvpolyPolyDef_818 hrep hx hy hy2 _ hφ = φ at h_mvpoly_poly_hyp_26 h_mem_hyp_3796
  have h_coeff_eq_hyp_30 (p : O[X]) : φ (aeval (schemesCurvesDef_798 hrep) p) = algebraMap O _ (p.coeff 0) := by
    rw [← aeval_algHom_apply, h_mem_hyp_3796, coeff_zero_eq_aeval_zero']
  obtain ⟨u, v, e⟩ := Ideal.mem_span_pair.mp (hs ▸ hc)
  obtain ⟨p, p', rfl⟩ := rep hrep s
  have p0 : IsUnit (p.coeff 0) := by
    by_contra h
    exact hsq (add_mem ((matrix_linear_ne_zero_lem_334 p).mpr (core_arithmetic_exists_lem_1208.ge h)) (Ideal.mul_mem_left _ _ (le core_arithmetic_le_lem_1694)))
  have := congrArg φ e
  simp only [map_add, map_mul, h_mvpoly_poly_hyp_26, h_coeff_eq_hyp_30, coeff_derivative, zero_add, a2, map_zero, mul_zero, zero_mul, add_zero,
    AlgHom.commutes] at this
  rw [← map_mul, eq_comm, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem] at this
  exact (Ideal.unit_mul_mem_iff_mem _ p0).mp this

theorem logDef (hB : CoreArithmeticStruct334) (hS : IsArtinGaloisIffPred110) (hC : AbelianHeightsStateNs.MatrixLinearNs724) [PerfectField F] {x y : K} {a a' : O[X]} {n : ℕ}
    (hK : IsFunctionField F K) (hx : Transcendental F x) (hy : 2 * y ≠ 0) (h1 : SchemesCurvesStruct196 O x a)
    (h2 : SchemesCurvesStruct196 O x⁻¹ a') (hc : IsCoprime a' a'.derivative) (h3 : IsIdealPrimeExistsPred2 O x y n)
    (h4 : IsIdealPrimeExistsPred2 O x⁻¹ (y / x ^ 4) 0) (a0 : a.coeff 0 ∈ maximalIdeal O) (a1 : a.coeff 1 = 0)
    (H : ∀ (k : Type) [Field k] [Algebra O k], {c : k | aeval c a = 0 ∧ aeval c a.derivative = 0}.encard ≤ 1) :
    ∃ C : SmoothCurve F, Nonempty (C.field ≃ₐ[F] K) ∧ (0 < n → IsSumSchemeExistsPred C O (1 / n)) ∧ IsSchemeExistsPred6 C O n := by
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
  have hT (hn : 0 < n) : IsSumSchemeExistsPred C O (1 / n) := by
    refine ⟨1, G.X, hI, G.t, _, fun z => if (G.t.stalkMap z).hom.FormallySmooth then 1 else n, hM,
      fun z => by dsimp only; split_ifs <;> omega, fun y => ?_, fun k _ o T hT => ?_⟩
    · rcases G.cover.ge (Set.mem_univ y) with hy | hy
      · obtain ⟨θ, hθ⟩ := ArtinGaloisNs512.schemes_curves_exists_of_scheme_lem_18 hS hC ⟨δ, h0, hD, hN, h3⟩ G.t G.a G.abs_le_lem_908
        exact ⟨_, θ, hy, hθ⟩
      · obtain ⟨θ, hθ⟩ := ArtinGaloisNs512.schemes_curves_exists_of_scheme_lem_18 hS hC (ArtinGaloisNs512.schemes_curves_prop_of_deriv_coprime_lem h2 hc n) G.t G.b G.prop_fld_1838
        exact ⟨_, θ, hy, hθ⟩
    · have h4 : (T.card : ℝ) ≤ 1 := by
        have : (T : Set (Spec (.of k) ⟶ G.X)).encard ≤ (1 : ℕ) :=
          le_trans (Set.encard_le_encard fun p hp => hT p hp) (hM.2.2.2.2 k o)
        rw [Set.encard_coe_eq_coe_finsetCard] at this
        exact_mod_cast this
      dsimp only
      rw [Finset.sum_congr rfl fun p hp => by rw [if_neg (hT p hp).2], Finset.sum_const, nsmul_eq_mul]
      exact mul_le_of_le_one_left (by positivity) h4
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
  have matrix_linear_ne_zero_lem_334 : G.a q ∈ G.a.opensRange := ⟨q, rfl⟩
  refine ⟨C, ⟨eK⟩, hT, 1, G.X, hI, G.t, _, fun z => if z = G.a q then n else 1,
    fun z => if z ∈ G.a.opensRange then G.a.opensRange else G.b.opensRange, θ,
    fun z => if z ∈ G.a.opensRange then 1 else -ι ⟨x, m⟩ ^ 2, hM, fun z => ?_, ResidueField O, _,
    spec (algebraMap O _), 1, 1, fun _ => spec φ.toRingHom ≫ G.a, fun _ => 1, fun _ _ => 1,
    fun _ => ⟨?_, witt_subspace_eq_lem_336 ▸ core_arithmetic_exists_lem_182⟩, fun _ z => ?_, fun _ _ => ?_, linearIndependent_unique_iff.2 one_ne_zero, ?_⟩
  · dsimp only
    by_cases hz : z ∈ G.a.opensRange
    · rw [if_pos hz, if_pos hz, one_smul]
      refine ⟨hz, c1, ?_⟩
      split_ifs with h
      · rw [SchemesCurvesNs570.ideal_prime_iff_of_scheme_lem G.t G.a G.abs_le_lem_908 q, hS _ _ δ hD h0 q.asIdeal] at core_arithmetic_exists_lem_182
        refine .inr fun c hc => ?_
        obtain ⟨s, hs, h5⟩ := combinatoricsGraphDef_290 q c (h ▸ hc)
        exact h3 q (by simpa using core_arithmetic_exists_lem_182) s hs c h5
      · exact .inl rfl
    · rw [if_neg hz, if_neg hz, if_neg fun h : z = G.a q => hz (h ▸ matrix_linear_ne_zero_lem_334), ← matrix_linear_eq_lem_9940]
      exact ⟨(G.cover.ge (Set.mem_univ z)).resolve_left hz, h_eq_hyp_2988, .inl rfl⟩
  · rw [Category.assoc, G.abs_le_lem_908, ← Spec.map_comp]
    exact congrArg spec φ.comp_algebraMap
  · dsimp only
    split_ifs
    · simpa using (combinatoricsGraphDef_634 1).1
    · convert (h_step_hyp_322 (⟨x⁻¹, m'⟩ ^ 4)).1 using 1
      rw [map_pow, eq_inv_of_mul_eq_one_left e1]
      ring
  · dsimp only
    rw [witt_subspace_eq_lem_336, if_pos matrix_linear_ne_zero_lem_334, one_pow, div_one]
    exact ⟨1, map_one _, map_one _⟩
  · simp only [witt_subspace_eq_lem_336, if_true, Finset.univ_unique, Finset.sum_singleton, le_refl]

open ConvexMeasureNs34.SchemesCurvesNs424 (ConvexMeasureNs174 core_arithmetic_prop_of_prime_lem_32 schemes_curves_eq_lem_562 schemes_curves_prop_of_coeff_lem) in
theorem schemes_curves_prop_lem_286 (pl : WittSubspaceNs2.WittSubspaceNs188) (hb : CoreArithmeticStruct334) (hj : AbelianHeightsStateNs.WittSubspaceStruct26) (hr : AbelianHeightsStateNs.ConvexMeasureNs60)
    (hc : AbelianHeightsStateNs.MatrixLinearNs724) (hs : AbelianHeightsStateNs.IsIdealPrimeExistsPred) : IsPrimeSpectrumValExistsPred14 := by
  obtain ⟨K, _, _, x, y, hd, hdr, hK, hli, hreg⟩ := SchemesCurvesNs902 hb (ArtinGaloisNs512.A.map ConvexMeasureNs174.subtype)
    ArtinGaloisNs512.poly_separable_eq_lem.squarefree (by rw [ArtinGaloisNs512.linear_recurrence_eq_lem_492.natDegree_map, ArtinGaloisNs512.deg_nat_deg_eq_lem_20])
  have : CharZero K := algebraRat.charZero K
  have core_arithmetic_eq_of_prime_lem_4 : IsCoprime ArtinGaloisNs512.A.reverse ArtinGaloisNs512.A.reverse.derivative := ArtinGaloisNs512.poly_deriv_eq_lem_90 ▸ ArtinGaloisNs512.deriv_coprime_eq_lem_2
  have h_step_hyp_22606 : IsUnit (ArtinGaloisNs512.A.coeff 8) := ArtinGaloisNs512.coeff_eq_lem_882 ▸ isUnit_one
  have sq := schemes_curves_prop_of_coeff_lem _ 8 h_step_hyp_22606 ArtinGaloisNs512.poly_separable_eq_lem.squarefree
  have a1 : ArtinGaloisNs512.A.coeff 0 ∈ maximalIdeal ConvexMeasureNs174 ^ 2 := by
    rw [ArtinGaloisNs512.coeff_eq_zero_lem_140, show (25 : ConvexMeasureNs174) = 5 ^ 2 by norm_num]
    exact Ideal.pow_mem_pow schemes_curves_eq_lem_562 2
  have a0 : ArtinGaloisNs512.A.coeff 0 ≠ 0 := fun h => by
    have := congrArg ConvexMeasureNs174.subtype (ArtinGaloisNs512.coeff_eq_zero_lem_140 ▸ h)
    rw [map_ofNat, map_zero] at this
    norm_num at this
  rw [schemes_curves_eq_of_inj_lem_6 (f := ConvexMeasureNs174.subtype) Subtype.val_injective ArtinGaloisNs512.A] at hdr
  obtain ⟨C, ⟨e⟩, -, hT⟩ := AbelianHeightsNs112.logDef hb (schemes_curves_eq_lem_2738 hr hc hs) hc hK hd.1
    (mul_ne_zero two_ne_zero fun h : y = 0 => hd.2.2.2 (h ▸ zero_mem _))
    (SchemesCurvesAdjoinNs hj SchemesCurvesNs548 ℚ K ConvexMeasureNs174 x y ArtinGaloisNs512.A core_arithmetic_prop_of_prime_lem_32 hd sq ⟨8, h_step_hyp_22606⟩ ArtinGaloisNs512.discr_log_prime_le_lem)
    (SchemesCurvesAdjoinNs hj SchemesCurvesNs548 ℚ K ConvexMeasureNs174 x⁻¹ (y / x ^ 4) ArtinGaloisNs512.A.reverse core_arithmetic_prop_of_prime_lem_32 hdr (Separable.squarefree core_arithmetic_eq_of_prime_lem_4)
      ⟨0, by rw [ArtinGaloisNs512.poly_deriv_eq_lem_90, ArtinGaloisNs512.coeff_eq_lem_1026]; exact isUnit_one⟩ (ideal_deriv_prop_of_coprime_lem _ core_arithmetic_eq_of_prime_lem_4)) core_arithmetic_eq_of_prime_lem_4
    (AbelianHeightsNs112.schemes_curves_prop_of_ideal_deriv_lem hj SchemesCurvesNs548 core_arithmetic_prop_of_prime_lem_32 hd sq ArtinGaloisNs512.discr_log_prime_le_lem (.inr ⟨ArtinGaloisNs512.mvpoly_poly_mem_lem_184, a0, a1, ArtinGaloisNs512.ideal_deriv_coeff_eq_zero_lem⟩))
    (AbelianHeightsNs112.schemes_curves_prop_of_ideal_deriv_lem hj SchemesCurvesNs548 core_arithmetic_prop_of_prime_lem_32 hdr (Separable.squarefree core_arithmetic_eq_of_prime_lem_4) (ideal_deriv_prop_of_coprime_lem _ core_arithmetic_eq_of_prime_lem_4) (.inl rfl))
    (Ideal.pow_le_self two_ne_zero a1) ArtinGaloisNs512.ideal_deriv_coeff_eq_zero_lem fun k _ _ => Set.encard_le_one_iff.mpr fun c d h h' =>
      (ArtinGaloisNs512.InjMvpolyPolyStruct k c h.1 h.2).trans (ArtinGaloisNs512.InjMvpolyPolyStruct k d h'.1 h'.2).symm
  obtain ⟨l, -, hl⟩ := ArtinGaloisNs2700.zmod_exists_lem_60 pl
  exact ⟨C, l.maximalIdeal, schemes_curves_le_of_lin_indep_lem hb C K e hK _ hli hreg, hl ▸ hT⟩

end Arithmetic2.Parshin.AbelianHeightsNs112
