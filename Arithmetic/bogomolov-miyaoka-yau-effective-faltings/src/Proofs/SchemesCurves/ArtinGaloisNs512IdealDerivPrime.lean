import Proofs.SchemesCurves.ArtinGaloisNs512SchemesCurvesEq
import Proofs.SchemesCurves.ConvexMeasureNs34WittSubspaceEq
import Proofs.SchemesCurves.ConvexMeasureNs34AdjoinSubmodule162

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs512

open CategoryTheory SmoothCurve AlgebraicGeometry Polynomial IntermediateField ConvexMeasureNs34 IsLocalRing

variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}

def IsIdealDerivPrimeExistsPred (O : ValuationSubring F) (x : K) (n : ℕ) : Prop := ∃ δ : Derivation O (convex_measure_eq_lem_122 O x) (convex_measure_eq_lem_122 O x),
  δ ≠ 0 ∧ IsDualising δ ∧ IsNodal δ ∧ ∀ q : PrimeSpectrum (convex_measure_eq_lem_122 O x), (∀ b, δ b ∈ q.asIdeal) → ∀ s ∉ q.asIdeal,
    ∀ c : O, s * algebraMap O _ c ∈ Ideal.span (Set.range δ) → c ∈ maximalIdeal O ^ n

theorem schemes_curves_prop_of_deriv_coprime_lem {x : K} {a : O[X]} (h : SchemesCurvesStruct196 O x a) (hc : IsCoprime a a.derivative) (n : ℕ) :
    IsIdealDerivPrimeExistsPred O x n := by
  obtain ⟨δ, h0, hD, hN, hk⟩ := h.deriv_sum_eq_of_coeff_lem
  refine ⟨δ, h0, hD, hN, fun q hq => ?_⟩
  obtain ⟨E⟩ := hk q.asIdeal.ResidueField
  obtain ⟨c, c1, c2⟩ := E ⟨IsScalarTower.toAlgHom O _ _, fun b => Ideal.algebraMap_residueField_eq_zero.mpr (hq b)⟩
  obtain ⟨u, v, huv⟩ := hc
  simpa [c1, c2] using congrArg (aeval c) huv

open SchemesCurvesAdjoinNs in
theorem schemes_curves_prop_of_ideal_deriv_lem (matrix_eq_zero_lem_168 : AbelianHeightsStateNs.WittSubspaceStruct26) (hR : SchemesCurvesStruct216) [IsDiscreteValuationRing O] {x y : K} {a : O[X]}
    {n : ℕ} (h2 : IsUnit (2 : O)) (hd : IsSchemesCurvesEqPred150 x y (a.map O.subtype)) (hsq : Squarefree a)
    (hU : Algebra.FormallyUnramified O (O[X] ⧸ Ideal.span {a, a.derivative}))
    (hX : .X ∈ Ideal.span {a, a.derivative}) (a0 : a.coeff 0 ≠ 0) (a1 : a.coeff 0 ∈ maximalIdeal O ^ n)
    (a2 : a.coeff 1 = 0) : IsIdealDerivPrimeExistsPred O x n := by
  have hrep := fun z => hR F K O x y a h2 hd hsq z
  obtain ⟨hx, -, hy2, hy⟩ := hd
  obtain ⟨δ, hδ⟩ := matrix_eq_zero_lem_168 O (convex_measure_eq_lem_122 O x) 1 (val_exists_of_deriv_coeff_lem hrep hx hy hy2)
  have hs := witt_subspace_le_lem_2 (a := a) hrep hδ h2
  have core_arithmetic_le_lem_1694 : schemesCurvesDef_10 hrep ∈ Ideal.span (Set.range δ) := hs ▸ Ideal.subset_span (by simp)
  have y2 : aeval (schemesCurvesDef_798 hrep) a.derivative ∈ Ideal.span (Set.range δ) := hs ▸ Ideal.subset_span (by simp)
  refine ⟨δ, ?_, ⟨1, _, hδ⟩, ?_, fun q hq s hsq c hc => ?_⟩
  · rintro rfl
    have : Ideal.span (Set.range (0 : Derivation O (convex_measure_eq_lem_122 O x) (convex_measure_eq_lem_122 O x))) ≤ ⊥ :=
      Ideal.span_le.mpr (by rintro _ ⟨b, rfl⟩; rfl)
    have h0 : y = 0 := congrArg Subtype.val (this core_arithmetic_le_lem_1694)
    exact hy (h0 ▸ zero_mem _)
  · unfold IsNodal
    rw [hs]
    exact deriv_eq_lem_12 hrep hx hy hy2 hU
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

open Classical in
theorem schemes_curves_exists_of_scheme_lem_18 (hS : IsArtinGaloisIffPred110) (hC : AbelianHeightsStateNs.MatrixLinearNs724) {x : K} {n : ℕ} (h : IsIdealDerivPrimeExistsPred O x n) {𝒳 : Scheme.{0}}
    [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) (j : Spec (.of (convex_measure_eq_lem_122 O x)) ⟶ 𝒳) [IsOpenImmersion j]
    (hj : j ≫ t = spec (algebraMap O _)) : ∃ θ, IsNodalChart t j.opensRange θ ∧ ∀ z ∈ j.opensRange,
      CombinatoricsGraphChainNs t j.opensRange θ z (if (t.stalkMap z).hom.FormallySmooth then 1 else n) := by
  obtain ⟨δ, h0, hD, hN, h⟩ := h
  obtain ⟨θ, h1, h2⟩ := abs_exists_lem_108 hC t j δ hj h0 hD hN
  refine ⟨θ, h1, ?_⟩
  rintro _ ⟨q : PrimeSpectrum (convex_measure_eq_lem_122 O x), rfl⟩
  split_ifs with h3
  · exact .inl rfl
  rw [SchemesCurvesNs570.ideal_prime_iff_of_scheme_lem t j hj q, hS _ _ δ hD h0 q.asIdeal] at h3
  refine .inr fun a ha => ?_
  obtain ⟨s, hs, h4⟩ := h2 q a ha
  exact h q (by simpa using h3) s hs a h4

theorem logDef (hB : CoreArithmeticStruct334) (hS : IsArtinGaloisIffPred110) (hC : AbelianHeightsStateNs.MatrixLinearNs724) [PerfectField F] {x : K} {a a' : O[X]} {n : ℕ}
    (hn : 0 < n) (hK : IsFunctionField F K) (hx : Transcendental F x) (h1 : SchemesCurvesStruct196 O x a)
    (h2 : SchemesCurvesStruct196 O x⁻¹ a') (hc : IsCoprime a' a'.derivative) (h3 : IsIdealDerivPrimeExistsPred O x n)
    (H : ∀ (k : Type) [Field k] [Algebra O k], {c : k | aeval c a = 0 ∧ aeval c a.derivative = 0}.encard ≤ 1) :
    ∃ C : SmoothCurve F, Nonempty (C.field ≃ₐ[F] K) ∧ IsSumSchemeExistsPred C O (1 / n) := by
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
  refine ⟨C, ⟨eK⟩, 1, G.X, hI, G.t, _, fun z => if (G.t.stalkMap z).hom.FormallySmooth then 1 else n, hM,
    fun z => by dsimp only; split_ifs <;> omega, fun y => ?_, fun k _ o T hT => ?_⟩
  · have := G.val_fld_5124
    have := G.val_fld_4572
    rcases (G.cover.ge (Set.mem_univ y)) with hy | hy
    · obtain ⟨θ, hθ⟩ := schemes_curves_exists_of_scheme_lem_18 hS hC h3 G.t G.a G.abs_le_lem_908
      exact ⟨_, θ, hy, hθ⟩
    · obtain ⟨θ, hθ⟩ := schemes_curves_exists_of_scheme_lem_18 hS hC (schemes_curves_prop_of_deriv_coprime_lem h2 hc n) G.t G.b G.prop_fld_1838
      exact ⟨_, θ, hy, hθ⟩
  · have h4 : (T.card : ℝ) ≤ 1 := by
      have : (T : Set (Spec (.of k) ⟶ G.X)).encard ≤ (1 : ℕ) :=
        le_trans (Set.encard_le_encard fun p hp => hT p hp) (hM.2.2.2.2 k o)
      rw [Set.encard_coe_eq_coe_finsetCard] at this
      exact_mod_cast this
    dsimp only
    rw [Finset.sum_congr rfl fun p hp => by rw [if_neg (hT p hp).2], Finset.sum_const, nsmul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) h4

end Arithmetic2.Parshin.ArtinGaloisNs512
