module
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearEqPart23
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRings348
public import Proofs.MatrixLinear.AbelianHeightsFinrankEqInj

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial Arithmetic2.PolynomialRingsNs260 Arithmetic2.MatrixLinearNs88 TensorProduct

variable {g M : ℕ}

theorem sum_mem_of_mvpoly_poly_lem_44 {σ R : Type} [CommSemiring R] (w : σ → ℕ)
    (φ : MvPolynomial σ R) :
    ∃ D : ℕ, φ = ∑ d ∈ Finset.range D, weightedHomogeneousComponent w d φ := by
  refine ⟨weightedTotalDegree w φ + 1, ?_⟩
  conv_lhs => rw [← sum_weightedHomogeneousComponent w φ]
  refine finsum_eq_sum_of_support_subset _ fun d hd => ?_
  rw [Finset.coe_range, Set.mem_Iio, Nat.lt_succ_iff]
  by_contra h
  exact hd (weightedHomogeneousComponent_eq_zero _ φ (not_le.1 h))

def Derivation.polynomialRingsDef_712 {A R K : Type} [CommRing A] [CommRing R] [CommRing K] [Algebra A K] [Algebra R K]
    (D : Derivation A K K) (h : ∀ r, D (algebraMap R K r) = 0) : Derivation R K K where
  toFun := D
  map_add' := D.map_add
  map_smul' r f := by
    show D (r • f) = r • D f
    rw [Algebra.smul_def, D.leibniz, h, smul_zero, add_zero, smul_eq_mul, Algebra.smul_def]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

theorem polynomial_rings_prop_lem_512 (M : ℕ) (e : CoreArithmeticNs3768 g M) (j : Fin g) :
    WittSubspaceNs1122 1 (combinatoricsGraphDef_670 g * combinatoricsGraphDef_456 {j} M e) :=
  ⟨fun τ => matrixDef_900 {j} M τ 0 e, fun _ => by
    simp only [pow_one]
    rfl⟩

theorem ideal_exists_lem_62 : WittSubspaceNs1122 2 (combinatoricsGraphDef_670 g ^ 2) :=
  ⟨fun _ => 1, fun _ => by
    simp only [mul_one]
    rfl⟩

theorem MatrixLinearNs1776.polynomial_rings_exists_of_ideal_lem_10 {c : ℕ} {B : Type} [CommRing B] [Algebra B (CoreArithmeticStruct348 g)]
    (T : MatrixLinearNs1776 g M c B) (a₀ : CoreArithmeticNs3768 g M) {𝔪 : Ideal B} (h_step_hyp_60104 : 𝔪 ≠ ⊤) : ∃ t, T.null t ∉ 𝔪 := by
  by_contra core_arithmetic_eq_lem_7230
  push Not at core_arithmetic_eq_lem_7230
  refine h_step_hyp_60104 (eq_top_iff.2 (T.ideal_abs_eq_fld a₀ ▸ Ideal.span_le.2 ?_))
  rintro _ ⟨a, -, rfl⟩
  exact core_arithmetic_eq_lem_7230 a

theorem MatrixLinearNs1776.polynomial_rings_prop_of_ideal_lem_24 {c : ℕ} {B : Type} [CommRing B] [Algebra B (CoreArithmeticStruct348 g)] (hM : 0 < M)
    (T : MatrixLinearNs1776 g M c B) (a₀ : CoreArithmeticNs3768 g M) {𝔪 : Ideal B} (h_step_hyp_60104 : 𝔪 ≠ ⊤) :
    ∃ s : Algebra.adjoin B (Set.range (coreArithmeticDef_2682 (g := g) M)) →ₐ[B] B,
      s ⟨coreArithmeticDef_2682 M a₀, Algebra.subset_adjoin ⟨a₀, rfl⟩⟩ ∉ 𝔪 := by
  obtain ⟨t, ht⟩ := T.polynomial_rings_exists_of_ideal_lem_10 a₀ h_step_hyp_60104
  obtain ⟨s, u, hs⟩ := T.schemes_curves_prop_of_ideal_lem_288 hM a₀ t
  refine ⟨s, fun hmem => ht ?_⟩
  rw [hs] at hmem
  simpa using 𝔪.mul_mem_left (↑u⁻¹) hmem

theorem MatrixLinearNs1776.matrix_linear_eq_lem_11130 {c : ℕ} {B : Type} [CommRing B] [Algebra B (CoreArithmeticStruct348 g)] (hM : 0 < M)
    (T : MatrixLinearNs1776 g M c B) (a₀ : CoreArithmeticNs3768 g M) {A : Type} [Field A] (x : B →+* A) :
    ∃ e : artin_galois_eq_lem_7100 B (coreArithmeticDef_2682 (g := g) M) a₀ →+* A, ∀ b, e (algebraMap _ _ b) = x b := by
  obtain ⟨s, hs⟩ := T.polynomial_rings_prop_of_ideal_lem_24 hM a₀ (RingHom.ker_ne_top x)
  exact Arithmetic2.AbelianHeights.matrix_linear_eq_lem_11130 (core_arithmetic_ne_zero_lem_476 M) x s a₀ hs
theorem SchemesCurvesNs168.polynomial_rings_prop_of_deriv_inj_lem {B K ι ν : Type} [CommRing B] [Field K] [CharZero K] [Algebra B K]
    (hinj : Function.Injective (algebraMap B K)) {y : ι → K} (P : SchemesCurvesNs168 B ν g y)
    (P' : SchemesCurvesNs168 (coreArithmeticDef_690 B K) ν g y) (hd : ∀ j f, P'.deriv j f = P.deriv j f) (c : ι)
    (hs : Algebra.Smooth B (artin_galois_eq_lem_7100 B y c)) (h : P'.IsDerivSumEqZeroPred c) : P.IsDerivSumEqZeroPred c :=
  have : FaithfulSMul B K := (faithfulSMul_iff_algebraMap_injective B K).2 hinj
  P.schemes_curves_prop_of_deriv_lem_22 (Algebra.algebraMapSubmonoid B (nonZeroDivisors ℤ)) P' hd c hs h

namespace PolynomialRingsNs1592

variable (T : PolynomialRingsNs1592 g M)

structure ComplexAnalyticStruct8 (N : ℕ) (F : MatrixLinearNs1642 T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) g) where
  val_fld_904 : F.Open ≃ Fin T.r
  den_eq : ∀ i, F.den i = T.mvpolyPolyDerivDef_4 N (val_fld_904 i)
  val_fld_3204 : F.val_fld_2828 ≃ CoreArithmeticNs3768 g M
  polynomial_rings_eq_lem_3164 : ∀ E, F.minor E = T.cone.zmodDef_152 (T.D (val_fld_3204 ∘ E))
  artinGaloisDef_1556 : F.Frame ≃ {f : T.cone.Φ // T.cone.W f ∉ T.cone.I}
  deriv_eq_lem_320 : ∀ f, F.jacobian f = T.cone.zmodDef_152 (T.cone.W (artinGaloisDef_1556 f))
  convexMeasureDef_638 : F.Frame → F.Member → T.cone.θ
  frame_eq : ∀ f i, F.frame f i = T.cone.zmodDef_152 (X (.inl (convexMeasureDef_638 f i)))
  prop_fld_1128 : ∀ (d : ℕ) (G : combinatoricsGraphDef_64 g), WittSubspaceNs1122 d G → F.scale (injDef_124 g G) = 2 ^ d * injDef_124 g G
  val_fld_5708 : 0 < F.schemes_curves_prop_lem_1272
  prop_fld_1260 : F.val_fld_4926 = 1
  prop_fld_1310 : F.val_fld_3212 = 2
  prop_fld_374 : F.val_fld_3806 = abelianHeightsDef_282 g

theorem polynomial_rings_eq_zero_lem_66 (j : Fin g) (r : T.cone.MvpolyPolyStruct298) :
    coreArithmeticDef_2636 j (algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) r) = 0 := by
  obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
  exact matrix_linear_eq_zero_lem_1042 j _

theorem polynomial_rings_exists_lem_220 (hS : MatrixLinearNs8.MvpolyPolyIdealStruct190) (hM : 0 < M) (h2 : 2 ∣ M) (ht : IsCardLePred74 g M) :
    ∃ (N : ℕ) (F : MatrixLinearNs1642 T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) g),
      0 < N ∧ T.N₀ ∣ N ∧ Nonempty (T.ComplexAnalyticStruct8 N F) := by
  classical
  obtain ⟨N, hN, hN2, polynomial_rings_eq_of_mvpoly_poly_lem_560⟩ := T.matrix_linear_prop_lem_820 hM h2 ht
  have hN₀ : T.N₀ ∣ N := dvd_trans (dvd_mul_left _ _) hN2
  obtain ⟨σ, h_step_hyp_11542, h_step_hyp_17474, h_step_hyp_59584⟩ := core_arithmetic_lt_of_matrix_lem g
  choose B h_step_hyp_11584 h_step_hyp_9136 using fun k => T.witt_subspace_eq_lem_3552 hN hN2 k
  have B' := fun k => (T.witt_subspace_nonempty_lem_6 hN hN2 k).some
  choose P h_eq_hyp_4996 hPc h_step_hyp_25710 h_step_hyp_1450 using fun k => (B k).deriv_eq_lem_824 hM h2
  choose P' h_coeff_hyp_86 h_coeff_hyp_16 h_step_hyp_4490 h_step_hyp_54500 using fun k => (B' k).deriv_eq_lem_824 hM h2
  have h_step_hyp_30618 := fun k => T.matrix_linear_prop_of_deriv_lem_6 hM h2 ht hN hN2 k (P' k) (h_coeff_hyp_86 k)
  let c₀ : CoreArithmeticNs3768 g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  let _ : LinearOrder (CoreArithmeticNs3768 g M) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hsum : ∀ r : T.cone.MvpolyPolyStruct298, ∃ (D : ℕ) (c : ℕ → T.cone.MvpolyPolyStruct298),
      (∀ d, σ (algebraMap _ (CoreArithmeticStruct348 g) (c d)) = 2 ^ d * algebraMap _ (CoreArithmeticStruct348 g) (c d)) ∧
        r = ∑ d ∈ Finset.range D, c d := by
    intro r
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨D, hD⟩ := sum_mem_of_mvpoly_poly_lem_44 T.cone.mvpolyPolyIdealDef G
    refine ⟨D, fun d => T.cone.zmodDef_152 (weightedHomogeneousComponent T.cone.mvpolyPolyIdealDef d G),
      fun d => T.witt_subspace_eq_of_mvpoly_poly_lem_126 h_step_hyp_59584 (weightedHomogeneousComponent_isWeightedHomogeneous _ _), ?_⟩
    conv_lhs => rw [hD]
    exact map_sum _ _ _
  have h_mem_hyp_2074 : ∀ k, Ideal.span (Set.range fun a : T.cone.θ =>
      algebraMap T.cone.MvpolyPolyStruct298 (T.WittSubspaceStruct212 N k) (T.cone.zmodDef_152 (X (.inl a)))) = ⊤ := by
    intro k
    refine eq_top_iff.2 ((B k).ideal_abs_eq_fld c₀ ▸ Ideal.span_mono ?_)
    rintro _ ⟨a, -, rfl⟩
    exact ⟨T.val_fld_4770.symm a, (h_step_hyp_9136 k a).symm⟩
  obtain ⟨n, rk, L, d, N', v, l, hN', h_mem_hyp_1406, h_step_hyp_27034, hrank, core_arithmetic_eq_lem_15176, hlm, hsplit, hind⟩ :=
    matrix_linear_prop_of_inj_sum_lem_4 (R := T.cone.MvpolyPolyStruct298) (K := CoreArithmeticStruct348 g) (ι := CoreArithmeticNs3768 g M)
      (κ := Fin T.r) (θ := T.cone.θ) hS T.mvpoly_poly_inj_eq_lem σ hsum (coreArithmeticDef_2682 M)
      (core_arithmetic_ne_zero_lem_476 M) (h_step_hyp_11542 M) c₀ (T.mvpolyPolyDerivDef_4 N) (T.witt_subspace_ne_zero_lem_2 hN)
      (fun a => T.cone.zmodDef_152 (X (.inl a)))
      (fun a => by
        have h := T.witt_subspace_eq_of_mvpoly_poly_lem_126 h_step_hyp_59584 (isWeightedHomogeneous_X ℤ T.cone.mvpolyPolyIdealDef (Sum.inl a))
        rwa [show T.cone.mvpolyPolyIdealDef (Sum.inl a) = 1 from rfl, pow_one] at h)
      h_mem_hyp_2074 P P' (fun k j f => by rw [h_coeff_hyp_86, h_eq_hyp_4996]) (fun k => by rw [h_coeff_hyp_16, hPc]) (fun k => by rw [h_step_hyp_4490, h_step_hyp_25710])
      (fun k => (h_step_hyp_30618 k).2 c₀) polynomial_rings_eq_of_mvpoly_poly_lem_560 (fun k => (h_step_hyp_30618 k).1) (fun k => (B k).polynomial_rings_prop_lem_336)
      (fun k => (B' k).polynomial_rings_prop_lem_336)
      (fun k _ h_step_hyp_60104 => (B' k).polynomial_rings_prop_of_ideal_lem_24 hM c₀ h_step_hyp_60104.ne_top)
  let F : MatrixLinearNs1642 T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) g :=
    { val_fld_466 := CoreArithmeticNs3768 g M
      val_fld_2828 := CoreArithmeticNs3768 g M
      Open := Fin T.r
      PolynomialRingsNs232 := Fin L
      Frame := {f : T.cone.Φ // T.cone.W f ∉ T.cone.I}
      Member := matrixDef_596 g
      injective := T.mvpoly_poly_inj_eq_lem
      scale := σ
      exists_sum := hsum
      coord := coreArithmeticDef_2682 M
      witt_subspace_ne_zero_lem_272 := core_arithmetic_ne_zero_lem_476 M
      prop_fld_604 := h_step_hyp_11542 M
      origin := c₀
      den := T.mvpolyPolyDerivDef_4 N
      den_ne_zero := T.witt_subspace_ne_zero_lem_2 hN
      prop_fld_80 := fun k => ⟨4 ^ g, T.witt_subspace_eq_of_mvpoly_poly_lem_126 h_step_hyp_59584 (by
        simpa using (isWeightedHomogeneous_C T.cone.mvpolyPolyIdealDef (N : ℤ)).mul (T.weighted_homog_fld k))⟩
      deriv := fun j => Derivation.polynomialRingsDef_712 (coreArithmeticDef_2636 j) (T.polynomial_rings_eq_zero_lem_66 j)
      val_fld_3646 := coreArithmeticDef_194 M
      volume := coreArithmeticDef_1162 g T.c
      minor := fun E => T.cone.zmodDef_152 (T.D E)
      val_fld_4926 := 1
      val_fld_3212 := 2
      deriv_eq_fld_2 := h_step_hyp_17474
      prop_fld_432 := fun e j => h_step_hyp_59584 1 _ (polynomial_rings_prop_lem_512 M e j)
      prop_fld_422 := by
        rw [coreArithmeticDef_1162, map_mul, map_natCast, h_step_hyp_59584 2 _ ideal_exists_lem_62]
        ring
      prop_fld_930 := P
      deriv_eq_fld_4 := h_eq_hyp_4996
      prop_fld_1650 := hPc
      prop_fld_1182 := h_step_hyp_25710
      prop_fld_1278 := fun k E => by rw [h_step_hyp_1450]; exact h_step_hyp_11584 k E
      smooth := polynomial_rings_eq_of_mvpoly_poly_lem_560
      faithful := fun k a => SchemesCurvesNs168.polynomial_rings_prop_of_deriv_inj_lem Subtype.val_injective (P k) (P' k)
        (fun j f => by rw [h_coeff_hyp_86, h_eq_hyp_4996]) a (polynomial_rings_eq_of_mvpoly_poly_lem_560 k a) ((h_step_hyp_30618 k).2 a)
      IsMatrixLinearIffPred80 := fun k => (B k).polynomial_rings_prop_lem_336
      order := n
      polynomial_rings_le_lem_78 := h_mem_hyp_1406
      rank := rk
      projective := h_step_hyp_27034
      finrank_eq := hrank
      mvpolyPolyDef_66 := v
      coreArithmeticDef_1082 := d
      prop_fld_286 := core_arithmetic_eq_lem_15176
      form := l
      prop_fld_1378 := hlm
      sum_exists_fld := hsplit
      schemes_curves_prop_lem_1272 := N'
      independent := hind
      exists_point := fun k _ _ x => (B k).matrix_linear_eq_lem_11130 hM c₀ x
      frame := fun f i => T.cone.zmodDef_152 (X (.inl (T.val_fld_4770.symm (T.val_fld_2292 f.1 i))))
      jacobian := fun f => T.cone.zmodDef_152 (T.cone.W f.1)
      val_fld_3806 := abelianHeightsDef_282 g
      prop_fld_1590 := fun f i => by
        have h := T.witt_subspace_eq_of_mvpoly_poly_lem_126 h_step_hyp_59584 (isWeightedHomogeneous_X ℤ T.cone.mvpolyPolyIdealDef (Sum.inl (T.val_fld_4770.symm (T.val_fld_2292 f.1 i))))
        rwa [show T.cone.mvpolyPolyIdealDef (Sum.inl (T.val_fld_4770.symm (T.val_fld_2292 f.1 i))) = 1 from rfl, pow_one] at h
      prop_fld_1430 := fun f => by
        have h := T.witt_subspace_eq_of_mvpoly_poly_lem_126 h_step_hyp_59584 (T.cone.weighted_homog_eq_fld f.1)
        rwa [T.k₁_eq] at h
      val_fld_5350 := fun k => T.witt_subspace_prop_lem_692 hN hN₀ k
      schemesCurvesDef_726 := fun k f => Classical.choice (T.witt_subspace_eq_lem_2898 hN hN₀ k f.2) }
  exact ⟨N, F, hN, hN₀, ⟨{
    val_fld_904 := Equiv.refl _
    den_eq := fun _ => rfl
    val_fld_3204 := Equiv.refl _
    polynomial_rings_eq_lem_3164 := fun _ => rfl
    artinGaloisDef_1556 := Equiv.refl _
    deriv_eq_lem_320 := fun _ => rfl
    convexMeasureDef_638 := fun f i => T.val_fld_4770.symm (T.val_fld_2292 f.1 i)
    frame_eq := fun _ _ => rfl
    prop_fld_1128 := h_step_hyp_59584
    val_fld_5708 := hN'
    prop_fld_1260 := rfl
    prop_fld_1310 := rfl
    prop_fld_374 := rfl }⟩⟩

end PolynomialRingsNs1592

end Arithmetic2.AbelianHeights
