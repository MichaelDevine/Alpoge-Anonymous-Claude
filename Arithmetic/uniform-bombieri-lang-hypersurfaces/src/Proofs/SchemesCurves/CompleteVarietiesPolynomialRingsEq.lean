module
public import Proofs.WittSubspace.CompleteVarietiesWittSubspace994
public import Proofs.SchemesCurves.CompleteVarietiesSchemeLocalRing

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties
open AlgebraicGeometry NumberField Module MvPolynomial TopologicalSpace IsDedekindDomain
  Arithmetic2.V.SchemeSetting SchemesCurvesPointsNs

namespace SchemesCurvesNs302

variable {k : Type} [Field k] [NumberField k]

private def polynomial_rings_eq_of_mvpoly_poly_lem_1040 (V : SchemesCurvesNs610 k) (b : Fin (V.M + 1))
    (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) : V.K :=
  aeval (fun i => V.coord i / V.coord b) (g.map (algebraMap (𝓞 k) k))

omit [NumberField k] in
private theorem schemes_curves_eq_of_mvpoly_poly_lem_62 {K : Type} [Field K] [Algebra k K] {n : ℕ}
    (G : MvPolynomial (Fin n) (𝓞 k)) {d : ℕ} (hG : G.IsHomogeneous d) (y : Fin n → K) (c : K) :
    aeval (fun i => y i / c) (G.map (algebraMap (𝓞 k) k)) =
      aeval y (G.map (algebraMap (𝓞 k) k)) / c ^ d := by
  classical
  simp only [aeval_def, eval₂_map]
  rw [eval₂_eq', eval₂_eq', Finset.sum_div]
  refine Finset.sum_congr rfl fun α hα => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i, α i = d := by
    have h := hG (mem_support_iff.1 hα)
    rw [← h, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  rw [mul_div_assoc]
  congr 1
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]

omit [NumberField k] in
private theorem schemes_curves_prop_of_mvpoly_poly_lem_132 (V : SchemesCurvesNs610 k) {x : V.X} {b : Fin (V.M + 1)}
    (hx : x ∈ (V.artin_galois_eq_lem_7100 b).1) (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) :
    PolynomialRingsNs314 x (polynomial_rings_eq_of_mvpoly_poly_lem_1040 V b g) := by
  refine (V.prop_fld_1564 b _).2 ?_ x hx
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨_, rfl⟩

omit [NumberField k] in
private theorem mvpoly_poly_supp_exists_lem_4 (V : SchemesCurvesNs610 k) {F : Type} [Field F] [Algebra k F]
    (P : (wittSubspaceDef_994 V).CoreArithmeticNs62 F) {n : ℕ} (t : Fin n → V.K) (ht : ∀ i, PolynomialRingsNs314 P.pt (t i))
    (p : MvPolynomial (Fin n) k) :
    PolynomialRingsNs314 P.pt (aeval t p) ∧ P.value_2 (aeval t p) = aeval (fun i => P.value_2 (t i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C]
    exact ⟨schemes_curves_eq_lem_3922 (V := wittSubspaceDef_994 V) P.pt a, P.polynomial_rings_eq_zero_lem_12 a⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨(localRing P.pt).add_mem hp.1 hq.1, by rw [P.schemes_curves_eq_lem_556 hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    exact ⟨(localRing P.pt).mul_mem hp.1 (ht i), by rw [P.core_arithmetic_ne_zero_lem_250 hp.1 (ht i), hp.2]⟩

omit [NumberField k] in
private theorem schemes_curves_eq_of_mvpoly_poly_lem_104 (V : SchemesCurvesNs610 k) {F : Type} [Field F] [Algebra k F]
    (P : (wittSubspaceDef_994 V).CoreArithmeticNs62 F) {b : Fin (V.M + 1)} (hP : P.pt ∈ (V.artin_galois_eq_lem_7100 b).1)
    (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) :
    P.value_2 (polynomial_rings_eq_of_mvpoly_poly_lem_1040 V b g) =
      aeval (fun i => P.value_2 (V.coord i / V.coord b)) (g.map (algebraMap (𝓞 k) k)) :=
  (mvpoly_poly_supp_exists_lem_4 V P _ (fun i => (V.mvpoly_poly_eq_lem_1330 b P.pt).1 hP i) _).2

omit [NumberField k] in
private theorem schemes_curves_ne_lem_24 (V : SchemesCurvesNs610 k) (b : Fin (V.M + 1)) :
    ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ x, x ∉ Z → x ∈ (V.artin_galois_eq_lem_7100 b).1 := by
  refine ⟨⟨((V.artin_galois_eq_lem_7100 b).1 : Set V.X)ᶜ, (V.artin_galois_eq_lem_7100 b).1.isOpen.isClosed_compl⟩, ?_, ?_⟩
  · intro h
    have hη : genericPoint V.X ∈ (V.artin_galois_eq_lem_7100 b).1 :=
      (V.mvpoly_poly_eq_lem_1330 b _).2 fun i => schemes_curves_mem_lem_336 _
    have : genericPoint V.X ∈ (⊤ : Closeds V.X) := trivial
    rw [← h] at this
    exact this hη
  · exact fun x hx => by_contra fun h => hx h

private theorem core_arithmetic_mem_lem_502 (V : SchemesCurvesNs610 k) (D : V.X.IdealSheafData) :
    ∃ (r : ℕ) (g : Fin r → MvPolynomial (Fin (V.M + 1)) (𝓞 k)), (∀ i, V.IsWittMvpolyPropPred12 D (g i)) ∧
      ∀ G, V.IsWittMvpolyPropPred12 D G → G ∈ Ideal.span (Set.range g) := by
  classical
  obtain ⟨s, hsS, h_mem_hyp_2074⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    {G : MvPolynomial (Fin (V.M + 1)) (𝓞 k) | V.IsWittMvpolyPropPred12 D G}).1
      (IsNoetherian.noetherian (Ideal.span {G | V.IsWittMvpolyPropPred12 D G}))
  refine ⟨s.card, fun i => (s.equivFin.symm i : MvPolynomial _ _),
    fun i => hsS (s.equivFin.symm i).2, fun G hG => ?_⟩
  have hrange : Set.range (fun i => (s.equivFin.symm i : MvPolynomial (Fin (V.M + 1)) (𝓞 k))) =
      (s : Set _) := by
    ext x
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (s.equivFin.symm i).2, fun hx => ⟨s.equivFin ⟨x, hx⟩, by simp⟩⟩
  have hmem : G ∈ Ideal.span {G | V.IsWittMvpolyPropPred12 D G} := Ideal.subset_span hG
  rw [hrange]
  change G ∈ Submodule.span _ _ at hmem
  rw [h_mem_hyp_2074] at hmem
  exact hmem

omit [NumberField k] in
private theorem val_le_of_mvpoly_poly_lem_2 {F : Type} [Field F] [NumberField F] [Algebra k F]
    {n : ℕ} (w : HeightOneSpectrum (𝓞 F)) (z : Fin n → F) (hz : ∀ j, w.valuation F (z j) ≤ 1)
    (c : MvPolynomial (Fin n) (𝓞 k)) :
    w.valuation F (aeval z (c.map (algebraMap (𝓞 k) k))) ≤ 1 := by
  induction c using MvPolynomial.induction_on with
  | C a =>
    rw [map_C, aeval_C]
    exact w.valuation_le_one (K := F) ⟨algebraMap k F a, IsIntegral.algebraMap a.2⟩
  | add p q hp hq =>
    rw [map_add, map_add]
    exact le_trans (Valuation.map_add _ _ _) (max_le hp hq)
  | mul_X p j hp =>
    rw [map_mul, map_X, map_mul, aeval_X, map_mul]
    exact mul_le_one' hp (hz j)

omit [NumberField k] in
private theorem val_lt_of_mvpoly_poly_lem_2 {F : Type} [Field F] [NumberField F] [Algebra k F]
    {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) (𝓞 k)) (G : MvPolynomial (Fin n) (𝓞 k))
    (hG : G ∈ Ideal.span (Set.range g)) (w : HeightOneSpectrum (𝓞 F)) (z : Fin n → F)
    (hz : ∀ j, w.valuation F (z j) ≤ 1)
    (hg : ∀ i, w.valuation F (aeval z ((g i).map (algebraMap (𝓞 k) k))) < 1) :
    w.valuation F (aeval z (G.map (algebraMap (𝓞 k) k))) < 1 := by
  induction hG using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hg i
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, map_add]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx hy)
  | smul c x _ hx =>
    rw [smul_eq_mul, map_mul, map_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (val_le_of_mvpoly_poly_lem_2 w z hz c)) hx

omit [NumberField k] in
private theorem prime_spectrum_val_exists_of_mvpoly_poly_lem {F : Type} [Field F] [NumberField F] [Algebra k F] {n : ℕ}
    (G : MvPolynomial (Fin n) (𝓞 k)) (e : ℕ) (hG : G.IsHomogeneous e) (y : Fin n → F)
    (hy : aeval y (G.map (algebraMap (𝓞 k) k)) ≠ 0) :
    {w : HeightOneSpectrum (𝓞 F) | ∃ b, y b ≠ 0 ∧
      (∀ i, w.valuation F (y i) ≤ w.valuation F (y b)) ∧
      w.valuation F (aeval (fun i => y i / y b) (G.map (algebraMap (𝓞 k) k))) < 1}.Finite := by
  set CoreArithmeticNs1036 := aeval y (G.map (algebraMap (𝓞 k) k)) with h_tendsto_hyp_40
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) CoreArithmeticNs1036⁻¹).union
    (Set.finite_iUnion fun i => HeightOneSpectrum.Support.finite (𝓞 F) (y i))).subset ?_
  rintro w ⟨b, hb, -, hlt⟩
  by_contra hw
  simp only [Set.mem_union, Set.mem_iUnion, HeightOneSpectrum.Support, Set.mem_ofPred_eq,
    not_or, not_exists, not_lt] at hw
  obtain ⟨h1, h2⟩ := hw
  rw [schemes_curves_eq_of_mvpoly_poly_lem_62 G hG y (y b), ← h_tendsto_hyp_40, map_div₀, map_pow] at hlt
  have h_ne_zero_hyp_878 : 1 ≤ w.valuation F CoreArithmeticNs1036 := by
    rw [map_inv₀] at h1
    exact (inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy))).1 h1
  have hyb : w.valuation F (y b) ^ e ≤ 1 := pow_le_one' (h2 b) e
  have hpos : w.valuation F (y b) ^ e ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hb)
  have : w.valuation F CoreArithmeticNs1036 ≤ w.valuation F CoreArithmeticNs1036 / w.valuation F (y b) ^ e := by
    rw [le_div_iff₀ (zero_lt_iff.2 hpos)]
    exact mul_le_of_le_one_right' hyb
  exact absurd (h_ne_zero_hyp_878.trans this) (not_le.2 hlt)

private theorem norm_iff_lem_62 {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    (x y : F) :
    Place.norm (.inr w) x ≤ Place.norm (.inr w) y ↔
      w.maximalIdeal.valuation F x ≤ w.maximalIdeal.valuation F y := by
  change w x ≤ w y ↔ _
  rw [← FinitePlace.norm_embedding_eq, ← FinitePlace.norm_embedding_eq,
    FinitePlace.norm_embedding', FinitePlace.norm_embedding', NNReal.coe_le_coe]
  exact (WithZeroMulInt.toNNReal_strictMono
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w.maximalIdeal)).le_iff_le

omit [NumberField k] in
private theorem supp_prop_of_ideal_lem_8 (V : SchemesCurvesNs610 k) {D : V.X.IdealSheafData}
    {D' : (wittSubspaceDef_994 V).SchemesCurvesNs8} (hD : SchemesCurvesNs636 D) (h_eq_hyp_4572 : IsIdealIdealMemPred2 D' D) {x : V.X}
    (hx : x ∉ D'.supp_eventually_lem) : x ∉ D.support := by
  intro hxD
  obtain ⟨-, U, hxU, n, f, J, -, h_eq_hyp_3798⟩ := hD x
  have hu := h_eq_hyp_4572 U (∏ i ∈ J, f i) x hxU h_eq_hyp_3798
  have hx' : IsUnitAt (V := wittSubspaceDef_994 V) x (D'.eqn x) := by
    simpa [SchemesCurvesNs8.supp_eventually_lem] using hx
  have hunit : IsUnitAt (V := wittSubspaceDef_994 V) x
      (algebraMap _ V.K (V.X.presheaf.germ U.1 x hxU (∏ i ∈ J, f i))) := by
    have := hu.mul hx'
    rwa [div_mul_cancel₀ _ (SchemesCurvesNs8.schemes_curves_ne_zero_lem_142 _ _)] at this
  rw [schemes_curves_iff_lem_42] at hunit
  rw [D.mem_support_iff_of_mem hxU] at hxD
  exact (Scheme.mem_zeroLocus_iff _ _ _).1 hxD _ (h_eq_hyp_3798 ▸ Ideal.mem_span_singleton_self _)
    ((Scheme.mem_basicOpen _ _ x hxU).2 hunit)

private theorem schemes_curves_prop_of_mvpoly_poly_lem_20 (V : SchemesCurvesNs610 k) {D : V.X.IdealSheafData}
    {D' : (wittSubspaceDef_994 V).SchemesCurvesNs8} (hD : SchemesCurvesNs636 D) (h_eq_hyp_4572 : IsIdealIdealMemPred2 D' D)
    (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (core_arithmetic_eq_lem_15176 : V.IsWittMvpolyPropPred12 D g) (x : V.X)
    (b : Fin (V.M + 1)) (hx : x ∈ (V.artin_galois_eq_lem_7100 b).1) :
    ∃ e : ℕ, PolynomialRingsNs314 x (polynomial_rings_eq_of_mvpoly_poly_lem_1040 V b g ^ e / D'.eqn x) := by
  classical
  obtain ⟨-, U, hxU, n, f, J, -, h_eq_hyp_3798⟩ := hD x
  obtain ⟨s, finrank_le_lem_260, hxs⟩ := U.2.exists_basicOpen_le (V := (V.artin_galois_eq_lem_7100 b).1) ⟨x, hx⟩ hxU
  set U' : V.X.affineOpens := V.X.affineBasicOpen s with hU'
  have h_le_hyp_5774 : U' ≤ U := V.X.affineBasicOpen_le s
  set h' : Γ(V.X, U'.1) :=
    (V.X.presheaf.map (CategoryTheory.homOfLE h_le_hyp_5774).op).hom (∏ i ∈ J, f i) with hh'
  have h_ideal_norm_ideal_le_hyp_10 : D.ideal U' = Ideal.span {h'} := by
    rw [← D.map_ideal h_le_hyp_5774, h_eq_hyp_3798, Ideal.map_span, Set.image_singleton]
  have h_eq_hyp_1782 : x ∈ U'.1 := hxs
  have h_mem_hyp_2702 : ∀ z ∈ U'.1, z ∈ (V.artin_galois_eq_lem_7100 b).1 := fun z hz => finrank_le_lem_260 hz
  have : Nonempty U'.1 := ⟨⟨x, h_eq_hyp_1782⟩⟩
  obtain ⟨sq, hsq⟩ := (schemes_curves_iff_lem_226 U'.2 (polynomial_rings_eq_of_mvpoly_poly_lem_1040 V b g)).2
    fun z hz => schemes_curves_prop_of_mvpoly_poly_lem_132 V (h_mem_hyp_2702 z hz) g
  have h_integral_hyp_2 : sq ∈ (Ideal.span {h'}).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro p ⟨hp, hpp⟩
    let P : PrimeSpectrum Γ(V.X, U'.1) := ⟨p, hpp⟩
    have hz : U'.2.fromSpec P ∈ U'.1 := ideal_prime_iff_lem_22 U'.2 P
    have h_step_hyp_12788 : U'.2.fromSpec P ∈ D.support := by
      rw [D.mem_support_iff_of_mem hz, Scheme.mem_zeroLocus_iff]
      intro a ha hza
      rw [h_ideal_norm_ideal_le_hyp_10] at ha
      have h1 : P ∈ U'.2.fromSpec ⁻¹ᵁ V.X.basicOpen a := hza
      rw [U'.2.fromSpec_preimage_basicOpen] at h1
      exact h1 (hp ha)
    obtain ⟨c, hc, h_le_hyp_2628⟩ := core_arithmetic_eq_lem_15176.2 _ h_step_hyp_12788 b (h_mem_hyp_2702 _ hz)
    let _ : Algebra Γ(V.X, U'.1) (V.X.presheaf.stalk (U'.2.fromSpec P)) :=
      TopCat.Presheaf.algebra_section_stalk V.X.presheaf ⟨U'.2.fromSpec P, hz⟩
    have : IsLocalization.AtPrime (V.X.presheaf.stalk (U'.2.fromSpec P)) P.asIdeal :=
      U'.2.isLocalization_stalk' P hz
    have h_step_hyp_46676 : algebraMap Γ(V.X, U'.1) (V.X.presheaf.stalk (U'.2.fromSpec P)) sq = c := by
      apply inj_eq_lem_484 (U'.2.fromSpec P)
      refine ((Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) hz sq).trans hsq).trans ?_
      exact h_le_hyp_2628.symm
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff
      (V.X.presheaf.stalk (U'.2.fromSpec P)) P.asIdeal sq).1 (h_step_hyp_46676 ▸ hc)
  obtain ⟨e, he⟩ := h_integral_hyp_2
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 he
  refine ⟨e, ?_⟩
  have h_step_hyp_56646 := h_eq_hyp_4572 U' h' x h_eq_hyp_1782 h_ideal_norm_ideal_le_hyp_10
  have hg : algebraMap _ V.K (V.X.presheaf.germ U'.1 x h_eq_hyp_1782 h') =
      V.X.germToFunctionField U'.1 h' :=
    Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) h_eq_hyp_1782 h'
  have hq : polynomial_rings_eq_of_mvpoly_poly_lem_1040 V b g ^ e =
      V.X.germToFunctionField U'.1 a * V.X.germToFunctionField U'.1 h' := by
    rw [← hsq, ← map_pow, ← ha, map_mul]
  rw [hq, mul_div_assoc, ← hg]
  exact (localRing x).mul_mem ⟨V.X.presheaf.germ U'.1 x h_eq_hyp_1782 a,
    Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) h_eq_hyp_1782 a⟩ h_step_hyp_56646.2.1

private theorem schemes_curves_eq_of_mvpoly_poly_lem_90 (V : SchemesCurvesNs610 k) {A : (wittSubspaceDef_994 V).SchemesCurvesNs8}
    (hA : IsWittSubspaceEqPred1520 V A) (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) {d : ℕ}
    (hg : g.IsHomogeneous d) {x : V.X} {b : Fin (V.M + 1)} (hx : x ∈ (V.artin_galois_eq_lem_7100 b).1) :
    ∃ u : V.K, PolynomialRingsNs314 x u ∧ polynomial_rings_eq_of_mvpoly_poly_lem_1040 V 0 g * A.eqn x ^ d = polynomial_rings_eq_of_mvpoly_poly_lem_1040 V b g * u ^ d := by
  have h0 : V.coord 0 ≠ 0 := V.core_arithmetic_ne_zero_lem_780 0
  have hb : V.coord b ≠ 0 := V.core_arithmetic_ne_zero_lem_780 b
  have hAx : A.eqn x ≠ 0 := A.schemes_curves_ne_zero_lem_142 x
  have hu := hA b x hx
  refine ⟨A.eqn x / (V.coord 0 / V.coord b), ?_, ?_⟩
  · simpa [inv_div] using hu.2.2
  · have key : polynomial_rings_eq_of_mvpoly_poly_lem_1040 V b g = polynomial_rings_eq_of_mvpoly_poly_lem_1040 V 0 g / (V.coord b / V.coord 0) ^ d := by
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_1040, polynomial_rings_eq_of_mvpoly_poly_lem_1040, ← schemes_curves_eq_of_mvpoly_poly_lem_62 g hg _ _]
      simp only [div_div_div_cancel_right₀ h0]
    rw [key]
    field_simp
    ring

private theorem schemes_curves_prop_of_mvpoly_poly_lem_62 (V : SchemesCurvesNs610 k)
    {D' A : (wittSubspaceDef_994 V).SchemesCurvesNs8} (hA : IsWittSubspaceEqPred1520 V A)
    (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) {d : ℕ} (hg : g.IsHomogeneous d) (e : ℕ) (x : V.X)
    (h : PolynomialRingsNs314 x (polynomial_rings_eq_of_mvpoly_poly_lem_1040 V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ)))) :
    PolynomialRingsNs314 x
      (polynomial_rings_eq_of_mvpoly_poly_lem_1040 V 0 g ^ (e + 1) * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ (((e + 1) * d : ℕ) : ℤ))) := by
  obtain ⟨b, hb⟩ := V.prop_fld_1276 x
  obtain ⟨u, hu, h_step_hyp_22564⟩ := schemes_curves_eq_of_mvpoly_poly_lem_90 V hA g hg hb
  have hreg : PolynomialRingsNs314 x (polynomial_rings_eq_of_mvpoly_poly_lem_1040 V 0 g * A.eqn x ^ d) := by
    rw [h_step_hyp_22564]
    exact (localRing x).mul_mem (schemes_curves_prop_of_mvpoly_poly_lem_132 V hb g) ((localRing x).pow_mem hu d)
  have : polynomial_rings_eq_of_mvpoly_poly_lem_1040 V 0 g ^ (e + 1) * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ (((e + 1) * d : ℕ) : ℤ)) =
      polynomial_rings_eq_of_mvpoly_poly_lem_1040 V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ)) *
        (polynomial_rings_eq_of_mvpoly_poly_lem_1040 V 0 g * A.eqn x ^ d) := by
    simp only [zpow_natCast, add_mul, one_mul, pow_add, pow_one]
    ring
  rw [this]
  exact (localRing x).mul_mem h hreg

private theorem schemes_curves_prop_of_mvpoly_poly_lem_54 (V : SchemesCurvesNs610 k) {D : V.X.IdealSheafData}
    {D' A : (wittSubspaceDef_994 V).SchemesCurvesNs8} (hD : SchemesCurvesNs636 D) (h_eq_hyp_4572 : IsIdealIdealMemPred2 D' D)
    (hA : IsWittSubspaceEqPred1520 V A) (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) {d : ℕ}
    (hg : g.IsHomogeneous d) (core_arithmetic_eq_lem_15176 : V.IsWittMvpolyPropPred12 D g) (x : V.X) :
    ∃ e : ℕ, PolynomialRingsNs314 x
      (polynomial_rings_eq_of_mvpoly_poly_lem_1040 V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ))) := by
  obtain ⟨b, hb⟩ := V.prop_fld_1276 x
  obtain ⟨e, he⟩ := schemes_curves_prop_of_mvpoly_poly_lem_20 V hD h_eq_hyp_4572 g core_arithmetic_eq_lem_15176 x b hb
  obtain ⟨u, hu, h_step_hyp_22564⟩ := schemes_curves_eq_of_mvpoly_poly_lem_90 V hA g hg hb
  refine ⟨e, ?_⟩
  have : polynomial_rings_eq_of_mvpoly_poly_lem_1040 V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ)) =
      polynomial_rings_eq_of_mvpoly_poly_lem_1040 V b g ^ e / D'.eqn x * (u ^ d) ^ e := by
    rw [zpow_natCast, zpow_neg_one, pow_mul']
    have : polynomial_rings_eq_of_mvpoly_poly_lem_1040 V 0 g ^ e * ((D'.eqn x)⁻¹ * (A.eqn x ^ d) ^ e) =
        (polynomial_rings_eq_of_mvpoly_poly_lem_1040 V 0 g * A.eqn x ^ d) ^ e * (D'.eqn x)⁻¹ := by ring
    rw [this, h_step_hyp_22564]
    ring
  rw [this]
  exact (localRing x).mul_mem he ((localRing x).pow_mem ((localRing x).pow_mem hu d) e)

omit [NumberField k] in
private theorem schemes_curves_mem_of_mvpoly_poly_lem_30 (V : SchemesCurvesNs610 k)
    {D' A : (wittSubspaceDef_994 V).SchemesCurvesNs8} (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (d e : ℕ) (x : V.X)
    (h : PolynomialRingsNs314 x (polynomial_rings_eq_of_mvpoly_poly_lem_1040 V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ)))) :
    ∃ U : V.X.Opens, x ∈ U ∧ ∀ y ∈ U,
      PolynomialRingsNs314 y (polynomial_rings_eq_of_mvpoly_poly_lem_1040 V 0 g ^ e * (D'.eqn y ^ (-1 : ℤ) * A.eqn y ^ ((e * d : ℕ) : ℤ))) := by
  obtain ⟨U₁, hx₁, h₁⟩ := schemes_curves_mem_lem_404 h
  obtain ⟨U₂, hx₂, h₂⟩ := D'.locally x
  obtain ⟨U₃, hx₃, h₃⟩ := A.locally x
  refine ⟨U₁ ⊓ U₂ ⊓ U₃, ⟨⟨hx₁, hx₂⟩, hx₃⟩, fun y hy => ?_⟩
  obtain ⟨⟨hy₁, hy₂⟩, h_ne_zero_hyp_1500⟩ := hy
  obtain ⟨h_coeff_ne_zero_hyp_14, h_step_hyp_13630, hAx, h_step_hyp_49166⟩ : D'.eqn x ≠ 0 ∧ D'.eqn y ≠ 0 ∧ A.eqn x ≠ 0 ∧ A.eqn y ≠ 0 :=
    ⟨D'.schemes_curves_ne_zero_lem_142 x, D'.schemes_curves_ne_zero_lem_142 y, A.schemes_curves_ne_zero_lem_142 x, A.schemes_curves_ne_zero_lem_142 y⟩
  have : polynomial_rings_eq_of_mvpoly_poly_lem_1040 V 0 g ^ e * (D'.eqn y ^ (-1 : ℤ) * A.eqn y ^ ((e * d : ℕ) : ℤ)) =
      polynomial_rings_eq_of_mvpoly_poly_lem_1040 V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ)) *
        (D'.eqn x / D'.eqn y) * ((A.eqn x / A.eqn y)⁻¹) ^ (e * d) := by
    rw [zpow_natCast, zpow_natCast, zpow_neg_one, zpow_neg_one, inv_div]
    have hn : A.eqn x ^ (e * d) ≠ 0 := pow_ne_zero _ hAx
    rw [div_pow]
    field_simp
  rw [this]
  exact (localRing y).mul_mem ((localRing y).mul_mem (h₁ y hy₁) (h₂ y hy₂).2.1)
    ((localRing y).pow_mem (h₃ y h_ne_zero_hyp_1500).2.2 _)

private theorem schemes_curves_prop_of_mvpoly_poly_lem_120 (V : SchemesCurvesNs610 k) {D : V.X.IdealSheafData}
    {D' A : (wittSubspaceDef_994 V).SchemesCurvesNs8} (hD : SchemesCurvesNs636 D) (h_eq_hyp_4572 : IsIdealIdealMemPred2 D' D)
    (hA : IsWittSubspaceEqPred1520 V A) (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) {d : ℕ}
    (hg : g.IsHomogeneous d) (core_arithmetic_eq_lem_15176 : V.IsWittMvpolyPropPred12 D g) :
    ∃ e : ℕ, ∀ x, PolynomialRingsNs314 x
      (polynomial_rings_eq_of_mvpoly_poly_lem_1040 V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ))) := by
  let R : ℕ → V.X → Prop := fun e y =>
    PolynomialRingsNs314 y (polynomial_rings_eq_of_mvpoly_poly_lem_1040 V 0 g ^ e * (D'.eqn y ^ (-1 : ℤ) * A.eqn y ^ ((e * d : ℕ) : ℤ)))
  let O : ℕ → Set V.X := fun e => {y | ∃ U : V.X.Opens, y ∈ U ∧ ∀ z ∈ U, R e z}
  have hO : ∀ e, IsOpen (O e) := fun e => by
    refine isOpen_iff_forall_mem_open.2 fun y ⟨U, hy, hU⟩ => ⟨U, fun z hz => ⟨U, hz, hU⟩, U.2, hy⟩
  have hmono : Monotone O := by
    refine monotone_nat_of_le_succ fun e y ⟨U, hy, hU⟩ => ⟨U, hy, fun z hz => ?_⟩
    exact schemes_curves_prop_of_mvpoly_poly_lem_62 V (D' := D') hA g hg e z (hU z hz)
  have hcover : (Set.univ : Set V.X) ⊆ ⋃ e, O e := fun x _ => by
    obtain ⟨e, he⟩ := schemes_curves_prop_of_mvpoly_poly_lem_54 V hD h_eq_hyp_4572 hA g hg core_arithmetic_eq_lem_15176 x
    obtain ⟨U, hx, hU⟩ := schemes_curves_mem_of_mvpoly_poly_lem_30 V (D' := D') (A := A) g d e x he
    exact Set.mem_iUnion.2 ⟨e, U, hx, hU⟩
  have : CompactSpace V.X := QuasiCompact.compactSpace_of_compactSpace V.toBase
  obtain ⟨e, he⟩ := isCompact_univ.elim_directed_cover O hO hcover hmono.directed_le
  exact ⟨e, fun x => (he (Set.mem_univ x)).elim fun U ⟨hx, hU⟩ => hU x hx⟩

end SchemesCurvesNs302

open SchemesCurvesNs302 in
theorem schemes_curves_eq_lem_408 : SchemesCurvesNs302 := by
  intro hPL h_step_hyp_40830 h_le_hyp_7008 h_le_hyp_3870 hSB hHG h_step_hyp_43670 k _ _ V D D' l hD h_eq_hyp_4572 hl
  classical
  obtain ⟨A, hA, -⟩ := h_le_hyp_3870 k V
  obtain ⟨abelianHeightsDef_64, h_step_hyp_25724⟩ := h_le_hyp_7008 k (wittSubspaceDef_994 V) A
  obtain ⟨r, g, h_step_hyp_15664, h_mem_hyp_2074⟩ := core_arithmetic_mem_lem_502 V D
  choose d hd using fun i => (h_step_hyp_15664 i).1
  choose e he using fun i => schemes_curves_prop_of_mvpoly_poly_lem_120 V hD h_eq_hyp_4572 hA (g i) (hd i) (h_step_hyp_15664 i)
  obtain ⟨MatrixLinearNs332, hZc, h_step_hyp_53644⟩ := schemes_curves_ne_lem_24 V 0
  have h_step_hyp_7254 : ∀ i, ∃ (Z : Closeds V.X) (N : ℕ+), Z ≠ ⊤ ∧ ∀ (F : Type) [Field F] [NumberField F]
      [Algebra k F] (P : (wittSubspaceDef_994 V).CoreArithmeticNs62 F) (w : Place F), P.pt ∉ Z → polynomial_rings_eq_of_mvpoly_poly_lem_1040 V 0 (g i) ≠ 0 →
        Real.log (w.norm (P.value_2 (polynomial_rings_eq_of_mvpoly_poly_lem_1040 V 0 (g i) ^ e i))) ≤
          -l F P w + ((e i * d i : ℕ) : ℝ) * abelianHeightsDef_64 F P w + Real.log (w.bound N) := by
    intro i
    by_cases h0 : polynomial_rings_eq_of_mvpoly_poly_lem_1040 V 0 (g i) = 0
    · exact ⟨MatrixLinearNs332, 1, hZc, fun F _ _ _ P w _ h => absurd h0 h⟩
    obtain ⟨Z, N, IsConvexMeasureExistsPred82, hb⟩ := hSB k (wittSubspaceDef_994 V) (Fin 2) ![D', A] ![l, abelianHeightsDef_64]
      ![-1, ((e i * d i : ℕ) : ℤ)] (polynomial_rings_eq_of_mvpoly_poly_lem_1040 V 0 (g i) ^ e i)
      (by intro j; fin_cases j <;> simpa) (pow_ne_zero _ h0)
      (by intro x; simpa [Fin.prod_univ_two] using he i x)
    refine ⟨Z, N, IsConvexMeasureExistsPred82, fun F _ _ _ P w hP _ => ?_⟩
    have := hb F P w hP
    simpa [Fin.sum_univ_two] using this
  choose PolynomialRingsNs988 PolynomialRingsNs1864 h_le_hyp_12500 h_supp_mem_hyp_60 using h_step_hyp_7254
  have h_sum_mem_hyp_72 : ∀ x b, x ∈ (V.artin_galois_eq_lem_7100 b).1 → ∃ u : V.K, IsUnitAt (V := wittSubspaceDef_994 V) x u ∧
      A.eqn x = V.coord 0 / V.coord b * u := by
    intro x b hx
    have h := hA b x hx
    refine ⟨(V.coord 0 / V.coord b / A.eqn x)⁻¹, h.core_arithmetic_eq_lem_90, ?_⟩
    have h1 : V.coord 0 / V.coord b ≠ 0 := div_ne_zero (V.core_arithmetic_ne_zero_lem_780 0) (V.core_arithmetic_ne_zero_lem_780 b)
    rw [inv_div, ← mul_div_assoc, mul_div_cancel_left₀ _ h1]
  obtain ⟨wittSubspaceDef_422, CombinatoricsGraphGenNs, CA, h_mem_hyp_714, hgen⟩ := hHG k (wittSubspaceDef_994 V) A abelianHeightsDef_64 (V.M + 1)
    (fun j => V.coord j / V.coord 0) h_step_hyp_25724
    (by
      intro j x
      obtain ⟨b, hb⟩ := V.prop_fld_1276 x
      obtain ⟨u, hu, h_step_hyp_61118⟩ := h_sum_mem_hyp_72 x b hb
      have : V.coord j / V.coord 0 * A.eqn x ^ 1 = V.coord j / V.coord b * u := by
        rw [pow_one, h_step_hyp_61118]
        field_simp [V.core_arithmetic_ne_zero_lem_780 0, V.core_arithmetic_ne_zero_lem_780 b]
      change PolynomialRingsNs314 x (V.coord j / V.coord 0 * A.eqn x ^ 1)
      rw [this]
      exact (localRing x).mul_mem ((V.mvpoly_poly_eq_lem_1330 b x).1 hb j) hu.2.1)
    (by
      intro x
      obtain ⟨b, hb⟩ := V.prop_fld_1276 x
      obtain ⟨u, hu, h_step_hyp_61118⟩ := h_sum_mem_hyp_72 x b hb
      refine ⟨b, ?_⟩
      have : V.coord b / V.coord 0 * A.eqn x = u := by
        rw [h_step_hyp_61118]
        field_simp [V.core_arithmetic_ne_zero_lem_780 0, V.core_arithmetic_ne_zero_lem_780 b]
      rw [this]
      exact hu)
  obtain ⟨IsSubmoduleEqZeroPred8, h_mvpoly_poly_eq_hyp_4, h_step_hyp_348⟩ := (h_step_hyp_43670 k (wittSubspaceDef_994 V)).2.1 D'
  obtain ⟨MatrixLinearSysNs, val_fld_588, h_step_hyp_52184⟩ := (h_step_hyp_43670 k (wittSubspaceDef_994 V)).2.2 (Fin r) PolynomialRingsNs988 h_le_hyp_12500
  obtain ⟨Z, IsConvexMeasureExistsPred82, h_prod_le_hyp_14⟩ := (h_step_hyp_43670 k (wittSubspaceDef_994 V)).2.2 (Fin 4) ![MatrixLinearSysNs, wittSubspaceDef_422, MatrixLinearNs332, IsSubmoduleEqZeroPred8]
    (by intro j; fin_cases j <;> simpa)
  have h_le_hyp_12168 : MatrixLinearSysNs ≤ Z := by simpa using h_prod_le_hyp_14 0
  have h_le_hyp_6926 : wittSubspaceDef_422 ≤ Z := by simpa using h_prod_le_hyp_14 1
  have h_le_hyp_8474 : MatrixLinearNs332 ≤ Z := by simpa using h_prod_le_hyp_14 2
  have h_le_hyp_10068 : IsSubmoduleEqZeroPred8 ≤ Z := by simpa using h_prod_le_hyp_14 3
  refine ⟨Z, ∏ i, (CombinatoricsGraphGenNs ^ (e i * d i) * PolynomialRingsNs1864 i), IsConvexMeasureExistsPred82, ?_⟩
  intro F _ _ _ P c h_le_hyp_2190 hc
  have hP0 : P.pt ∈ (V.artin_galois_eq_lem_7100 0).1 := h_step_hyp_53644 _ fun h => h_le_hyp_2190 (h_le_hyp_8474 h)
  have h_step_hyp_56208 : P.pt ∉ D'.supp_eventually_lem := fun h => h_le_hyp_2190 (h_le_hyp_10068 (h_step_hyp_348 h))
  have h_step_hyp_15192 : P.pt ∉ wittSubspaceDef_422 := fun h => h_le_hyp_2190 (h_le_hyp_6926 h)
  have hPs : ∀ i, P.pt ∉ PolynomialRingsNs988 i := fun i h => h_le_hyp_2190 (h_le_hyp_12168 (h_step_hyp_52184 i h))
  set u : Fin (V.M + 1) → F := fun j => P.value_2 (V.coord j / V.coord 0) with hu
  have hu0 : u 0 = 1 := by
    simp only [hu, div_self (V.core_arithmetic_ne_zero_lem_780 0)]
    rw [← map_one (algebraMap k V.K), CoreArithmeticNs62.polynomial_rings_eq_zero_lem_12, map_one]
  have h_step_hyp_306 : (c • fun i => P.value_2 (V.coord i / V.coord 0)) = fun j => c * u j :=
    funext fun j => by simp [hu]
  rw [h_step_hyp_306]
  refine ⟨?_, ?_⟩
  · have hxD : P.pt ∉ D.support := supp_prop_of_ideal_lem_8 V hD h_eq_hyp_4572 h_step_hyp_56208
    obtain ⟨G, h_le_hyp_10430, h_step_hyp_59874, h_step_hyp_25874, h_det_hyp_70⟩ := h_step_hyp_40830 k V D P.pt hxD
    obtain ⟨cc, hcc, h_step_hyp_42048⟩ := h_det_hyp_70 0 hP0
    have h_step_hyp_63052 : aeval u (G.map (algebraMap (𝓞 k) k)) ≠ 0 := by
      rw [← schemes_curves_eq_of_mvpoly_poly_lem_104 V P hP0 G, CoreArithmeticNs62.schemes_curves_iff_lem_154]
      have : polynomial_rings_eq_of_mvpoly_poly_lem_1040 V 0 G = algebraMap _ V.K cc := h_step_hyp_42048.symm
      rw [this]
      exact schemes_curves_iff_lem_42.2 hcc
    have hy : aeval (fun j => c * u j) (G.map (algebraMap (𝓞 k) k)) ≠ 0 := by
      intro h0
      apply h_step_hyp_63052
      have := schemes_curves_eq_of_mvpoly_poly_lem_62 G h_step_hyp_59874 (fun j => c * u j) c
      simp only [mul_div_cancel_left₀ _ hc] at this
      rw [this, h0, zero_div]
    refine (prime_spectrum_val_exists_of_mvpoly_poly_lem G h_le_hyp_10430 h_step_hyp_59874 _ hy).subset ?_
    intro w hw
    exact hw G h_step_hyp_25874
  · intro w hnot
    simp only [SchemesCurvesNs610.IsPrimeSpectrumIdealPropPred] at hnot
    push Not at hnot
    obtain ⟨G, h_step_hyp_25874, hG⟩ := hnot
    set v := w.maximalIdeal.valuation F with core_arithmetic_eq_lem_15176
    set wp : Place F := .inr w with hwp
    obtain ⟨matrix_linear_eq_lem_4104, -, polynomial_rings_eq_lem_496⟩ := Finset.exists_max_image Finset.univ (fun j => v (c * u j))
      Finset.univ_nonempty
    have hy0 : c * u 0 ≠ 0 := by rw [hu0, mul_one]; exact hc
    have h_ne_zero_hyp_1638 : c * u matrix_linear_eq_lem_4104 ≠ 0 := by
      intro h
      have := polynomial_rings_eq_lem_496 0 (Finset.mem_univ _)
      rw [h, map_zero] at this
      exact hy0 ((Valuation.zero_iff _).1 (le_antisymm this zero_le))
    have h_ne_zero_hyp_412 : u matrix_linear_eq_lem_4104 ≠ 0 := right_ne_zero_of_mul h_ne_zero_hyp_1638
    have val_fld_2938 := hG matrix_linear_eq_lem_4104 h_ne_zero_hyp_1638 (fun j => polynomial_rings_eq_lem_496 j (Finset.mem_univ _))
    set z : Fin (V.M + 1) → F := fun j => c * u j / (c * u matrix_linear_eq_lem_4104) with hz
    have h_le_hyp_11138 : ∀ j, v (z j) ≤ 1 := by
      intro j
      rw [hz, map_div₀]
      exact (div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h_ne_zero_hyp_1638))).2
        (polynomial_rings_eq_lem_496 j (Finset.mem_univ _))
    obtain ⟨i, hi⟩ : ∃ i, 1 ≤ v (aeval z ((g i).map (algebraMap (𝓞 k) k))) := by
      by_contra hcon
      push Not at hcon
      exact absurd (val_lt_of_mvpoly_poly_lem_2 g G (h_mem_hyp_2074 G h_step_hyp_25874) w.maximalIdeal z h_le_hyp_11138 hcon)
        (not_lt.2 val_fld_2938)
    obtain ⟨hmul, supp_coeff_le_of_mvpoly_poly_lem_80, -, -, -⟩ := hPL F
    have h_step_hyp_16 : ∀ x y, wp.norm (x * y) = wp.norm x * wp.norm y := fun x y => (hmul wp x y).1
    have hnpos : ∀ x, x ≠ 0 → 0 < wp.norm x := fun x hx =>
      lt_of_le_of_ne (hmul wp x x).2.2.1 (Ne.symm fun h => hx ((hmul wp x x).2.2.2.1.1 h))
    have hn1 : wp.norm 1 = 1 := map_one w
    have h_le_hyp_7666 : ∀ x (m : ℕ), wp.norm (x ^ m) = wp.norm x ^ m := by
      intro x m
      induction m with
      | zero => simp [hn1]
      | succ m ih => rw [pow_succ, h_step_hyp_16, ih, pow_succ]
    have h_step_hyp_1528 : ∀ N N' : ℕ+, Real.log (wp.bound (N * N')) =
        Real.log (wp.bound N) + Real.log (wp.bound N') := by
      intro N N'
      have h1 := (supp_coeff_le_of_mvpoly_poly_lem_80 wp N N').1
      have h2 := (supp_coeff_le_of_mvpoly_poly_lem_80 wp N' N).1
      rw [(supp_coeff_le_of_mvpoly_poly_lem_80 wp N N').2.1, Real.log_mul (by linarith) (by linarith)]
    have h_step_hyp_47000 : ∀ N : ℕ+, 0 ≤ Real.log (wp.bound N) := fun N => Real.log_nonneg (supp_coeff_le_of_mvpoly_poly_lem_80 wp N N).1
    have h_mem_hyp_950 : ∀ (N : ℕ+) (m : ℕ), Real.log (wp.bound (N ^ m)) = m * Real.log (wp.bound N) := by
      intro N m
      induction m with
      | zero =>
        have h := h_step_hyp_1528 1 1
        rw [mul_one] at h
        simp only [pow_zero, Nat.cast_zero, zero_mul]
        linarith
      | succ m ih => rw [pow_succ, h_step_hyp_1528, ih]; push_cast; ring
    have h_step_hyp_3028 : ∀ (f : V.K) (m : ℕ), PolynomialRingsNs314 P.pt f →
        P.value_2 (f ^ m) = P.value_2 f ^ m ∧ PolynomialRingsNs314 P.pt (f ^ m) := by
      intro f m hf
      induction m with
      | zero =>
        refine ⟨?_, ?_⟩
        · rw [pow_zero, pow_zero, ← map_one (algebraMap k V.K), CoreArithmeticNs62.polynomial_rings_eq_zero_lem_12, map_one]
        · rw [pow_zero, ← map_one (algebraMap k V.K)]
          exact schemes_curves_eq_lem_3922 _ _
      | succ m ih =>
        refine ⟨?_, ?_⟩
        · rw [pow_succ, P.core_arithmetic_ne_zero_lem_250 ih.2 hf, ih.1, pow_succ]
        · rw [pow_succ]
          exact (localRing P.pt).mul_mem ih.2 hf
    have hzu : z = fun j => u j / u matrix_linear_eq_lem_4104 := by
      ext j
      simp only [hz]
      exact mul_div_mul_left _ _ hc
    have h_step_hyp_25830 : aeval z ((g i).map (algebraMap (𝓞 k) k)) ≠ 0 := fun h => by
      rw [h, map_zero] at hi; exact absurd hi (by simp)
    have hgu : aeval u ((g i).map (algebraMap (𝓞 k) k)) =
        aeval z ((g i).map (algebraMap (𝓞 k) k)) * u matrix_linear_eq_lem_4104 ^ d i := by
      rw [hzu, schemes_curves_eq_of_mvpoly_poly_lem_62 (g i) (hd i) u (u matrix_linear_eq_lem_4104), div_mul_cancel₀ _ (pow_ne_zero _ h_ne_zero_hyp_412)]
    have zmodDef_48 : P.value_2 (polynomial_rings_eq_of_mvpoly_poly_lem_1040 V 0 (g i)) = aeval u ((g i).map (algebraMap (𝓞 k) k)) :=
      schemes_curves_eq_of_mvpoly_poly_lem_104 V P hP0 (g i)
    have h_step_hyp_16346 : aeval u ((g i).map (algebraMap (𝓞 k) k)) ≠ 0 := by
      rw [hgu]
      exact mul_ne_zero h_step_hyp_25830 (pow_ne_zero _ h_ne_zero_hyp_412)
    have h_step_hyp_35822 : polynomial_rings_eq_of_mvpoly_poly_lem_1040 V 0 (g i) ≠ 0 := ((CoreArithmeticNs62.schemes_curves_iff_lem_154 P).1 (zmodDef_48 ▸ h_step_hyp_16346)).1
    have finrank_le_lem_260 := h_supp_mem_hyp_60 i F P wp (hPs i) h_step_hyp_35822
    rw [(h_step_hyp_3028 _ (e i) (schemes_curves_prop_of_mvpoly_poly_lem_132 V hP0 (g i))).1, zmodDef_48, h_le_hyp_7666, hgu, h_step_hyp_16, h_le_hyp_7666,
      Real.log_pow, Real.log_mul (hnpos _ h_step_hyp_25830).ne' (pow_pos (hnpos _ h_ne_zero_hyp_412) _).ne',
      Real.log_pow] at finrank_le_lem_260
    have h_log_le_hyp_692 : 0 ≤ Real.log (wp.norm (aeval z ((g i).map (algebraMap (𝓞 k) k)))) := by
      apply Real.log_nonneg
      rw [← hn1]
      exact (norm_iff_lem_62 w 1 _).2 (by rw [map_one]; exact hi)
    have h_step_hyp_6060 : ∀ j, wp.norm (u j) ≤ wp.norm (u matrix_linear_eq_lem_4104) := by
      intro j
      have h := (norm_iff_lem_62 w (c * u j) (c * u matrix_linear_eq_lem_4104)).2 (polynomial_rings_eq_lem_496 j (Finset.mem_univ _))
      have hcpos := hnpos c hc
      change wp.norm (c * u j) ≤ wp.norm (c * u matrix_linear_eq_lem_4104) at h
      rw [h_step_hyp_16, h_step_hyp_16] at h
      exact le_of_mul_le_mul_left h hcpos
    have hsup : (⨆ j, wp.norm (u j)) = wp.norm (u matrix_linear_eq_lem_4104) :=
      le_antisymm (ciSup_le h_step_hyp_6060)
        (le_ciSup (f := fun j => wp.norm (u j)) (Set.finite_range _).bddAbove matrix_linear_eq_lem_4104)
    have hA' := ((hgen F P h_step_hyp_15192).1 wp)
    change |abelianHeightsDef_64 F P wp - Real.log (⨆ j, wp.norm (u j))| ≤ _ at hA'
    rw [hsup] at hA'
    have h_step_hyp_55504 := (abs_le.1 hA').2
    have mvpoly_poly_tot_deg_le_lem_206 : Real.log (wp.bound (CombinatoricsGraphGenNs ^ (e i * d i) * PolynomialRingsNs1864 i)) ≤
        Real.log (wp.bound (∏ i, (CombinatoricsGraphGenNs ^ (e i * d i) * PolynomialRingsNs1864 i))) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        h_step_hyp_1528 (CombinatoricsGraphGenNs ^ (e i * d i) * PolynomialRingsNs1864 i)]
      linarith [h_step_hyp_47000 (∏ j ∈ Finset.univ.erase i, (CombinatoricsGraphGenNs ^ (e j * d j) * PolynomialRingsNs1864 j))]
    rw [h_step_hyp_1528, h_mem_hyp_950] at mvpoly_poly_tot_deg_le_lem_206
    have key : ((e i * d i : ℕ) : ℝ) * abelianHeightsDef_64 F P wp ≤ ((e i * d i : ℕ) : ℝ) *
        (Real.log (wp.norm (u matrix_linear_eq_lem_4104)) + Real.log (wp.bound CombinatoricsGraphGenNs)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have hcast : ((e i * d i : ℕ) : ℝ) = (e i : ℝ) * d i := by push_cast; ring
    rw [hcast] at key mvpoly_poly_tot_deg_le_lem_206 finrank_le_lem_260
    have h_le_hyp_3252 : 0 ≤ (e i : ℝ) * Real.log (wp.norm (aeval z ((g i).map (algebraMap (𝓞 k) k)))) :=
      mul_nonneg (Nat.cast_nonneg _) h_log_le_hyp_692
    change l F P wp ≤ _
    nlinarith [finrank_le_lem_260, key, mvpoly_poly_tot_deg_le_lem_206, h_le_hyp_3252]

end Arithmetic2.CompleteVarieties
