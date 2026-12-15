import Proofs.PolynomialRings.EffectiveAbcEnginePrimeZmodExists
import Proofs.CoreArithmetic.ConvexMeasureNs2020ElementsCoreArithmeticLe
import Proofs.ConvexMeasure.MatrixLinearNs1746FixedConvexMeasureFixed

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.EffectiveAbcEngine
open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs826 PlacedTensorLiouville.CoreArithmeticNs170
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (CoreArithmeticNs2718 ConvexMeasureSitesNs CoreArithmeticNs1034 ConvexMeasureNs1122 matrix_linear_prop_of_mvpoly_poly_lem_16 polynomial_rings_prop_of_mvpoly_poly_lem_412 convexMeasureDef_662 polynomial_rings_eq_lem_2610 artinGaloisDef_1574 InjSurjStruct)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.MatrixLinearNs1746 (ConvexMeasureFixedNs measurable_abs_le_lem_20 prime_sum_exists_lem
  sum_eq_lem_1432 convex_measure_eq_lem_6872 convex_measure_eq_of_measurable_lem_96 sum_mem_lem_2068)

section Sets
variable {B : Type}

private theorem abs_le_lem_1860 (P : ConvexMeasureNs1122) : P.CoreArithmeticNs918 \ P.PolynomialRingsNs1660 = P.CoreArithmeticNs918 ∩
    ((⋃ β : B, {ω : ConvexMeasureSitesNs B | P.A + P.Δ ≤ polynomial_rings_eq_lem_2610 ω β}) ∪ ⋃ β : B, {ω : ConvexMeasureSitesNs B | P.R ≤ (ω β).2}) := by
  ext ω
  simp only [ConvexMeasureNs1122.CoreArithmeticNs918, ConvexMeasureNs1122.PolynomialRingsNs1660, ConvexMeasureNs1122.IsAbsLePred50, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union,
    Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hM, hg⟩
    refine ⟨hM, ?_⟩
    by_contra h
    push Not at h
    exact hg ⟨fun β => ⟨(hM β).1, h.1 β⟩, fun β => ⟨(hM β).2, h.2 β⟩⟩
  · rintro ⟨hM, h⟩
    refine ⟨hM, fun ⟨core_arithmetic_eq_lem_15176, hx⟩ => ?_⟩
    rcases h with ⟨β, hβ⟩ | ⟨β, hβ⟩
    · exact (not_le.2 (core_arithmetic_eq_lem_15176 β).2) hβ
    · exact (not_le.2 (hx β).2) hβ

private theorem prime_exists_lem_26 (P : ConvexMeasureNs1122) : (P.PolynomialRingsNs1660 : Set (ConvexMeasureSitesNs B)) ⊆ P.CoreArithmeticNs918 :=
  fun _ hω β => ⟨(hω.1 β).1, (hω.2 β).1⟩
end Sets

section h_step_hyp_5040
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {Ω : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)} {κ : ℝ}

private theorem convex_measure_eq_lem_4576 (X : CoreArithmeticNs1034 p Ω j κ) (P : ConvexMeasureNs1122) (z : B → ℤ) :
    ∃ g : Ω.Sub Unit ≃o Ω.Sub Unit, (∀ S, matrixLinearDef_900 (g S) = matrixLinearDef_900 S) ∧
      (∀ s t c, g (X.Y 0 s t c) = X.Y z s t c) ∧ g (X.M P) = X.M P ∧ g (X.CoreArithmeticNs98 P) = X.CoreArithmeticNs98 P := by
  obtain ⟨g, len, hg⟩ := X.move z
  have level : ∀ s t c, s ≤ t → ConvexMeasureFixedNs X.C g {ω | c ≤ matrix_linear_prop_of_mvpoly_poly_lem_16 s t ω} := fun s t c h =>
    ⟨measurable_abs_le_lem_20 s t c, by rw [← X.matrix_lt_lem_96, hg, X.fix z s t c h]⟩
  have v : ∀ β c, ConvexMeasureFixedNs X.C g {ω | c ≤ polynomial_rings_eq_lem_2610 ω β} := fun β c => by
    simpa only [convex_measure_eq_lem_6872] using level (Pi.single β 1) (Pi.single β 1) c le_rfl
  have x : ∀ β c, ConvexMeasureFixedNs X.C g {ω : ConvexMeasureSitesNs B | c ≤ (ω β).2} := fun β c => by
    simpa only [sum_eq_lem_1432] using level 0 (Pi.single β 1) c zero_le
  have M : ConvexMeasureFixedNs X.C g P.CoreArithmeticNs918 := by
    have : P.CoreArithmeticNs918 = ⋂ β : B, ({ω : ConvexMeasureSitesNs B | P.A ≤ polynomial_rings_eq_lem_2610 ω β} ∩ {ω | 0 ≤ (ω β).2}) := by
      ext ω
      simp [ConvexMeasureNs1122.CoreArithmeticNs918]
    rw [this]
    exact .convex_measure_eq_lem_38 fun β => (v β P.A).convex_measure_eq_lem_2 (x β 0)
  have K : ConvexMeasureFixedNs X.C g (P.CoreArithmeticNs918 \ P.PolynomialRingsNs1660) := by
    rw [abs_le_lem_1860]
    exact M.convex_measure_eq_lem_2 ((ConvexMeasureFixedNs.convex_measure_prop_of_measurable_lem_2 fun β => v β _).convex_measure_prop_of_measurable_lem (ConvexMeasureFixedNs.convex_measure_prop_of_measurable_lem_2 fun β => x β _))
  exact ⟨g, len, hg, M.2, K.2⟩

private theorem convex_measure_eq_of_measurable_lem_116 (X : CoreArithmeticNs1034 p Ω j κ) (P : ConvexMeasureNs1122) {E : Set (ConvexMeasureSitesNs B)}
    (hE : MeasurableSet E) :
    matrixLinearDef_900 (X.C.cell E ⊓ X.M P) - matrixLinearDef_900 (X.C.cell E ⊓ X.CoreArithmeticNs98 P) = (convexMeasureDef_662 j κ).real (E ∩ P.PolynomialRingsNs1660) := by
  have hM := P.measurable_eq_lem_112 (B := B)
  have hK := hM.diff (P.measurable_abs_lt_lem (B := B))
  rw [CoreArithmeticNs1034.M, CoreArithmeticNs1034.CoreArithmeticNs98, ← X.C.measurable_eq_fld _ _ hE hM, ← X.C.measurable_eq_fld _ _ hE hK,
    convex_measure_eq_of_measurable_lem_96 X (hE.inter hM), convex_measure_eq_of_measurable_lem_96 X (hE.inter hK), Set.inter_sdiff_distrib_left,
    measureReal_sdiff (Set.inter_subset_inter_right _ (prime_exists_lem_26 P))
      (hE.inter P.measurable_abs_lt_lem)]
  ring

private theorem abs_le_lem_210 (X : CoreArithmeticNs1034 p Ω j κ) (P : ConvexMeasureNs1122) (z : B → ℤ) (s t : B → ℝ≥0) (c : ℝ) :
    matrixLinearDef_900 (X.Y z s t c ⊓ X.M P) - matrixLinearDef_900 (X.Y z s t c ⊓ X.CoreArithmeticNs98 P) =
      (convexMeasureDef_662 j κ).real ({ω | c ≤ matrix_linear_prop_of_mvpoly_poly_lem_16 s t ω} ∩ P.PolynomialRingsNs1660) := by
  obtain ⟨g, len, hg, hM, hK⟩ := convex_measure_eq_lem_4576 X P z
  rw [← hg, ← hM, ← hK, ← g.map_inf, ← g.map_inf, len, len, X.matrix_lt_lem_96]
  exact convex_measure_eq_of_measurable_lem_116 X P (measurable_abs_le_lem_20 s t c)
end h_step_hyp_5040

private theorem inj_prop_of_prime_lem {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)}
    {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} (h : IsUnit f) : Function.Injective f.1 := by
  obtain ⟨u, rfl⟩ := h
  refine Function.LeftInverse.injective (g := (↑u⁻¹ : M.toCoreArithmeticNs170.matrixLinearDef_1282).1) fun x => ?_
  calc (↑u⁻¹ : M.toCoreArithmeticNs170.matrixLinearDef_1282).1 ((u : M.toCoreArithmeticNs170.matrixLinearDef_1282).1 x)
      = ((↑u⁻¹ * ↑u : M.toCoreArithmeticNs170.matrixLinearDef_1282)).1 x := rfl
    _ = x := by rw [u.inv_mul]; rfl

theorem convex_measure_eq_lem_7376 : IsPolynomialRingsEqPred1670 := by
  intro _ shift len card_le_lem_910 log_eventually_lem_8 p _ ι _ _ dep n a e σ S z T θ hT
  set b := Fintype.card (MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 dep)
  set P := IsMatrixCoeffMatrixEqZeroPred b n a e σ
  obtain ⟨h_step_hyp_29270, h_step_hyp_11146, -⟩ := log_eventually_lem_8 p ι dep n a e σ S
  have hKM : S.X.CoreArithmeticNs98 P ≤ S.X.M P := h_step_hyp_29270.trans h_step_hyp_11146
  have hσ : 0 < σ := by
    obtain ⟨hb1, hn1, ⟨he, -⟩, ⟨ha, -⟩, hl⟩ := S.sizes
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb1
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
    exact lt_of_lt_of_le (div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hb' 3)) hn')
      (by linarith)) (pow_pos he 2)) hl
  obtain ⟨π, hd⟩ := S.dist
  set f := S.Z.ϱ (S.E z)
  have inj : Function.Injective f.1 :=
    inj_prop_of_prime_lem ((shift p ι dep S.Z.toConvexMeasureBlocksNs2).2 _ (hd.supp_coeff_eq_zero_of_mvpoly_poly_lem z))
  set U := InjSurjStruct dep T
  have hUne : U.Nonempty := by
    obtain ⟨l, hl⟩ := hT
    exact ⟨⟨(l, 0), (S.depth l).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩
  set c : ℝ := U.card * P.A - θ * P.N with hc
  set H : Set (MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ) :=
    {t | ∑ β ∈ U, (convexMeasureDef_572 p t β - P.Δ + 6) ≤ θ * P.N}
  set Y := S.X.Y (fun β => z β.1.1) (polynomial_rings_prop_of_mvpoly_poly_lem_412 U) 0 c
  have hQ : (S.Z.G.core_arithmetic_prop_lem_12 H).matrixLinearDef_58 f ≤ S.Z.L.lift Y := by
    refine (Sub.submodule_eq_lem_330 f).l_le (S.Z.G.combinatorics_graph_le_lem_32 fun t ht => (Sub.submodule_eq_lem_330 f).le_u ?_)
    refine S.Z.point z U t c ?_
    have split : ∑ β ∈ U, (P.A + P.Δ - 6 - convexMeasureDef_572 p t β) +
        ∑ β ∈ U, (convexMeasureDef_572 p t β - P.Δ + 6) = U.card * P.A := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun _ _ => by ring, Finset.sum_const,
        nsmul_eq_mul]
    have ht' : ∑ β ∈ U, (convexMeasureDef_572 p t β - P.Δ + 6) ≤ θ * P.N := ht
    linarith
  have h_le_hyp_1588 : S.Z.L.lift Y ≤ S.Z.L.lift (coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P (.t z T θ)) := by
    rw [← S.Z.L.prop_fld_2162 Y]
    exact S.Z.L.mono (sup_le_sup (inf_comm _ _).le h_step_hyp_29270)
  simp only [ConvexMeasureBlocksNs.convexMeasureDef_26, coreArithmeticDef_646]
  refine ⟨sup_le (hQ.trans h_le_hyp_1588) (S.Z.L.mono le_sup_right), ?_⟩
  have two := ((len p _ (artinGaloisDef_1574 dep) S.Ω S.Z.N (σ ^ 2) (1 / (4 * σ)) 3 S.X.toCoreArithmeticNs1034 P S.Z.G (convexMeasureDef_572 p)
    S.Z.L (Y ⊓ S.X.M P ⊔ S.X.CoreArithmeticNs98 P) (S.X.CoreArithmeticNs16 P) (sup_le inf_le_right hKM)).1 le_sup_right h_step_hyp_29270 h_step_hyp_11146).2
  have join : Y ⊓ S.X.M P ⊔ S.X.CoreArithmeticNs98 P ⊔ S.X.CoreArithmeticNs16 P = S.X.M P ⊓ Y ⊔ S.X.CoreArithmeticNs16 P := by
    rw [sup_assoc, sup_eq_right.2 h_step_hyp_29270, inf_comm]
  rw [join, S.Z.L.prop_fld_2162] at two
  have h_eq_hyp_6440 := (S.Z.L.length Y).2
  have h_eq_hyp_532 := abs_le_lem_210 S.X.toCoreArithmeticNs1034 P (fun β => z β.1.1) (polynomial_rings_prop_of_mvpoly_poly_lem_412 U) 0 c
  set E' := {ω : ConvexMeasureSitesNs (MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 dep) | c + 9 * U.card ≤ matrix_linear_prop_of_mvpoly_poly_lem_16 (polynomial_rings_prop_of_mvpoly_poly_lem_412 U) 0 ω}
  have mE' : MeasurableSet E' := measurable_abs_le_lem_20 _ _ _
  have h_eq_hyp_4942 := (S.Z.L.length (S.X.C.cell E')).1
  have h_eq_hyp_7804 := convex_measure_eq_of_measurable_lem_116 S.X.toCoreArithmeticNs1034 P mE'
  have sums : ∀ ω : ConvexMeasureSitesNs (MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 dep), matrix_linear_prop_of_mvpoly_poly_lem_16 (polynomial_rings_prop_of_mvpoly_poly_lem_412 U) 0 ω = ∑ β ∈ U, (ω β).1 :=
    fun ω => by rw [prime_sum_exists_lem, sum_mem_lem_2068]
  have hsub : S.Z.L.lift (S.X.C.cell E') ≤ S.Z.G.core_arithmetic_prop_lem_12 H := by
    refine (S.Z.L.lift_le E' mE').trans (S.Z.G.matrix_linear_eq_zero_lem_30 fun t ht _ => ?_)
    obtain ⟨ω, ⟨hω, -⟩, h_eq_hyp_3334⟩ := ht
    have matrixLinearDef_1242 : c + 9 * U.card ≤ ∑ β ∈ U, (ω β).1 := by rw [← sums]; exact hω
    have artin_galois_eq_lem_548 : ∀ β ∈ U, convexMeasureDef_572 p t β - P.Δ + 6 ≤ P.A + 9 - (ω β).1 := fun β _ => by
      have := (abs_le.1 (h_eq_hyp_3334 β)).1
      simp only [ConvexMeasureNs1122.y] at this
      linarith
    have total := Finset.sum_le_sum artin_galois_eq_lem_548
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at total
    change ∑ β ∈ U, (convexMeasureDef_572 p t β - P.Δ + 6) ≤ θ * P.N
    linarith
  have h_step_hyp_11886 : matrixLinearDef_900 ((S.Z.G.core_arithmetic_prop_lem_12 H).matrixLinearDef_58 f) = matrixLinearDef_900 (S.Z.G.core_arithmetic_prop_lem_12 H) :=
    ConvexMeasureNs2020.core_arithmetic_prop_of_inj_lem_16 inj _
  have h_eq_hyp_4530 := core_arithmetic_le_lem_1328 hsub
  have h_card_eq_hyp_52 := card_le_lem_910 _ (artinGaloisDef_1574 dep) σ c (9 * U.card) U hσ (by positivity) hUne
  have cover : {ω | c ≤ matrix_linear_prop_of_mvpoly_poly_lem_16 (polynomial_rings_prop_of_mvpoly_poly_lem_412 U) 0 ω} ∩ P.PolynomialRingsNs1660 ⊆ (E' ∩ P.PolynomialRingsNs1660) ∪
      {ω | c ≤ ∑ β ∈ U, (ω β).1 ∧ ∑ β ∈ U, (ω β).1 ≤ c + 9 * U.card} := by
    rintro ω ⟨hω, hg⟩
    by_cases deep : c + 9 * U.card ≤ matrix_linear_prop_of_mvpoly_poly_lem_16 (polynomial_rings_prop_of_mvpoly_poly_lem_412 U) 0 ω
    · exact .inl ⟨deep, hg⟩
    · have h_step_hyp_25444 : c ≤ matrix_linear_prop_of_mvpoly_poly_lem_16 (polynomial_rings_prop_of_mvpoly_poly_lem_412 U) 0 ω := hω
      rw [sums] at h_step_hyp_25444 deep
      exact .inr ⟨h_step_hyp_25444, (not_le.1 deep).le⟩
  have mass := (measureReal_mono (μ := convexMeasureDef_662 (artinGaloisDef_1574 dep) (σ ^ 2)) cover (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)
  have det_eq_lem_342 := ConvexMeasureNs2062.convex_measure_le_lem_2974 (S.Z.L.lift (S.X.M P ⊓ Y ⊔ S.X.CoreArithmeticNs16 P))
    (S.Z.L.lift Y ⊔ S.Z.L.lift (S.X.CoreArithmeticNs16 P)) ((S.Z.G.core_arithmetic_prop_lem_12 H).matrixLinearDef_58 f ⊔ S.Z.L.lift (S.X.CoreArithmeticNs16 P))
  have sup := ConvexMeasureNs2062.convex_measure_le_lem_2880 (S.Z.L.lift Y) ((S.Z.G.core_arithmetic_prop_lem_12 H).matrixLinearDef_58 f) (S.Z.L.lift (S.X.CoreArithmeticNs16 P))
  have h_step_hyp_56774 : ConvexMeasureNs2062.rel (S.Z.L.lift Y) ((S.Z.G.core_arithmetic_prop_lem_12 H).matrixLinearDef_58 f) =
      matrixLinearDef_900 (S.Z.L.lift Y) - matrixLinearDef_900 ((S.Z.G.core_arithmetic_prop_lem_12 H).matrixLinearDef_58 f) := by
    rw [ConvexMeasureNs2062.rel, inf_eq_right.2 hQ]
    rfl
  have card : (U.card : ℝ) ≤ b := Nat.cast_le.2 (Finset.card_le_univ U)
  have bound : 2 / 5 * (9 * U.card) / σ + 3 * (1 / (4 * σ)) ≤ (18 / 5 * b + 3 / 4) / σ := by
    rw [show 2 / 5 * (9 * (U.card : ℝ)) / σ + 3 * (1 / (4 * σ)) = (18 / 5 * U.card + 3 / 4) / σ by
      field_simp; ring]
    exact div_le_div_of_nonneg_right (by linarith) hσ.le
  linarith

end Arithmetic2.EffectiveAbcEngine
