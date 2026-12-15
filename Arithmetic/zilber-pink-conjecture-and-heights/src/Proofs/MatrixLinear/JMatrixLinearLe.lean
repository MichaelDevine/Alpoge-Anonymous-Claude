import Proofs.MatrixLinear.JPolynomialRingsNs1156
import Proofs.PolynomialRings.JPolynomialRingsNs1604
import Proofs.WittSubspace.MixedShimuraArtinGaloisDvd
import Proofs.PolynomialRings.PolynomialRingsNs1194AbelianHeightsEq

set_option autoImplicit false
noncomputable section
namespace MixedShimura.J
open PureShimura MixedShimura.L CoreArithmeticNs3622 MatrixLinearNs2372.F
open OptimalSubvarieties (subsetEqualIndicator MatrixLinearNs1276)
open OptimalSubvarieties.N (artin_galois_subset_lem_16)
open PureShimuraBounds (ArtinGaloisNs818 ContainsSpecialLinear)
open PureShimuraBounds.K (coreArithmeticDef_1832 absDef)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {R R' : ℕ}
theorem matrix_linear_le_lem_554 {K : Type} [CommRing K] {z : K} (h : PureShimuraBounds.PolynomialRingsNs410 R z) (l : R ≤ R') : PureShimuraBounds.PolynomialRingsNs410 R' z :=
  h.imp fun _ p => ⟨p.1, p.2.1.trans l, fun i => (p.2.2.1 i).trans (Int.ofNat_le.2 l), p.2.2.2⟩
theorem matrix_linear_eq_lem_12628 {D : PolynomialRingsNs280} (h : ArtinGaloisNs818 D R) (l : R ≤ R') : ArtinGaloisNs818 D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun j => matrix_linear_le_lem_554 (h.2.2 j) l⟩
theorem matrix_linear_le_lem_684 {D : PolynomialRingsNs280} (h : ArtinGaloisNs818 D R) : PureShimuraBounds.ArtinGaloisNs2270.MatrixLinearNs466 D R :=
  ⟨h.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (h.2.1.2 i j k))⟩
theorem matrix_linear_le_lem_408 {g : ℕ} {B : CoreArithmeticNs3622 g} (h : MixedShimuraBounds.MatrixLinearNs2200 B R) (l : R ≤ R') : MixedShimuraBounds.MatrixLinearNs2200 B R' :=
  ⟨matrix_linear_eq_lem_12628 h.1 l, matrix_linear_eq_lem_12628 h.2.1 l, matrix_linear_eq_lem_12628 h.2.2.1 l, fun i j k => matrix_linear_le_lem_554 (h.2.2.2 i j k) l⟩
theorem submodule_le_lem_12 {g M : ℕ} {ι : MatrixLinearNs1568 g M} (h : MixedShimuraBounds.CombinatoricsGraphNs938 ι R) (l : R ≤ R') : MixedShimuraBounds.CombinatoricsGraphNs938 ι R' :=
  ⟨⟨⟨h.1.1.1.trans l, h.1.1.2.trans l⟩, h.1.2.1.trans l, fun i => (h.1.2.2.1 i).trans l, h.1.2.2.2.trans (Submodule.span_mono
    fun _ ⟨u, b, v, w⟩ => ⟨u, b, fun i j => (v i j).trans (Int.ofNat_le.2 l), w⟩)⟩, matrix_linear_le_lem_408 h.2 l⟩
theorem matrix_linear_eq_lem_4394 {D : PolynomialRingsNs280} {y} (h : PureShimuraBounds.ConvexMeasureNs1340 D R y) (p : 0 < R) (l : R ≤ R') : PureShimuraBounds.ConvexMeasureNs1340 D R' y := h.imp fun _ u =>
  ⟨fun i j => ⟨(u.1 i j).1.trans (Int.ofNat_le.2 l), (u.1 i j).2.trans (Int.ofNat_le.2 l)⟩,
    PureShimuraBounds.PolynomialRingsNs1194.polynomial_rings_le_lem_556 u.2 (one_div_le_one_div_of_le (Nat.cast_pos.2 p) (Nat.cast_le.2 l))⟩

theorem matrix_linear_prop_lem_2580 (a : CoreArithmeticStruct268) (x₀ : CoreArithmeticStruct38) (y₀ : CoreArithmeticStruct132) (poly_exists_lem_24 : IsComplexAnalyticExistsPred34) (l1 : IsFinrankIffPred4) (sqrtNormIntegralDef : IsAnalyticConvexDetIffPred) (core_arithmetic_le_lem_1308 : IsAnalyticEventuallyPred) (two : MeasurableExpNormStruct) (h_step_hyp_5834 : CombinatoricsGraphNs1064.IsTensorLiouvilleIffPred8) (combinatoricsGraphDef_88 : MatrixLinearNs2372.N.IsAbelianHeightsExistsPred208)
    {inf_place_fld_8 : ℕ} (hκ : inf_place_fld_8 ≤ 7) (tac_step_4 : OptimalSubvarieties.IsMatrixExistsPred246 inf_place_fld_8) (mvpolyPolyDef_182 : WittSubspaceNs918.IsArtinGaloisIffPred40 inf_place_fld_8) (core_arithmetic_eq_lem_23704 : WittSubspaceNs918.IsWittSubspaceIffPred12 inf_place_fld_8) (al : WittSubspaceNs918.IsMatrixLinearEqPred1630 inf_place_fld_8) (ju : WittSubspaceNs918.IsWittSubspaceMemPred10 inf_place_fld_8) : MixedShimuraBounds.IsPolynomialRingsEqPred1244 := by
  rintro Φ 𝒮 polynomialRingsDef_452 ⟨pd, absDef_436, cn, core_arithmetic_dvd_of_card_lem⟩ g M lv ⟨r, 𝔲, D, B⟩ φ R scheme_eq_lem_284
  have abs_exists_lem_148 : ArtinGaloisNs298.ConvexMeasureSitesNs inf_place_fld_8 g M := lv.mono hκ le_rfl
  have core_arithmetic_le_lem_4034 : ArtinGaloisNs298.ConvexMeasureSitesNs 6 g M := lv.mono (by norm_num) le_rfl
  have M0 := lv.1
  have h3 : 3 ∣ M := (Nat.dvd_factorial three_pos (le_trans (by omega) (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 7 (g + 65536)))).trans lv.2
  obtain ⟨c₀, 𝒯, hg⟩ := tac_step_4 g M abs_exists_lem_148
  have h2 : 2 ∣ M := dvd_trans ⟨2, rfl⟩ hg.polynomial_rings_prop_lem_952.2.1
  have polynomialRingsDef_692 : MixedShimuraBounds.MatrixLinearNs2200 B R := scheme_eq_lem_284.2
  have IsMatrixLinearExistsPred124 : M ≤ R := (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 95 M).trans scheme_eq_lem_284.1.1.1
  have matrixLinearDef_1292 : g + r ≤ R := scheme_eq_lem_284.1.1.2
  obtain ⟨𝔰, s0, s1, s2, witt_subspace_eq_lem_2272⟩ : ∃ 𝔰 : PureShimuraBounds.K.Sc, R = 𝔰.convex_measure_le_lem_54 0 ∧ (∀ j, Φ (𝔰.convex_measure_le_lem_54 j) = 𝔰.convex_measure_le_lem_54 (j + 1)) ∧ (∀ j, PureShimuraBounds.A 30 (𝔰.convex_measure_le_lem_54 j) ≤ 𝔰.convex_measure_le_lem_54 (4 + j)) ∧
      𝔰.convex_measure_le_lem_54 99 = PureShimuraBounds.IsCombinatoricsGraphLePred60 Φ R := ⟨coreArithmeticDef_1832 polynomialRingsDef_452.matrixLinearDef_1292.toPolynomialRingsNs712 polynomialRingsDef_692.1.1, rfl, fun j => ((coreArithmeticDef_1832 polynomialRingsDef_452.matrixLinearDef_1292.toPolynomialRingsNs712 polynomialRingsDef_692.1.1).computable_eq_lem_30 j).symm, fun j =>
    (PureShimuraBounds.K.core_arithmetic_le_lem_2526 polynomialRingsDef_452.matrixLinearDef_1292.toPolynomialRingsNs712 (n := 4) (by norm_num) _).trans_eq (Function.iterate_add_apply Φ 4 j R).symm, rfl⟩
  have i : ∀ {c}, c ≤ R → PureShimuraBounds.K.CoreArithmeticNs1070 𝔰 c 0 := fun h => ⟨h.trans_eq s0⟩
  have up : ∀ j, R ≤ 𝔰.convex_measure_le_lem_54 j := fun j => s0.trans_le (𝔰.up j.zero_le)
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792, core_arithmetic_le_lem_5312⟩ := And.intro (i le_rfl) (And.intro (i IsMatrixLinearExistsPred124) (And.intro (i (le_self_add.trans matrixLinearDef_1292))
    (And.intro (i (le_add_self.trans matrixLinearDef_1292)) (i polynomialRingsDef_692.1.2.1.1))))
  obtain ⟨k₀, -, bs⟩ := (polynomialRingsDef_452.nm.nm B.D M R polynomialRingsDef_692.1 ⟨M0, h3, IsMatrixLinearExistsPred124⟩).bs
  have hb := ((𝒮.C B.D).base M M0 h3).1
  obtain ⟨r1, -, r2⟩ := polynomialRingsDef_452.red B.D _ (matrix_linear_eq_lem_12628 polynomialRingsDef_692.1 (up 0))
  replace r2 := (r2 M M0 (IsMatrixLinearExistsPred124.trans (up 0))).2
  rw [s1] at r1 r2
  have red : ∀ z ∈ B.X r, ∃ γ, MatrixLinearNs1276 γ ∧ ∃ δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 3, PolynomialRingsNs1604 (𝔰.convex_measure_le_lem_54 20) (matrix_linear_eq_lem_120 γ δ z) := fun z h =>
    let ⟨γ, u, v⟩ := OptimalSubvarieties.ArtinGaloisNs1838.abs_le_lem_1750 a.G.f.val_fld_4024 a.l.val_fld_388 a.l.val_fld_346 a.l.val_fld_1226 combinatoricsGraphDef_88 h.1
    let ⟨δ, d, w⟩ := r1 _ h.2
    ⟨γ, u, δ, d, v, matrix_linear_eq_lem_4394 w (M0.trans_le (IsMatrixLinearExistsPred124.trans (up _))) 𝔰.up⟩
  obtain ⟨Γ, h_step_hyp_47984, hΓ⟩ := (OptimalSubvarieties.MatrixLinearNs1036.val_iff_lem_12 a.G a.l a.b).card_exists_lem_80 (g := g) (r := r) M0 h2
  obtain ⟨T, convexMeasureDef_830, hT⟩ := PureShimuraBounds.PolynomialRingsNs1194.inj_card_iff_lem B.D.n (𝔰.convex_measure_le_lem_54 (0 + 1))
  obtain ⟨x₁, _, ex⟩ : ∃ x, PureShimuraBounds.K.CoreArithmeticNs1070 𝔰 x 2 ∧ Fintype.card (MatrixLinearNs2372.MatrixLinearNs1568 g M) = x := ⟨M ^ (g + g), ⟨absDef 𝔰 _ _⟩, by simp⟩
  obtain ⟨x₂, _, mvpolyPolyMvpolyDef_202⟩ : ∃ x, PureShimuraBounds.K.CoreArithmeticNs1070 𝔰 x 2 ∧ Fintype.card (OptimalSubvarieties.complexAnalyticDef_96 r) = x := ⟨_, ⟨le_trans (by
    rw [Fintype.card_option]; exact Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp))) (absDef 𝔰 (r * r + 1) _)⟩, rfl⟩
  replace h_step_hyp_47984 : Γ.card ≤ x₁.factorial * (4 * M) ^ (x₂ * x₁) := by rw [← ex, ← mvpolyPolyMvpolyDef_202, ← Fintype.card_prod]; exact h_step_hyp_47984
  have core_arithmetic_le_lem_5848 : PureShimuraBounds.K.CoreArithmeticNs1070 𝔰 Γ.card 9 := ⟨h_step_hyp_47984.trans (absDef 𝔰 _ _)⟩
  have core_arithmetic_le_lem_5370 : PureShimuraBounds.K.CoreArithmeticNs1070 𝔰 T.card 9 := ⟨convexMeasureDef_830.trans (absDef 𝔰 _ _)⟩
  have nu : Γ.card * T.card * Fintype.card (OptimalSubvarieties.complexAnalyticDef_96 r → MatrixLinearNs2372.MatrixLinearNs1568 g M) * 𝔰.convex_measure_le_lem_54 (20 + 1) * 3 ≤ PureShimuraBounds.IsCombinatoricsGraphLePred60 Φ R := by
    rw [Fintype.card_fun (α := OptimalSubvarieties.complexAnalyticDef_96 r), ex, mvpolyPolyMvpolyDef_202]
    exact (absDef 𝔰 _ 99).trans_eq witt_subspace_eq_lem_2272
  have L := (l1 g r B).2
  have submoduleDef_184 := fun V (cut : CoreArithmeticNs1418.PolynomialRingsNs2300 (B.X r) (artin_galois_exists_lem_240 D.θ ((𝒮.C B.D).θ M)) Set.univ R V) S Q => combinatorics_graph_prop_lem_174 (S := S) (Q := Q) (C := 𝔰.convex_measure_le_lem_54 (20 + 1))
    a x₀ poly_exists_lem_24 l1 h3 hg D M0 (mvpolyPolyDef_182 g M abs_exists_lem_148 r 𝔲 D h3 B _ _ _ hb).2 (fun p h =>
      (al g M abs_exists_lem_148 r 𝔲 D h3 B _ _ _ hb _ p ((L _ p).1 ((l1 g r B).1 𝔲 D.symm p h).1).1 le_sup_right).2) (core_arithmetic_eq_lem_23704 g M abs_exists_lem_148 r 𝔲 D h3 B _ _ _ hb).2.2
    (ju g M abs_exists_lem_148 r 𝔲 D h3 B _ _ _ hb) red hΓ (T := T) (fun δ d => let ⟨t, u, _, w⟩ := r2 δ (core_arithmetic_le_lem_6248 x₀.lv _ (one_dvd 3) d)
      ⟨t, (hT t).2 u, by simpa using mul_mem d (inv_mem (core_arithmetic_le_lem_6248 x₀.lv _ h3 w)), w⟩) nu (cut.submodule_mem_lem_6 subset_rfl)
    (mvpoly_poly_lt_lem_14 a x₀ poly_exists_lem_24 l1 h_step_hyp_5834 M0 h2 (a.b.val_fld_5832 g r M _ _ hg) D bs scheme_eq_lem_284.1.2.2.1 cut (absDef 𝔰 _ _) (absDef 𝔰 _ _))
  rw [← s1 20] at submoduleDef_184
  refine ⟨fun e V e0 coreArithmeticDef_1016 cut k N F n1 hF => ?_, fun e V e0 coreArithmeticDef_1016 cut s hs k N F n1 hF => ?_⟩
  · have hV : Closed2 (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 D.θ ((𝒮.C B.D).θ M))) V := cut.submodule_mem_lem_6 subset_rfl
    have core_arithmetic_le_lem_5186 := i coreArithmeticDef_1016
    refine submoduleDef_184 V cut _ _ (polynomial_rings_exists_lem_302 a l1 cn core_arithmetic_le_lem_4034 φ (submodule_le_lem_12 scheme_eq_lem_284 (up 20))) 0 e0 (absDef 𝔰 _ _) () k N N F (Nat.one_le_cast.2 n1) le_rfl
      fun p m => ⟨(hF p m).1, (hF p m).2.1, fun z u γ i δ d => ?_⟩
    obtain ⟨v, -, n, v1, l, x, v2, v3, matrix_linear_le_lem_1238⟩ := hF p m
    obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, -⟩ := core_arithmetic_prop_lem_1610 a l1 D.symm (artin_galois_subset_lem_16 hV v) u
    change coreArithmeticDef_62 M 𝔲 p = abelian_heights_le_lem_94 M (submoduleAbsDef (B := B) (r := r) l x) at matrix_linear_le_lem_1238
    rw [coreArithmeticDef_62, ← matrix_linear_ne_zero_lem_38] at matrix_linear_le_lem_1238
    obtain ⟨γ₀, g1, δ₀, g2, w, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := matrix_linear_le_lem_1238.le (artin_galois_mem_lem_1248 ((L _ z).2 ((L _ z).1 ((l1 g r B).1 𝔲 D.symm z matrix_linear_mem_lem_1776).1).1).1)
    obtain ⟨abelianHeightsDef_260, complexAnalyticDef_38, -⟩ := ((L _ _).2 ((L _ _).1 v2).1).2.2.1 w coreArithmeticDef_2204
    obtain ⟨⟨_, -, -, -, t⟩, _, -, -, -, t'⟩ := And.intro ((poly_exists_lem_24 g r B).1 γ₀ (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l g1) δ₀ (core_arithmetic_le_lem_6248 x₀.lv _ h3 g2)) ((poly_exists_lem_24 g r B).1 γ i δ d)
    obtain ⟨l', -, -, t1, t2⟩ := t l
    obtain ⟨l'', -, -, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := t' l'
    obtain ⟨matrix_linear_eq_lem_12402, matrix_linear_prop_lem_1706, matrix_linear_eq_lem_1684, -⟩ := t2 w abelianHeightsDef_260
    rw [← show z = matrix_linear_eq_lem_120 γ₀ δ₀ w from artin_galois_eq_lem_10278] at matrix_linear_eq_lem_12402 matrix_linear_prop_lem_1706 matrix_linear_eq_lem_1684
    obtain ⟨-, t8, t9, -⟩ := matrix_linear_lt_lem_352 z matrix_linear_eq_lem_12402
    refine ⟨l'', t8 (matrix_linear_prop_lem_1706 ((((L _ _).1 v2).2 w).1 coreArithmeticDef_2204)), combinatorics_graph_le_lem_2542 (matrix_linear_le_lem_2088 _ (t1 _ v3)) (by rw [pow_one]; omega), t9.ge.trans ((Set.image_mono
      (convex_measure_eq_lem_120 a x₀ poly_exists_lem_24 l1 h3 sqrtNormIntegralDef core_arithmetic_le_lem_1308 D.symm matrix_linear_eq_lem_12402 (matrix_linear_eq_lem_1684.ge.trans ?_))).trans (artin_galois_mem_lem_78 poly_exists_lem_24 l1 D.symm i d matrix_linear_mem_lem_1776).2.1.le)⟩
    rintro _ ⟨o, matrix_linear_le_lem_2040, rfl⟩
    exact matrix_linear_le_lem_1238.ge ⟨γ₀, g1, δ₀, g2, o, complexAnalyticDef_38.le matrix_linear_le_lem_2040, rfl⟩
  have hV : Closed2 (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 D.θ ((𝒮.C B.D).θ M))) V := cut.submodule_mem_lem_6 subset_rfl
  have core_arithmetic_le_lem_5186 := i coreArithmeticDef_1016
  obtain ⟨D₂, e₁, q, d₂⟩ := pd B.D B.D _ (matrix_linear_eq_lem_12628 polynomialRingsDef_692.1 (up 0)) (matrix_linear_eq_lem_12628 polynomialRingsDef_692.1 (up 0))
  obtain ⟨E₂, e₂, q₂, d₃⟩ := pd B.E B.E _ (matrix_linear_eq_lem_12628 polynomialRingsDef_692.2.2.1 (up 0)) (matrix_linear_eq_lem_12628 polynomialRingsDef_692.2.2.1 (up 0))
  rw [s1] at d₂ d₃
  obtain ⟨B₂, rfl, h_step_hyp_28846⟩ := polynomialRingsDef_452.matrix_linear_exists_of_lin_indep_matrix_lem (g + g) D₂ _ (absDef 𝔰 _ _) d₂
  have h_eq_hyp_7308 := artin_galois_mem_lem_1260 (polynomialRingsDef_452.red B.E _ (matrix_linear_eq_lem_12628 polynomialRingsDef_692.2.2.1 (up 0))).1 (polynomialRingsDef_452.red B.E _ (matrix_linear_eq_lem_12628 polynomialRingsDef_692.2.2.1 ((up _).trans (s1 0).ge))).2.1
  rw [s1] at h_step_hyp_28846 h_eq_hyp_7308
  rw [s1] at h_eq_hyp_7308
  obtain ⟨⟨a₁, mvpolyPolyDef_950, linear_recurrence_eq_lem_486⟩, a₂, core_arithmetic_eq_lem_9840, linear_recurrence_eq_lem_500⟩ := And.intro (MatrixLinearNs806.MatrixLinearNs1450.matrix_linear_eq_lem_5978 B.E _ (𝔰.abs_lt_lem_418 0) (matrix_linear_le_lem_684 (matrix_linear_eq_lem_12628 polynomialRingsDef_692.2.2.1 (up 0)))) (MatrixLinearNs806.MatrixLinearNs1450.matrix_linear_eq_lem_5978 E₂ _ d₃.1 (matrix_linear_le_lem_684 d₃))
  obtain ⟨c, prop_fld_68, linear_recurrence_eq_lem_320⟩ := matrix_linear_exists_lem_212 𝔰 q₂ x₀ h_eq_hyp_7308 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 ⟨𝔰.up⟩ ⟨(mvpolyPolyDef_950.trans (s2 _)).trans 𝔰.up⟩ ⟨(core_arithmetic_eq_lem_9840.trans (s2 _)).trans 𝔰.up⟩
  obtain ⟨n, prop_fld_1064, tac_step⟩ := matrix_linear_mem_lem_200 𝔰 a l1 D.symm x₀ poly_exists_lem_24 q linear_recurrence_eq_lem_320 (absDef_436 g r B B B₂ e₁ E₂ e₂ _ q q₂ (absDef 𝔰 _ _) (matrix_linear_le_lem_408 polynomialRingsDef_692 (up _)) (matrix_linear_le_lem_408 polynomialRingsDef_692 (up _)) h_step_hyp_28846
    (matrix_linear_eq_lem_12628 d₃ 𝔰.up)) scheme_eq_lem_284.1.2.2.2 prop_fld_68 ⟨(s1 _).le⟩ core_arithmetic_le_lem_4728
  obtain ⟨γ₁, i₁, δ₁, d₁, r₁⟩ := red s hs
  refine submoduleDef_184 V cut _ _ (polynomial_rings_eq_lem_4662 a l1 y₀ two core_arithmetic_dvd_of_card_lem core_arithmetic_le_lem_4034 φ (submodule_le_lem_12 scheme_eq_lem_284 (up 20)) q (matrix_linear_le_lem_408 h_step_hyp_28846 𝔰.up)) n e0 (absDef 𝔰 _ _) ⟨_, r₁⟩ k ⌊N⌋₊ N F n1
    (Nat.floor_le (by linarith)) fun p m => ⟨(hF p m).1, (hF p m).2.1, fun z u γ i δ d => ?_⟩
  obtain ⟨v, -, ⟨𝔮, n₁, v1, v2⟩, U, n₂, v3, matrix_linear_le_lem_1238, primeSpectrumIdealPrimeDef_4, v6, h_step_hyp_39770⟩ := hF p m
  exact (tac_step _ s hs p (artin_galois_subset_lem_16 hV v) ⟨𝔮, n₁, Nat.cast_le.2 (Nat.le_floor v1), v2⟩ ⟨U, n₂, v3, matrix_linear_le_lem_1238, primeSpectrumIdealPrimeDef_4, Nat.cast_le.2 (Nat.le_floor v6), h_step_hyp_39770⟩
    z u γ₁ γ i₁ i δ₁ d₁ δ d).imp fun _ w => ⟨w.1, combinatorics_graph_le_lem_2542 w.2.1 (Nat.pow_le_pow_right (by omega) n.le_succ), w.2.2⟩
end MixedShimura.J
