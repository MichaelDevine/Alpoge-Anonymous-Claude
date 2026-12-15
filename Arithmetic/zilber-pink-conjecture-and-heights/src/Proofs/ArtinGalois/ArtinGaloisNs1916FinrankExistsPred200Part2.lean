import Proofs.WittSubspace.MixedShimuraArtinGaloisDvd
import Proofs.ArtinGalois.ArtinGaloisNs1916FinrankExists6

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace MixedShimura.ArtinGaloisNs1916
open MvPolynomial PureShimura CoreArithmeticNs3622
open MatrixLinearNs2372 (ConvexMeasureNs1122 ArtinGaloisNs1088)
open MatrixLinearNs2372.F (ArtinGaloisNs4 IsMvpolyPolyCoeffExistsPred32)
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 IsMvpolyPolyCoeffNeZeroPred ht discrFinrankLogDef_6 IsAbelianHeightsExistsPred94 ArtinGaloisNs1728 PolynomialRingsNs1702 combinatorics_graph_mem_lem_360 artin_galois_eq_lem_1958 matrix_linear_eq_lem_8806)
open Module (finrank)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {κ κ' : Type}
def _root_.WittSubspaceNs918.IsFinrankExistsPred200 (inf_place_fld_8 : ℕ) : Prop := ∀ g, ArtinGaloisNs298.PolynomialRingsNs256 inf_place_fld_8 g fun M => ∀ r, ∃ c : ℕ, ∀ (T : ArtinGaloisNs1088 (g + r)) (k : AlgClosureLoc10) [NumberField k] y, PolynomialRingsNs1702 M T k y →
  ∃ (𝔥 : MatrixLinearNs2372.Lie (g + r)) (N : ℕ), OptimalSubvarieties.ConvexMeasureNs1540 𝔥 T ∧ 𝔥 ≤ combinatorics_graph_mem_lem_360 ⊥ T ∧ OptimalSubvarieties.MatrixLinearNs466 𝔥 N ∧ (N : ℝ) ≤ (finrank ℚ k + ht y + 2) ^ c
end MixedShimura.ArtinGaloisNs1916
end
noncomputable section
namespace MixedShimura.ArtinGaloisNs1916
open PureShimura CoreArithmeticNs3622
open MatrixLinearNs2372 (ConvexMeasureNs1122 ArtinGaloisNs1088)
open MatrixLinearNs2372.F (ArtinGaloisNs4 IsMvpolyPolyCoeffExistsPred32 polynomial_rings_iff_lem_218)
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 IsMvpolyPolyCoeffNeZeroPred ht discrFinrankLogDef_6 IsAbelianHeightsExistsPred94 ConvexMeasureNs1494 PolynomialRingsNs1702 IsCoreArithmeticExistsPred424 IsCoreArithmeticExistsPred482 WittSubspaceNs24 CoreArithmeticNs3204 hasDerivDef_8 artin_galois_eq_lem_1958 artin_galois_iff_lem_850 matrix_linear_eq_lem_8806 log_height_le_lem_88 finrank_lt_lem_86 artin_galois_le_lem_1782 artin_galois_prop_lem_2656)
open Module (finrank)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {𝔲 : OptimalSubvarieties.Sub r} {B : CoreArithmeticNs3622 g}
variable (𝒟 : OptimalSubvarieties.TensorLiouvilleNs16 g r M 𝔲) (C : B.D.LinearRecurrenceNs6) (C' : B.E.LinearRecurrenceNs6)
variable {𝒟 C C'} {K : AlgClosureLoc10} (a : CoreArithmeticStruct268) (F : ArtinGaloisNs220 𝒟 C C' K) {x x' : B.P r}
include F
include a
omit a
omit F
set_option maxHeartbeats 400000 in
theorem _root_.WittSubspaceNs918.artin_galois_prop_lem_322 {inf_place_fld_8 : ℕ} (lb : WittSubspaceNs918.MatrixLinearNs380 inf_place_fld_8) (a : CoreArithmeticStruct268) (b : CoreArithmeticStruct38) (sum_mem_of_ideal_lem_10 : WittSubspaceNs918.IsCoreArithmeticEqPred714 inf_place_fld_8) (lc : WittSubspaceNs918.IsFinrankExistsPred200 inf_place_fld_8) (hb : WittSubspaceNs918.IsMvpolyPolyWeightedHomogExistsPred42 inf_place_fld_8) (polynomial_rings_le_lem_124 : IsValExistsPred26) (mvpolyPolyDef_182 : WittSubspaceNs918.IsArtinGaloisIffPred40 inf_place_fld_8) (val_fld_6344 : WittSubspaceNs918.IsAbsMemPred60 inf_place_fld_8) (core_arithmetic_eq_lem_18220 : WittSubspaceNs918.IsCardExistsPred104 inf_place_fld_8) (S : WittSubspaceNs1120)
    (mk : WittSubspaceNs918.IsWittSubspaceExistsPred40 inf_place_fld_8 S) (polynomial_rings_eq_lem_4332 : WittSubspaceNs918.IsArtinGaloisExistsPred122 inf_place_fld_8 S) (coreArithmeticDef_1350 : IsArtinGaloisExistsPred198 S) (combinatorics_graph_eq_lem_5898 : IsFinrankExistsPred202 S) (artin_galois_eq_lem_2710 : IsFinrankExistsPred94 S) (artinGaloisDef_132 : IsArtinGaloisEqPred1432 S) : WittSubspaceNs918.IsArtinGaloisExistsPred366 inf_place_fld_8 S := by
  classical
  intro g
  refine ArtinGaloisNs298.PolynomialRingsNs256.mono (ArtinGaloisNs298.PolynomialRingsNs256.core_arithmetic_eq_lem_264 (lb.good g) (ArtinGaloisNs298.PolynomialRingsNs256.core_arithmetic_eq_lem_264 (mvpolyPolyDef_182 g) (ArtinGaloisNs298.PolynomialRingsNs256.core_arithmetic_eq_lem_264 (val_fld_6344 g) (ArtinGaloisNs298.PolynomialRingsNs256.core_arithmetic_eq_lem_264 (core_arithmetic_eq_lem_18220 g) (ArtinGaloisNs298.PolynomialRingsNs256.core_arithmetic_eq_lem_264 (hb g)
    (ArtinGaloisNs298.PolynomialRingsNs256.core_arithmetic_eq_lem_264 (sum_mem_of_ideal_lem_10 g) (ArtinGaloisNs298.PolynomialRingsNs256.core_arithmetic_eq_lem_264 (lc g) (ArtinGaloisNs298.PolynomialRingsNs256.core_arithmetic_eq_lem_264 (mk g) (polynomial_rings_eq_lem_4332 g))))))))) ?_
  rintro M M0 ⟨⟨c₀, 𝒯, hg⟩, mvpolyPolyDef_182, val_fld_6344, core_arithmetic_eq_lem_18220, hb, sum_mem_of_ideal_lem_10, lc, mk, polynomial_rings_eq_lem_4332⟩ r 𝔲 𝒟 LinearRecurrenceNs110 B E V artinGaloisDef_1418 hV
  have A := MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_eq_lem_3544 a.G.f.val_fld_3218
  have hu : OptimalSubvarieties.MatrixLinearNs1842.PolynomialRingsNs2078 𝔲 := 𝒟.symm
  have bs := ((S.C B.D).base M M0 LinearRecurrenceNs110).1
  have hV' := OptimalSubvarieties.polynomial_rings_prop_lem_1004 (Set.subset_univ _) hV
  obtain ⟨⟨_, finrankDef_12⟩, -⟩ := mvpolyPolyDef_182 r 𝔲 𝒟 LinearRecurrenceNs110 B _ _ _ bs
  obtain ⟨ζ, h_step_hyp_52278, polynomial_rings_eq_lem_4332⟩ := polynomial_rings_eq_lem_4332 r 𝔲 𝒟 LinearRecurrenceNs110 B
  obtain ⟨ζ', h_step_hyp_4614, mk⟩ := mk r 𝔲 𝒟 LinearRecurrenceNs110 B
  have MatrixLinearNs1854 := (a.G.f.val_fld_6206 _ _ _ _ _ _ _ _ _ finrankDef_12 polynomial_rings_eq_lem_4332).2.2
  replace val_fld_6344 := val_fld_6344 r 𝔲 𝒟 LinearRecurrenceNs110 B _ _ _ bs V hV'
  obtain ⟨K, _, matrix_eq_lem_1114, h_norm_le_hyp_170, F⟩ : ∃ (K : AlgClosureLoc10) (_ : NumberField K), (∀ ⦃t⦄, t ∈ E → t ∈ K) ∧ ζ ∈ K ∧ ArtinGaloisNs220 𝒟 (S.C B.D) (S.C B.E) K := by
    let E₀ : AlgClosureLoc10 := E.toIntermediateField fun q => SubfieldClass.ratCast_mem E q
    have coreArithmeticDef_1968 : NumberField E := ⟨⟩
    have : NumberField E₀ := coreArithmeticDef_1968
    have m := artin_galois_le_lem_1782 E₀ ![hasDerivDef_8 M, ζ, ζ', (S.C B.D).ζ 3, (S.C B.D).ζ M, (S.C B.E).ζ 3]
    exact ⟨_, artin_galois_prop_lem_2656 E₀ fun i => by
      fin_cases i
      exacts [OptimalSubvarieties.MatrixLinearNs1842.artin_galois_eq_lem_9144 M0, h_step_hyp_52278, h_step_hyp_4614, ((S.C B.D).base 3 three_pos dvd_rfl).2, ((S.C B.D).base M M0 LinearRecurrenceNs110).2,
        ((S.C B.E).base 3 three_pos dvd_rfl).2], le_sup_left (a := E₀), m 1, M0, LinearRecurrenceNs110, hg.galois_mem_lem_4, m 0, m 3, m 4, m 5,
      fun σ s x x' c => (mk σ (s _ (m 2)) x c.1).2 x' c⟩
  obtain ⟨n, hn⟩ := OptimalSubvarieties.MatrixLinearNs1842.artin_galois_exists_lem_154 a.G a.l a.b hg 𝒟
  obtain ⟨c1, sum_mem_of_ideal_lem_10⟩ := sum_mem_of_ideal_lem_10 r
  obtain ⟨c2, coreArithmeticDef_1350⟩ := coreArithmeticDef_1350 B.D
  obtain ⟨matrix_linear_eq_lem_12938, artin_galois_eq_lem_2710⟩ := artin_galois_eq_lem_2710 B.E
  obtain ⟨c, l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308⟩ : ∃ c, c1 ≤ c ∧ c2 ≤ c ∧ matrix_linear_eq_lem_12938 ≤ c := ⟨c1 + c2 + matrix_linear_eq_lem_12938, by omega⟩
  obtain ⟨mvpoly_poly_coeff_le_lem_92, lc⟩ := lc r
  obtain ⟨matrixLinearDef_836, combinatorics_graph_eq_lem_5898⟩ := combinatorics_graph_eq_lem_5898 B.D
  obtain ⟨artinGaloisDef_1328, val_fld_682, h_eq_hyp_7516, polynomial_rings_le_lem_124⟩ := polynomial_rings_le_lem_124 _ (S.C B.D) M M0 LinearRecurrenceNs110
  obtain ⟨C, core_arithmetic_eq_lem_18220⟩ := core_arithmetic_eq_lem_18220 r 𝔲 𝒟 LinearRecurrenceNs110 B _ _ _ bs V ((2 * (c + 1) : ℕ) : ℝ)⁻¹ hV' (by positivity)
  obtain ⟨μ, _, α, 𝒢, g1, g2⟩ := convex_measure_eq_lem_120 (K := K) (OptimalSubvarieties.polynomial_rings_prop_lem_1004 matrix_eq_lem_1114 hV)
  obtain ⟨PolynomialRingsMapsNs, hb⟩ := hb r 𝔲 𝒟 _ 𝒢 g1
  obtain ⟨cont_deriv_norm_eq_lem_4, artin_galois_exists_lem_598⟩ := OptimalSubvarieties.MatrixLinearNs1842.ArtinGaloisNs88.matrix_linear_eq_lem_10600 a.G.f.val_fld_3218 K
  obtain ⟨N, MatrixLinearNs996, polynomial_rings_eventually_lem_36⟩ := OptimalSubvarieties.MatrixLinearNs1842.ArtinGaloisNs88.polynomial_rings_eventually_lem_36 K
  obtain ⟨mvpoly_poly_coeff_le_lem_128, zmodDef_180, artinGaloisDef_132⟩ := finrank_le_lem_204 (B := B) (M := M) a b artinGaloisDef_132 hu
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 1 + |PolynomialRingsMapsNs| + |matrixLinearDef_836| + |artinGaloisDef_1328| + n ^ 3 * (1 + 4 * |C|) + n := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 14 * P ^ 4 := ⟨_, rfl⟩
  have SchemesCurvesNs650 : 2 ≤ β := by
    linarith [one_le_pow₀ (show 1 ≤ P by rw [hP]; simp only [add_assoc]; exact le_add_of_nonneg_right (by positivity)) (n := 4)]
  have PolynomialRingsNs498 : 2 ≤ (β * 2 ^ 0) ^ 2 := by nlinarith
  obtain ⟨CoreArithmeticNs3880, h_eq_hyp_5966⟩ := sum_mem_of_ideal_lem_10 _ PolynomialRingsNs498
  have idealNormIdealDiscrDef_2 := Real.log_natCast_nonneg N
  have lL := Real.log_natCast_nonneg val_fld_682
  have α0 := log_height_le_lem_88 α
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (4 * β ^ 2 + 1) ^ c := ⟨_, rfl⟩
  have CoreArithmeticNs2152 : 0 ≤ W := by rw [hW]; positivity
  refine ⟨⌈((n + 14 * P ^ 4 * (|cont_deriv_norm_eq_lem_4| + Real.log N + n ^ 3 * (Real.log val_fld_682 + W) + (n + 1) * W + 1 + ht α + |artinGaloisDef_1328|) + 2) *
    finrank ℚ K ^ (2 * c + 2)) ^ mvpoly_poly_coeff_le_lem_92⌉₊ + mvpoly_poly_coeff_le_lem_128 * finrank ℚ K ^ zmodDef_180 + (CoreArithmeticNs3880 + ⌈((β * 2 ^ 0) ^ 2) ^ c2⌉₊), (2 * c + 2) * mvpoly_poly_coeff_le_lem_92 + zmodDef_180,
    fun d p hp dl IsAbsExistsPred342 => or_iff_not_imp_right.2 fun h_step_hyp_16910 => ?_⟩
  have pm : p ∈ B.X r := by obtain ⟨_, -, rfl⟩ := hV; exact hp.1
  obtain ⟨T, CombinatoricsGraphNs618, nm, hn⟩ := hn p.1 pm.1
  obtain ⟨x, rfl, ex⟩ : ∃ x : B.P r, x.1 = T ∧ x.2 = p.2 := ⟨(T, p.2), rfl, rfl⟩
  have wittSubspaceDef_836 : x ∈ B.X r := ⟨CombinatoricsGraphNs618.1, ex ▸ pm.2⟩
  have norm_le_lem_972 : ∀ {κ : Type} (v : κ → ℂ), ConvexMeasureNs1122 v v := fun v => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  have mvpolyPolyIdealDef_116 : ConvexMeasureNs1122 (artin_galois_exists_lem_240 𝒟.θ ((S.C B.D).θ M) p) (artin_galois_exists_lem_240 𝒟.θ ((S.C B.D).θ M) x) :=
    artin_galois_prop_lem_1230 ((𝒟.sep _ pm.1 _ CombinatoricsGraphNs618.1).2 (OptimalSubvarieties.artin_galois_mem_lem_1248 _ CombinatoricsGraphNs618)) (ex ▸ norm_le_lem_972 _)
  obtain ⟨IsPolynomialRingsEqPred1002, artinGaloisDef_534⟩ := (((MatrixLinearNs1854 (RingEquiv.refl ℂ) rfl).2 p x ⟨pm, wittSubspaceDef_836, mvpolyPolyIdealDef_116⟩).2 E fun _ _ => rfl).2 V hV
  obtain ⟨d1, k, _, hk, IsHasSumEqPred⟩ := OptimalSubvarieties.MatrixLinearNs1842.convex_measure_le_lem_1108 A E K matrix_eq_lem_1114 dl (artin_galois_eq_lem_1958 mvpolyPolyIdealDef_116)
  have absSumDef_12 : K ≤ k := hk ▸ le_sup_left
  obtain ⟨m1, log_sum_prod_exists_lem⟩ := F.convex_measure_mem_lem_12 a wittSubspaceDef_836 absSumDef_12 fun i => hk ▸ artin_galois_le_lem_1782 K _ i
  obtain ⟨h_eq_hyp_9032, core_arithmetic_eq_lem_13336⟩ := hn k (absSumDef_12 F.z) m1
  have h_step_hyp_16592 : ∀ (σ : ℂ ≃+* ℂ) x', (∀ t ∈ K, σ t = t) → ArtinGaloisNs4 (B.X r) (artin_galois_exists_lem_240 𝒟.θ ((S.C B.D).θ M)) σ x x' →
      ¬ IsCoreArithmeticExistsPred482 𝔲 CoreArithmeticNs3880 x'.1 ∧ ¬ H.ConvexMeasurePermNs B.D x'.2 (((β * 2 ^ 0) ^ 2) ^ c2) := fun σ x' s val_lt_lem_128 => not_or.1 fun u => by
    refine h_step_hyp_16910 ⟨σ, x', fun t m => s t (matrix_eq_lem_1114 m), ⟨pm, val_lt_lem_128.2.1, artin_galois_iff_lem_850 (fun z => finrankDef_12.ne p pm (funext fun i => by
      simpa using congrFun z i)) (by rw [matrix_linear_eq_lem_8806 val_lt_lem_128, artin_galois_eq_lem_1958 mvpolyPolyIdealDef_116]; ext i; simp [IsMvpolyPolyCoeffNeZeroPred])⟩, u.imp
      (fun ⟨𝔫, n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608⟩ => ⟨𝔫, n1, polynomial_rings_not_lem_24, convexMeasureDef_106, OptimalSubvarieties.convex_measure_eventually_lem_94 polynomial_rings_le_lem_1608 (le_add_left le_self_add)⟩) fun ⟨U, Y, n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608, polynomial_rings_le_lem_1756⟩ =>
        ⟨U, Y, n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608, polynomial_rings_le_lem_1756.trans ((Nat.le_ceil _).trans (Nat.cast_le.2 (le_add_left le_add_self)))⟩⟩
  obtain ⟨core_arithmetic_eq_lem_18448, deriv_norm_integral_le_lem⟩ := h_step_hyp_16592 (RingEquiv.refl ℂ) x (fun _ _ => rfl) ⟨wittSubspaceDef_836, wittSubspaceDef_836, norm_le_lem_972 _⟩
  clear h_step_hyp_16910
  replace h_eq_hyp_9032 : ∀ i, IsAlgebraic ℚ (measurableDef_2 𝒟 (S.C B.D) (S.C B.E) x i) := Sum.rec h_eq_hyp_9032 fun i =>
    IntermediateField.isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨_, log_sum_prod_exists_lem i⟩ : k))
  obtain ⟨k₁, _, h_step_hyp_62300, h_mem_hyp_1502, core_arithmetic_eq_lem_13336, h_step_hyp_6176⟩ : ∃ (k₁ : AlgClosureLoc10) (_ : NumberField k₁), k ≤ k₁ ∧ (∀ i, measurableDef_2 𝒟 (S.C B.D) (S.C B.E) x i ∈ k₁) ∧
      (CoreArithmeticNs3204 k (measurableDef_2 𝒟 (S.C B.D) (S.C B.E) x)).ncard ≤ n ∧ finrank ℚ k₁ ≤ n * finrank ℚ k := by
    have := artin_galois_prop_lem_2656 k h_eq_hyp_9032
    have u : (CoreArithmeticNs3204 k (measurableDef_2 𝒟 (S.C B.D) (S.C B.E) x)).ncard ≤ n := (Set.ncard_le_ncard_of_injOn (· ∘ Sum.inl)
      (by rintro _ ⟨σ, s, rfl⟩; exact ⟨σ, s, rfl⟩) (by
        rintro _ ⟨σ, s, rfl⟩ _ ⟨σ', s', rfl⟩ e
        exact funext (Sum.rec (congrFun e) fun i => (s _ (log_sum_prod_exists_lem i)).trans (s' _ (log_sum_prod_exists_lem i)).symm))
      (OptimalSubvarieties.MatrixLinearNs1842.finrank_ncard_le_lem k _ fun i => artin_galois_le_lem_1782 k (measurableDef_2 𝒟 (S.C B.D) (S.C B.E) x) (Sum.inl i)).1).trans core_arithmetic_eq_lem_13336
    exact ⟨_, this, le_sup_left, artin_galois_le_lem_1782 k _, u, OptimalSubvarieties.MatrixLinearNs1842.mvpoly_poly_tot_deg_iff_lem_8 A k h_eq_hyp_9032 u⟩
  obtain ⟨y, matrix_linear_nonempty_lem_12⟩ : ∃ y, PolynomialRingsNs1702 M x.1 k₁ y := ⟨_, (F.matrix_linear_nonempty_lem_12 wittSubspaceDef_836 (absSumDef_12.trans h_step_hyp_62300) h_mem_hyp_1502).1⟩
  obtain ⟨ω, hω⟩ : ∃ ω : _ → k, ∀ i, (ω i : ℂ) = IsMvpolyPolyCoeffNeZeroPred ((S.C B.D).θ M x.2) i := ⟨fun i => ⟨_, log_sum_prod_exists_lem (.inr (.inl i))⟩, fun _ => rfl⟩
  obtain ⟨⟨z, core_arithmetic_eq_zero_lem_70, matrix_linear_eq_lem_662⟩, lv⟩ := polynomial_rings_le_lem_124 _ wittSubspaceDef_836.2 k ω (absSumDef_12 F.matrix_linear_mem_lem_616) (absSumDef_12 F.IsMatrixLinearExistsPred624) hω
  obtain ⟨h_step_hyp_54740, h_step_hyp_27442⟩ := OptimalSubvarieties.MatrixLinearNs1842.finrank_ncard_le_lem K k fun i => log_sum_prod_exists_lem (.inl i)
  obtain ⟨𝒮, h_mem_hyp_212, cS⟩ : ∃ 𝒮 : Finset _, ↑𝒮 = CoreArithmeticNs3204 K (IsMvpolyPolyCoeffNeZeroPred (artin_galois_exists_lem_240 𝒟.θ ((S.C B.D).θ M) x)) \ {IsMvpolyPolyCoeffNeZeroPred (artin_galois_exists_lem_240 𝒟.θ ((S.C B.D).θ M) x)} ∧
      𝒮.card ≤ finrank ℚ k := ⟨h_step_hyp_54740.diff.toFinset, Set.Finite.coe_toFinset _, by
    rw [← Set.ncard_eq_toFinset_card _ h_step_hyp_54740.diff]; exact (Set.ncard_le_ncard Set.diff_subset h_step_hyp_54740).trans h_step_hyp_27442⟩
  have h_step_hyp_59176 : 1 ≤ finrank ℚ k := Module.finrank_pos
  obtain ⟨I, IsCoreArithmeticLePred400, polynomialRingsDef_1182⟩ : ∃ I : ℕ, (finrank ℚ k : ℝ) ≤ 2 ^ I ∧ (2 : ℝ) ^ I ≤ 2 * finrank ℚ k := ⟨Nat.log 2 (finrank ℚ k) + 1,
    by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two _).le,
    by rw [pow_succ']; exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))⟩
  obtain ⟨j, hj, sj⟩ := OptimalSubvarieties.MatrixLinearNs1842.core_arithmetic_eventually_lem_84 𝒮 (fun i val_fld_48 => ∃ x', (∃ σ : ℂ ≃+* ℂ, (∀ t ∈ K, σ t = t) ∧
      ArtinGaloisNs4 (B.X r) (artin_galois_exists_lem_240 𝒟.θ ((S.C B.D).θ M)) σ x x') ∧ IsMvpolyPolyCoeffNeZeroPred (artin_galois_exists_lem_240 𝒟.θ ((S.C B.D).θ M) x') = val_fld_48 ∧
      IsCoreArithmeticExistsPred424 𝔲 (((β * 2 ^ i) ^ 2) ^ c) x.1 x'.1 ∧ CoreArithmeticNs1070 B.E (((β * 2 ^ i) ^ 2) ^ c) (B.IsMatrixLinearLePred x') (B.IsMatrixLinearLePred x)) |C| β I (by linarith)
    (abs_nonneg C) (fun i s _ hS => by
      have PolynomialRingsNs1210 : 2 ≤ β * 2 ^ i := SchemesCurvesNs650.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ one_le_two))
      refine abs_sum_le_of_matrix_det_lem PolynomialRingsNs1210 (fun f => core_arithmetic_eq_lem_18220 x wittSubspaceDef_836 (MatrixLinearNs2372.F.dim (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 𝒟.θ ((S.C B.D).θ M))) (coreArithmeticDef_62 M 𝔲 x)) _ f
        (one_le_pow₀ (one_le_pow₀ (one_le_two.trans PolynomialRingsNs1210)))) s fun t ht => ?_
      obtain ⟨x', ⟨σ, hσ, val_lt_lem_128⟩, e, nb⟩ := hS t ht
      obtain ⟨e', convexMeasureDef_830⟩ := (MatrixLinearNs1854 σ (hσ _ h_norm_le_hyp_170)).2 x _ val_lt_lem_128
      obtain ⟨v, j⟩ := (convexMeasureDef_830 E fun t m => hσ t (matrix_eq_lem_1114 m)).2 V hV
      exact ⟨x', ⟨v.1 (IsPolynomialRingsEqPred1002.1 hp), e', nb⟩, fun u => IsAbsExistsPred342 (artinGaloisDef_534 (j u)), e⟩)
    ((Nat.cast_le.2 cS).trans (IsCoreArithmeticLePred400.trans (pow_le_pow_left₀ zero_le_two (by norm_num) I)))
  have sumDef_200 := log_height_le_lem_88 y
  have z0 := log_height_le_lem_88 z
  have primeDef_224 : 0 ≤ discrFinrankLogDef_6 k := div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero k))) (Nat.cast_nonneg _)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = W * (finrank ℚ k : ℝ) ^ (2 * c) := ⟨_, rfl⟩
  have IsPolynomialRingsExistsPred146 : 0 ≤ Y := by rw [hY]; positivity
  have le : ∀ i ≤ I, ∀ c' ≤ c, ∀ u s : ℝ, u ≤ ht y + ht z + discrFinrankLogDef_6 k → 0 ≤ s → s ≤ finrank ℚ k ^ 2 → u / (β * 2 ^ i) ^ 2 +
      ((β * 2 ^ i) ^ 2 + s) ^ c' ≤ (ht y + ht z + discrFinrankLogDef_6 k) * (1 / (β * 2 ^ i) ^ 2) + Y := fun i u c' v w s abelianHeightsDef_260 complexAnalyticDef_38 complexAnalyticDef_128 => by
    rw [mul_one_div, hY, hW]
    exact add_le_add (div_le_div_of_nonneg_right abelianHeightsDef_260 (sq_nonneg _)) ((matrix_linear_eq_of_mvpoly_poly_lem_4 SchemesCurvesNs650 polynomialRingsDef_1182 u v).2.2.2 s complexAnalyticDef_38 complexAnalyticDef_128)
  have matrix_linear_mem_lem_1976 := fun i u c' v w abelianHeightsDef_260 => le i u c' v w 0 abelianHeightsDef_260 le_rfl (sq_nonneg _)
  simp only [add_zero] at matrix_linear_mem_lem_1976
  have e1 := artin_galois_exists_lem_598 _ _ k 𝒮 (fun t => Real.log N + n ^ 3 * ((ht y + ht z + discrFinrankLogDef_6 k) * (1 / (β * 2 ^ j t) ^ 2) + (Real.log val_fld_682 + Y)))
    hk h_mem_hyp_212 fun val_fld_48 h' k' _ IsCoreArithmeticLePred110 h_lt_hyp_1590 => by
      obtain ⟨⟨σ₀, s0, rfl⟩, ne⟩ := h_mem_hyp_212.le h'
      obtain ⟨mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := hj fun i => σ₀ (IsMvpolyPolyCoeffNeZeroPred (artin_galois_exists_lem_240 𝒟.θ ((S.C B.D).θ M) x) i)
      refine OptimalSubvarieties.MatrixLinearNs1842.artin_galois_prop_of_ncard_val_lem A a.wt K k k' hk MatrixLinearNs996 polynomial_rings_eventually_lem_36 h_eq_hyp_9032 core_arithmetic_eq_lem_13336 s0 IsCoreArithmeticLePred110 h_lt_hyp_1590 (by positivity) fun σ s1 s2 k₃ _ h_step_hyp_9928 abelian_heights_eq_lem_2914 val_fld_1812 => ?_
      generalize j _ = i at mvpolyPolyDef_950 core_arithmetic_eq_lem_9840 ⊢
      obtain ⟨x', val_lt_lem_128, e⟩ := F.val_lt_lem_128 a s1 wittSubspaceDef_836
      have e' := (matrix_linear_eq_lem_8806 val_lt_lem_128).trans (funext s2)
      obtain ⟨p1, witt_subspace_eq_lem_336⟩ := F.matrix_linear_nonempty_lem_12 wittSubspaceDef_836 (absSumDef_12.trans h_step_hyp_9928) abelian_heights_eq_lem_2914
      obtain ⟨p2, core_arithmetic_exists_lem_182⟩ := F.matrix_linear_nonempty_lem_12 val_lt_lem_128.2.1 (absSumDef_12.trans h_step_hyp_9928) (e ▸ val_fld_1812)
      have hy := (finrank_lt_lem_86 a.h0 fun i => (p1.2.2 i).trans (matrix_linear_nonempty_lem_12.2.2 i).symm).trans_le (show ht y ≤ ht y + ht z + discrFinrankLogDef_6 k by linarith)
      have hz := (finrank_lt_lem_86 a.h0 fun i => (witt_subspace_eq_lem_336.2 i).trans (core_arithmetic_eq_zero_lem_70.2 i).symm).trans_le (show ht z ≤ ht y + ht z + discrFinrankLogDef_6 k by linarith)
      have A2 := (matrix_linear_eq_of_mvpoly_poly_lem_4 SchemesCurvesNs650 polynomialRingsDef_1182 mvpolyPolyDef_950 l1).2.1.trans' SchemesCurvesNs650
      rw [← e]
      rcases core_arithmetic_eq_lem_9840 with rfl | euclid_norm_eq_lem_8
      · by_cases o : x'.1 ∈ MatrixLinearNs2372.abelian_heights_le_lem_94 (OptimalSubvarieties.artin_galois_eq_lem_4852 g r M) (OptimalSubvarieties.submoduleAbsDef (OptimalSubvarieties.subsetEqualIndicator g 𝔲) x.1)
        · refine OptimalSubvarieties.MatrixLinearNs1842.ConvexMeasureNs1494.mono (log_prop_of_val_lem a.wt h_eq_hyp_7516 ((coreArithmeticDef_1350 _ PolynomialRingsNs498 _ _ k₃ _ witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182.1).resolve_left deriv_norm_integral_le_lem) ?_) (fun _ u => u) ?_
          · exact fun O v m => or_iff_not_imp_left.2 fun nb => ⟨artin_galois_eq_lem_5246 m (.inr ∘ .inr ∘ .inr ∘ .inl), fun u =>
              F.log_eventually_lem_8 wittSubspaceDef_836 val_lt_lem_128.2.1 (e'.trans_ne ne) o ((lv _ val_lt_lem_128.2.1.2 O v (artin_galois_eq_lem_5246 m (.inr ∘ .inr ∘ .inl))).2 nb u)⟩
          linarith [matrix_linear_mem_lem_1976 0 mvpolyPolyDef_950 _ sqrtNormIntegralDef _ hz]
        · exact ((h_eq_hyp_5966 𝔲 _ _ k₃ _ _ hu p1 p2).2.resolve_right (h_step_hyp_16592 _ _ s1 val_lt_lem_128).1).mono (fun O m => ⟨artin_galois_eq_lem_5246 m .inl, trivial, .inl o⟩)
            (by linarith [matrix_linear_mem_lem_1976 0 mvpolyPolyDef_950 _ l1 _ hy])
      obtain ⟨_, sum_le_lem_556⟩ := sum_mem_of_ideal_lem_10 _ A2
      rcases (sum_le_lem_556 𝔲 _ _ k₃ _ _ hu p1 p2).1 with w | ⟨𝔮, N₁, abelianHeightsDef_260, w⟩
      · exact w.mono (fun O m => ⟨artin_galois_eq_lem_5246 m .inl, trivial⟩) (by linarith [matrix_linear_mem_lem_1976 i mvpolyPolyDef_950 _ l1 _ hy])
      obtain ⟨k₀, _, _, f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836⟩ := finrank_exists_lem_28 σ hk (k₃ := k₃) (fun t u => (s1 t u).symm ▸ h_step_hyp_9928 (absSumDef_12 u)) fun i => val_fld_1812 (.inr (.inl i))
      rcases artin_galois_eq_lem_2710 _ A2 _ _ k₀ (k ⊔ k₀) ⟨finrank_exists_lem_6 val_lt_lem_128.2.1, inferInstance, s1 _ F.prop_fld_264 ▸ linear_recurrence_eq_lem_228 _ (absSumDef_12 F.prop_fld_264), fun s t => Set.mem_of_eq_of_mem
        (congrFun (F.IsSumEqPred54 s1 val_lt_lem_128) (s, t)) (linear_recurrence_eq_lem_228 _ (log_sum_prod_exists_lem (.inr (.inr (.inr (s, t))))))⟩ le_sup_right ⟨finrank_exists_lem_6 wittSubspaceDef_836, inferInstance,
          le_sup_left (a := k) (absSumDef_12 F.prop_fld_264), fun s t => le_sup_left (a := k) (log_sum_prod_exists_lem (.inr (.inr (.inr (s, t)))))⟩ with ⟨U, N₂, v⟩ | v
      · exact (euclid_norm_eq_lem_8 ⟨x', ⟨σ, s1, val_lt_lem_128⟩, e', ⟨𝔮, N₁, abelianHeightsDef_260.trans (matrix_linear_eq_of_mvpoly_poly_lem_4 SchemesCurvesNs650 polynomialRingsDef_1182 mvpolyPolyDef_950 l1).2.2.1, w⟩, U, N₂, v.1, v.2.1, v.2.2.1,
          v.2.2.2.1.trans (matrix_linear_eq_of_mvpoly_poly_lem_4 SchemesCurvesNs650 polynomialRingsDef_1182 mvpolyPolyDef_950 core_arithmetic_le_lem_1308).2.2.1, v.2.2.2.2⟩).elim
      · exact (((a.wt _).2.2.2 k₃ _ _ 1 (sup_le h_step_hyp_9928 linear_recurrence_eq_lem_836)).1 v).mono (fun O m => artin_galois_eq_lem_468 (artin_galois_eq_lem_5246 m (.inr ∘ .inr ∘ .inr ∘ .inr)))
          (by linarith [le i mvpolyPolyDef_950 _ core_arithmetic_le_lem_1308 (discrFinrankLogDef_6 k₀) _ (by linarith) (Nat.cast_nonneg _) f2])
  have witt_subspace_le_of_fin_place_ideal_lem_2 : ∀ c' ≤ c, ∀ u ≤ ht y + ht z + discrFinrankLogDef_6 k, u / (β * 2 ^ 0) ^ 2 + ((β * 2 ^ 0) ^ 2) ^ c' ≤ (ht y + ht z + discrFinrankLogDef_6 k) / β + Y :=
    fun c' v u w => (matrix_linear_mem_lem_1976 0 (Nat.zero_le _) c' v u w).trans (add_le_add (by
      rw [mul_one_div]; exact div_le_div_of_nonneg_left (by linarith) (by linarith) (matrix_linear_eq_of_mvpoly_poly_lem_4 SchemesCurvesNs650 polynomialRingsDef_1182 (Nat.zero_le _) v).2.1) le_rfl)
  have e2 := combinatorics_graph_eq_lem_5898 _ k z _ core_arithmetic_eq_zero_lem_70 (((coreArithmeticDef_1350 _ PolynomialRingsNs498 _ _ k z core_arithmetic_eq_zero_lem_70 core_arithmetic_eq_zero_lem_70.1).resolve_left deriv_norm_integral_le_lem).mono (fun _ => .inl) (witt_subspace_le_of_fin_place_ideal_lem_2 _ sqrtNormIntegralDef _ (by linarith)))
  have matrix_linear_eq_lem_9940 := hb k k₁ (Sum.elim (fun i => ⟨_, absSumDef_12 (α i).2⟩) ω) {T | (T, x.2) ∈ V} ((g2 _ wittSubspaceDef_836.2 (bs.model.ne _ wittSubspaceDef_836.2)).trans (by
      rw [show Sum.elim (fun i => (α i : ℂ)) (IsMvpolyPolyCoeffNeZeroPred ((S.C B.D).θ M x.2)) = fun i => ((Sum.elim (fun i => ⟨_, absSumDef_12 (α i).2⟩) ω : _ → k) i : ℂ)
        from funext (Sum.rec (fun _ => rfl) fun i => (hω i).symm)])) x.1 (IsPolynomialRingsEqPred1002.1 hp) y _ (absSumDef_12 F.z) m1 matrix_linear_nonempty_lem_12 nm
    (val_fld_6344 x (IsPolynomialRingsEqPred1002.1 hp) fun u => IsAbsExistsPred342 (artinGaloisDef_534 u)) (((a.wt k).2.2.2 k₁ _ _ n h_step_hyp_62300).2 h_step_hyp_6176 (((h_eq_hyp_5966 𝔲 _ _ k₁ y y hu matrix_linear_nonempty_lem_12 matrix_linear_nonempty_lem_12).2.resolve_right core_arithmetic_eq_lem_18448).mono
      (fun O u => ⟨⟨RingEquiv.refl ℂ, fun t _ _ => by simp, rfl⟩, trivial, .inr u⟩) (witt_subspace_le_of_fin_place_ideal_lem_2 _ l1 _ (by linarith))))
  rw [show ht (Sum.elim (fun i => ⟨_, absSumDef_12 (α i).2⟩) ω : _ → k) = ht α + ht ω by
    rw [← finrank_lt_lem_86 a.h0 (y := α) (y' := fun i => (⟨_, absSumDef_12 (α i).2⟩ : k)) fun _ => rfl]
    simp only [ht, Fintype.sum_sum_type, add_div, Sum.elim_inl, Sum.elim_inr]] at matrix_linear_eq_lem_9940
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← mul_add (𝒮.card : ℝ)] at e1
  have abelianHeightsDef_210 : (1 : ℝ) ≤ finrank ℚ k := Nat.one_le_cast.2 h_step_hyp_59176
  have matrix_linear_eq_lem_8308 := abelian_heights_le_lem_14 (Z := (finrank ℚ k : ℝ) ^ (2 * c + 2)) (W := W) sumDef_200 z0 (log_height_le_lem_88 ω) primeDef_224 (Nat.cast_nonneg n) abelianHeightsDef_210 idealNormIdealDiscrDef_2 lL α0 IsPolynomialRingsExistsPred146
    (Nat.cast_le.2 cS) (pow_le_pow_right₀ abelianHeightsDef_210 le_add_self) (by
      rw [hY, mul_left_comm, ← pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ abelianHeightsDef_210 (by omega)) CoreArithmeticNs2152) hP (sj.trans_eq (by rw [hβ])) e1 (hβ ▸ e2) matrix_linear_eq_lem_662 (hβ ▸ matrix_linear_eq_lem_9940)
  obtain ⟨𝔥, N', s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ := lc _ k₁ y matrix_linear_nonempty_lem_12
  refine artinGaloisDef_132 p x.1 𝔥 N' k pm CombinatoricsGraphNs618 s1 s2 witt_subspace_eq_lem_2272 (fun i => ex ▸ log_sum_prod_exists_lem (.inr (.inr (.inr i)))) _ (witt_subspace_le_of_fin_place_lem_126 d1 (by positivity) IsHasSumEqPred (witt_subspace_eq_lem_3180.trans
    (pow_le_pow_left₀ (by positivity) (le_trans ?_ matrix_linear_eq_lem_8308) _)))
  have : (finrank ℚ k₁ : ℝ) ≤ n * finrank ℚ k := by exact_mod_cast h_step_hyp_6176
  linarith
end MixedShimura.ArtinGaloisNs1916
end
