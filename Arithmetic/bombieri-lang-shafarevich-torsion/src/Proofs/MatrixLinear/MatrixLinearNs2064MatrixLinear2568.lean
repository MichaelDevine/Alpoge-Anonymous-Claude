import Proofs.ArtinGalois.UniformBoundsArtinGaloisEq
import Proofs.MatrixLinear.MatrixLinearNs2064MatrixDetEq
import Proofs.CoreArithmetic.MatrixLinearNs702ArtinGaloisExists

set_option autoImplicit false
noncomputable section
namespace UniformBounds.MatrixLinearNs2064
open Submodule Set Filter
open MatrixLinearNs2160.MatrixLinearNs718 (MatrixLinearNs718 MatrixLinearNs240 CombinatoricsGraphNs812 PolynomialRingsNs1156 matrixLinearDef_666 ArtinGaloisNs2824 IsPolynomialRingsExistsPred102 MatrixLinearNs540 matrix_linear_eq_lem_536)
open MatrixLinearNs2160.MatrixLinearNs2412 (PolynomialRingsNs1660 CoreArithmeticNs2910 PolynomialRingsNs6 matrix_linear_eq_lem_7804 matrix_linear_eq_lem_8648)
open MatrixLinearNs2160.MatrixLinearNs2412.MatrixLinearNs2844 (abs_iff_lem_128 abs_prod_exists_lem)
open MatrixLinearNs2160.MatrixLinearNs2412.MatrixLinearNs996 (submodule_prod_eventually_lem val_iff_lem_400 prod_eventually_of_submodule_lem prime_eventually_lem_2 submodule_val_prod_le_lem matrix_linear_mem_lem_1402)
open DynamicalSetting (ArtinGaloisStruct462)
section
variable {Ω R L τ κ I : Type} [Field Ω] [Field R] [Field L] [Algebra ArtinGaloisStruct462 Ω] [Algebra Ω R] [Algebra ArtinGaloisStruct462 R] [Algebra Ω L] [Algebra ArtinGaloisStruct462 L] [Fintype τ] [Fintype κ] [Fintype I]
  [DecidableEq τ] [DecidableEq κ] [DecidableEq I] {W : CoreArithmeticNs2910 ArtinGaloisStruct462} {ι : I → R →ₐ[Ω] L} [IsScalarTower ArtinGaloisStruct462 Ω R] [IsScalarTower ArtinGaloisStruct462 Ω L] [PolynomialRingsNs1660 ArtinGaloisStruct462 Ω] [PolynomialRingsNs1660 ArtinGaloisStruct462 R] [PolynomialRingsNs1660 ArtinGaloisStruct462 L]
theorem _root_.UniformBounds.MatrixLinearNs702.matrix_linear_prop_lem_2568 {μ : PolynomialRingsNs654 Ω R} (matrix_linear_eq_lem_10280 : IsSubmoduleCardProdMemPred) (lim : CombinatoricsGraphNs804) (hW : PolynomialRingsNs6 W) {t : τ → Ω} {y : κ → R} {D₀ D₁ D₂} (f₀ : ArtinGaloisNs1316 (k := ArtinGaloisStruct462) t D₀) (f₁ : ArtinGaloisNs1316 (k := ArtinGaloisStruct462) (Sum.elim (algebraMap Ω R ∘ t) y) D₁)
    (f₂ : ArtinGaloisNs1316 (k := ArtinGaloisStruct462) (Z t y ι) D₂) (un : ∀ D, ArtinGaloisNs1316 (k := ArtinGaloisStruct462) (Z t y ι) D → D = D₂) {V K : Submodule Ω R} {M 𝒦 : Submodule ArtinGaloisStruct462 L} (polynomial_rings_eq_lem_1896 : V.FG) (artinGaloisDef_710 : K.FG) (combinatoricsGraphDef_404 : M.FG)
    (h_step_hyp_8558 : 𝒦.FG) {m N i c c' l : ℕ} {b : Fin l → Ω} (hb : range t ⊆ range b)
    (tac_step_34 : PolynomialRingsNs1928 W t y (m + 2) N fun p _ C J => ∀ g ∈ IsPolynomialRingsExistsPred102 (W Ω p) (W R p) V ^ (J - i) * IsPolynomialRingsExistsPred102 _ _ K, C g ∈ IsPolynomialRingsExistsPred102 (W Ω p) (W R p) V) (h_step_hyp_51388 : span Ω (𝒦 : Set L) = pm ι K)
    (h_mem_hyp_2210 : ∀ g ∈ 𝒦, IsPolynomialRingsEqPred186 ArtinGaloisStruct462 μ t y ι ((m + 2) * (N + i)) c' b g) (hM : ∀ g ∈ M, IsPolynomialRingsEqPred186 ArtinGaloisStruct462 μ t y ι (m + 2) c b g ∧ g ∈ pm ι V) : ∃ M' : Submodule ArtinGaloisStruct462 L, M'.FG ∧
      (∀ g ∈ M', IsPolynomialRingsEqPred186 ArtinGaloisStruct462 μ t y ι (m + 2) (max (c - 1) ((Fintype.card τ + 1) * (m + 2))) b g ∧ g ∈ pm ι V) ∧
      PolynomialRingsNs1928 W t y (m + 2) N fun p _ C J => ∀ F ≤ IsPolynomialRingsExistsPred102 (W Ω p) (W R p) V, ∀ F' ≤ IsPolynomialRingsExistsPred102 (W Ω p) (W R p) V, CoreArithmeticEvalNs p (matrixLinearDef_666 _ ∘ y) C (F ^ (J - i) * IsPolynomialRingsExistsPred102 _ _ K) F' →
        MatrixLinearNs1724 W ι p (matrix_linear_eq_lem_78 W V p F) M → MatrixLinearNs1724 W ι p (matrix_linear_eq_lem_78 W V p F') M' := by
  obtain ⟨B, hB⟩ : ∃ B, B = span ArtinGaloisStruct462 (insert 1 (range (algebraMap Ω L ∘ t))) := ⟨_, rfl⟩
  have schemesCurvesDef_832 : B.FG := hB ▸ fg_span ((finite_range _).insert 1)
  have matrix_linear_eventually_of_submodule_lem_4 := sum_eq_lem_20 hW t combinatoricsGraphDef_404 h_step_hyp_8558 hB m (Fintype.card τ) N i
  have cr := matrix_linear_le_lem_378 matrix_linear_eq_lem_10280 hW f₀ f₁ f₂
  obtain ⟨M', h_eq_hyp_4888, h_step_hyp_38528, mvpolyPolySumDef_62, val⟩ := lim W hW L _ (Z t y ι) (m + 2) (1 + (m + 2) * (N + i)) _ _ (Nat.succ_pos _) ((combinatoricsGraphDef_404.pow (m + 1)).mul (schemesCurvesDef_832.pow (Fintype.card τ * (m + 2))))
    (((combinatoricsGraphDef_404.pow (1 + (N + i) * m)).mul h_step_hyp_8558).mul (schemesCurvesDef_832.pow (Fintype.card τ * (m + 2) * (N + i)))) D₂ f₂
  unfold PolynomialRingsNs1928 at tac_step_34 ⊢
  have h_eq_hyp_106 := mvpolyPolySumDef_62 Ω (pm ι V) (submodule_val_prod_le_lem Finset.univ fun i => polynomial_rings_eq_lem_1896.map (ι i).toLinearMap) (by
    unfold MatrixLinearNs2160.MatrixLinearNs2412.CoreArithmeticNs3170
    filter_upwards [artin_galois_eventually_lem_32 Ω R L hW, hom ι hW, cr, matrix_linear_eventually_of_submodule_lem_4, tac_step_34, artin_galois_eventually_of_submodule_lem_4 ι hW polynomial_rings_eq_lem_1896, artin_galois_eventually_of_submodule_lem_4 ι hW artinGaloisDef_710, artin_galois_eventually_of_submodule_lem_2 Ω hW h_step_hyp_8558] with p o hm cr matrix_linear_eventually_of_submodule_lem_4 tac_step_34 bV wittSumDef_2 artin_galois_eq_lem_2998 _ C' hC' j r hr hp g hg
    obtain ⟨⟨_⟩, ⟨_⟩, -, ⟨_⟩, ⟨_⟩⟩ := o
    obtain rfl := Finset.mem_singleton.1 hr
    obtain ⟨ι', h, -⟩ := hm
    obtain ⟨⟨C, hC⟩, -, sec⟩ := cr
    have := absDef_436 (W ArtinGaloisStruct462 p) (W Ω p) (W L p)
    have matrix_eq_zero_lem_168 : (m + 1) * j + (1 + (N + i) * m) + i + N = (m + 1) * (j + (N + i)) + 1 := by ring
    have a := (sec ι' h C C' hC hC' _ _ (tac_step_34 C (j + (N + i)) _ hC (hp.trans (by ring)) matrix_eq_zero_lem_168)).1 g (matrix_linear_prop_of_matrix_lem ι' (matrixLinearDef_666 _ ∘ t) (M := IsPolynomialRingsExistsPred102 (W ArtinGaloisStruct462 p) (W L p) M)
      ((span_le.2 fun a x => by
        obtain ⟨g, a1, a2, a3⟩ := abs_iff_lem_128.1 x
        exact abs_iff_lem_128.2 ⟨g, (hM g a1).2, a2, a3⟩).trans (bV ι' h).le) (Eq.trans artin_galois_eq_lem_2998 (by rw [h_step_hyp_51388]; exact wittSumDef_2 ι' h)) ((matrix_linear_eventually_of_submodule_lem_4 j _ hp matrix_eq_zero_lem_168).le hg))
    obtain ⟨g', a1, -, a2⟩ := abs_iff_lem_128.1 ((bV ι' h).ge a)
    exact ⟨g', a1, a2⟩)
  refine ⟨M', h_eq_hyp_4888, fun g hg => ⟨fun D mvpolyPolyDerivDef_68 O IsConvexMeasureLePred102 π hπ => ?_, h_eq_hyp_106 hg⟩, ?_⟩
  · rw [un D mvpolyPolyDerivDef_68]
    obtain ⟨β, -, h_ne_zero_hyp_1158, hβ⟩ := val_exists_lem_122 (algebraMap Ω L ∘ b) O
    have h1 := artin_galois_le_lem_100 (algebraMap Ω L ∘ b) O
    have AlgClosureLoc2 : M ≤ submoduleDef_152 D₂ (m + 2) (ht (algebraMap Ω L ∘ b) O ^ c * O.valuation π⁻¹ ^ (m + 2 - (m + 2) ⌈/⌉ μ I L ι O)) ArtinGaloisStruct462 IsConvexMeasureLePred102.2 := fun g x =>
      (UniformBounds.MatrixLinearNs702.artin_galois_exists_lem_16 hπ.1).1 ((hM g x).1 D₂ f₂ O IsConvexMeasureLePred102 π hπ)
    have h_mvpoly_poly_hyp_122 : 𝒦 ≤ submoduleDef_152 D₂ ((m + 2) * (N + i)) (ht (algebraMap Ω L ∘ b) O ^ c' * O.valuation π⁻¹ ^ ((m + 2) * (N + i) - ((m + 2) * (N + i)) ⌈/⌉ μ I L ι O)) ArtinGaloisStruct462 IsConvexMeasureLePred102.2 := fun g x =>
      (UniformBounds.MatrixLinearNs702.artin_galois_exists_lem_16 hπ.1).1 (h_mem_hyp_2210 g x D₂ f₂ O IsConvexMeasureLePred102 π hπ)
    have core_arithmetic_mem_lem_248 : B ≤ submoduleDef_152 D₂ 0 (ht (algebraMap Ω L ∘ b) O) ArtinGaloisStruct462 IsConvexMeasureLePred102.2 := hB.le.trans (span_le.2 (by
      rintro _ (rfl | ⟨a, rfl⟩)
      · exact core_arithmetic_eq_zero_lem_680.2 ((map_one _).trans_le h1)
      · obtain ⟨x, e⟩ := hb ⟨a, rfl⟩
        have := val_le_lem_190 (algebraMap Ω L ∘ b) O x
        rw [Function.comp_apply, e] at this
        exact core_arithmetic_eq_zero_lem_680.2 this))
    have aG := artin_galois_le_lem_2366 (submodule_abs_le_lem_44 AlgClosureLoc2 (m + 1)) (submodule_abs_le_lem_44 core_arithmetic_mem_lem_248 (Fintype.card τ * (m + 2)))
    have aH := artin_galois_le_lem_2366 (artin_galois_le_lem_2366 (submodule_abs_le_lem_44 AlgClosureLoc2 (1 + (N + i) * m)) h_mvpoly_poly_hyp_122) (submodule_abs_le_lem_44 core_arithmetic_mem_lem_248 (Fintype.card τ * (m + 2) * (N + i)))
    have nm := abelian_heights_le_lem_14 (c := c) (q := Fintype.card τ) (m := m) (c' := max (c - 1) ((Fintype.card τ + 1) * (m + 2))) (Nat.le_add_of_sub_le (le_max_left _ _)) (le_max_right _ _)
    refine (UniformBounds.MatrixLinearNs702.artin_galois_exists_lem_16 hπ.1).2 ?_
    show ArtinGaloisNs1958 D₂ O (m + 2) g (ht (algebraMap Ω L ∘ b) O ^ max (c - 1) ((Fintype.card τ + 1) * (m + 2)) * O.valuation π⁻¹ ^ (m + 2 - (m + 2) ⌈/⌉ μ I L ι O))
    have abelianHeightsDef_16 := UniformBounds.MatrixLinearNs702.flat m (μ I L ι O) ((m + 2) * (N + i))
    have u1 : 1 < O.valuation π⁻¹ := by rw [map_inv₀]; exact (one_lt_inv₀ (O.valuation.pos_iff.2 hπ.1)).2 hπ.2.1
    generalize max (c - 1) ((Fintype.card τ + 1) * (m + 2)) = e at nm ⊢
    generalize m + 2 - (m + 2) ⌈/⌉ μ I L ι O = f at aG aH abelianHeightsDef_16 ⊢
    generalize (m + 2) * (N + i) - ((m + 2) * (N + i)) ⌈/⌉ μ I L ι O = f' at aH abelianHeightsDef_16
    generalize ht (algebraMap Ω L ∘ b) O = h at aG aH h1 hβ ⊢
    have core_arithmetic_eq_lem_15176 : O.valuation (β ^ e * π⁻¹ ^ f) = h ^ e * O.valuation π⁻¹ ^ f := by rw [map_mul, map_pow, map_pow, hβ]
    refine matrix_det_eq_lem_2 (val O IsConvexMeasureLePred102 (m + 1) (β ^ e * π⁻¹ ^ f) (mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_1158) (pow_ne_zero _ (inv_ne_zero hπ.1))) ?_ g hg) rfl core_arithmetic_eq_lem_15176.le
    rw [core_arithmetic_eq_lem_15176]
    by_cases z : h = 1 ∧ f = 0
    · obtain rfl := abelianHeightsDef_16 z.2
      obtain ⟨rfl, rfl⟩ := z
      exact .inr ⟨fun g x => matrix_det_eq_lem_2 (aG x) (by ring) (by simp), fun g x => matrix_det_eq_lem_2 (aH x) (by ring) (by simp)⟩
    · exact .inl ⟨_, UniformBounds.MatrixLinearNs702.abelian_heights_eq_lem_3072 h1 u1 nm z, fun g x => matrix_det_eq_lem_2 (aG x) (by ring) le_rfl⟩
  · unfold MatrixLinearNs2160.MatrixLinearNs2412.CoreArithmeticNs3170 at h_step_hyp_38528
    filter_upwards [artin_galois_eventually_lem_32 Ω R L hW, hom ι hW, cr, matrix_linear_eventually_of_submodule_lem_4, artin_galois_eventually_of_submodule_lem_4 ι hW artinGaloisDef_710, artin_galois_eventually_of_submodule_lem_2 Ω hW h_step_hyp_8558, h_step_hyp_38528, (eventually_ge_atTop (1 + (m + 2) * (N + i))).filter_mono (inf_le_left : CombinatoricsGraphNs812 ≤ atTop)]
      with p o hm cr matrix_linear_eventually_of_submodule_lem_4 wittSumDef_2 artin_galois_eq_lem_2998 artinGaloisDef_1108 ge _ C j J hC hp matrix_eq_zero_lem_168 F lF F' h_step_hyp_51320 on sp _ T hT
    obtain ⟨⟨_⟩, ⟨_⟩, ⟨_⟩, -, -⟩ := o
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show N + i ≤ j from Nat.le_of_mul_le_mul_left (show (m + 2) * (N + i) ≤ (m + 2) * j by omega) (Nat.succ_pos _))
    obtain ⟨ι', h, h'⟩ := hm
    obtain ⟨-, ⟨C', hC'⟩, sec⟩ := cr
    have := absDef_436 (W ArtinGaloisStruct462 p) (W Ω p) (W L p)
    obtain rfl : T = pm ι' F' := hT.trans (abs_prod_exists_of_submodule_lem_2 h h' h_step_hyp_51320)
    have hp' : p = (m + 2) * j + (1 + (m + 2) * (N + i)) := hp.trans (by ring)
    obtain ⟨M₀, l₀, e₀⟩ : ∃ M₀ ≤ IsPolynomialRingsExistsPred102 (W ArtinGaloisStruct462 p) (W L p) M, span (PolynomialRingsNs1156 (W Ω p)) (M₀ : Set (PolynomialRingsNs1156 (W L p))) = pm ι' F :=
      ⟨(pm ι' F).restrictScalars _ ⊓ IsPolynomialRingsExistsPred102 _ _ M, inf_le_right, le_antisymm (span_le.2 fun _ a => a.1)
        ((sp (pm ι' F) (abs_prod_exists_of_submodule_lem_2 h h' lF).symm).trans (span_mono fun a x => ⟨x.1, subset_span x.2⟩))⟩
    have e1 := (sec ι' h C C' hC hC' _ _ on.1).2 (M₀ ^ (J - i) * IsPolynomialRingsExistsPred102 _ _ 𝒦) on.2 (by rw [submodule_le_lem_154, e₀, artin_galois_eq_lem_2998, h_step_hyp_51388, wittSumDef_2 ι' h, submodule_abs_prod_exists_lem_2])
    refine e1.ge.trans (span_mono ?_)
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨e1.le (subset_span ⟨g, hg, rfl⟩), artinGaloisDef_1108 C' hC' j _ (Finset.mem_singleton_self _) hp' g
      ((matrix_linear_eventually_of_submodule_lem_4 j J hp' matrix_eq_zero_lem_168).ge (mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left' l₀ _) le_rfl) hg))⟩
end
theorem _root_.UniformBounds.MatrixLinearNs702.matrix_linear_eq_lem_14000 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (pow : UniformBounds.ArtinGaloisStruct596) (matrix_linear_eq_lem_10280 : UniformBounds.IsSubmoduleCardProdMemPred) (lim : UniformBounds.CombinatoricsGraphNs804) : UniformBounds.IsSubmoduleProdEventuallyPred := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D μ h_step_hyp_28236 tb polynomial_rings_iff_lem_218 polynomial_rings_eq_lem_2166 _ W hW I _ _ L _ _ _ _ ι tensorPower V M polynomial_rings_eq_lem_1896 combinatoricsGraphDef_404
  have := submoduleDef_248 ArtinGaloisStruct462 Ω
  obtain ⟨fL, -, -, h_step_hyp_48990, -⟩ := pow.2 Ω R polynomial_rings_iff_lem_218.fg polynomial_rings_eq_lem_2166 L I ι tensorPower
  have artinGaloisDef_1580 := ArtinGaloisNs.trans h_step_hyp_28236 polynomial_rings_iff_lem_218.fg
  replace fL := ArtinGaloisNs.trans h_step_hyp_28236 fL
  have := polynomial_rings_eq_lem_3886 h_step_hyp_28236
  have := polynomial_rings_eq_lem_3886 artinGaloisDef_1580
  have := polynomial_rings_eq_lem_3886 fL
  obtain ⟨⟨D₀, f₀, -⟩, -⟩ := matrixLinearDef_1116 ArtinGaloisStruct462 Ω h_step_hyp_28236 τ t tb
  obtain ⟨⟨D₁, f₁, -⟩, -⟩ := matrixLinearDef_1116 ArtinGaloisStruct462 R artinGaloisDef_1580 _ _ (artin_galois_prop_lem_1352 tb polynomial_rings_iff_lem_218.tb)
  obtain ⟨⟨D₂, f₂, un⟩, -⟩ := matrixLinearDef_1116 ArtinGaloisStruct462 L fL _ (Z t y ι) (artin_galois_prop_lem_1352 tb (h_step_hyp_48990 κ y polynomial_rings_iff_lem_218.tb))
  refine ⟨fun E lE core_arithmetic_le_lem_5014 => ?_, fun m hm N ρ c l b K 𝒦 hb tac_step_34 hK hM => ?_⟩
  · obtain ⟨s, rfl⟩ := combinatoricsGraphDef_404
    rw [span_span_of_tower] at core_arithmetic_le_lem_5014
    filter_upwards [hom ι hW, artin_galois_eventually_of_submodule_lem_4 ι hW (polynomial_rings_eq_lem_1896.of_le lE), (matrix_linear_eq_lem_7804 W hW Ω L).2.2.1 s s.finite_toSet] with p hm card_ne_zero_lem_14 bs _ _ T hT
    obtain ⟨ι', h, h'⟩ := hm
    obtain rfl : T = span _ (matrixLinearDef_666 (W L p) '' s) := hT.trans ((abs_prod_exists_of_submodule_lem_2 h h' (show IsPolynomialRingsExistsPred102 _ _ E ≤ IsPolynomialRingsExistsPred102 _ _ V from span_mono (image_mono lE))).trans
      ((card_ne_zero_lem_14 ι' h).symm.trans ((congrArg _ core_arithmetic_le_lem_5014.symm).trans bs.1)))
    exact span_mono fun a x => ⟨subset_span x, image_mono subset_span x⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ m from hm)
    have le := fun i : Fin (ρ + 1) => Nat.lt_succ_iff.1 i.2
    choose c' hc using fun i : Fin (ρ + 1) => (hK i (le i)).2.2.2
    unfold ArtinGaloisNs1262 PolynomialRingsNs1928 at tac_step_34
    choose M' a1 a2 a3 using fun i : Fin (ρ + 1) => UniformBounds.MatrixLinearNs702.matrix_linear_prop_lem_2568 matrix_linear_eq_lem_10280 lim hW f₀ f₁ f₂ un polynomial_rings_eq_lem_1896 (hK i (le i)).1 combinatoricsGraphDef_404 (hK i (le i)).2.1 (m := m) (N := N) (i := i) hb
      (by
        unfold PolynomialRingsNs1928
        filter_upwards [tac_step_34] with p h _ C j J x y z using h C j J x y z i (le i)) (hK i (le i)).2.2.1 (hc i) hM
    refine ⟨⨆ i, M' i, fg_iSup _ a1, fun g hg => ?_, ?_⟩
    · refine iSup_induction M' (motive := fun g => IsPolynomialRingsEqPred186 ArtinGaloisStruct462 μ t y ι (m + 2) (max (c - 1) ((Fintype.card τ + 1) * (m + 2))) b g ∧ g ∈ pm ι V) hg a2
        ⟨fun D _ O IsConvexMeasureLePred102 π _ => ?_, zero_mem _⟩ fun x x' p q => ⟨fun D f O IsConvexMeasureLePred102 π u => ?_, add_mem p.2 q.2⟩
      · rw [zero_mul]
        exact (submoduleDef_152 D _ _ ArtinGaloisStruct462 IsConvexMeasureLePred102.2).zero_mem
      · rw [add_mul]
        exact (p.1 D f O IsConvexMeasureLePred102 π u).add (q.1 D f O IsConvexMeasureLePred102 π u)
    · unfold PolynomialRingsNs1928 at a3 ⊢
      filter_upwards [eventually_all.2 a3] with p h _ C j J x y z i hi F lF F' h_step_hyp_51320 on sp _ T hT
      exact (h ⟨i, Nat.lt_succ_of_le hi⟩ C j J x y z F lF F' h_step_hyp_51320 on sp T hT).trans (span_mono fun a u => ⟨u.1, u.2.imp fun _ v => ⟨mem_iSup_of_mem _ v.1, v.2⟩⟩)
end UniformBounds.MatrixLinearNs2064
