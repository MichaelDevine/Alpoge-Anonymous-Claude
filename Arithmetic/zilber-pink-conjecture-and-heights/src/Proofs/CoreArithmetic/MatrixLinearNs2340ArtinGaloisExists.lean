import Proofs.MatrixLinear.MatrixLinearNs2340CoreArithmetic2996
import Proofs.CoreArithmetic.MixedShimuraBoundsAbsLe1170
import Proofs.PolynomialRings.BMono
import Proofs.ArtinGalois.MatrixLinearNs2068NcardSuppEq

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.MatrixLinearNs2340
attribute [local irreducible] CoreArithmeticNs1418.E CoreArithmeticNs1418.absDef_436
open Matrix PureShimura PureShimura.L MixedShimura MixedShimura.S MixedShimura.ProjectiveVarieties
open MatrixLinearNs2372 (IsMultiplicativeSpectrumPoint TensorLiouvilleNs68 ConvexMeasureNs1122 combinatoricsGraphDef_32 artin_galois_exists_of_submodule_lem)
open OptimalSubvarieties (co artin_galois_eq_lem_4852 MatrixLinearNs1276)
open CoreArithmeticNs1418 (E matrix_linear_prop_of_surj_lem_4 core_arithmetic_le_lem_4468)
open PureShimuraBounds (PolynomialRingsNs712 IsCombinatoricsGraphLePred60)
open PureShimuraBounds.B (IsFinrankEqPred22 IsMatrixLinearExistsPred262 MatrixLinearExpansionNs)

def IsArtinGaloisExistsPred184 : Prop := PureShimuraBounds.B.IsSubmodulePropPred4 fun D g _ c R => IsMatrixLinearExistsPred262 g R → ∀ τ, PureShimuraBounds.B.SchemesCurvesNs922 c τ → ∃ N, 0 < N ∧ N ≤ E 20 R ∧ ∀ M, 0 < M → 3 ∣ M → ∀ δ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g,
  TensorLiouvilleNs68 (N * M) δ.1 1 → ∀ x ∈ D.X, ∀ x' ∈ D.X, τ x' = MatrixLinearNs2372.arithmeticAction δ.1 (τ x) → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, IsFinrankEqPred22 τ γ δ
theorem mono {F G : ℕ → ℕ} (h : IsComplexAnalyticLePred8 F) (l : ∀ R, F R ≤ G R) : IsComplexAnalyticLePred8 G := fun n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R s k f p p' b v d =>
  (h n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R s k f p p' b v ((Nat.factorial_dvd_factorial (l R)).trans d)).imp fun _ o =>
    ⟨o.1, ⟨o.2.1.1, o.2.1.2.imp fun _ t => ⟨t.1.trans (l _), t.2⟩⟩, o.2.2⟩
theorem card_nat_deg_norm_le_lem (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (pt : MatrixLinearNs642.IsPolynomialRingsExistsPred100) (matrixLinearDef_486 : OptimalSubvarieties.MatrixLinearNs192.MatrixLinearStruct158) (tac_step_4 : ArtinGaloisNs298.IsWittSubspaceEqPred1046) (norm_le_lem_130 : PureShimuraBounds.K.IsNormAbsNeZeroPred) (convex_eq_lem_2 : PureShimuraBounds.B.IsMatrixLinearExistsPred622) (polyIdealPrimeDef : PureShimuraBounds.B.CardStruct106)
    (mul : PureShimuraBounds.B.IsCardMemPred4) (sp : IsArtinGaloisExistsPred184) {F : ℕ → ℕ} (diffOnDiffProdDef : PolynomialRingsNs712 F) (gp : IsPolynomialRingsExistsPred502 F) : IsComplexAnalyticLePred8 (IsCombinatoricsGraphLePred60 F) := by
  intro n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R polynomial_rings_eq_lem_2330 cs mvpoly_poly_le_of_submodule_lem q0 witt_subspace_eq_lem_336 poly_prop_of_coeff_lem_4 ⟨M0, _⟩ val_iff_lem_160
  have sd := polynomial_rings_eq_lem_2330.2.2.1.1
  have b : CoreArithmeticNs1418.ContainsSpecialLinear R := sd.1
  have b' : CoreArithmeticNs1418.ContainsSpecialLinear (R + M) := b.mono (Nat.le_add_right _ _)
  have i0 : ∀ k R, R ≤ F^[k] R := fun k R => core_arithmetic_le_lem_5572 diffOnDiffProdDef (Nat.zero_le k) R
  have polynomial_rings_eq_lem_4016 : 65536 ≤ F R := b.trans (i0 1 R)
  obtain ⟨L, hL⟩ : ∃ L, (F R).factorial = L := ⟨_, rfl⟩
  have h_eq_hyp_7516 : 0 < L := hL ▸ Nat.factorial_pos _
  have artinGaloisDef_1108 : ∀ G ≤ g + g', ∀ M, 0 < M → L ∣ M → ArtinGaloisNs298.MvpolyPolyExpStruct6 G M (E 95 M) := fun G l M o d => tac_step_4 G M ⟨o, .trans (hL ▸
    Nat.factorial_dvd_factorial ((CoreArithmeticNs1418.matrix_linear_le_lem_1746 6 (matrix_linear_prop_of_surj_lem_4 b (.add (.core_arithmetic_le_lem_78 l (.add (.coreArithmeticDef_56 (le_of_add_le_left polynomial_rings_eq_lem_2330.2.1)) (.coreArithmeticDef_56 cs.1))) .abelian_heights_le_lem_14))).trans
      ((CoreArithmeticNs1418.abs_le_lem_1444 6 1 R).trans_le (core_arithmetic_le_lem_354 (m := 0) diffOnDiffProdDef b le_rfl)))) d⟩
  have abelianHeightsDef_526 : R + 1 ≤ L := (core_arithmetic_le_lem_4074 diffOnDiffProdDef R).trans_le (hL ▸ Nat.self_le_factorial _)
  have r1 : R + 1 ≤ E 95 L := abelianHeightsDef_526.trans (core_arithmetic_le_lem_4468 _ _)
  have r2 : E 95 L ≤ F^[3] R := core_arithmetic_le_lem_354 diffOnDiffProdDef (b.trans (le_of_lt abelianHeightsDef_526)) ((hL ▸ matrix_linear_prop_of_surj_lem_4 polynomial_rings_eq_lem_4016 (.core_arithmetic_eq_lem_178 (.coreArithmeticDef_56 le_rfl))).trans (core_arithmetic_le_lem_354 (m := 1) diffOnDiffProdDef polynomial_rings_eq_lem_4016 le_rfl))
  have n1 : MatrixLinearExpansionNs B.D (E 95 L) := PureShimuraBounds.B.MatrixLinearExpansionNs.mono ⟨b.mono (Nat.le_succ R), ⟨sd.2.1.1.trans (Nat.le_succ R), fun i j k =>
    (sd.2.1.2 i j k).trans (Nat.cast_le.2 (Nat.le_succ R))⟩, _, CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62, fun i => by
      obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := sd.2.2 (i, ())
      exact ((Complex.norm_real _).ge.trans (norm_le_lem_130 R _ ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70, (Polynomial.aeval_algHom_apply Complex.ofRealHom.toIntAlgHom _ P).trans
        ((congrArg _ matrix_linear_le_lem_512).trans (map_zero _))⟩).1).trans_eq (Nat.cast_succ R).symm⟩ r1
  have c1 := PureShimuraBounds.B.polynomial_rings_le_lem_448 cs (le_of_lt r1)
  have matrixLinearDef_936 := artinGaloisDef_1108 g' (Nat.le_add_left _ _) L h_eq_hyp_7516 dvd_rfl
  have matrix_linear_exists_lem_470 : ∀ R', E 95 L ≤ R' → IsMatrixLinearExistsPred262 g' R' := fun R' l => ⟨_, matrixLinearDef_936.good.red.1, by
    rw [one_div, inv_inv]; exact_mod_cast matrixLinearDef_936.pure.1.1.red.2.2.trans l, matrixLinearDef_936.good.red.2⟩
  obtain ⟨AbelianHeightsNs314, mvpoly_poly_eq_lem_1986, IsNormLePred22⟩ := convex_eq_lem_2 B.D g' m c _ n1 c1 q τ q0 poly_prop_of_coeff_lem_4 mvpoly_poly_le_of_submodule_lem
  obtain ⟨N, MatrixLinearNs996, WittSubspaceWeightNs10, sp⟩ := sp B.D g' m c _ n1 c1 (matrix_linear_exists_lem_470 _ le_rfl) τ mvpoly_poly_le_of_submodule_lem
  have polynomial_rings_exists_lem_690 := b.mono (i0 4 R)
  replace val_iff_lem_160 : N * L ∣ M := ((Nat.mul_dvd_mul (Nat.dvd_factorial MatrixLinearNs996 (WittSubspaceWeightNs10.trans (core_arithmetic_le_lem_354 diffOnDiffProdDef n1.1 r2))) hL.symm.dvd).trans
    ((Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans (Nat.factorial_dvd_factorial ((matrix_linear_prop_of_surj_lem_4 polynomial_rings_exists_lem_690 (.add (.coreArithmeticDef_56 le_rfl)
      (.coreArithmeticDef_56 (core_arithmetic_le_lem_5572 diffOnDiffProdDef (m := 1) (by norm_num) R)))).trans ((core_arithmetic_le_lem_354 diffOnDiffProdDef polynomial_rings_exists_lem_690 le_rfl).trans (core_arithmetic_le_lem_5572 diffOnDiffProdDef (by norm_num) R)))))).trans val_iff_lem_160
  have matrixLinearDef_724 : L ∣ M := dvd_of_mul_left_dvd val_iff_lem_160
  have core_arithmetic_le_lem_1308 : 3 ∣ L := hL ▸ Nat.dvd_factorial three_pos (le_trans (by norm_num) polynomial_rings_eq_lem_4016)
  have G' := (artinGaloisDef_1108 g' (Nat.le_add_left _ _) M M0 matrixLinearDef_724).good
  have m0 := a.b.val_fld_5832 g r L _ _ (artinGaloisDef_1108 g (Nat.le_add_right _ _) L h_eq_hyp_7516 dvd_rfl).good
  have m1 := a.b.val_fld_5832 g r M _ _ (artinGaloisDef_1108 g (Nat.le_add_right _ _) M M0 matrixLinearDef_724).good
  have fx : ∀ v : IsPolynomialRingsEqPred490 B.D.n ℝ, W.artin_galois_iff_lem_86 1 *ᵥ v = v := fun v => by rw [show W.artin_galois_iff_lem_86 1 = 1 from PureShimura.L.matrix_eq_lem_870, one_mulVec]
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Subgroup (matrixLinearDef_768 B.D.n), ∀ γ, γ ∈ Λ ↔ ∃ δ ∈ artin_galois_exists_of_submodule_lem g' M, IsFinrankEqPred22 τ γ δ :=
    ⟨(CoreArithmeticNs3740.R.CoreArithmeticInjNs2 IsNormLePred22 1 ⊓ (artin_galois_exists_of_submodule_lem g' M).comap (MonoidHom.snd _ _)).map (MonoidHom.fst _ _), fun γ =>
      ⟨by rintro ⟨a, ⟨m, m'⟩, rfl⟩; exact ⟨a.2, m', m.1, fun x hx => m.2.2.2 x ⟨hx, fx x⟩⟩, fun ⟨δ, m', m⟩ =>
        ⟨(γ, δ), ⟨⟨m.1, fun _ _ => one_dvd _, (mul_one _).trans (one_mul _).symm, fun x hx => m.2 x hx.1⟩, m'⟩, rfl⟩⟩⟩
  replace sp : ∀ δ ∈ artin_galois_exists_of_submodule_lem g' M, ∀ x ∈ B.D.X, ∀ x' ∈ B.D.X, τ x' = MatrixLinearNs2372.arithmeticAction δ.1 (τ x) → ∃ γ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 L, IsFinrankEqPred22 τ γ δ :=
    fun δ d x hx x' hx' e => by
      have val_iff_lem_160 : ((N * L : ℕ) : ℤ) ∣ (2 * M : ℕ) := Int.natCast_dvd_natCast.2 (val_iff_lem_160.mul_left 2)
      obtain k | k := G'.base.polynomial_rings_prop_of_mvpoly_poly_lem_702 δ d
      · exact sp L h_eq_hyp_7516 core_arithmetic_le_lem_1308 δ (fun i j => val_iff_lem_160.trans (k i j)) x hx x' hx' e
      have matrix_linear_eq_lem_8260 := fun x hx => CoreArithmeticNs192.Top.polynomial_rings_eq_lem_4328 MatrixLinearNs2372.abelian_heights_eq_lem_1568 δ (mvpoly_poly_le_of_submodule_lem x hx).1.1
      obtain ⟨γ, o, t⟩ := sp L h_eq_hyp_7516 core_arithmetic_le_lem_1308 ⟨-δ.1, SymplecticGroup.neg_mem δ.2⟩ (fun i j => val_iff_lem_160.trans (by
        rw [← dvd_neg, ← Matrix.neg_apply, neg_sub', neg_neg]; exact k i j)) x hx x' hx' (e.trans (matrix_linear_eq_lem_8260 x hx).symm)
      exact ⟨γ, o, t.1, fun x hx => (t.2 x hx).trans (matrix_linear_eq_lem_8260 x hx)⟩
  have matrix_linear_le_lem_1950 : F^[4] R ≤ F^[4] (R + M) := diffOnDiffProdDef.mono.iterate 4 (Nat.le_add_right _ _)
  have val_fld_864 := (r2.trans (core_arithmetic_le_lem_5572 diffOnDiffProdDef (n := 4) (by norm_num) R)).trans matrix_linear_le_lem_1950
  have core_arithmetic_le_lem_4728 := polyIdealPrimeDef B.D g' _ τ AbelianHeightsNs314 q (2 * M ^ 2) _ Λ (n1.mono val_fld_864) IsNormLePred22 (matrix_linear_exists_lem_470 _ val_fld_864) (c1.1.trans val_fld_864) ((mvpoly_poly_eq_lem_1986.trans (core_arithmetic_le_lem_354 diffOnDiffProdDef n1.1 r2)).trans matrix_linear_le_lem_1950)
    (witt_subspace_eq_lem_336.trans ((le_of_lt r1).trans val_fld_864)) (by positivity) ((matrix_linear_prop_of_surj_lem_4 b' (.mul .abelian_heights_le_lem_14 (.pow (.coreArithmeticDef_56 (Nat.le_add_left _ _)) .abelian_heights_le_lem_14))).trans
      (core_arithmetic_le_lem_354 diffOnDiffProdDef b' (i0 3 _))) (fun γ h => ((hΛ γ).1 h).elim fun _ k => CoreArithmeticNs3740.R.polynomial_rings_eq_lem_90 k.2.1)
    fun γ δ k t => (hΛ γ).2 ⟨δ, (mul g' M _ G'.polynomial_rings_prop_lem_952).2 δ k, t⟩
  obtain ⟨Γ₀, g1, -⟩ := gp n D μ₀ h₀ g r B 𝔲 e R polynomial_rings_eq_lem_2330 L h_eq_hyp_7516 hL.dvd
  obtain ⟨Γ₁, g2, core_arithmetic_le_lem_2850⟩ := gp n D μ₀ h₀ g r B 𝔲 e R polynomial_rings_eq_lem_2330 M M0 (hL.dvd.trans matrixLinearDef_724)
  obtain ⟨core_arithmetic_le_lem_3670, T, t1, t2⟩ := IsArtinGaloisLtPred2 e a x.lv m1 g2 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_4728
  have core_arithmetic_le_lem_4402 := b'.mono (i0 5 _)
  refine ⟨MatrixLinearNs556 e M Λ, ⟨⟨core_arithmetic_le_lem_3670, T, T.finite_toSet, t2⟩, fun γ ⟨β, s, δ, d, k⟩ => let ⟨δ', d1, d2⟩ := (hΛ δ).1 d; ⟨β, s, δ, δ', d1, d2, k⟩⟩,
    ⟨core_arithmetic_le_lem_3670, T, (t1.trans (matrix_linear_prop_of_surj_lem_4 core_arithmetic_le_lem_4402 (.mul (.coreArithmeticDef_56 (core_arithmetic_le_lem_5572 diffOnDiffProdDef (m := 1) (by norm_num) _)) (.coreArithmeticDef_56 (core_arithmetic_le_lem_354 diffOnDiffProdDef (n1.1.mono val_fld_864) le_rfl))))).trans
      ((core_arithmetic_le_lem_354 diffOnDiffProdDef core_arithmetic_le_lem_4402 le_rfl).trans (core_arithmetic_le_lem_5572 diffOnDiffProdDef (n := 99) (by norm_num) _)), t2⟩,
    witt_subspace_eq_lem_6 e a mvpoly_poly_le_of_submodule_lem pt (a.b.val_fld_5832 _ _ M _ _ (artinGaloisDef_1108 _ le_rfl M M0 matrixLinearDef_724).good) h₀ (fun γ ⟨β, s, δ, d, k⟩ μ h =>
      matrix_eq_lem_2276 (R := ℂ) γ ▸ (k.polynomial_rings_eq_lem_5700 a ((m1.mem β).1 s).1 (core_arithmetic_le_lem_4728.1 δ d) h).1) fun μ h μ' h' => ?_⟩
  obtain ⟨⟨x1, core_arithmetic_le_lem_5742⟩, -⟩ := polynomial_rings_nonempty_lem e h
  obtain ⟨⟨core_arithmetic_le_lem_1694, y2⟩, -⟩ := polynomial_rings_nonempty_lem e h'
  refine (polynomialRingsDef_2 a m1 G'.polynomial_rings_prop_lem_952 x1 core_arithmetic_le_lem_1694 (mvpoly_poly_le_of_submodule_lem _ core_arithmetic_le_lem_5742).1.1 (mvpoly_poly_le_of_submodule_lem _ y2).1.1).trans ⟨fun ⟨p, p'⟩ => ?_, ?_⟩
  · obtain ⟨β, s, w⟩ := m1.sep _ x1 _ core_arithmetic_le_lem_1694 p
    obtain ⟨δ', d1, d2⟩ := G'.base.sep _ (mvpoly_poly_le_of_submodule_lem _ core_arithmetic_le_lem_5742).1.1 _ (mvpoly_poly_le_of_submodule_lem _ y2).1.1 p'
    obtain ⟨δ, d3, core_arithmetic_le_lem_3474⟩ := sp δ' d1 _ core_arithmetic_le_lem_5742 _ y2 d2
    have combinatorics_graph_eq_lem_3330 : (e.σ μ').2 = arithmeticAction δ (e.σ μ).2 := MatrixLinearNs642.B.inj_eq_lem_454 c ((mvpoly_poly_le_of_submodule_lem _ y2).2.symm.trans ((congrArg _ (d2.trans (core_arithmetic_le_lem_3474.2 _ core_arithmetic_le_lem_5742).symm)).trans
      (mvpoly_poly_le_of_submodule_lem _ ((CoreArithmeticNs3740.R.polynomial_rings_eq_lem_90 core_arithmetic_le_lem_3474.1).2.le ⟨_, core_arithmetic_le_lem_5742, rfl⟩)).2))
    have s0 := matrix_linear_le_lem_1816 matrixLinearDef_486 M0 matrixLinearDef_724 s
    obtain ⟨γ, o, k⟩ := matrix_linear_iff_lem_896.1 ((g1.2.2 μ h μ' h').1.1 ⟨β, s0, δ, d3, _, rfl, Prod.ext w combinatorics_graph_eq_lem_3330⟩)
    obtain ⟨β', s', δ₁, matrix_eq_zero_lem_198, R'⟩ := g1.2.1 γ o
    have tensorLiouvilleDef_126 : ∀ {β}, β ∈ artin_galois_eq_lem_4852 g r L → MatrixLinearNs1276 β := fun h => ((m0.mem _).1 h).1
    obtain ⟨h_eq_hyp_9174, h_step_hyp_39832⟩ := ((x.lv _ L).1 _).1 matrix_eq_zero_lem_198
    have v := (MatrixLinearNs100.polynomial_rings_eq_lem_5700 a (tensorLiouvilleDef_126 s') h_eq_hyp_9174 (γ := submoduleDef_162 γ) R' h).2
    rw [matrix_eq_lem_2276, ← k] at v
    have mm := mul_mem (inv_mem s0) s'
    have e1 := polynomial_rings_prop_lem_1586 a (tensorLiouvilleDef_126 mm) (matrix_linear_eq_lem_1916 e a m0 (hL ▸ Nat.dvd_factorial two_pos (le_trans (by norm_num) polynomial_rings_eq_lem_4016)) mm) x1 (by
      rw [(mvpoly_poly_supp_eq_zero_lem_18 a).linear_recurrence_eq_lem_954 (tensorLiouvilleDef_126 s') (tensorLiouvilleDef_126 (inv_mem s0)) x1, show MatrixLinearNs2372.arithmeticAction β'.1 _ = _ from (congrArg Prod.fst v).trans w,
        ← (mvpoly_poly_supp_eq_zero_lem_18 a).linear_recurrence_eq_lem_954 (tensorLiouvilleDef_126 s0) (tensorLiouvilleDef_126 (inv_mem s0)) x1, inv_mul_cancel, OptimalSubvarieties.core_arithmetic_eq_lem_248])
    have e2 := MatrixLinearNs826.MatrixLinearNs2068.ncard_supp_eq_zero_of_lin_indep_lem x.c2 (mul_mem (inv_mem core_arithmetic_le_lem_3474.1) (((x.lv _ 3).1 _).2 ⟨h_eq_hyp_9174, fun i j =>
      (Int.natCast_dvd_natCast.2 core_arithmetic_le_lem_1308).trans (h_step_hyp_39832 i j)⟩)) core_arithmetic_le_lem_5742 (by
        rw [arithmeticAction, show Matrix.map _ _ = _ from matrix_eq_lem_940 _ _, ← mulVec_mulVec,
          show PureShimura.L.artinGaloisDef_1108 ℝ δ₁ *ᵥ _ = PureShimura.L.artinGaloisDef_1108 ℝ δ *ᵥ _ from (congrArg Prod.snd v).trans combinatorics_graph_eq_lem_3330, mulVec_mulVec, (matrix_linear_eq_lem_8980 δ).2, one_mulVec])
    rw [← inv_mul_eq_one.1 e1, ← inv_mul_eq_one.1 e2] at R'
    exact ⟨γ, ⟨β, s, δ, (hΛ δ).2 ⟨δ', d1, core_arithmetic_le_lem_3474⟩, R'⟩, k⟩
  · rintro ⟨γ, ⟨β, s, δ, d, R'⟩, k⟩
    obtain ⟨δ', d1, d2⟩ := (hΛ δ).1 d
    have v := (R'.polynomial_rings_eq_lem_5700 a ((m1.mem β).1 s).1 (core_arithmetic_le_lem_4728.1 δ d) h).2
    rw [matrix_eq_lem_2276, ← k] at v
    rw [← v]
    exact ⟨((m1.mem β).1 s).2 _ x1, d2.2 _ core_arithmetic_le_lem_5742 ▸ ((a.G.f.val_fld_3636 g' M _ G'.polynomial_rings_prop_lem_952).1 δ').1 d1 _ (mvpoly_poly_le_of_submodule_lem _ core_arithmetic_le_lem_5742).1.1⟩
end MixedShimuraBounds.MatrixLinearNs2340
