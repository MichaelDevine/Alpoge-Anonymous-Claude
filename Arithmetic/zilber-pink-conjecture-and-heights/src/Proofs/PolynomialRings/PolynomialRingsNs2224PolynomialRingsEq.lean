import Proofs.ArtinGalois.MixedShimuraBoundsFinrankSumLe
import Proofs.PolynomialRings.PolynomialRingsNs2224AbelianHeightsLe
import Proofs.MatrixLinear.PolynomialRingsNs2224PolynomialRingsEq
import Proofs.MatrixLinear.ArtinGaloisNs2390SubmoduleLe46
import Proofs.MatrixLinear.MixedShimuraBoundsMatrixLinearExists
import Proofs.CoreArithmetic.WittSubspaceNs918CoreArithmeticEq
import Proofs.CoreArithmetic.KSumEq62
import Proofs.ArtinGalois.MatrixLinearNs192CoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.PolynomialRingsNs2224
open Matrix PureShimura MixedShimura Set MvPolynomial
open MixedShimura.CoreArithmeticNs3622 (ConvexMeasureNs1540 ArtinGaloisNs1668 submoduleAbsDef PolynomialRingsNs272 artin_galois_exists_lem_240 CoreArithmeticNs2664)
open OptimalSubvarieties.PolynomialRingsNs58 (computable_eq_lem_108 convex_measure_eq_zero_lem_1000 core_arithmetic_eq_lem_5108 polynomial_rings_exists_lem_650)
open CoreArithmeticNs1418 (PolynomialRingsNs2300 PolynomialRingsNs232 E core_arithmetic_le_lem_4468)
open ArtinGaloisNs298.A (card_prop_lem_8 tensor_liouville_le_lem_94 IsCoreArithmeticLePred110)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218)
open PureShimuraBounds.K (coreArithmeticDef_1832 absDef CoreArithmeticNs1070)

theorem polynomial_rings_eq_lem_6130 {n δ δ' : ℕ} {D : SchemesCurvesNs262 n} {μ₀ Γ V} (h : CutOutInWeight D μ₀ Γ δ V) (l : δ ≤ δ') : CutOutInWeight D μ₀ Γ δ' V := h.imp fun _ u =>
  ⟨fun _ v => let ⟨k, a, s, f, b, c⟩ := u.1 v
    ⟨k, a.trans l, s, f, fun χ w => ⟨fun i => ⟨((b χ w).1 i).1.trans l, ((b χ w).1 i).2.trans l⟩, (b χ w).2⟩, c⟩, u.2⟩

theorem polynomial_rings_prop_lem_458 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (fx : CoreArithmeticNs1418.SchemesCurvesNs450) (IsNormLePred22 : CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree.IsCoreArithmeticExistsPred302) (l1 : IsFinrankIffPred4) (h_step_hyp_23984 : MatrixLinearNs1186) (core_arithmetic_eq_lem_23888 : IsPolynomialRingsEqPred1482) (matrix_deriv_eq_lem_10 : IsComplexAnalyticMemPred4)
    (fa : ∀ S, PureShimura.IsPolynomialRingsEqPred S → WittSubspaceNs918.CoreArithmeticNs1604 9 S) (norm_le_lem_130 : PureShimuraBounds.K.IsNormAbsNeZeroPred) (li : PureShimuraBounds.B.SumStruct4) (matrix_linear_le_lem_2338 : PureShimuraBounds.MatrixLinearNs1876.IsCoreArithmeticExistsPred210)
    (fst : ArtinGaloisNs78.IsPolynomialRingsExistsPred64) (sr : ArtinGaloisNs78.mvpolyPolyDef_184) (polynomial_rings_eq_lem_6198 : ArtinGaloisNs78.IsMvpolyPolyAbsEqZeroPred) (artin_galois_le_lem_1608 : ArtinGaloisNs78.DynamicalSetting) (sep : ArtinGaloisNs78.IsPolyCoeffNatDegNeZeroPred8) : IsArtinGaloisEqPred1204 := by
  rintro F S polynomialRingsDef_452 ⟨-, dg⟩ n D μ₀ p g r B 𝔲 e R M Γ polynomial_rings_eq_lem_2330 lv submodule_iff_lem_122 gp δ
  have G := polynomialRingsDef_452.matrixLinearDef_1292.toPolynomialRingsNs712
  have h_le_hyp_9428 : 65536 ≤ R := polynomial_rings_eq_lem_2330.2.2.1.1.1
  have abelian_heights_eq_lem_2914 := WittSubspaceNs918.primeCardDef lv
  have core_arithmetic_le_lem_1406 : ArtinGaloisNs298.ConvexMeasureSitesNs 7 g M := lv.mono (by norm_num) le_rfl
  have poly_prop_of_coeff_lem_4 := ((S.C B.D).base M lv.1 abelian_heights_eq_lem_2914).1
  have lm := core_arithmetic_eq_lem_23888 g M core_arithmetic_le_lem_1406 r B _ _ _ poly_prop_of_coeff_lem_4
  obtain ⟨s0, mp, -⟩ := matrix_deriv_eq_lem_10 n D μ₀ p g r B 𝔲 e M _ _ Γ lm gp
  obtain ⟨⟨-, -, ⟨c₁, h_step_hyp_5426, go⟩, -⟩, ⟨𝒯, finrankDef_12⟩, par, -⟩ := lm
  obtain ⟨norm_sum_eq_lem_28, ⟨k, kl, bs⟩, -⟩ := polynomialRingsDef_452.nm.nm B.D M R polynomial_rings_eq_lem_2330.2.2.1.1 ⟨lv.1, abelian_heights_eq_lem_2914, submodule_iff_lem_122⟩
  have r1 := (core_arithmetic_le_lem_4074 G R).le
  have r2 := core_arithmetic_le_lem_4468 1 (F R)
  have scheme_eq_lem_284 : ArtinGaloisNs298.CombinatoricsGraphNs938 g r M (F R) := ⟨(CoreArithmeticNs1418.matrix_linear_le_lem_1746 95 submodule_iff_lem_122).trans (core_arithmetic_le_lem_354 G (m := 0) h_le_hyp_9428 le_rfl), polynomial_rings_eq_lem_2330.2.1.trans r1⟩
  obtain ⟨a₁, al, fs⟩ := fst g M r _ lv scheme_eq_lem_284
  have matrix_linear_le_lem_238 : E 3 R ≤ E 1 (F R) := (core_arithmetic_le_lem_354 G (m := 0) h_le_hyp_9428 le_rfl).trans r2
  have coreArithmeticDef_926 : Fintype.card (OptimalSubvarieties.tensorLiouvilleDef_74 g r M) ≤ E 1 (F R) := (ArtinGaloisNs298.PolynomialRingsNs58.artin_galois_le_lem_1444 (δ := 0) (h_le_hyp_9428.trans r1) (Nat.le_of_add_right_le scheme_eq_lem_284.2)
    (Nat.le_of_add_left_le scheme_eq_lem_284.2) (submodule_iff_lem_122.trans r1) (Nat.zero_le _) (ArtinGaloisNs298.PolynomialRingsNs58.mvpoly_poly_card_exists_lem_20 g r M)).1
  have artin_galois_eq_lem_2998 : PureShimuraBounds.ContainsSpecialLinear (δ + R) := le_add_left h_le_hyp_9428
  have n1 : CoreArithmeticNs1070 (coreArithmeticDef_1832 G artin_galois_eq_lem_2998) (F R) 1 := ⟨G.mono le_add_self⟩
  have polynomial_rings_not_lem_24 : CoreArithmeticNs1070 (coreArithmeticDef_1832 G artin_galois_eq_lem_2998) (E 1 (F R)) 2 := ⟨core_arithmetic_le_lem_354 G (m := 1) (h_le_hyp_9428.trans r1) n1.le⟩
  generalize E 1 (F R) = b at r2 al fs matrix_linear_le_lem_238 coreArithmeticDef_926 polynomial_rings_not_lem_24
  have matrix_det_ne_zero_of_lin_indep_lem_4 : 65536 ≤ b := h_le_hyp_9428.trans (r1.trans r2)
  obtain ⟨t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := sr n D μ₀ p g r B 𝔲 e R polynomial_rings_eq_lem_2330
  have artin_galois_le_lem_2234 : ArtinGaloisNs78.MatrixLinearNs1250 e b := ⟨t1.trans matrix_linear_le_lem_238, t2.trans matrix_linear_le_lem_238, fun i u v => PureShimuraBounds.B.artin_galois_le_lem_3564 (matrix_linear_le_lem_2088 i u v) matrix_linear_le_lem_238, fun t u A PolynomialRingsNs498 h i =>
    (matrix_linear_lt_lem_352 t u A PolynomialRingsNs498 h i).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 matrix_linear_le_lem_238) PolynomialRingsNs498)⟩
  have sc := coeffSumDef_2 (b := b) x IsNormLePred22 lv.1 abelian_heights_eq_lem_2914 (by omega) bs
  have lw : ArtinGaloisNs78.Lw e M (B.D.core_arithmetic_eq_of_matrix_lem_476 M) Γ := fun γ u => ⟨gp.1.1 γ u, gp.2.1 γ u⟩
  replace polynomial_rings_eq_lem_6198 := polynomial_rings_eq_lem_6198 n D μ₀ p g r B 𝔲 e M _ _ _ Γ _ _ _ b _ matrix_det_ne_zero_of_lin_indep_lem_4 al (by omega) (kl.trans r2) artin_galois_le_lem_2234 fs sc lw δ
  replace artin_galois_le_lem_1608 := artin_galois_le_lem_1608 n D μ₀ p g r B 𝔲 e M _ _ _ Γ _ _ _ b _ matrix_det_ne_zero_of_lin_indep_lem_4 al (by omega) (kl.trans r2) artin_galois_le_lem_2234 fs sc lw
    (fun μ u μ' v => (mp.sep μ u μ' v).1) δ
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 G artin_galois_eq_lem_2998) δ 0 := ⟨le_self_add⟩
  have convexMeasureDef_106 : ∀ j ≤ 999, E j (δ + b) ≤ (coreArithmeticDef_1832 G artin_galois_eq_lem_2998).convex_measure_le_lem_54 4 := fun j l => core_arithmetic_le_lem_354 G (m := 3) (le_add_left matrix_det_ne_zero_of_lin_indep_lem_4) (absDef (coreArithmeticDef_1832 G artin_galois_eq_lem_2998) _ 3) l
  refine ⟨fun V v => ?_, ?_⟩
  swap
  · rintro _ ⟨𝒢, h, rfl⟩
    refine polynomial_rings_eq_lem_6130 (δ := E 2 (δ + b)) (core_arithmetic_eq_lem_5108 (X := MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D.IsWittSubspaceLePred2 μ₀) (𝓕 := formsLe D.IsWittSubspaceLePred2 μ₀ Γ _) (fun _ u => u.1) fun μ u m => ?_)
      ((convexMeasureDef_106 2 (by norm_num)).trans ((coreArithmeticDef_1832 G artin_galois_eq_lem_2998).up (j := 99)))
    obtain ⟨P, i, j⟩ := not_forall₂.1 fun v => m ⟨u, mp.mem u, v⟩
    exact (polynomial_rings_exists_lem_650 (X := MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D.IsWittSubspaceLePred2 μ₀) (𝓕 := formsLe D.IsWittSubspaceLePred2 μ₀ Γ _) (polynomial_rings_eq_lem_6198 P (h P i)) u fun v => j v.2).imp fun f v =>
      ⟨v.1, fun q w => v.2.1 q ⟨w.1, w.2.2 P i⟩, v.2.2⟩
  obtain ⟨⟨h_step_hyp_48706, hM⟩, -⟩ := a.b.val_fld_2890 g r M _ _ go
  obtain ⟨𝒟, q, d1, d2⟩ := ArtinGaloisNs298.PolynomialRingsNs58.core_arithmetic_prop_of_matrix_norm_lem a.l.val_fld_3830 (a.b.val_fld_5832 g r M _ _ go) hM
  obtain ⟨f⟩ := fa S polynomialRingsDef_452.norm_le_lem_740 g M lv ⟨r, ⊥, 𝒟, B⟩
  obtain ⟨g1, g2⟩ := dg g M core_arithmetic_le_lem_1406 _ f b ⟨⟨⟨scheme_eq_lem_284.1.trans r2, scheme_eq_lem_284.2.trans r2⟩, ((Fintype.card_fin _).symm.trans (Fintype.card_congr q)).trans_le coreArithmeticDef_926,
    fun i => (d1 i).trans_le (by omega), bot_le⟩, MixedShimuraBounds.matrix_linear_le_lem_362 polynomial_rings_eq_lem_2330.2.2.1 (r1.trans r2)⟩
  have hq : ∀ z i, f.coreArithmeticDef_62.θ z i = artin_galois_exists_lem_240 (OptimalSubvarieties.co M) ((S.C B.D).θ M) z (q.prodCongr (Equiv.refl _) i) := fun z i => congrArg (· * _) (d2 z.1 i.1)
  have deg : ∀ Z N, PolynomialRingsNs272 M ⊥ Z → CoreArithmeticNs2664 M Z N → ArtinGaloisNs298.ArtinGaloisNs3186 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) ((S.C B.D).θ M)) (MatrixLinearNs2372.F.dim (B.X r)
      (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) ((S.C B.D).θ M))) Z) ((N + 2) ^ F b) Z := fun Z N u v => by
    have := OptimalSubvarieties.MatrixLinearNs192.artin_galois_prop_lem_2794 _ hq ((g2 N).2 Z u v)
    rwa [show f.coreArithmeticDef_62.matrixLinearDef_510 Z = _ from congrArg (MatrixLinearNs2372.F.dim (B.X r) · Z) (OptimalSubvarieties.MatrixLinearNs192.polynomial_rings_eq_lem_952 _ hq univ)] at this
  obtain ⟨ad, -, w⟩ := (h_step_hyp_23984 n D μ₀ p g r B 𝔲 e).2.2.1 ⊤ (fun _ _ _ _ => trivial) μ₀ (ArtinGaloisNs2390.submoduleDef_184.ge (mem_connectedComponentIn p))
  rw [ArtinGaloisNs2390.submoduleDef_184] at w
  have no := (((l1 g r B).2 _ _).1 ad).1
  have artinGaloisDef_678 := polynomial_rings_eq_lem_2330.2.2.1.2.2.1
  obtain ⟨c, cl, hc⟩ := matrix_linear_le_lem_2338 B.E R h_le_hyp_9428 ⟨artinGaloisDef_678.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (artinGaloisDef_678.2.1.2 i j k))⟩
  obtain ⟨N, WittSubspaceWeightNs10, N2⟩ := (hc _ _ (matrix_linear_eq_lem_5842 a norm_le_lem_130 li polynomial_rings_eq_lem_2330)).1 _ no.2
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 G artin_galois_eq_lem_2998) R 0 := ⟨le_add_self⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 G artin_galois_eq_lem_2998) (E 4 R) 1 := ⟨core_arithmetic_le_lem_354 G (m := 0) h_le_hyp_9428 le_add_self⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 G artin_galois_eq_lem_2998) c 4 := ⟨cl.trans ((PureShimuraBounds.K.core_arithmetic_le_lem_2526 G (n := 4) (by norm_num) R).trans (G.mono.iterate 4 le_add_self))⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 G artin_galois_eq_lem_2998) (F b) 3 := ⟨core_arithmetic_le_lem_6324 G (m := 2) polynomial_rings_not_lem_24.le⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 G artin_galois_eq_lem_2998) (Fintype.card (OptimalSubvarieties.tensorLiouvilleDef_74 g r M)) 2 := ⟨coreArithmeticDef_926.trans polynomial_rings_not_lem_24.le⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 G artin_galois_eq_lem_2998) ((S.C B.D).r M) 1 := ⟨norm_sum_eq_lem_28.trans n1.le⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 G artin_galois_eq_lem_2998) (IsCoreArithmeticLePred110 (Fintype.card (OptimalSubvarieties.tensorLiouvilleDef_74 g r M × Fin ((S.C B.D).r M)))) 8 := ⟨by rw [IsCoreArithmeticLePred110]; exact absDef _ _ _⟩
  have core_arithmetic_mem_lem_1062 : PolynomialRingsNs272 M ⊥ (CoreArithmeticNs3622.abelian_heights_le_lem_94 M (submoduleAbsDef (e.IsSubmoduleAbsExistsPred58 ⊤) (e.σ μ₀))) := ⟨_, _, ad, ArtinGaloisNs2390.submodule_le_lem_46 _, rfl⟩
  have coreArithmeticDef_1502 := s0.1 _ core_arithmetic_mem_lem_1062
  have coreArithmeticDef_1054 := tensor_liouville_le_lem_94 (card_prop_lem_8 fx finrankDef_12 coreArithmeticDef_1502 (absDef (coreArithmeticDef_1832 G artin_galois_eq_lem_2998) _ 9) (ArtinGaloisNs298.A.ArtinGaloisNs3186.mono (deg _ ((coreArithmeticDef_1832 G artin_galois_eq_lem_2998).convex_measure_le_lem_54 6) core_arithmetic_mem_lem_1062
    ⟨_, _, ad, ⟨mvpoly_poly_eq_zero_lem_76 norm_le_lem_130 polynomial_rings_eq_lem_2330 (absDef _ _ _), N, WittSubspaceWeightNs10.trans (absDef _ _ _), N2⟩, rfl⟩) (absDef _ _ _))) (absDef (coreArithmeticDef_1832 G artin_galois_eq_lem_2998) _ 11)
  have pr : ∀ Y ⊆ submoduleAbsDef (e.IsSubmoduleAbsExistsPred58 ⊤) (e.σ μ₀), ∀ z ∈ CoreArithmeticNs3622.abelian_heights_le_lem_94 M Y, ∃ y ∈ Y, MatrixLinearNs2372.ConvexMeasureNs1122 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) ((S.C B.D).θ M) y)
      (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) ((S.C B.D).θ M) z) ∧ z ∈ CoreArithmeticNs3622.abelian_heights_le_lem_94 M {y} := fun Y s z u => by
    obtain ⟨y, i, -, j⟩ := MixedShimura.artin_galois_exists_lem_600 a (fun _ m => computable_eq_lem_108 coreArithmeticDef_1502.1 (MixedShimura.artin_galois_mem_lem_1248 (s m))) u
    exact ⟨y, i, (par _ (computable_eq_lem_108 coreArithmeticDef_1502.1 (MixedShimura.artin_galois_mem_lem_1248 (s i))) _ (computable_eq_lem_108 coreArithmeticDef_1502.1 (MixedShimura.matrix_linear_subset_lem_24 s u))).2 j, j⟩
  have fb := convex_measure_eq_lem_120 fx finrankDef_12 (s0.1 _ f.spec.top) (absDef (coreArithmeticDef_1832 G artin_galois_eq_lem_2998) _ 9) (ArtinGaloisNs298.A.ArtinGaloisNs3186.mono (deg _ _ f.spec.top g1) (absDef _ _ _)) coreArithmeticDef_1054 (absDef _ _ _) (absDef _ _ _)
    (fun _ => MixedShimura.artin_galois_mem_lem_1248) fun z u => (pr _ subset_rfl z u).imp fun _ v => ⟨v.1, v.2.1⟩
  have matrix_det_le_of_prod_lem_2 : V ⊆ MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ := computable_eq_lem_108 (ArtinGaloisNs2390.polynomial_rings_eq_lem_5104 (D := D.IsWittSubspaceLePred2) v)
  have sV : e.σ '' V ⊆ submoduleAbsDef (e.IsSubmoduleAbsExistsPred58 ⊤) (e.σ μ₀) := (image_mono matrix_det_le_of_prod_lem_2).trans w.ge
  refine polynomial_rings_eq_lem_3250 ((MixedShimura.matrix_linear_subset_lem_24 sV).trans (computable_eq_lem_108 coreArithmeticDef_1502.1)) fun z u m => ?_
  by_cases o : z ∈ CoreArithmeticNs3622.abelian_heights_le_lem_94 M (submoduleAbsDef (e.IsSubmoduleAbsExistsPred58 ⊤) (e.σ μ₀))
  · obtain ⟨y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := pr _ subset_rfl z o
    obtain ⟨μ, i, rfl⟩ := w.le core_arithmetic_le_lem_1694
    obtain ⟨φ, f1, f2, linear_recurrence_eq_lem_228⟩ := polynomial_rings_exists_lem_650 (X := MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D.IsWittSubspaceLePred2 μ₀) (𝓕 := formsLe D.IsWittSubspaceLePred2 μ₀ Γ δ) v i fun j =>
      m (MixedShimura.matrix_linear_subset_lem_24 (singleton_subset_iff.2 (mem_image_of_mem _ j)) h_val_hyp_172)
    obtain ⟨j, t, ideal_zmod_eventually_lem, matrix_det_prod_ne_zero_lem, matrix_linear_eq_lem_6810, hb, t0, MatrixLinearSizeNs⟩ := artin_galois_le_lem_1608 φ f1 μ i linear_recurrence_eq_lem_228
    rw [← w] at matrix_linear_eq_lem_6810 hb
    obtain ⟨P, ⟨⟨d, dl, hd⟩, p1⟩, p2, core_arithmetic_ne_zero_lem_70⟩ := sep g r M B _ _ _ _ _ _ _ _ _ j t lv.1 abelian_heights_eq_lem_2914 go poly_prop_of_coeff_lem_4 finrankDef_12 no coreArithmeticDef_1502 fb ideal_zmod_eventually_lem matrix_linear_eq_lem_6810 hb _ core_arithmetic_le_lem_1694 t0
    have : CoreArithmeticNs1070 (coreArithmeticDef_1832 G artin_galois_eq_lem_2998) j 4 := ⟨matrix_det_prod_ne_zero_lem.trans (convexMeasureDef_106 1 (by norm_num))⟩
    refine ⟨P, ⟨⟨d, dl.trans (absDef (coreArithmeticDef_1832 G artin_galois_eq_lem_2998) _ 99), hd⟩, p1⟩, mt (convex_measure_eq_zero_lem_1000 ⟨d, P, hd, p1, rfl⟩ y2).1 p2, fun z' u' => ?_⟩
    obtain ⟨_, ⟨μ', i', rfl⟩, IsWittSubspaceLtPred50, -⟩ := pr _ sV z' u'
    exact (convex_measure_eq_zero_lem_1000 ⟨d, P, hd, p1, rfl⟩ IsWittSubspaceLtPred50).2 (core_arithmetic_ne_zero_lem_70 _ (sV (mem_image_of_mem _ i')) (MatrixLinearSizeNs μ' (matrix_det_le_of_prod_lem_2 i') (f2 μ' i')))
  · obtain ⟨𝒢, h, h'⟩ := tensor_liouville_le_lem_94 coreArithmeticDef_1054 ((coreArithmeticDef_1832 G artin_galois_eq_lem_2998).up (j := 99))
    obtain ⟨P, i, j⟩ := not_forall₂.1 fun v => o (h'.ge ⟨u, v⟩)
    exact ⟨P, h P i, j, fun z' u' => (h'.le (MixedShimura.matrix_linear_subset_lem_24 sV u')).2 P i⟩
end MixedShimuraBounds.PolynomialRingsNs2224
