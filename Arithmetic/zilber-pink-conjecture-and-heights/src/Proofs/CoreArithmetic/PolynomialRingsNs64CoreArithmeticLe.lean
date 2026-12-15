import Proofs.MatrixLinear.PolynomialRingsNs64ArtinGaloisNs3170
import Proofs.CombinatoricsGraph.PolynomialRingsNs64DetNeZero
import Proofs.MatrixLinear.MixedShimuraBoundsMatrixLinearExists
import Proofs.CombinatoricsGraph.ArtinGaloisNs298DegExistsPred4

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.PolynomialRingsNs64
open PureShimura MixedShimura MixedShimura.CoreArithmeticNs3622
open CoreArithmeticNs1418 (E Le)
open ArtinGaloisNs298.S (ad core_arithmetic_le_lem_90 core_arithmetic_eq_lem_16174 tensorPower)
attribute [local irreducible] CoreArithmeticNs1418.E CoreArithmeticNs1418.absDef_436

theorem core_arithmetic_le_lem_6802 {Q n n' n'' M i x r w e c K z N B : ℕ} (hR : CoreArithmeticNs1418.ContainsSpecialLinear Q) (hn : n ≤ Q) (h1 : n' ≤ Q) (h2 : n'' ≤ Q) (hM : M ≤ Q) (hi : i ≤ Q)
    (hr : r ≤ Q) (hx : x ≤ r * r + 1) (he : e ≤ Q) (hc : c ≤ Q) (hK : K ≤ Q) (hz : z ≤ i.factorial * (4 * M) ^ (x * i) * (M ^ n') ^ n')
    (hw : w ≤ Q * Q) (hB : B ≤ (N + 2) ^ ((2 + e) * ((n + n) * (n + n) * ((n + n) * (n + n))) + (2 * c + 2) * (n'' * n''))) :
    z * B + 1 ≤ (N + 2) ^ E 1 Q ∧ (w + 1) * (K * (i ^ x * (z * B))) + 1 ≤ (N + 2) ^ E 1 Q := by
  have A : ∀ {a}, a ≤ Q → Le 0 Q a := .coreArithmeticDef_56
  have n1 : Le 0 Q 1 := .abelian_heights_le_lem_14
  have polynomial_rings_not_lem_24 : Le 0 Q 2 := .abelian_heights_le_lem_14
  have polynomial_rings_le_lem_1608 : Le 0 Q 4 := .abelian_heights_le_lem_14
  have artinGaloisDef_132 : Le 2 Q x := (ad (core_arithmetic_le_lem_90 (A hr) (A hr)) n1).core_arithmetic_le_lem_78 hx
  have cg : Le 9 Q z := ((core_arithmetic_le_lem_90 (core_arithmetic_le_lem_90 (A hi).core_arithmetic_eq_lem_178 (core_arithmetic_eq_lem_16174 (core_arithmetic_le_lem_90 polynomial_rings_le_lem_1608 (A hM)) (core_arithmetic_le_lem_90 artinGaloisDef_132 (A hi)))) (core_arithmetic_eq_lem_16174 (core_arithmetic_eq_lem_16174 (A hM) (A h1)) (A h1))).core_arithmetic_le_lem_78 hz).mono (by norm_num)
  have c2 := ad (A hn) (A hn)
  have ce : Le 98 Q _ := (ad (core_arithmetic_le_lem_90 (ad polynomial_rings_not_lem_24 (A he)) (core_arithmetic_le_lem_90 (core_arithmetic_le_lem_90 c2 c2) (core_arithmetic_le_lem_90 c2 c2))) (core_arithmetic_le_lem_90 (ad (core_arithmetic_le_lem_90 polynomial_rings_not_lem_24 (A hc)) polynomial_rings_not_lem_24) (core_arithmetic_le_lem_90 (A h2) (A h2)))).mono (by norm_num)
  have fin : ∀ a, Le 98 Q a → a * B + 1 ≤ (N + 2) ^ E 1 Q := fun a h =>
    (Nat.succ_le_succ (Nat.mul_le_mul_left _ hB)).trans ((tensorPower _ _ _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 hR (h.add ce))))
  refine ⟨fin _ (cg.mono (by norm_num)), le_of_eq_of_le ?_ (fin _ ((core_arithmetic_le_lem_90 (ad ((core_arithmetic_le_lem_90 (A le_rfl) (A le_rfl)).core_arithmetic_le_lem_78 hw) n1)
    (core_arithmetic_le_lem_90 (A hK) (core_arithmetic_le_lem_90 (core_arithmetic_eq_lem_16174 (A hi) artinGaloisDef_132) cg))).mono (by norm_num)))⟩
  ring

theorem mvpoly_poly_deg_eq_lem_6 (a : CoreArithmeticStruct268) (x₀ : CoreArithmeticStruct38) (poly_exists_lem_24 : IsComplexAnalyticExistsPred34) (l1 : IsFinrankIffPred4) (core_arithmetic_le_lem_1308 : IsAnalyticEventuallyPred) (fx : CoreArithmeticNs1418.SchemesCurvesNs450) (combinatoricsGraphDef_88 : MatrixLinearNs2372.N.IsAbelianHeightsExistsPred208) (artinGaloisDef_1108 : ArtinGaloisNs298.IsWittSubspaceEqPred1046) (ms : OptimalSubvarieties.IsSubmoduleAbsIffPred2)
    (norm_le_lem_130 : PureShimuraBounds.K.IsNormAbsNeZeroPred) : IsCoreArithmeticEqPred1624 := by
  intro F S polynomialRingsDef_452 cn g M lv ⟨r, 𝔲, D, B⟩ f R scheme_eq_lem_284
  have matrixLinearDef_1292 := polynomialRingsDef_452.matrixLinearDef_1292.1
  have core_arithmetic_le_lem_4034 : ArtinGaloisNs298.ConvexMeasureSitesNs 6 g M := lv.mono (by norm_num) le_rfl
  have lt := core_arithmetic_le_lem_4074 matrixLinearDef_1292 R
  have ft' := matrix_linear_lt_lem_134 scheme_eq_lem_284 lt.le
  replace cn : CoreArithmeticNs100 (artin_galois_exists_lem_240 (OptimalSubvarieties.co (r := r) M) ((S.C B.D).θ M)) (F R) (F (F R)) := cn g M core_arithmetic_le_lem_4034 _ f _ ft'
  obtain ⟨⟨scheme_eq_lem_284, f1, f2, -⟩, s1, -, witt_subspace_eq_lem_2272, -⟩ := scheme_eq_lem_284
  dsimp only at scheme_eq_lem_284 f1 f2 s1 witt_subspace_eq_lem_2272
  have hg := (artinGaloisDef_1108 g M core_arithmetic_le_lem_4034).good
  obtain ⟨m1, log_sum_prod_exists_lem⟩ := (artinGaloisDef_1108 g M core_arithmetic_le_lem_4034).pure.1.1.le
  have hR : CoreArithmeticNs1418.ContainsSpecialLinear R := s1.1
  have MatrixLinearNs1918 : 65536 ≤ R := hR
  have g1 : g ≤ R := (Nat.le_add_right _ _).trans scheme_eq_lem_284.2
  have r1 : r ≤ R := (Nat.le_add_left _ _).trans scheme_eq_lem_284.2
  have h3 : 3 ∣ M := lv.core_arithmetic_le_lem_20 three_pos (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ (by omega))
  have hb := ((S.C B.D).base M lv.1 h3).1
  obtain ⟨e, e1, ms⟩ := ArtinGaloisNs298.S.core_arithmetic_eq_lem_14800 combinatoricsGraphDef_88 ms g M core_arithmetic_le_lem_4034 r R scheme_eq_lem_284
  obtain ⟨G, g2, hG⟩ := card_exists_lem (r := r) (B := B) a x₀ lv.1 (dvd_trans ⟨2, rfl⟩ hg.polynomial_rings_prop_lem_952.2.1)
  have red : ∀ z ∈ B.X r, ∃ γ, OptimalSubvarieties.MatrixLinearNs1276 γ ∧ ∃ δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 3, ArtinGaloisNs3170 (F R) (matrix_linear_eq_lem_120 γ δ z) := fun z m =>
    let ⟨γ, u, v⟩ := OptimalSubvarieties.ArtinGaloisNs1838.abs_le_lem_1750 a.G.f.val_fld_4024 a.l.val_fld_388 a.l.val_fld_346 a.l.val_fld_1226 combinatoricsGraphDef_88 m.1
    let ⟨δ, u', v'⟩ := (polynomialRingsDef_452.red _ R s1).1 _ m.2
    ⟨γ, u, δ, u', v, v'⟩
  have q0 : R ≤ F^[3] R := core_arithmetic_le_lem_5572 (m := 0) matrixLinearDef_1292 (by norm_num) R
  have witt_subspace_eq_lem_336 : F R ≤ F^[3] R := core_arithmetic_le_lem_5572 (m := 1) matrixLinearDef_1292 (by norm_num) R
  have core_arithmetic_exists_lem_182 : F (F R) ≤ F^[3] R := core_arithmetic_le_lem_5572 (m := 2) matrixLinearDef_1292 (by norm_num) R
  have matrix_linear_ne_zero_lem_334 : F (E 9 (F R)) ≤ F^[3] R := core_arithmetic_le_lem_6324 matrixLinearDef_1292 (core_arithmetic_le_lem_354 (m := 1) matrixLinearDef_1292 (hR.mono lt.le) le_rfl)
  have core_arithmetic_exists_lem_1208 : ∀ k ≤ 999, E k R ≤ F R := fun k l => core_arithmetic_le_lem_354 (m := 0) matrixLinearDef_1292 hR le_rfl l
  have up : E 1 (F^[3] R) ≤ PureShimuraBounds.IsCombinatoricsGraphLePred60 F R := (core_arithmetic_le_lem_354 matrixLinearDef_1292 (hR.mono q0) le_rfl).trans (core_arithmetic_le_lem_5572 (n := 99) matrixLinearDef_1292 (by norm_num) R)
  have h_le_hyp_3450 := (polynomialRingsDef_452.nm.nm _ M R s1 ⟨lv.1, h3, m1.trans scheme_eq_lem_284.1⟩).r
  refine ⟨?_, fun N => ?_⟩
  · obtain ⟨𝔥, T, t1, t2, matrix_linear_le_lem_2088⟩ := OptimalSubvarieties.ArtinGaloisNs1838.combinatorics_graph_prop_lem_1106 a.G a.l D hR g1 r1
    have c := ((core_arithmetic_exists_lem_1208 9 (by norm_num)).trans witt_subspace_eq_lem_336).trans ((CoreArithmeticNs1418.core_arithmetic_le_lem_4468 1 _).trans up)
    have sumDef_200 : B.D.y₀ ∈ B.D.X := N.PolynomialRingsNs328.sumDef_200
    refine ⟨(𝔥, ⊤), (T, B.D.y₀), ⟨t1, MixedShimura.L.matrix_linear_mem_lem_328 ⟨t1.1, sumDef_200⟩, fun _ _ _ _ => trivial, L.matrix_linear_mem_lem_2534⟩, ⟨OptimalSubvarieties.convex_measure_eventually_lem_94 t2 c, 1,
      le_trans (by omega) ((CoreArithmeticNs1418.core_arithmetic_le_lem_4468 9 R).trans c), one_pos, fun v => ⟨v, trivial, fun _ _ => by simp⟩⟩, Set.ext fun z => ⟨fun m => ?_, ?_⟩⟩
    · obtain ⟨γ, u, T', v, w⟩ := matrix_linear_le_lem_2088.le m.1
      exact ⟨γ, u, 1, one_mem _, (T', z.2), ⟨v, MixedShimura.L.matrix_linear_mem_lem_328 ⟨v.1, m.2⟩, L.matrix_linear_mem_lem_2534⟩, Prod.ext w (artin_galois_eq_lem_8122 _).symm⟩
    · rintro ⟨γ, u, δ, v, y, w, rfl⟩
      exact ⟨OptimalSubvarieties.polynomial_rings_mem_lem_578 a.G a.l (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l u) w.1.1, AbelianHeightsNs16.polynomial_rings_mem_lem_578 x₀.lv v (MixedShimura.L.matrix_linear_mem_lem_1662 w.1.1 w.2.1).2⟩
  obtain ⟨𝒩, n1, h_mem_hyp_2676⟩ := abs_sum_le_of_matrix_det_lem (b := F R) x₀ ms (fun y q => matrix_linear_le_lem_2050 a combinatoricsGraphDef_88 norm_le_lem_130 g r B _ (g1.trans lt.le) ft'.2 y q.1 q.2)
    (polynomialRingsDef_452.red _ _ (matrix_linear_le_lem_2262 witt_subspace_eq_lem_2272 (lt.le.trans (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 9 _)))).2.1 N
  have nu := fun w (hw : w ≤ F^[3] R * F^[3] R) => core_arithmetic_le_lem_6802 (i := Fintype.card (MatrixLinearNs2372.MatrixLinearNs1568 g M)) (x := Fintype.card (OptimalSubvarieties.complexAnalyticDef_96 r)) (hR.mono q0)
    (scheme_eq_lem_284.2.trans q0) (s1.2.1.1.trans q0) (witt_subspace_eq_lem_2272.2.1.1.trans q0) ((m1.trans scheme_eq_lem_284.1).trans q0)
    (le_trans (by simpa [two_mul] using log_sum_prod_exists_lem.trans scheme_eq_lem_284.1) q0) (r1.trans q0) (by
      rw [Fintype.card_option]; exact Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp)))
    ((e1.trans (core_arithmetic_exists_lem_1208 29 (by norm_num))).trans witt_subspace_eq_lem_336) matrix_linear_ne_zero_lem_334 core_arithmetic_exists_lem_182 (g2.trans_eq (by rw [Fintype.card_prod])) hw n1
  replace up := Nat.pow_le_pow_right (n := N + 2) (Nat.succ_pos _) up
  refine ⟨(card_ncard_abs_le_lem_2 a x₀ hg hb poly_exists_lem_24 l1 red hG h_mem_hyp_2676).trans ((Nat.le_succ _).trans ((nu 0 (Nat.zero_le _)).1.trans up)), fun Z h1 h2 c => ?_⟩
  have schemesCurvesDef_666 := (f.spec.sub Z h1).1
  obtain ⟨P, p1, ⟨⟨k, p2, core_arithmetic_ne_zero_lem_70⟩, -⟩, matrix_linear_le_lem_512⟩ := ArtinGaloisNs298.S.artin_galois_prop_of_abs_lem_10 fx f.model f.spec (mem_algebraicClosure_iff.2 f.alg) h1 rfl
    (card_le_of_deg_abs_lem a x₀ hg hb poly_exists_lem_24 l1 red hG h_mem_hyp_2676 core_arithmetic_le_lem_1308 cn D (fun i => (f2 i).trans_lt lt) (by omega) schemesCurvesDef_666.1 h2) c
  rw [Fintype.card_fun (α := OptimalSubvarieties.complexAnalyticDef_96 r)] at p2
  exact ⟨P, p1, ⟨⟨k, p2.trans ((nu _ ((CoreArithmeticNs1418.ArtinGaloisNs2422.abs_le_lem_20 fx f.model schemesCurvesDef_666).trans (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact Nat.mul_le_mul (f1.trans q0) (h_le_hyp_3450.trans witt_subspace_eq_lem_336)))).2.trans up), core_arithmetic_ne_zero_lem_70⟩, fun _ => trivial⟩, matrix_linear_le_lem_512⟩
end MixedShimuraBounds.PolynomialRingsNs64
