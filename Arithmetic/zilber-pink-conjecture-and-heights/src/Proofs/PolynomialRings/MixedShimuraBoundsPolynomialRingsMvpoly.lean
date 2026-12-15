import Proofs.MatrixLinear.MixedShimuraBoundsMatrixLinearExists

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds
open MixedShimura PureShimura MixedShimura.CoreArithmeticNs3622
open PureShimuraBounds (ContainsSpecialLinear PolynomialRingsNs712 IsCombinatoricsGraphLePred60)
open CoreArithmeticNs1418 (E)
attribute [local irreducible] CoreArithmeticNs1418.E

theorem polynomial_rings_prop_of_mvpoly_poly_lem_966 (h0 : OptimalSubvarieties.MatrixLinearNs1842.CardStruct) (l1 : IsFinrankIffPred4) (artin_galois_mem_lem_526 : IsComplexAnalyticExistsPred72) (pt : ArtinGaloisNs26) (polynomial_rings_eq_lem_5784 : IsWittSubspaceEqPred1366) (all : ArtinGaloisNs298.CardNcardAbsStruct2) {Φ : ℕ → ℕ} {S : WittSubspaceNs1120} (matrixLinearDef_1292 : PolynomialRingsNs712 Φ) (fac : IsIdealPrimeExistsPred32 Φ S)
    (core_arithmetic_eq_lem_18220 : IsWittSubspaceExistsPred30 Φ S) (deg : IsArtinGaloisExistsPred248 Φ S) (finrank_exists_lem_56 : IsAbelianHeightsLePred10 Φ S) (matrix_linear_prop_lem_2022 : IsPolynomialRingsEqPred1100 Φ S) : IsWittSubspaceEqPred242 (IsCombinatoricsGraphLePred60 (PureShimuraBounds.artinGaloisDef (IsCombinatoricsGraphLePred60 Φ))) S := by
  intro g M lv a _ R scheme_eq_lem_284
  obtain ⟨f, cn⟩ := fac g M lv a
  have g1 := core_arithmetic_eq_lem_8354 matrixLinearDef_1292
  have g2 := mono_eq_lem_72 g1
  have matrix_linear_mem_of_mvpoly_poly_lem_134 := (ArtinGaloisNs298.P.card_le_lem_282 lv scheme_eq_lem_284.1.1).1
  have lF := fun x => (core_arithmetic_le_lem_4074 matrixLinearDef_1292 x).le
  obtain ⟨b, hb⟩ : ∃ b, b = Φ R := ⟨_, rfl⟩
  have h_step_hyp_31594 : R ≤ b := (lF R).trans hb.ge
  have matrix_det_ne_zero_of_lin_indep_lem_4 : ContainsSpecialLinear b := matrix_linear_mem_of_mvpoly_poly_lem_134.trans h_step_hyp_31594
  have artin_galois_le_lem_2990 : E 1 b ≤ Φ b := core_arithmetic_le_lem_354 (m := 0) matrixLinearDef_1292 matrix_det_ne_zero_of_lin_indep_lem_4 le_rfl
  obtain ⟨c, hc⟩ : ∃ c, c = PureShimuraBounds.artinGaloisDef (IsCombinatoricsGraphLePred60 Φ) (Φ b) := ⟨_, rfl⟩
  have complexAnalyticDef_134 : Φ b ≤ c := (core_arithmetic_le_lem_4074 g2 _).le.trans hc.ge
  have cc := ((lF b).trans complexAnalyticDef_134).trans (core_arithmetic_le_lem_4074 g1 c).le
  have fb := matrix_linear_lt_lem_134 scheme_eq_lem_284 h_step_hyp_31594
  have pu : ∀ {μ κ : Type} {x y} {𝒢 : Set (MvPolynomial (μ ⊕ κ) ℤ)}, ArtinGaloisNs298.CoreArithmeticNs1386 x 𝒢 → x ≤ y → ArtinGaloisNs298.CoreArithmeticNs1386 y 𝒢 :=
    fun h l P u => ⟨ArtinGaloisNs298.P.artin_galois_prop_of_mvpoly_poly_lem_40 (h P u).1 l l, (h P u).2⟩
  have p := polynomial_rings_eq_lem_5784 Φ f.coreArithmeticDef_62 _ c matrixLinearDef_1292 (matrix_det_ne_zero_of_lin_indep_lem_4.trans (lF b)) complexAnalyticDef_134 (cn b fb) (hc ▸ pt Φ f.coreArithmeticDef_62 _ matrixLinearDef_1292 (matrix_det_ne_zero_of_lin_indep_lem_4.trans (lF b)) (cn b fb) (matrix_linear_prop_lem_2022 g M lv a f b fb))
    (fun p m d t u => let ⟨N, n1, polynomial_rings_not_lem_24⟩ := finrank_exists_lem_56 g M (lv.mono (by norm_num) le_rfl) a f b fb p m d t u
      ⟨N, n1.trans (pow_le_pow_right₀ (by linarith [(ArtinGaloisNs298.P.artin_galois_le_lem_1020 h0 u).2.2, Nat.cast_nonneg (α := ℝ) d]) complexAnalyticDef_134), polynomial_rings_not_lem_24⟩)
    fun R' l => (core_arithmetic_eq_lem_18220 g M (lv.mono (by norm_num) le_rfl) a f R' (matrix_linear_lt_lem_134 fb ((lF b).trans l))).1
  have mvpolyPolyDef_182 : ∀ Z N N', N ≤ N' → f.coreArithmeticDef_62.CoreArithmeticNs2664 Z N → f.coreArithmeticDef_62.CoreArithmeticNs2664 Z N' := fun Z N N' l ⟨k, x, u, v, w⟩ =>
    ⟨k, x, u, ⟨OptimalSubvarieties.convex_measure_eventually_lem_94 v.1 l, v.2.imp fun _ q => ⟨q.1.trans l, q.2⟩⟩, w⟩
  obtain ⟨d0, d1⟩ := deg g M (lv.mono (by norm_num) le_rfl) a f R scheme_eq_lem_284
  rw [← hb] at d0 d1
  have h := all _ _ _ _ _ _ _ _ _ b _ f.model f.spec matrix_det_ne_zero_of_lin_indep_lem_4 ((cn R scheme_eq_lem_284).1.trans hb.ge) cc (mvpolyPolyDef_182 _ _ _ cc d0)
    (fun Z ⟨k, x, u, _, w⟩ => let ⟨N, v⟩ := (artin_galois_mem_lem_526 g a.r a.B).1 k x (((l1 g a.r a.B).2 k x).1 u).1; ⟨N, k, x, u, v, w⟩) mvpolyPolyDef_182 (fun N => by
      have u := Nat.pow_le_pow_right (show 0 < N + 2 by omega) cc
      refine ⟨(d1 N).1.trans u, fun Z x y i => ?_⟩
      obtain ⟨P, p1, ⟨⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩, p2⟩, core_arithmetic_ne_zero_lem_70⟩ := (d1 N).2 Z x y i
      exact ⟨P, p1, ⟨⟨k, linear_recurrence_eq_lem_486.trans u, linear_recurrence_eq_lem_500⟩, p2⟩, core_arithmetic_ne_zero_lem_70⟩) fun μ m 𝒢 u => p μ (m.trans artin_galois_le_lem_2990) 𝒢 (pu u artin_galois_le_lem_2990)
  intro μ hμ 𝒢 h𝒢 x d H ha
  obtain ⟨ω, a1, a2⟩ := h μ (hμ.trans h_step_hyp_31594) 𝒢 (pu h𝒢 h_step_hyp_31594) x d H ha
  refine ⟨ω, a1.trans (pow_le_pow_right₀ (by linarith [(ArtinGaloisNs298.P.artin_galois_le_lem_1020 h0 ha).2.2, Nat.cast_nonneg (α := ℝ) d]) ?_), a2⟩
  have v1 : ∀ y, IsCombinatoricsGraphLePred60 Φ y ≤ PureShimuraBounds.artinGaloisDef (IsCombinatoricsGraphLePred60 Φ) y := fun y => core_arithmetic_le_lem_2334 (m := 99) matrixLinearDef_1292 (by omega)
  have v0 : ∀ y, Φ y ≤ PureShimuraBounds.artinGaloisDef (IsCombinatoricsGraphLePred60 Φ) y := fun y => core_arithmetic_le_lem_2334 (m := 1) matrixLinearDef_1292 (by omega)
  have w := core_arithmetic_le_lem_354 (k := 3) g2 (matrix_det_ne_zero_of_lin_indep_lem_4.trans cc) ((v1 c).trans (core_arithmetic_le_lem_6324 g2 (hc.le.trans (core_arithmetic_le_lem_6324 g2 ((v0 b).trans (core_arithmetic_le_lem_6324 (m := 1) (R := R) g2
    (hb.le.trans (v0 R))))))))
  exact w.trans (core_arithmetic_le_lem_5572 (n := 99) g2 (by norm_num) R)
end MixedShimuraBounds
