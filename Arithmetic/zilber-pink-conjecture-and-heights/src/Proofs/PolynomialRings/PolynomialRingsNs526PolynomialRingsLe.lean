import Proofs.CombinatoricsGraph.PureShimuraBoundsPolynomialRingsEq
import Proofs.CoreArithmetic.MCoreArithmeticExists

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.PolynomialRingsNs526
open Matrix MvPolynomial NumberField PureShimura.CoreArithmeticNs3762 ArtinGaloisNs530
open MatrixLinearNs2048 (MatrixLinearNs62)
open Subring (inclusion)
theorem polynomial_rings_le_lem_894 {σ B : Type} [CommRing B] {ρ : σ → B} {a : B} {R R'} (h : PureShimuraBounds.C.MatrixLinearNs2678 R ρ a) (l : R ≤ R') : PureShimuraBounds.C.MatrixLinearNs2678 R' ρ a :=
  h.imp fun _ p => ⟨⟨p.1.1.trans l, fun m => (p.1.2 m).trans (Int.ofNat_le.2 l)⟩, p.2⟩
theorem polynomial_rings_eq_lem_3800 {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s K N R R'} {a : MatrixDetStruct4 C s K N} (h : PureShimuraBounds.C.CoreArithmeticNs1386 R a) (l : R ≤ R') : PureShimuraBounds.C.CoreArithmeticNs1386 R' a :=
  let ⟨n, υ, ζ, p, q, u, v, w⟩ := h
  ⟨n, υ, ζ, ⟨p.1.trans l, p.2.1, PureShimuraBounds.K.P.matrix_linear_eq_lem_5486 p.2.2 l⟩, ⟨PureShimuraBounds.PolynomialRingsNs274.polynomial_rings_le_lem_1476 q.1 l, q.2⟩, polynomial_rings_le_lem_894 u l, fun i => polynomial_rings_le_lem_894 (v i) l,
    fun b => ⟨(w b).1, fun i => polynomial_rings_le_lem_894 ((w b).2.1 i) l, fun i => polynomial_rings_le_lem_894 ((w b).2.2 i) l⟩⟩
theorem polynomial_rings_prop_lem_740 {ℱ : ℕ → ℕ} {S : WittSubspaceNs1120} (diffOnDiffProdDef : PureShimuraBounds.PolynomialRingsNs712 ℱ) (c1 : SchemesCurvesNs34) (c2 : ArtinGaloisNs674) (matrix_linear_eq_lem_12938 : MatrixLinearNs1582) (combinatoricsGraphDef_634 : PolynomialRingsNs1868) (combinatoricsGraphDef_290 : PolynomialRingsNs2338) (polynomial_rings_prop_lem_1164 : PolynomialRingsNs2174) (matrix_linear_prop_lem_1382 : ArtinGaloisNs1898) (matrix_linear_prop_lem_1058 : ArtinGaloisNs714)
    (matrix_linear_eq_lem_12148 : CoreArithmeticNs2540) (inj : SchemesCurvesNs.AbsStruct34) (convexMeasureDef_662 : PureShimuraBounds.C.IsSchemesCurvesExistsPred48) (artin_galois_prop_of_ideal_lem_22 : PureShimuraBounds.M.coreArithmeticDef_2528 (fun R => ℱ (ℱ R)) S) : PureShimuraBounds.M.IsMvpolyPolyMemPred (PureShimuraBounds.IsCombinatoricsGraphLePred60 ℱ) S := fun D 𝔱 T o m x R combinatoricsGraphDef_40 z₀ xs ε li => by
  obtain ⟨s, l, H, μ, N₀, K, W, sh, sz, h1, h2, A, g, abs_exists_lem_148, h⟩ := artin_galois_prop_of_ideal_lem_22 D 𝔱 T o m x R combinatoricsGraphDef_40 z₀ xs ε li
  obtain ⟨𝒢, ok, G, pr⟩ := convexMeasureDef_662 _ _ _ _ W _ H _ A _ sz.2.2.2 g
  refine ⟨s, l, H, μ, N₀, K, 𝒢, sh, ⟨PureShimuraBounds.M.combinatorics_graph_le_of_abs_lem_28 sz.1 (diffOnDiffProdDef.IsMatrixLinearLePred76 2), sz.2.1.trans (diffOnDiffProdDef.IsMatrixLinearLePred76 2), sz.2.2.1.trans (PureShimuraBounds.M.combinatorics_graph_le_of_abs_lem_36 (diffOnDiffProdDef.IsMatrixLinearLePred76 2)),
    fun a k => polynomial_rings_eq_lem_3800 (pr a k) (diffOnDiffProdDef.IsMatrixLinearLePred76 2)⟩, A.fin.2.2.1, h1, h2, G, fun p hp n v r m₀ δ matrixLinearDef_1624 => ⟨W.IsAbsExistsPred2 v, ?_⟩⟩
  have h := h p hp.out n v r m₀ δ matrixLinearDef_1624
  obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, a7⟩ := c1 _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := c2 _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨d1, d2, d3, core_arithmetic_le_lem_3474, combinatorics_graph_eq_lem_3330⟩ := matrix_linear_eq_lem_12938 _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨e1, e2, matrix_linear_eq_lem_9940⟩ := combinatoricsGraphDef_634 _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨f1, f2⟩ := matrix_linear_eq_lem_12148 _ _ _ _ W _ H _ A p v h T o m _ _ _ _ abs_exists_lem_148 ε.symm.surjective matrixLinearDef_1624.prod_mem_of_submodule_lem_12.dense.1 fun y I τ c i =>
    ((inj T m _ p matrixLinearDef_1624.matrix_linear_le_lem_224.tac_step_4 y).2 I τ c ⟨_, Subring.subset_closure (.inr ⟨i, rfl⟩)⟩).1
  exact { IsAbsExistsPred156 := f1, exp := f2, all := a1, dom := a2, core_arithmetic_eq_of_matrix_lem_476 := a3, core_arithmetic_prop_lem_2488 := polynomial_rings_le_lem_1128, sum_eq_lem_2258 := polynomial_rings_le_lem_1056, sg := polynomial_rings_exists_lem_148, val_fld_712 := a7, loc := mvpoly_poly_eq_lem_1986, cont_mem_lem_26 := polynomial_rings_eq_lem_4406, val_lt_fld := polynomial_rings_eq_lem_3516, eta := polynomial_rings_exists_lem_690
          cover := d1, fin := d2, matrix_linear_exists_of_coprime_lem_4 := d3, up := core_arithmetic_le_lem_3474, meet := combinatorics_graph_eq_lem_3330, val_lt_lem_294 := e1, polynomial_rings_iff_of_mvpoly_poly_lem_42 := e2, abs_ne_zero_of_mvpoly_poly_lem_22 := matrix_linear_eq_lem_9940
          fn := combinatoricsGraphDef_290 _ _ _ _ W _ H _ A p v h 𝒢 ok, tg := polynomial_rings_prop_lem_1164 _ _ _ _ W _ H _ A p v h 𝒢 ok
          val_fld_3854 := matrix_linear_prop_lem_1382 _ _ _ _ W _ H _ A p v h _ _ _ _ matrixLinearDef_1624.prod_mem_of_submodule_lem_12.core_arithmetic_eq_of_matrix_lem_476, prop_fld_1916 := matrix_linear_prop_lem_1058 _ _ _ _ W _ H _ A p v h T o m _ abs_exists_lem_148 }
end PureShimura.PolynomialRingsNs526
namespace PureShimura.PolynomialRingsNs1196
open Matrix PureShimura.ArtinGaloisNs1350 PureShimura.CoreArithmeticNs3762 PureShimura.MatrixLinearNs832
theorem polynomial_rings_mem_lem_500 {ℱ : ℕ → ℕ} {S : WittSubspaceNs1120} (diffOnDiffProdDef : PureShimuraBounds.PolynomialRingsNs712 ℱ) (matrix_linear_iff_lem_120 : matrixMatrixDef_282) (artin_galois_iff_lem_538 : PureShimuraBounds.M.CombinatoricsGraphNs484 ℱ S) (abs_lt_lem_418 : PureShimuraBounds.M.IsMvpolyPolyValIffPred2 ℱ S) (sp : PureShimuraBounds.M.IsMeasurableExistsPred ℱ S) (cont_eq_zero_lem : PureShimuraBounds.M.TensorLiouvilleNs176 ℱ S) (lin_indep_exists_lem : PureShimuraBounds.M.IsMvpolyPolyMemPred ℱ S) (phi : PureShimuraBounds.M.IsMvpolyPolyIffPred12 ℱ S) :
    PureShimuraBounds.M.ArtinGaloisStruct8 (PureShimuraBounds.IsCombinatoricsGraphLePred60 ℱ) S fun b 𝒢 => ∀ g ∈ 𝒢, PureShimuraBounds.C.CoreArithmeticNs1386 b g := fun D c 𝔱 m₀ R combinatoricsGraphDef_40 h₀ _ => by
  have := diffOnDiffProdDef.complex_analytic_eq_lem_4 combinatoricsGraphDef_40.1.1
  obtain ⟨T, o, m, z₀, wt, ε, a, ha⟩ := artin_galois_iff_lem_538 D 3 R combinatoricsGraphDef_40.1 PureShimuraBounds.M.norm_abs_le_lem_8
  obtain ⟨x, rfl, xs⟩ := (abs_lt_lem_418 D _ 3 T o m _ z₀).1 c (matrix_linear_iff_lem_120 D c 𝔱 combinatoricsGraphDef_40.2.1).1 (PureShimuraBounds.M.matrix_le_lem_198 combinatoricsGraphDef_40.2.2.1)
  obtain ⟨r, _, r1, r2, h1⟩ := sp D 𝔱 T o m x _ combinatoricsGraphDef_40.up z₀.up xs m₀ h₀ (by omega)
  have h3 := cont_eq_zero_lem D _ 𝔱 3 T o m _ combinatoricsGraphDef_40.up z₀ rfl
  obtain ⟨s, l, H, μ, N₀, K, 𝒢, sh, ⟨s1, _, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, a7, h2⟩ := lin_indep_exists_lem D 𝔱 T o m x (ℱ (ℱ (ℱ (ℱ R)))) combinatoricsGraphDef_40.up z₀.up xs.up ε ⟨wt, a, ha⟩
  have h4 := phi D 𝔱 T o m x _ combinatoricsGraphDef_40.up z₀.up xs.up ε ⟨wt, a, ha⟩ s l H μ N₀ K 𝒢 sh s1
  have := diffOnDiffProdDef.mul R (a := 3) (c := m₀)
  replace polynomial_rings_le_lem_1056 := (Nat.dvd_factorial (by have := r1.pos; positivity) (diffOnDiffProdDef.mul (ℱ (ℱ (ℱ R))) (a := 3 * m₀) (c := r))).trans polynomial_rings_le_lem_1056
  refine ⟨s, l, H, μ, r, N₀, K, 𝒢, sh, PureShimuraBounds.M.combinatorics_graph_le_of_abs_lem_28 s1, r1, r2, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, by omega, witt_subspace_eq_lem_2272.trans PureShimuraBounds.M.combinatorics_graph_le_of_abs_lem_36, fun g k => PolynomialRingsNs526.polynomial_rings_eq_lem_3800 (witt_subspace_eq_lem_3180 g k) (by omega), a7,
    fun p hp _ v => ?_⟩
  have n : (True ∧ (ℱ (ℱ R)) < p) ∧ ¬ p ∣ N₀ ∧ (ℱ (ℱ (ℱ (ℱ (ℱ (ℱ R)))))) < p := ⟨⟨trivial, by omega⟩, Nat.not_dvd_of_pos_of_lt polynomial_rings_le_lem_1128 (by omega), by omega⟩
  replace h1 := PureShimuraBounds.M.prime_le_lem_86 h1 hp.out v
  refine ⟨h1.1, fun k => ?_⟩
  obtain ⟨δ, s2, absDef_436⟩ := h1.2 fun a ha => k a (polynomial_rings_exists_lem_148 (PureShimuraBounds.M.combinatorics_graph_le_of_abs_lem_36 (by omega) ha))
  refine ⟨_, s2, fun matrix_linear_prop_of_prime_lem_26 => ?_⟩
  obtain ⟨j, A, e⟩ := s2.core_arithmetic_eq_lem_18274.2.2.1
  have g : CoreArithmeticStruct156 (S.C D) 𝔱 o m x v K r m₀ δ := ⟨k, matrix_linear_prop_of_prime_lem_26, ⟨(hp.out.coprime_iff_not_dvd.mpr fun d => n.2.1 ((d.mul_left _).trans polynomial_rings_le_lem_1056)).symm,
    (hp.out.coprime_iff_not_dvd.mpr fun d => n.2.1 (((d.mul_left 3).mul_right _).trans polynomial_rings_le_lem_1056)).symm⟩, s2, absDef_436,
    h3 p hp.out n.1.2 v.V v.lt v.lt (fun a ha => k a (polynomial_rings_exists_lem_148 (PureShimuraBounds.M.combinatorics_graph_le_of_abs_lem_36 (by omega) ha))) δ ⟨s2.core_arithmetic_eq_lem_18274.1, s2.core_arithmetic_eq_lem_18274.2.1,
      ⟨j, of fun i i' => m₀ * A i i', e.trans (by ext; simp [mul_assoc])⟩, s2.core_arithmetic_eq_lem_18274.2.2.2⟩⟩
  obtain ⟨𝒜, F⟩ := h2 p n.2.1 v r m₀ δ g
  obtain ⟨Φ, G⟩ := h4 p n.2.2 v r m₀ δ g 𝒜 F
  exact ⟨𝒜, Φ, artin_galois_prop_lem_910 F G⟩
end PureShimura.PolynomialRingsNs1196
