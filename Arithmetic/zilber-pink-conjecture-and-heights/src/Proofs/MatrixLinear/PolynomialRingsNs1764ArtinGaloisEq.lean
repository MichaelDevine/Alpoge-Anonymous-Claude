import Proofs.MatrixLinear.PolynomialRingsNs1764MatrixLinearEq
import Proofs.CoreArithmetic.CoreArithmeticNs3696CoreArithmeticExists
import Proofs.CoreArithmetic.CoreArithmeticNs3696SubmoduleEq418
import Proofs.CombinatoricsGraph.ArtinGaloisNs298DegExistsPred4

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem OptimalSubvarieties.ArtinGaloisNs1838.artin_galois_eq_lem_5652 (l : OptimalSubvarieties.coreArithmeticDef_1042) {g r R : ℕ} (hB : CoreArithmeticNs1418.ContainsSpecialLinear R) (hg : g ≤ R) (hr : r ≤ R) {𝔭 : MatrixLinearNs2372.Lie (g + r)} (h : ∀ A, A ∈ 𝔭 ↔ OptimalSubvarieties.IsTensorLiouvilleExistsPred10 A)
    {N : ℕ} (n : CoreArithmeticNs1418.E 9 R ≤ N) : OptimalSubvarieties.MatrixLinearNs466 𝔭 N := by
  obtain ⟨f, pf, hf⟩ := matrix_linear_exists_of_submodule_lem_42 l.val_fld_388 _ (submodule_matrix_card_lt_lem hB hg hr le_rfl) (𝔭 := 𝔭.toSubmodule) h
  have := hf ⊤ 0 ⟨∅, fun _ h => h.elim, fun x => ⟨fun _ _ h => h.elim, fun _ => trivial⟩⟩
  rw [top_inf_eq] at this
  exact submodule_matrix_eq_lem_22 (matrix_linear_eq_of_matrix_lem_1150 this (le_trans (CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 hB (pf.val CoreArithmeticNs1418.Le.abelian_heights_le_lem_14).mono)) n))
namespace MixedShimuraBounds.PolynomialRingsNs1764
open PureShimura MixedShimura MixedShimura.CoreArithmeticNs3696 MixedShimura.CoreArithmeticNs3622 Matrix
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open PureShimuraBounds (ContainsSpecialLinear PolynomialRingsNs712 IsArtinGaloisEqPred1512 ArtinGaloisNs818 IsCombinatoricsGraphLePred60)
variable {F : ℕ → ℕ} {S : WittSubspaceNs1120}
theorem matrix_linear_lt_lem_256 {D : PolynomialRingsNs280} {R R' : ℕ} (h : ArtinGaloisNs818 D R) (l : R ≤ R') : ArtinGaloisNs818 D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun j => PureShimuraBounds.PolynomialRingsNs274.polynomial_rings_le_lem_1476 (h.2.2 j) l⟩
theorem core_arithmetic_prop_lem_226 (x : CoreArithmeticStruct38) {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) {M : ℕ} (m0 : 0 < M) (abelian_heights_eq_lem_2914 : 3 ∣ M) {y} (u : y ∈ D.X) {γ} (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) :
    ConvexMeasureNs1122 (C.θ M y) (C.θ M (arithmeticAction γ y)) :=
  ((C.base M m0 abelian_heights_eq_lem_2914).1.sep y u _ ((((x.lv D M).1 γ).1 h).1.2.le ⟨y, u, rfl⟩)).2 ⟨γ, h, rfl⟩
theorem matrix_linear_prop_lem_1512 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (y : CoreArithmeticStruct132) (tac_step_4 : OptimalSubvarieties.IsMatrixExistsPred246 8) (fa : ∀ g M, ArtinGaloisNs298.ConvexMeasureSitesNs 8 g M → ∀ i : MatrixLinearNs1568 g M, Nonempty (CoreArithmeticNs1898 S i)) (matrixLinearDef_1292 : PolynomialRingsNs712 F)
    (nm : PureShimuraBounds.ExplicitInequalities F S) (pd : IsCoreArithmeticExistsPred32 F) (ht : IsPolynomialRingsExistsPred490 F S) : IsPolynomialRingsEqPred850 F^[42] S := by
  rintro g M lv ⟨r, 𝔲, 𝒟, B⟩ f R ⟨scheme_eq_lem_284, h_step_hyp_36044, coreArithmeticDef_2286, artinGaloisDef_678, h_eq_hyp_4360⟩
  obtain ⟨b, hg, hr, hM⟩ := ArtinGaloisNs298.CombinatoricsGraphNs938.matrix_linear_mem_of_mvpoly_poly_lem_134 lv scheme_eq_lem_284.1
  have m0 := lv.1
  have abelian_heights_eq_lem_2914 := norm_abs_le_lem_8 lv
  have l1 := (core_arithmetic_le_lem_4074 matrixLinearDef_1292 R).le
  have sqrtNormIntegralDef := (core_arithmetic_le_lem_4074 matrixLinearDef_1292 (F R)).le
  obtain ⟨_, _, go⟩ := tac_step_4 g M lv
  have coreArithmeticDef_2492 := a.b.val_fld_5832 g r M _ _ go
  obtain ⟨E', e', h', h_eq_hyp_4246⟩ := pd _ _ R coreArithmeticDef_2286 artinGaloisDef_678
  obtain ⟨U, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := prod_eq_lem_8 B.card_prod_le_lem_40 h'
  obtain ⟨α, a1, a2, a3⟩ := matrix_eq_lem_924 B.card_prod_le_lem_40
  obtain ⟨𝔭, hp, hp'⟩ := (a.l.val_fld_3830 g r).2.1
  obtain ⟨f'⟩ := fa g M lv ⟨r, 𝔲, 𝒟, B.up h'⟩
  obtain ⟨τ, hτ⟩ := (a.G.f.val_fld_574 g).2.2.2
  obtain ⟨o, m⟩ : ∃ o, o ∈ B.X r := ⟨(_, B.D.y₀), ((a.l.val_fld_1226 g r).2.1 τ hτ 0 0 isSymm_zero).1, mem_connectedComponentIn B.D.mem⟩
  have i0 : ∀ p : B.P r, (B.up h').IsMatrixLinearLePred (p.1, B.IsMatrixLinearLePred p) ∈ matrixLinearDef_666 U := fun p => (wittMvpolyPolyDef_84 _ _ _).2 rfl
  have core_arithmetic_le_lem_4728 : ∀ p ∈ B.X r, (B.up h').IsMatrixLinearLePred (p.1, B.IsMatrixLinearLePred p) ∈ E'.X := fun p u => matrix_linear_mem_lem_328 (B := B.up h') (p := (p.1, B.IsMatrixLinearLePred p)) ⟨u.1, matrix_linear_mem_lem_328 u⟩
  have W : ∀ z, z ∈ submoduleAbsDef (B := B.up h') (𝔭, U) (o.1, B.IsMatrixLinearLePred o) ↔ ∃ p ∈ B.X r, z = (p.1, B.IsMatrixLinearLePred p) := by
    refine fun ⟨T, z⟩ => ⟨fun ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ => ?_, ?_⟩
    · obtain ⟨c, d, rfl⟩ := MatrixLinearNs806.CoreArithmeticNs170.abs_exists_lem_418 (e := B.e) z
      obtain rfl : B.π (OptimalSubvarieties.tau_2 T) = c := (wittMvpolyPolyDef_84 _ _ d).1 ((Submodule.sub_mem_iff_left _ (i0 o)).1 linear_recurrence_eq_lem_320)
      exact ⟨(T, d), ⟨linear_recurrence_eq_lem_486.1, ((B.card_prod_le_lem_40.2.1 _ _).1 ((h'.2.1 _ _).1 linear_recurrence_eq_lem_500).2).2⟩, rfl⟩
    · rintro ⟨p, u, k⟩
      rw [k]
      exact ⟨(hp' _ m.1).2.1.ge u.1, core_arithmetic_le_lem_4728 p u, sub_mem (i0 p) (i0 o)⟩
  have H := ht g M lv ⟨r, 𝔲, 𝒟, B.up h'⟩ f' (F R) ⟨⟨⟨scheme_eq_lem_284.1.1.trans l1, scheme_eq_lem_284.1.2.trans l1⟩, scheme_eq_lem_284.2.1.trans l1, fun i => (scheme_eq_lem_284.2.2.1 i).trans l1,
    OptimalSubvarieties.ArtinGaloisNs1838.matrix_linear_eq_of_matrix_lem_1150 scheme_eq_lem_284.2.2.2 l1⟩, matrix_linear_lt_lem_256 artinGaloisDef_678 l1, matrix_linear_lt_lem_256 coreArithmeticDef_2286 l1, h_eq_hyp_4246, fun i j k => PureShimuraBounds.PolynomialRingsNs274.polynomial_rings_le_lem_1476 (h_eq_hyp_4360 i j k) l1⟩ (𝔭, U) (o.1, B.IsMatrixLinearLePred o)
    ⟨(hp' _ m.1).1, core_arithmetic_le_lem_4728 o m, u1, i0 o⟩ ⟨OptimalSubvarieties.ArtinGaloisNs1838.artin_galois_eq_lem_5652 a.l b hg hr hp (core_arithmetic_le_lem_354 matrixLinearDef_1292 (m := 0) b le_rfl), 2, le_trans (by decide) (b.trans l1), core_arithmetic_eq_lem_20322⟩
  have h_eq_hyp_8952 : PureShimuraBounds.ConvexMeasureSitesNs M R := ⟨m0, abelian_heights_eq_lem_2914, hM⟩
  have v3 : PureShimuraBounds.ConvexMeasureSitesNs 3 R := ⟨three_pos, dvd_rfl, le_trans (by decide) b⟩
  have z0 : ∀ n, PureShimuraBounds.IsArtinGaloisEqPred1018 ℝ R (0 : IsPolynomialRingsEqPred490 n ℝ) := fun _ _ => PureShimuraBounds.PolynomialRingsNs274.polynomial_rings_le_lem_102 (le_trans (by decide) b)
  have G := nm.matrixLinearDef_1292 _ _ α 0 M M R artinGaloisDef_678 h_step_hyp_36044 h_eq_hyp_8952 h_eq_hyp_8952 (a2 R b) (z0 _) a1
  have G' := nm.matrixLinearDef_1292 _ _ 1 0 M 3 R artinGaloisDef_678 artinGaloisDef_678 h_eq_hyp_8952 v3 (fun i j => by rw [one_apply]; exact matrix_linear_le_lem_110 b _) (z0 _)
    (mvpoly_poly_nat_deg_iff_lem (fun x => by simp) fun y u => (inf_place_exists_lem y).symm ▸ u)
  have c : ∀ {D N}, ArtinGaloisNs818 D R → PureShimuraBounds.ConvexMeasureSitesNs N R → Fintype.card (Fin ((S.C D).r N)) ≤ F (F R) := fun s v =>
    (Fintype.card_fin _).trans_le ((nm.nm _ _ R s v).r.trans sqrtNormIntegralDef)
  have K := supp_prod_exists_of_card_lem matrixLinearDef_1292 (b.trans (l1.trans sqrtNormIntegralDef)) ((ArtinGaloisNs298.R.card_le_lem_370 b hg hr hM).trans ((core_arithmetic_le_lem_354 matrixLinearDef_1292 (m := 0) b le_rfl).trans sqrtNormIntegralDef))
    ((Fintype.card_fin _).trans_le (scheme_eq_lem_284.2.1.trans (l1.trans sqrtNormIntegralDef))) (c h_step_hyp_36044 h_eq_hyp_8952) (c artinGaloisDef_678 v3) (c artinGaloisDef_678 h_eq_hyp_8952) 𝒟.α
    (fun i k => (Finsupp.le_degree k _).trans ((scheme_eq_lem_284.2.2.1 i).trans (l1.trans sqrtNormIntegralDef))) H (PureShimuraBounds.K.P.matrix_linear_eq_lem_5486 G sqrtNormIntegralDef) (PureShimuraBounds.K.P.matrix_linear_eq_lem_5486 G' sqrtNormIntegralDef)
  refine (congrArg (IsArtinGaloisEqPred1512 _) (funext fun z => propext ⟨?_, ?_⟩)).mp K
  · rintro ⟨u, v, w, ⟨_, ⟨γ, g1, δ, g2, q, k, rfl⟩, pa⟩, ⟨y₁, m1, s, s', s0, s1, e1⟩, ⟨y₂, log_sum_prod_exists_lem, t, t', t0, t1, e2⟩, e⟩
    obtain ⟨p, n, rfl⟩ := (W q).1 k
    obtain ⟨j, hj⟩ := (coreArithmeticDef_2492.off p.1 n.1).2 none
    have bs := ((S.C B.E).base M m0 abelian_heights_eq_lem_2914).1
    obtain ⟨p1, p2⟩ := matrix_linear_ne_zero_lem_464 (x := u) (x' := v) (Function.ne_iff.2 ⟨_, hj⟩) (bs.model.ne _ (matrix_linear_mem_lem_328 n))
      (matrix_linear_eq_lem_3008 (matrix_linear_eq_lem_12252 (artin_galois_eq_lem_9848 (((coreArithmeticDef_2492.mem γ).1 g1).2 _ n.1) (core_arithmetic_prop_lem_226 x (S.C B.E) m0 abelian_heights_eq_lem_2914 (matrix_linear_mem_lem_328 n) g2)) pa))
    obtain ⟨δ₁, d1, rfl⟩ := (bs.sep _ (matrix_linear_mem_lem_328 n) _ m1).1 (matrix_linear_eq_lem_3008 (matrix_linear_eq_lem_12252 ⟨s, s0, congrArg Prod.fst e1⟩ p2))
    obtain ⟨δ₂, d2, rfl⟩ := (bs.sep _ (matrix_linear_mem_lem_328 n) _ log_sum_prod_exists_lem).1 (matrix_linear_eq_lem_3008 (matrix_linear_eq_lem_12252 ⟨t, t0, congrArg Prod.fst e2⟩ p2))
    obtain ⟨β, -, β', d3, core_arithmetic_le_lem_3474⟩ := ((y.lp _ _ _ _ B.card_prod_le_lem_40).1 M δ₁ abelian_heights_eq_lem_2914).1 d1
    obtain ⟨N, hN⟩ := deg_abs_exists_lem 𝒟
    replace e1 : w = s' • (S.C B.D).θ M (submoduleMatrixMatrixDef_2 α *ᵥ arithmeticAction δ₁ (MatrixLinearNs806.card_abs_prod_le_lem B.e _ _) + 0) := congrArg Prod.snd e1
    replace e2 : z.2 = t' • (S.C B.E).θ 3 (submoduleMatrixMatrixDef_2 1 *ᵥ _ + 0) := congrArg Prod.snd e2
    rw [MatrixLinearNs806.CoreArithmeticNs170.polynomial_rings_eq_lem_1488 core_arithmetic_le_lem_3474, a3] at e1
    rw [inf_place_exists_lem] at e2
    refine ⟨p, n, ?_, matrix_linear_eq_lem_12252 (core_arithmetic_prop_lem_226 x _ three_pos dvd_rfl (matrix_linear_mem_lem_328 n) (MatrixLinearNs806.core_arithmetic_le_lem_6248 abelian_heights_eq_lem_2914 d2)) ⟨t', t1, e2⟩⟩
    rw [show z.1 = mkPlacedTensor (OptimalSubvarieties.prod_eq_lem_2 𝒟.α u) w from funext e]
    exact artin_galois_eq_lem_9848 (matrix_linear_prop_of_deg_lem hN (matrix_linear_eq_lem_3008 p1)) (matrix_linear_eq_lem_12252 (core_arithmetic_prop_lem_226 x _ m0 abelian_heights_eq_lem_2914 n.2 d3) ⟨s', s1, e1⟩)
  · rintro ⟨p, n, ⟨s, s0, e1⟩, t, t0, e2⟩
    refine ⟨OptimalSubvarieties.co M p.1, (S.C B.E).θ M (B.IsMatrixLinearLePred p), s • (S.C B.D).θ M p.2, ⟨_, CoreArithmeticNs3696.artin_galois_mem_lem_1248 ((W _).2 ⟨p, n, rfl⟩), 1, one_ne_zero, (one_smul _ _).symm⟩,
      ⟨_, matrix_linear_mem_lem_328 n, 1, s, one_ne_zero, s0, Prod.ext (one_smul _ _).symm (congrArg (s • (S.C B.D).θ M ·) (a3 _ _).symm)⟩,
      ⟨_, matrix_linear_mem_lem_328 n, 1, t, one_ne_zero, t0, Prod.ext (one_smul _ _).symm (e2.trans (congrArg (t • (S.C B.E).θ 3 ·) (inf_place_exists_lem _).symm))⟩,
      fun i => (congrFun e1 i).trans (mul_left_comm _ _ _)⟩
theorem artin_galois_eq_lem_8370 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (y : CoreArithmeticStruct132) (l1 : IsFinrankIffPred4) (tac_step_4 : OptimalSubvarieties.IsMatrixExistsPred246 8) (al : WittSubspaceNs918.IsMatrixLinearEqPred1630 8)
    (fa : ∀ S, IsPolynomialRingsEqPred S → ∀ g M, ArtinGaloisNs298.ConvexMeasureSitesNs 8 g M → ∀ i : MatrixLinearNs1568 g M, Nonempty (CoreArithmeticNs1898 S i)) :
    CoreArithmeticNs3820 (fun F S => IsCoreArithmeticExistsPred32 F ∧ IsPolynomialRingsExistsPred490 F S) fun F S => IsPolynomialRingsEqPred850 F S ∧ IsIdealPrimeExistsPred32 F S := fun F S p h => by
  have matrixLinearDef_1292 := p.matrixLinearDef_1292.toPolynomialRingsNs712
  have L := matrix_linear_prop_lem_1512 a x y tac_step_4 (fa S p.norm_le_lem_740) matrixLinearDef_1292 p.nm h.1 h.2
  refine ⟨fun g M lv i f R k => PureShimuraBounds.K.P.matrix_linear_eq_lem_5486 (L g M lv i f R k) (core_arithmetic_le_lem_5572 matrixLinearDef_1292 (n := 99) (by norm_num) R), fun g M lv i => ?_⟩
  replace lv : ArtinGaloisNs298.ConvexMeasureSitesNs 8 g M := lv.mono (Nat.le_succ 8) le_rfl
  obtain ⟨f⟩ := fa S p.norm_le_lem_740 g M lv i
  obtain ⟨f, hf⟩ := core_arithmetic_prop_lem_3690 matrixLinearDef_1292 p.nm a y y.conj l1 PureShimuraBounds.K.CoreArithmeticNs186.polynomialRingsDef_528 tac_step_4 al lv f
  refine ⟨f, fun R k => ?_⟩
  obtain ⟨b, -, -, hM⟩ := ArtinGaloisNs298.CombinatoricsGraphNs938.matrix_linear_mem_of_mvpoly_poly_lem_134 lv k.1.1
  have l := (core_arithmetic_le_lem_4074 matrixLinearDef_1292 R).le
  have c : Fintype.card f.coreArithmeticDef_62.κ ≤ F^[2] R := by
    refine le_trans (le_of_eq ((Fintype.card_prod _ _).trans (by rw [Fintype.card_fin, Fintype.card_fin]))) (le_trans (PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 (j := 0) (b.trans l)
      (k.1.2.1.trans l) (p.nm.nm _ M R k.2.1 ⟨lv.1, norm_abs_le_lem_8 lv, hM⟩).r) ((core_arithmetic_le_lem_4240 (by decide) _).trans (matrixLinearDef_1292.le _)))
  have u := core_arithmetic_le_lem_5572 matrixLinearDef_1292 (m := 2) (n := 99) (by norm_num) R
  refine ⟨c.trans u, artin_galois_le_lem_3056 (hf R k) u, fun T _ => T.card_le_univ.trans (c.trans u), PureShimuraBounds.K.P.matrix_linear_eq_lem_5486 ?_ (core_arithmetic_le_lem_5572 matrixLinearDef_1292 (m := 9 + 42) (n := 99) (by norm_num) R)⟩
  rw [Function.iterate_add_apply]
  refine (congrArg (IsArtinGaloisEqPred1512 _) (funext fun z => propext ⟨fun ⟨_, q, n, e, _⟩ => ⟨q, n, e⟩, fun ⟨q, n, e⟩ => ⟨_, q, n, e, 1, one_ne_zero, rfl⟩⟩)).mp
    (matrix_linear_exists_of_card_lem_2 matrixLinearDef_1292 (b.trans (core_arithmetic_le_lem_5572 matrixLinearDef_1292 (m := 0) (by norm_num) R)) (c.trans (core_arithmetic_le_lem_5572 matrixLinearDef_1292 (by norm_num) R)) ((Fintype.card_fin _).trans_le
      ((p.nm.nm _ 3 R k.2.2.2.1 ⟨three_pos, dvd_rfl, le_trans (by decide) b⟩).r.trans (core_arithmetic_le_lem_5572 matrixLinearDef_1292 (m := 1) (by norm_num) R))) (L g M lv i f R k))
theorem matrix_linear_prop_lem_1960 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (y : CoreArithmeticStruct132) (l1 : IsFinrankIffPred4) (tac_step_4 : OptimalSubvarieties.IsMatrixExistsPred246 8) (al : WittSubspaceNs918.IsMatrixLinearEqPred1630 8)
    (fa : ∀ S, IsPolynomialRingsEqPred S → ∀ g M, ArtinGaloisNs298.ConvexMeasureSitesNs 8 g M → ∀ i : MatrixLinearNs1568 g M, Nonempty (CoreArithmeticNs1898 S i)) (pd : ∀ F, PolynomialRingsNs712 F → IsCoreArithmeticExistsPred32 F) : IsPolynomialRingsEqPred156 :=
  fun F S p h => artin_galois_eq_lem_8370 a x y l1 tac_step_4 al fa F S p ⟨pd F p.matrixLinearDef_1292.toPolynomialRingsNs712, h⟩
end MixedShimuraBounds.PolynomialRingsNs1764
