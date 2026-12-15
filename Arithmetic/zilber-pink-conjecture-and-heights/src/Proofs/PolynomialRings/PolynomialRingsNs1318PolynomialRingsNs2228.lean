import Proofs.PolynomialRings.PolynomialRingsNs1318MatrixLinearMatrix
import Proofs.PolynomialRings.PolynomialRingsNs1318AbsLe158
import Proofs.PolynomialRings.PolynomialRingsNs1318CoreArithmeticEq
import Proofs.PolynomialRings.PolynomialRingsNs1318AbsLe1984
import Proofs.PolynomialRings.PolynomialRingsNs1402CoreArithmeticNs1934

set_option autoImplicit false
set_option synthInstance.maxSize 9999
namespace PureShimuraBounds.PolynomialRingsNs1402.PolynomialRingsNs1318
open PureShimura PureShimuraBounds.K Matrix MvPolynomial Filter Topology PolynomialRingsNs1568.K
open W (deriv_eq_zero_lem coreArithmeticDef_224)
open PolynomialRingsNs882 (hom)
variable {D : PolynomialRingsNs280} {κ : Type} {M w r Z Δ d₀ : ℕ} {β : Fin (deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ} {cd : IsPolynomialRingsEqPred490 D.n ℝ → Fin (deriv_eq_zero_lem D) → ℂ} {y₀ : IsPolynomialRingsEqPred490 D.n ℝ}
  {η : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} {𝒞 : IsPolynomialRingsEqPred490 D.n ℝ → Prop}
open PolynomialRingsNs882 (core_arithmetic_eq_lem_9302 primeDef_258 polynomial_rings_prop_of_card_lem_26 hb matrix_eq_lem_1302)
open CoreArithmeticNs3740.J (matrix_linear_lt_lem_86 polynomial_rings_prop_lem_952)
structure PolynomialRingsNs2228 : Prop where
  (lv : PureShimura.F.CanonicalHeights) (core_arithmetic_le_lem_6338 : PureShimura.F.MatrixLinearNs992) (complex_analytic_eq_lem_634 : PureShimura.F.PolynomialRingsNs2336) (abs_subset_lem : PureShimura.F.IsAbsMemPred16) (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (it : AbelianHeightsNs16.CoreArithmeticNs1416) (ho : AbelianHeightsNs16.IsAnalyticContNormExistsPred) (matrix_linear_le_of_matrix_lem_2 : PolynomialRingsNs1568.IsMvpolyPolyValIffPred2) (ja : PolynomialRingsNs1568.MvpolyPolyMatrixStruct36)
  (pr : CoreArithmeticNs3740.IsCompactEventuallyPred) (id : MatrixLinearNs826.IsDiffAnalyticSubmoduleNeZeroPred) (dg : IsNormExistsPred70) (li : IsPolynomialRingsEventuallyPred24)
variable {F : ℕ → ℕ}
theorem polynomial_rings_eq_lem_582 (LinearRecurrenceNs110 : 3 ∣ M) (h : AbelianHeightsNs16.ConvexMeasureNs1494 D M η w) : AbelianHeightsNs490 D w η := ⟨h.1, fun j f a =>
  let ⟨_, p1, p2⟩ := (h.2 j f).1 (witt_subspace_eq_lem_1516 a LinearRecurrenceNs110); (hb p1).imp fun _ c y m => (congrArg norm (p2 y m)).trans_le (c _)⟩
theorem complex_analytic_eq_lem_4 (g : PolynomialRingsNs712 F) {R : ℕ} (z : ContainsSpecialLinear R) : ∃ L : ℕ → ℕ, Monotone L ∧ L 0 = R ∧ (∀ i, L (i + 1) = F (L i)) ∧ (∀ i, ContainsSpecialLinear (L i)) ∧
    (∀ i k, k ≤ 9 → A k (L i) ≤ L (i + 1)) ∧ ∀ i, L i = F^[i] R :=
  ⟨fun i => F^[i] R, fun _ _ h => polynomial_rings_le_lem_860 g h R, rfl, fun i => Function.iterate_succ_apply' F i R, fun i => le_trans z (polynomial_rings_le_lem_860 g i.zero_le R),
    fun i _ h => ((core_arithmetic_le_lem_4240 h _).trans (g.le _)).trans_eq (Function.iterate_succ_apply' F i R).symm, fun _ => rfl⟩
theorem matrix_linear_le_lem_4 {e N K : ℕ} (z : ContainsSpecialLinear Z) (a : e ≤ Z) (b : w ≤ Z) (c : r ≤ Z) (d : N ≤ Z) (k : K ≤ Z) : w * (N.factorial ^ 2 * K) ≤ A 1 Z ∧
    e + 1 + 1 ≤ A 1 Z ∧ (e + 1) * (N * (w * (e + 1) + 1) ^ e + 1) ≤ A 1 Z ∧ w * (e + 1) + 1 ≤ A 1 Z ∧ r ^ (e + 1) ≤ A 1 Z ∧
      (r + r) * (w * N) + (w * K + w * K) ≤ A 1 Z ∧ w * K + (N + r ^ K) ≤ A 1 Z :=
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) e 0 := ⟨a⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) w 0 := ⟨b⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) r 0 := ⟨c⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) N 0 := ⟨d⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) K 0 := ⟨k⟩
  ⟨polynomial_rings_le_of_abs_lem_2 z _, polynomial_rings_le_of_abs_lem_2 z _, polynomial_rings_le_of_abs_lem_2 z _, polynomial_rings_le_of_abs_lem_2 z _, polynomial_rings_le_of_abs_lem_2 z _, polynomial_rings_le_of_abs_lem_2 z _, polynomial_rings_le_of_abs_lem_2 z _⟩
theorem polynomial_rings_eq_lem_2490 (H : PolynomialRingsNs2228) (sum_le_lem_288 : CoreArithmeticNs1860 (A 20)) (g : PolynomialRingsNs712 F) : IsMatrixDetDerivEqPred F := fun D R q hs B b M w r η β m l u v hβ => by
  obtain ⟨L, mvpolyPolyDef_182, convexMeasureDef_642, artin_galois_le_lem_820, abs_lt_lem_418, la, li⟩ := complex_analytic_eq_lem_4 g (le_trans q.sd.1 b)
  have lb : ∀ i, B ≤ L i := fun i => convexMeasureDef_642.ge.trans (mvpolyPolyDef_182 i.zero_le)
  have sd := fun i => matrix_linear_eq_lem_12628 q.sd (b.trans (lb i))
  have abelianHeightsDef_260 := fun i => (le_of_add_le_left l).trans (lb i)
  have r1 := fun i => (le_of_add_le_right l).trans (lb i)
  have e1 : ∀ i, deriv_eq_zero_lem D ≤ L i := fun i => ((Nat.div_le_self _ _).trans (rank_le_width _)).trans (sd i).2.1.1
  obtain ⟨cd, c⟩ := ex H.matrix_linear_le_of_matrix_lem_2 hβ
  obtain ⟨y₀, c₀⟩ : ∃ y, CoreArithmeticNs782 D (L 2) y := by_contra fun n => one_ne_zero (core_arithmetic_eq_lem_9302 H.lv g q b m (Nat.zero_le _) (witt_subspace_eq_lem_1868 1)
    (fun y c => absurd ⟨y, by rwa [artin_galois_le_lem_820, artin_galois_le_lem_820, convexMeasureDef_642]⟩ n) _ (mem_connectedComponentIn D.mem))
  obtain ⟨α, a1, -, norm_sum_eq_lem_28⟩ := sum_le_lem_288 D _ y₀ (sd 2) c₀
  replace a1 : MatrixLinearNs1734 (L 5) α := core_arithmetic_le_of_matrix_lem_48 a1 (by rw [li 5, li 2]; exact (core_arithmetic_le_lem_2526 g (n := 3) (by omega) _).trans_eq (Function.iterate_add_apply F 3 2 B).symm)
  obtain ⟨δ, h⟩ := core_arithmetic_eq_lem_134 c H.ja norm_sum_eq_lem_28.1.1 (fun i k => linear_recurrence_dvd_of_coprime_supp_lem (a1 i k)) (Nat.factorial_pos _)
  have q0 := mul_pos (Nat.pow_pos (n := 2) (L 5).factorial_pos) (matrix_linear_eq_zero_lem_334 (D := D))
  have m1 : ConvexMeasureSitesNs (M * _) (L 6) := ⟨mul_pos m.1 q0, m.2.1.mul_right _, (matrix_linear_le_lem_4 (abs_lt_lem_418 5) (e1 5) (m.2.2.trans (lb 5)) (r1 5) le_rfl
    ((abs_le_lem_158 (sd 4)).trans (la 4 1 (by omega)))).1.trans (la 5 1 (by omega))⟩
  generalize (L 5).factorial ^ 2 * _ = q₀ at h q0 m1
  obtain ⟨_, r', η', ⟨a, rfl⟩, l', u', v'⟩ := hs _ (b.trans (lb 6)) _ w m1 u.2.1 (abelianHeightsDef_260 6)
  rw [← artin_galois_le_lem_820] at l'
  have a0 : 0 < a := Nat.pos_of_mul_pos_left u'.2.1
  have a7 : a ≤ L 7 := (Nat.le_mul_of_pos_left a u.2.1).trans (le_of_add_le_left l')
  obtain ⟨-, s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, -⟩ := matrix_linear_le_lem_4 (abs_lt_lem_418 8) (e1 8) (abelianHeightsDef_260 8) (r1 8) le_rfl le_rfl
  have val_fld_3436 := la 8 1 (by omega)
  have polynomial_rings_eq_lem_2330 : ∀ k ≤ A 1 (L 9), ∀ f, D.ArtinGaloisNs1316 (M * q₀) k f → (∀ y, CoreArithmeticNs782 D (L 11) y → f y = 0) → ∀ y ∈ D.X, f y = 0 := fun k p f a => by
    rw [artin_galois_le_lem_820, artin_galois_le_lem_820]
    exact core_arithmetic_eq_lem_9302 H.lv g q (b.trans (lb 9)) (core_arithmetic_le_lem_6596 m1 (mvpolyPolyDef_182 (by omega))) (p.trans ((la 9 1 (by omega)).trans_eq (artin_galois_le_lem_820 9))) a
  have im := fun y => core_arithmetic_eq_lem_19028 (y := y) c H.poly_prop_of_coeff_lem_4 m.1 m.2.1 u.2
  have d1 := polynomial_rings_eq_lem_582 m.2.1 u.2
  have t : ∀ f : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ, (∀ i, D.ArtinGaloisNs1316 (M * q₀) w (f · i)) → AbelianHeightsNs490 D w f → (∀ y, CoreArithmeticNs782 D (L 11) y → PolynomialRingsNs402 (L 13) (f y)) →
      CoreArithmeticNs1462 D (PolynomialRingsNs410 (L 15)) 1 η' fun y i => f y i ^ a := fun f x y z => (polynomial_rings_prop_of_card_lem_26 H.lv H.poly_prop_of_coeff_lem_4 H.it H.ho (𝒞 := CoreArithmeticNs782 D (L 11)) m1.1 (abs_lt_lem_418 14)
    ⟨(le_of_add_le_right l').trans (mvpolyPolyDef_182 (by omega)), le_trans (by decide) (abs_lt_lem_418 14), (Fintype.card_fin r).trans_le (r1 14)⟩ u'.2
    (fun i => by rw [mul_one, mul_comm w]; exact mvpoly_poly_weighted_homog_eq_lem_16 (x i) a) (by rw [mul_one]; exact polynomial_rings_eq_lem_3624 y a0)
    (fun k p => polynomial_rings_eq_lem_2330 k ((p.trans (by rw [mul_one]; exact Nat.le_add_left _ _)).trans
      (matrix_linear_le_lem_4 (abs_lt_lem_418 9) (e1 9) (abelianHeightsDef_260 9) (r1 9) le_rfl (a7.trans (mvpolyPolyDef_182 (by omega)))).2.2.2.2.2.1))
    fun x p => ⟨p.1.1, (v' _ (mvpolyPolyDef_182 (by omega)) x p).mono ((artin_galois_le_lem_820 11).ge.trans (mvpolyPolyDef_182 (by omega))),
      (artin_galois_le_lem_1690 (abs_lt_lem_418 13) (a7.trans (mvpolyPolyDef_182 (by omega))) (z x p)).mono (la 13 1 (by omega))⟩).mono fun _ p => matrix_linear_le_lem_554 p (la 14 4 (by omega))
  obtain ⟨k, linear_recurrence_eq_lem_476, idealSubmoduleDef⟩ := coreArithmeticDef_2378 (abs_lt_lem_418 15) a0 ⟨a7.trans (mvpolyPolyDef_182 (by omega)), (le_of_add_le_right l').trans (mvpolyPolyDef_182 (by omega))⟩
    (t η (fun i => witt_subspace_eq_lem_1516 (polynomial_rings_le_lem_340 u.2 i) (dvd_mul_right _ _)) d1 fun y p => (v _ (lb 11) y p).mono ((artin_galois_le_lem_820 11).ge.trans (mvpolyPolyDef_182 (by omega))))
    (t (fun y i => δ y ^ w * η (coreArithmeticDef_224 α y) i) (fun i => h.polynomial_rings_iff_lem_218 M w _ (polynomial_rings_le_lem_340 u.2 i)) (polynomial_rings_eq_of_norm_lem_8 c H.ja norm_sum_eq_lem_28.1.1 h u.2.1 (fun i => (polynomial_rings_le_lem_340 u.2 i).1.1) im
      fun M j f p a => (H.dg D w _ η d1).2 _ _ j f (polynomial_rings_prop_lem_952 H.lv p) (matrix_linear_lt_lem_86 a)) fun y p => matrix_eq_lem_1302 ((v _ (lb 12) _ ((polynomial_rings_prop_lem_630 H.core_arithmetic_le_lem_6338 H.complex_analytic_eq_lem_634 H.abs_subset_lem (sd 11)
        norm_sum_eq_lem_28.1.1 (core_arithmetic_le_of_matrix_lem_48 a1 (mvpolyPolyDef_182 (by omega))) p).mono (la 11 1 (by omega)))).mono (artin_galois_le_lem_820 12).ge) (pow_ne_zero w (h.ne.1 y p.1.1).1))
  obtain ⟨I₀, n₀⟩ := im y₀ c₀.1.1
  have h_le_hyp_3640 := val_fld_3436.trans (mvpolyPolyDef_182 (show 9 ≤ 16 by omega))
  refine (matrix_linear_prop_of_matrix_lem (𝒞 := CoreArithmeticNs782 D (L 11)) (Δ := L 8) c H.id H.pr (abs_lt_lem_418 16) m.1 m.2.1 u.2 h q0 linear_recurrence_eq_lem_476 (c₀.mono (mvpolyPolyDef_182 (by omega))) norm_sum_eq_lem_28.2.2.1
    (fun f a => H.li D α f a y₀ c₀.1.1 norm_sum_eq_lem_28) I₀ n₀ rfl rfl ⟨s1.trans h_le_hyp_3640, s2.trans h_le_hyp_3640, abelianHeightsDef_260 16⟩ ⟨r1 16, witt_subspace_eq_lem_2272.trans h_le_hyp_3640, witt_subspace_eq_lem_3180.trans h_le_hyp_3640⟩
    (fun k n f x y => artin_galois_le_lem_820 7 ▸ q.dim _ (b.trans (lb 7)) _ k n f (core_arithmetic_le_lem_1238 (polynomial_rings_prop_lem_952 H.lv m1.1) ((primeDef_258 g (sd 6) m1).trans (artin_galois_le_lem_820 6).ge)) (fun i => matrix_linear_lt_lem_86 (x i)) y)
    (fun k p => polynomial_rings_eq_lem_2330 k (p.trans (matrix_linear_le_lem_4 (abs_lt_lem_418 9) (e1 9) (abelianHeightsDef_260 9) (r1 9) (s2.trans val_fld_3436) (witt_subspace_eq_lem_2272.trans val_fld_3436)).2.2.2.2.2.1)) fun y p => ⟨p.1.1,
      (idealSubmoduleDef y p.1.1 ((v' _ (mvpolyPolyDef_182 (by omega)) y p).mono ((artin_galois_le_lem_820 11).ge.trans (mvpolyPolyDef_182 (by omega))))).imp fun _ x =>
        ⟨x.1, fun i => matrix_linear_le_lem_554 (x.2.1 i) (la 15 3 (by omega)), fun i => matrix_linear_le_lem_554 (x.2.2 i) (la 15 3 (by omega))⟩⟩).mono fun _ p => matrix_linear_le_lem_554 p ?_
  exact ((mono_eq_lem_66 2 9 _).ge.trans ((mono_le_lem_88 2 (la 16 9 le_rfl)).trans (la 17 2 (by omega)))).trans ((mvpolyPolyDef_182 (show 18 ≤ 99 by omega)).trans_eq (li 99))
theorem polynomial_rings_eq_lem_2768 (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (matrix_linear_le_of_matrix_lem_2 : PolynomialRingsNs1568.IsMvpolyPolyValIffPred2) (pr : CoreArithmeticNs3740.IsCompactEventuallyPred) (IsCoreArithmeticEqPred2272 : IsArtinGaloisExistsPred474) (g : PolynomialRingsNs712 F) (wr : IsMatrixDetDerivEqPred F) : IsPolynomialRingsEqPred1620 F := fun D R q hs B b M m lv m0 coreArithmeticDef_2210 => by
  obtain ⟨w, r, η, submodule_eq_lem_196, l, u, v⟩ := hs B b M m lv m0 coreArithmeticDef_2210
  obtain ⟨β, hβ⟩ := (matrix_linear_le_of_matrix_lem_2 D).1
  obtain ⟨cd, c⟩ := ex matrix_linear_le_of_matrix_lem_2 hβ
  have polynomial_rings_eq_lem_4016 := abs_eq_lem_1510 g B
  obtain ⟨t, Q, t0, e⟩ := wr D R q hs _ (b.trans polynomial_rings_eq_lem_4016) M w r η β (core_arithmetic_le_lem_6596 lv polynomial_rings_eq_lem_4016) l u (v.mono le_rfl polynomial_rings_eq_lem_4016) hβ
  obtain ⟨n, n1, ι, s, θ, s0, bs, hθ⟩ := card_norm_exists_of_mvpoly_poly_lem IsCoreArithmeticEqPred2272 lv.1 lv.2.1 u.2 (Nat.succ_pos _) (Q := Q) (fun I => ⟨(e I).1, fun s =>
    abs_le_lem_1984 (pr D M w r η β I lv.1 lv.2.1 (polynomial_rings_le_lem_340 u.2) hβ).2.1 (s * t⁻¹) fun y p => by
      rw [show W.deriv_dvd_lem D β _ y ^ w = _ from (e I).2.2 y p, mul_assoc, inv_mul_cancel_left₀ t0]⟩) fun y p =>
    (core_arithmetic_eq_lem_19028 c poly_prop_of_coeff_lem_4 lv.1 lv.2.1 u.2 p).imp fun I x => right_ne_zero_of_mul (((e I).2.2 y p).symm.trans_ne (pow_ne_zero w x))
  have z : ContainsSpecialLinear (F B) := le_trans (le_trans q.sd.1 b) polynomial_rings_eq_lem_4016
  have e1 : deriv_eq_zero_lem D ≤ F B := ((Nat.div_le_self _ _).trans (rank_le_width _)).trans (matrix_linear_eq_lem_12628 q.sd (b.trans polynomial_rings_eq_lem_4016)).2.1.1
  obtain ⟨-, -, -, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, -⟩ := matrix_linear_le_lem_4 z e1 (le_of_add_le_left l) (le_of_add_le_right l) le_rfl le_rfl
  have a1 := PolynomialRingsNs1402.matrix_linear_le_lem_576 1 (F B)
  have nn : ∀ x, F^[102] x ≤ IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 F) x := fun x => (polynomial_rings_le_lem_860 g (by norm_num) x).trans_eq (congrFun (abs_le_lem_1068 F 2) x).symm
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at n1
  refine ⟨_, n, θ, submodule_eq_lem_196.mul_right _, ((Nat.add_le_add_left n1 _).trans (matrix_linear_le_lem_4 (le_trans z a1) (e1.trans a1) ((le_of_add_le_left l).trans a1)
    ((le_of_add_le_right l).trans a1) witt_subspace_eq_lem_3180 witt_subspace_eq_lem_2272).2.2.2.2.2.2).trans (((mono_eq_lem_66 1 1 _).trans_le ((core_arithmetic_le_lem_4240 (by omega) _).trans (g.le _))).trans
      ((polynomial_rings_le_lem_860 g (j := 2) (by omega) B).trans (nn B))), bs, fun B' b' y p => ⟨bs.1.1.elim fun _ x => x.1.model.ne y p.1.1, ?_⟩⟩
  obtain ⟨L, mvpolyPolyDef_182, -, artin_galois_le_lem_820, abs_lt_lem_418, la, li⟩ := complex_analytic_eq_lem_4 g (le_trans (le_trans q.sd.1 b) b')
  obtain ⟨-, σ, h_step_hyp_7516, σ1⟩ := v B' b' y p
  have linear_recurrence_eq_lem_486 : F B ≤ L 1 := (g.mono b').trans_eq (li 1).symm
  have mvpolyPolyDef_950 := (witt_subspace_eq_lem_2272.trans ((mono_le_lem_88 1 linear_recurrence_eq_lem_486).trans (la 1 1 (by omega)))).trans (mvpolyPolyDef_182 (show 2 ≤ 100 by omega))
  have r1 := fun i (x : 1 ≤ i) => (Fintype.card_fin r).trans_le (((le_of_add_le_right l).trans linear_recurrence_eq_lem_486).trans (mvpolyPolyDef_182 x))
  have : ∀ a : _ ⊕ (Fin (w * (deriv_eq_zero_lem D + 1) + 1) → Fin r), (a.elim Q fun I => ∏ l, X (I l)).IsHomogeneous (w * (deriv_eq_zero_lem D + 1) + 1) ∧
      PolynomialRingsNs8 (L 101) (a.elim Q fun I => ∏ l, X (I l)) := Sum.rec (fun I => ⟨(e I).1, (e I).1.totalDegree_le.trans (mvpolyPolyDef_950.trans (mvpolyPolyDef_182 (by omega))),
    fun μ => matrix_linear_le_lem_554 ((e I).2.1 μ) (((mono_lt_lem g 100 b').trans_eq (li 100).symm).trans (mvpolyPolyDef_182 (by omega)))⟩) fun I => ⟨mvpoly_poly_submodule_eq_zero_lem_4 I, PolynomialRingsNs274.polynomial_rings_eq_lem_1320
        (PolynomialRingsNs274.card_prod_mem_lem_46 (r1 100 (by omega)) (by simpa using mvpolyPolyDef_950) fun l _ => PolynomialRingsNs274.mvpoly_poly_eq_lem_2430 (le_trans (by decide) (abs_lt_lem_418 100)) _)
          ((((witt_subspace_le_lem_560 (abs_lt_lem_418 100)).matrix_linear_le_lem_32 0 8).trans (polynomial_rings_le_lem_248 _ 1)).trans (la 100 1 (by omega)))⟩
  refine ⟨σ ^ (w * (deriv_eq_zero_lem D + 1) + 1) * s⁻¹, mul_ne_zero (pow_ne_zero _ h_step_hyp_7516) (inv_ne_zero s0), fun i => ?_⟩
  rw [hθ, mul_assoc, inv_mul_cancel_left₀ s0, ← hom (this _).1]
  exact matrix_linear_le_lem_554 (det_ne_zero_of_mvpoly_poly_lem_8 (abs_lt_lem_418 101) (r1 101 (by omega)) (this _).2 fun i => matrix_linear_le_lem_554 (σ1 i) ((li 1).ge.trans (mvpolyPolyDef_182 (by omega))))
    (((la 101 1 (by omega)).trans_eq (li 102)).trans (nn B'))
end PureShimuraBounds.PolynomialRingsNs1402.PolynomialRingsNs1318
