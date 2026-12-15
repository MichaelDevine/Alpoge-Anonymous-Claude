import Proofs.ArtinGalois.GMatrixLinearEqPart2

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PureShimuraBounds.G
open PureShimura PureShimura.AbelianHeightsNs16 PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.MatrixLinearNs1610 Matrix Set PureShimuraBounds.U.CoreArithmeticNs1482 PureShimuraBounds.K
open CoreArithmeticNs1418 (PolynomialRingsNs2300)
open MatrixLinearNs2372.F (ArtinGaloisNs4)
variable {D E : PolynomialRingsNs280} {M R R' d δ : ℕ} {K : IntermediateField ℚ ℂ}

theorem artin_galois_prop_lem_2418 (dq : MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsStruct336) (lv : F.CanonicalHeights) {S : WittSubspaceNs1120} (N : ExplicitInequalities artinGaloisDef_144 S) {e : Fin D.n ⊕ Fin D.n ≃ Fin E.n} (h : MatrixLinearStruct24 e) (sd : ArtinGaloisNs818 D R)
    (polynomial_rings_eq_lem_2330 : ArtinGaloisNs818 E R) (l : ConvexMeasureSitesNs M R) (c : Countable K.toSubfield) (k : ∀ z, PolynomialRingsNs410 (artinGaloisDef_144 R) z → z ∈ K) {x y} (z : tendstoDef_18 e x y ∈ E.X)
    (u : PolynomialRingsNs2300 D.X ((S.C D).θ M) K δ (abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) {x})) (w : PolynomialRingsNs2300 D.X ((S.C D).θ M) K δ (abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) {y})) :
    PolynomialRingsNs2300 E.X ((S.C E).θ M) K 1 (abelian_heights_le_lem_94 (E.core_arithmetic_eq_of_matrix_lem_476 M) {tendstoDef_18 e x y}) := by
  have B := ((S.C E).base M l.1 l.2.1).1
  obtain ⟨α, a1, a2, a3⟩ := artin_galois_exists_lem_744 (D := D) (fun i => e (.inl i)) (fun s t => by
    obtain ⟨a, b, rfl⟩ := core_arithmetic_iff_lem_196 e s
    obtain ⟨a', b', rfl⟩ := core_arithmetic_iff_lem_196 e t
    rw [core_arithmetic_eq_lem_24304 h, core_arithmetic_eq_lem_6668, core_arithmetic_eq_lem_6668, core_arithmetic_eq_lem_6668]) (fun s m => by
    obtain ⟨a, b, rfl⟩ := core_arithmetic_iff_lem_196 e s
    exact (core_arithmetic_eq_lem_6668 a b).symm ▸ ((core_arithmetic_iff_lem_788 h a b).1 m).1) sd.1
  obtain ⟨β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := artin_galois_exists_lem_744 (D := D) (fun i => e (.inr i)) (fun s t => by
    obtain ⟨a, b, rfl⟩ := core_arithmetic_iff_lem_196 e s
    obtain ⟨a', b', rfl⟩ := core_arithmetic_iff_lem_196 e t
    rw [core_arithmetic_eq_lem_24304 h, core_arithmetic_exists_lem_1236, core_arithmetic_exists_lem_1236, core_arithmetic_exists_lem_1236]) (fun s m => by
    obtain ⟨a, b, rfl⟩ := core_arithmetic_iff_lem_196 e s
    exact (core_arithmetic_exists_lem_1236 a b).symm ▸ ((core_arithmetic_iff_lem_788 h a b).1 m).2) sd.1
  refine artin_galois_prop_lem_1200 dq c (artin_galois_eq_lem_6834 lv B z) fun σ f p m => ?_
  obtain ⟨γ, g, _, rfl, rfl⟩ := id m
  obtain ⟨p, ⟨-, p1, p2⟩, -, -, core_arithmetic_ne_zero_lem_70⟩ := artin_galois_exists_lem_976 (N.matrixLinearDef_1292 E D α 0 M M R polynomial_rings_eq_lem_2330 sd l l a1 (fun _ => artin_galois_le_lem_174 sd.1 (mul_zero (0 : ℝ))) a2)
    (fun t o => f t (k t o)) (polynomial_rings_mem_lem_578 lv g z)
  obtain ⟨q, ⟨-, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩, -, -, matrix_linear_ne_zero_lem_334⟩ := artin_galois_exists_lem_976 (N.matrixLinearDef_1292 E D β 0 M M R polynomial_rings_eq_lem_2330 sd l l mvpoly_poly_eq_lem_1986 (fun _ => artin_galois_le_lem_174 sd.1 (mul_zero (0 : ℝ))) polynomial_rings_eq_lem_4406)
    (fun t o => f t (k t o)) (polynomial_rings_mem_lem_578 lv g z)
  obtain ⟨η, i, rfl⟩ := (B.sep q witt_subspace_eq_lem_336 p p1).1 (matrix_linear_eq_lem_12252 (matrix_linear_eq_lem_3008 core_arithmetic_exists_lem_182) p2)
  obtain ⟨γ₁, g1, γ₂, g2, rfl⟩ := (core_arithmetic_iff_lem_34 h lv l.2.1 γ).1 g
  obtain ⟨η₁, -, η₂, core_arithmetic_le_lem_2850, rfl⟩ := (core_arithmetic_iff_lem_34 h lv l.2.1 η).1 i
  obtain ⟨a, b, rfl⟩ := core_arithmetic_iff_lem_196 e q
  simp only [a3, polynomial_rings_eq_lem_3516, core_arithmetic_iff_lem_100, core_arithmetic_eq_lem_6668, core_arithmetic_exists_lem_1236] at p1 core_arithmetic_ne_zero_lem_70 matrix_linear_ne_zero_lem_334
  obtain ⟨s, s1, _, rfl, s2⟩ := artin_galois_mem_lem_212 u f ⟨_, g1, _, rfl, rfl⟩ ((core_arithmetic_iff_lem_788 h _ _).1 p1).1 core_arithmetic_ne_zero_lem_70
  obtain ⟨t, t1, _, rfl, t2⟩ := artin_galois_mem_lem_212 w f ⟨_, g2, _, rfl, rfl⟩ ((core_arithmetic_iff_lem_788 h _ _).1 witt_subspace_eq_lem_336).2 matrix_linear_ne_zero_lem_334
  exact ⟨_, m, ⟨_, (core_arithmetic_iff_lem_34 h lv l.2.1 _).2 ⟨s, s1, η₂ * t, mul_mem core_arithmetic_le_lem_2850 t1, rfl⟩, _, rfl, by
    rw [core_arithmetic_iff_lem_100, core_arithmetic_iff_lem_100, s2, core_arithmetic_eq_lem_24950, t2]⟩, p2⟩
theorem mvpoly_poly_eq_lem_1026 {n r : ℕ} {L : MatrixMatrixSumStruct n} {J} {θ : Fin r → MatrixLinearNs718 L J → ℂ} {ζ} (h : ArtinGaloisNs80 L J θ M R ζ) (l : R ≤ R') : ArtinGaloisNs80 L J θ M R' ζ :=
  have k : ∀ {κ : Type} {P : MvPolynomial κ ℤ}, MatrixLinearNs466 R P → MatrixLinearNs466 R' P := fun p => ⟨p.1.trans l, fun m => (p.2 m).trans (Int.ofNat_le.2 l)⟩
  ⟨h.card.trans l, h.form.imp fun _ a => ⟨a.1, a.2.1.trans l, a.2.2⟩, h.ne, h.sep, h.alg.imp fun _ a => ⟨a.1, k a.2.1, a.2.2⟩,
    h.eqn.imp fun _ a => a.imp fun _ a => ⟨fun P p => k (a.1 P p), a.2⟩⟩
theorem artin_galois_le_lem_3654 {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) (h : ∀ R, ContainsSpecialLinear R → F R ≤ ack 18 R) (s : ℕ) (b : ContainsSpecialLinear (s + 65536)) : (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 99 ≤ ackermannBound s := by
  have k : ∀ j, (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 j ≤ ack 19 (s + 65536 + j) := fun j => j.rec (lt_ack_right _ _).le fun j i =>
    ((coreArithmeticDef_1832 g b).computable_eq_lem_30 j).trans_le ((h _ ((coreArithmeticDef_1832 g b).abs_lt_lem_418 j)).trans ((ack_mono_right 18 i).trans_eq (ack_succ_succ 18 _).symm))
  refine (k 99).trans ((ack_mono_right 19 ?_).trans_eq (ack_succ_succ 19 (s + 8)).symm)
  refine le_trans ?_ ((ack_le_ack (show 3 ≤ 19 by omega) (add_add_one_le_ack 20 (s + 7))).trans_eq (ack_succ_succ 19 (s + 7)).symm)
  have := Nat.lt_two_pow_self (n := s)
  rw [ack_three, show 20 + (s + 7) + 1 + 3 = s + 31 by omega, pow_add]
  omega

theorem core_arithmetic_eq_lem_21782 (n1 : MatrixLinearNs2372.F.WittSubspaceWeightNs10) (tensorKronecker : MatrixLinearNs2372.F.ArtinGaloisStruct496) (dq : MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsStruct336) (lv : F.CanonicalHeights) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (matrixDef_896 : MvpolyPolyCoeffStruct26) (mvpolyPolyIdealDef_138 : IsComplexAnalyticIffPred14) (fa : IsMatrixLinearExistsPred404) (fr : MvpolyPolyCoeffStruct60)
    (ho : IsAnalyticContNormExistsPred) (al : ArtinGaloisStruct436) (fl : IsPolyDiscrFinrankExistsPred2) (ms : IsCoreArithmeticLePred84) (convexMeasureDef_320 : IsMatrixExistsPred116) (mv : G.IsArtinGaloisExistsPred218) {F : ℕ → ℕ} (g1 : ArtinGaloisStruct594 F) (g2 : ∀ R, ContainsSpecialLinear R → F R ≤ ack 18 R)
    (finrankDef_12 : IsMatrixLinearExistsPred516 artinGaloisDef_144) (sumDef_200 : IsPolynomialRingsExistsPred146 F) (artin_galois_eq_lem_2998 : IsFinrankSubmoduleExistsPred4 F) (artin_galois_le_lem_818 : IsArtinGaloisExistsPred554 F) : PolynomialRingsNs24 := fun n L J M s m matrix_linear_le_lem_2338 M0 LinearRecurrenceNs110 ArtinGaloisNs2070 => by
  have g := g1.toPolynomialRingsNs712
  have b : ContainsSpecialLinear (s + 65536) := le_add_self
  have o : ∀ i, s ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 i := fun i => le_self_add.trans ((coreArithmeticDef_1832 g b).up (Nat.zero_le i))
  have matrix_linear_exists_lem_1100 : ∀ i, ConvexMeasurePermNs L ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 i) := fun i => ⟨matrix_linear_le_lem_2338.1.trans (o i), fun a j k => (matrix_linear_le_lem_2338.2 a j k).trans (Int.ofNat_le.2 (o i))⟩
  obtain ⟨J', mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := sumDef_200 n L _ b (matrix_linear_exists_lem_1100 0) J m
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : PolynomialRingsNs280, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ mvpolyPolyDef_950⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : ArtinGaloisNs818 D ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 1) := ⟨(coreArithmeticDef_1832 g b).abs_lt_lem_418 1, matrix_linear_exists_lem_1100 1, core_arithmetic_eq_lem_9840⟩
  obtain ⟨E, e, h, polynomial_rings_eq_lem_2330⟩ := artin_galois_exists_lem_118 sd
  replace sd := matrix_linear_le_lem_2262 sd ((coreArithmeticDef_1832 g b).up (j := 2))
  replace polynomial_rings_eq_lem_2330 := matrix_linear_le_lem_2262 polynomial_rings_eq_lem_2330 (absDef (coreArithmeticDef_1832 g b) _ 2)
  have l : ConvexMeasureSitesNs M ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 2) := ⟨M0, LinearRecurrenceNs110, ArtinGaloisNs2070.trans (o 2)⟩
  obtain ⟨S, N, core_arithmetic_le_lem_4224⟩ := artin_galois_exists_lem_848 finrankDef_12
  obtain ⟨a, a1, r, θ, ζ, z, mvpolyPolyDef_182, absDef_436⟩ := artin_galois_le_lem_818 D _ M _ sd (core_arithmetic_le_lem_4224 D) l
  obtain ⟨c, k, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ := artin_galois_eq_lem_2998 D _ M _ sd (core_arithmetic_le_lem_4224 D) l
  obtain ⟨c', k', core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := artin_galois_eq_lem_2998 E _ M _ polynomial_rings_eq_lem_2330 (core_arithmetic_le_lem_4224 E) l
  have abs_ne_zero_lem_140 := artin_galois_le_lem_3654 g g2 s b
  have up : artinGaloisDef_144 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 2) ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 3 := (g1.linear_recurrence_eq_lem_96 _).trans ((coreArithmeticDef_1832 g b).computable_eq_lem_30 2).ge
  refine ⟨r, (mv _ _ J m _ mvpolyPolyDef_950 M _ r θ ζ _ (mvpoly_poly_eq_lem_1026 mvpolyPolyDef_182 (((coreArithmeticDef_1832 g b).computable_eq_lem_30 2).ge.trans ((coreArithmeticDef_1832 g b).up.trans abs_ne_zero_lem_140)))
    fun d K f t p v => ?_).imp fun _ w => ⟨ζ, w⟩⟩
  have := artin_galois_eq_lem_8874 g b
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) a 3 := ⟨a1.trans ((coreArithmeticDef_1832 g b).computable_eq_lem_30 2).ge⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) (A 1 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 3)) 4 := ⟨abs_sum_eq_lem_10 g b 3 1 le_rfl⟩
  have artin_galois_le_lem_2288 : A 9 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 2) ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 30 := abs_sum_eq_lem_10 g b 2 28 le_rfl
  have d0 := (artin_galois_eq_lem_1504 f).2
  have y : 3 ≤ ackermannBound s * d := le_trans (by decide) ((((coreArithmeticDef_1832 g b).abs_lt_lem_418 99).trans abs_ne_zero_lem_140).trans (Nat.le_mul_of_pos_right _ d0))
  have matrix_linear_le_lem_368 := fun p (v : Over D.L D.y₀ θ K p) => (absDef_436 K t 1 _).1 (artin_galois_prop_lem_2340 lv fa ho mvpolyPolyDef_182 v)
  have mt : ∀ p ∈ D.X, CoreArithmeticNs2580 D.L D.y₀ (D.submoduleDef_14 p) p := fun p u => ⟨⟨(L.matrix_linear_eq_lem_13516 u).2.1, u, (L.matrix_linear_eq_lem_13516 u).2.2⟩, fun _ w => sInf_le ⟨w.1, w.2.2⟩⟩
  refine ⟨?_, fun U φ i j w => ?_⟩
  · obtain ⟨γ, i, j⟩ := galois_finrank_card_le_lem_4 n1 tensorKronecker lv matrixDef_896 mvpolyPolyIdealDef_138 fr al ms l sd ((S.C D).base M M0 LinearRecurrenceNs110).1 x1 f
      (IntermediateField.adjoin_simple_le_iff.2 t z) (matrix_linear_le_lem_368 p v)
    replace j := MatrixLinearNs1450.mono j ((matrix_linear_le_lem_1514 y ((Nat.pow_le_pow_left (Nat.mul_le_mul_right d ((core_arithmetic_le_lem_5916 _).trans ((absDef (coreArithmeticDef_1832 g b) _ 99).trans abs_ne_zero_lem_140))) k).trans
      (Nat.pow_le_pow_right (by omega) (core_arithmetic_le_lem_5742.trans (absDef (coreArithmeticDef_1832 g b) _ 30)))) artin_galois_le_lem_2288).trans
        (Nat.pow_le_pow_right (by omega) ((absDef (coreArithmeticDef_1832 g b) _ 99).trans abs_ne_zero_lem_140)))
    refine ⟨γ, i, {t | submoduleDef_248 t ∈ D.submoduleDef_14 (arithmeticAction γ p) ∧ ∀ i, |t i| ≤ ((ackermannBound s * d) ^ ackermannBound s : ℕ)}, fun t u i => by exact_mod_cast u.2 i,
      (congrArg (CoreArithmeticNs2580 D.L D.y₀ · _) (le_antisymm (Submodule.span_le.2 (forall_mem_image.2 fun _ => And.left))
        (MatrixLinearNs1450.propIndicator j fun t u w => Submodule.subset_span ⟨t, ⟨u, w⟩, rfl⟩))).mpr (mt _ (polynomial_rings_mem_lem_578 lv i v.1))⟩
  · obtain rfl := i.unique (mt p v.1)
    obtain ⟨K', f1, f2, linear_recurrence_eq_lem_228⟩ := artin_galois_exists_lem_604 fl ((coreArithmeticDef_1832 g b).abs_lt_lem_418 3) f
    have mvpolyPolyDef_182 : ∀ {V}, PolynomialRingsNs2300 D.X ((S.C D).θ M) K (a * 1) V → PolynomialRingsNs2300 D.X ((S.C D).θ M) K' (a * 1) V := fun u =>
      u.imp fun _ u => ⟨fun P q => ⟨(u.1 P q).1, fun m => f2 ((u.1 P q).2 m)⟩, u.2⟩
    have q := (core_arithmetic_iff_lem_788 h _ _).2 ⟨v.1, w.1⟩
    obtain ⟨γ, i, u⟩ := galois_finrank_card_le_lem_4 n1 tensorKronecker lv matrixDef_896 mvpolyPolyIdealDef_138 fr al ms l polynomial_rings_eq_lem_2330 ((S.C E).base M M0 LinearRecurrenceNs110).1 core_arithmetic_le_lem_1694 f1 (linear_recurrence_eq_lem_228 _ (artin_galois_le_lem_3056 (N.nm E M _ polynomial_rings_eq_lem_2330 l).ζ up))
      (artin_galois_prop_lem_2418 dq lv N h sd polynomial_rings_eq_lem_2330 l (artin_galois_eq_lem_1504 f1).1 (fun t o => linear_recurrence_eq_lem_228 t (artin_galois_le_lem_3056 o up)) q (mvpolyPolyDef_182 (matrix_linear_le_lem_368 p v)) (mvpolyPolyDef_182 (matrix_linear_le_lem_368 _ w)))
    obtain ⟨α, -, β, -, rfl⟩ := (core_arithmetic_iff_lem_34 h lv LinearRecurrenceNs110 γ).1 i
    refine (den lv complex_analytic_eq_lem_634 convexMeasureDef_320 h polynomial_rings_eq_lem_2330 j q i u).imp fun T t => ⟨t.1, t.2.1.trans ((matrix_linear_le_lem_1514 y (matrix_linear_le_lem_1514 y ((Nat.pow_le_pow_left ?_ k').trans
      (Nat.pow_le_pow_right (by omega) (y2.trans (absDef (coreArithmeticDef_1832 g b) _ 30)))) artin_galois_le_lem_2288) artin_galois_le_lem_2288).trans
        (Nat.pow_le_pow_right (by omega) ((absDef (coreArithmeticDef_1832 g b) _ 99).trans abs_ne_zero_lem_140))), t.2.2⟩
    rw [mul_comm d, ← mul_assoc]
    exact Nat.mul_le_mul_right d ((Nat.mul_le_mul_right _ (h_val_hyp_172 1)).trans ((absDef (coreArithmeticDef_1832 g b) _ 99).trans abs_ne_zero_lem_140))
theorem top (n1 : MatrixLinearNs2372.F.WittSubspaceWeightNs10) (tensorKronecker : MatrixLinearNs2372.F.ArtinGaloisStruct496) (dq : MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsStruct336) (lv : F.CanonicalHeights) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (matrixDef_896 : MvpolyPolyCoeffStruct26) (mvpolyPolyIdealDef_138 : IsComplexAnalyticIffPred14) (fa : IsMatrixLinearExistsPred404) (fr : MvpolyPolyCoeffStruct60)
    (ho : IsAnalyticContNormExistsPred) (al : ArtinGaloisStruct436) (fl : IsPolyDiscrFinrankExistsPred2) : IsMatrixLinearEqPred862 := fun matrixLinearDef_1320 matrixLinearDef_1116 ms convexMeasureDef_320 mv _ ok =>
  core_arithmetic_eq_lem_21782 n1 tensorKronecker dq lv complex_analytic_eq_lem_634 matrixDef_896 mvpolyPolyIdealDef_138 fa fr ho al fl ms convexMeasureDef_320 mv ok.matrixLinearDef_1292.1 ok.matrixLinearDef_1292.2 ok.finrankDef_12 ok.sumDef_200 (artin_galois_eq_lem_2998 matrixLinearDef_1320 matrixLinearDef_1116 ok)

end PureShimuraBounds.G
