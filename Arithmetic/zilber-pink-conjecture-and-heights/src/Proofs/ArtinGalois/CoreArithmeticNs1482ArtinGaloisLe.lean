import Proofs.PolynomialRings.UMvpolyPolyCard
import Proofs.PolynomialRings.UPolynomialRingsEq
import Proofs.ArtinGalois.FArtinGaloisLePart2

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PureShimuraBounds.U.CoreArithmeticNs1482
open PureShimura PureShimura.AbelianHeightsNs16 Matrix MvPolynomial PureShimuraBounds.K Set
open CoreArithmeticNs1418 (PolynomialRingsNs2300 PolynomialRingsNs232)
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218 ArtinGaloisNs4)
variable {D E : PolynomialRingsNs280} {j R R' : ℕ} {e : Fin j × Fin D.n ≃ Fin E.n}

theorem artin_galois_le_lem_3056 {K : Type} [CommRing K] {z : K} (h : PolynomialRingsNs410 R z) (l : R ≤ R') : PolynomialRingsNs410 R' z :=
  h.imp fun _ p => ⟨p.1, p.2.1.trans l, fun i => (p.2.2.1 i).trans (Int.ofNat_le.2 l), p.2.2.2⟩
theorem matrix_linear_le_lem_2262 (h : ArtinGaloisNs818 D R) (l : R ≤ R') : ArtinGaloisNs818 D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun i => artin_galois_le_lem_3056 (h.2.2 i) l⟩
theorem artin_galois_le_lem_174 {K : Type} [CommRing K] (b : ContainsSpecialLinear R) {z : K} (h : z * z = z) : PolynomialRingsNs410 R z := by
  have : (2 : ℤ) ≤ R := by exact_mod_cast le_trans (by decide) b
  refine ⟨.X ^ 2 - .X, fun e => by simpa [Polynomial.coeff_X] using congrArg (·.coeff 2) e,
    le_trans (by compute_degree) (Int.ofNat_le.1 this), fun i => ?_, by simp [sq, h]⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X, abs_le]
  split_ifs <;> omega
theorem artin_galois_le_lem_2648 (R : ℕ) : R ≤ artinGaloisDef_144 R := (lt_ack_right _ R).le
theorem artin_galois_eq_lem_6336 {α : Type} (z : IsPolynomialRingsEqPred490 E.n α) : (matrixLinearDef_486 e fun i a => z (e (i, a))) = z := funext fun k => congrArg z (e.apply_symm_apply k)
theorem matrix_eq_lem_1832 {α : Type} (p : Fin j → IsPolynomialRingsEqPred490 D.n α) (i) : (fun a => matrixLinearDef_486 e p (e (i, a))) = p i := funext fun a => by
  simp only [matrixLinearDef_486, Equiv.symm_apply_apply]
variable (e) in
def idealSumDef (i : Fin j) : Matrix (Fin D.n) (Fin E.n) ℚ := of fun a k => if e (i, a) = k then 1 else 0
theorem artin_galois_eq_lem_10352 (h : PolynomialRingsNs922 e) (i) : MatrixLinearNs898 E D (idealSumDef e i) 0 ∧ ∀ z, submoduleMatrixMatrixDef_2 (idealSumDef e i) *ᵥ z + 0 = fun a => z (e (i, a)) := by
  have k : ∀ z, idealSumDef e i *ᵥ z = fun a => z (e (i, a)) := fun z => funext fun a => by simp [idealSumDef, mulVec, dotProduct]
  have k' : ∀ z, submoduleMatrixMatrixDef_2 (idealSumDef e i) *ᵥ z + 0 = fun a => z (e (i, a)) := fun z => funext fun a => by
    simp [idealSumDef, submoduleMatrixMatrixDef_2, mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ)]
  refine ⟨⟨fun x => ext_iff_mulVec.2 fun y => ?_, ⟨by simp [ad], ?_⟩, fun z u => k' z ▸ (h.2.1 _).1 ((artin_galois_eq_lem_6336 z).symm ▸ u) i⟩, k'⟩
  · have := h.1 ℚ (fun i a => x (e (i, a))) fun i a => y (e (i, a))
    rw [artin_galois_eq_lem_6336, artin_galois_eq_lem_6336] at this
    rw [← mulVec_mulVec, ← mulVec_mulVec, this, k, k, k, matrix_eq_lem_1832]
  · refine Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_
    rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨(WittSubspaceNs26.submodule_eq_zero_lem_40 (ArtinGaloisStruct12 D)).2.1, zero_mem _⟩ : D.submoduleDef_14 0 ≤ ⊥) u), mulVec_zero]
theorem matrixLinearDef_440 (matrixMatrixDef_114 : IsPolynomialRingsEqPred1502) (h_eq_hyp_4306 : IsPolynomialRingsIffPred18) {S : WittSubspaceNs1120} (N : ExplicitInequalities artinGaloisDef_144 S) (h : PolynomialRingsNs922 e) (d : ArtinGaloisNs818 D R) (d' : ArtinGaloisNs818 E R) (ideal_zmod_eventually_lem : 0 < j) (l : j ≤ artinGaloisDef_144 R) :
    IsArtinGaloisEqPred1512 (A 27 (artinGaloisDef_144 R)) (IsPolynomialRingsExistsPred280 E.X ((S.C E).θ 3) (sumDef_8 e ((S.C D).θ 3))) := by
  have lv : ConvexMeasureSitesNs 3 R := ⟨three_pos, dvd_rfl, le_trans (by decide) d.1⟩
  have B := ((S.C D).base 3 three_pos dvd_rfl).1
  have B' := ((S.C E).base 3 three_pos dvd_rfl).1
  have := prod_eq_lem_90 (d.1.trans (artin_galois_le_lem_2648 R)) ((Fintype.card_fin _).trans_le (N.nm E 3 R d' lv).r)
    ((Fintype.card_fin _).trans_le (N.nm D 3 R d lv).r) matrixMatrixDef_114 l fun i => N.matrixLinearDef_1292 E D (idealSumDef e i) 0 3 3 R d' d lv lv
      (fun a k => artin_galois_le_lem_174 d.1 (by simp only [idealSumDef, of_apply]; split_ifs <;> simp)) (fun _ => artin_galois_le_lem_174 d.1 (mul_zero (0 : ℝ))) (artin_galois_eq_lem_10352 h i).1
  simp only [(artin_galois_eq_lem_10352 h _).2] at this
  refine (congrArg (IsArtinGaloisEqPred1512 _) (funext fun p => propext ?_)).mpr this
  refine ⟨fun ⟨y, u, s, t, s0, t0, o⟩ => ⟨t, t0, _, fun i => ⟨y, u, s, 1, s0, one_ne_zero, Prod.ext (congrArg Prod.fst o :)
    (one_smul _ _).symm⟩, congrFun (congrArg Prod.snd o :)⟩, fun ⟨t, t0, u, g, o⟩ => ?_⟩
  choose y m s s' s0 t' q using g
  have x := fun i => (h.2.1 _).1 ((artin_galois_eq_lem_6336 (y i)).symm ▸ m i)
  choose a a0 r using fun i => show ConvexMeasureNs1122 ((S.C D).θ 3 fun a => y ⟨0, ideal_zmod_eventually_lem⟩ (e (i, a))) ((S.C D).θ 3 fun a => y i (e (i, a))) from
    let ⟨γ, g, k⟩ := (B'.sep _ (m ⟨0, ideal_zmod_eventually_lem⟩) _ (m i)).1 ⟨(s i)⁻¹ * s ⟨0, ideal_zmod_eventually_lem⟩, mul_ne_zero (inv_ne_zero (s0 i)) (s0 _), by
      rw [mul_smul, eq_inv_smul_iff₀ (s0 i)]
      exact (congrArg Prod.fst (q i) :).symm.trans (congrArg Prod.fst (q ⟨0, ideal_zmod_eventually_lem⟩) :)⟩
    let ⟨β, c, _, w, z⟩ := ((h_eq_hyp_4306 D E j e (S.C D) h).2.2.2 _ _).1 ⟨γ, g, _, (artin_galois_eq_lem_6336 _).symm, (artin_galois_eq_lem_6336 _).trans k⟩ i
    (B.sep _ (x _ i) _ (x i i)).2 ⟨β, c, w ▸ z⟩
  refine ⟨_, m ⟨0, ideal_zmod_eventually_lem⟩, _, t * ∏ i, s' i * a i, s0 ⟨0, ideal_zmod_eventually_lem⟩, mul_ne_zero t0 (Finset.prod_ne_zero_iff.2 fun i _ =>
    mul_ne_zero (t' i) (a0 i)), Prod.ext (congrArg Prod.fst (q ⟨0, ideal_zmod_eventually_lem⟩) :) (funext fun c => (o c).trans ?_)⟩
  simp only [show ∀ i, u i = _ from fun i => (congrArg Prod.snd (q i) :), r, sumDef_8, Pi.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, mul_assoc]
theorem abs_sum_eq_lem_10 {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) (b : ContainsSpecialLinear R) (i n : ℕ) {k x : ℕ} (h : x ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 i) (l : k ≤ 9 * n := by omega) :
    A k x ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 (n + i) :=
  (core_arithmetic_le_lem_2526 g l x).trans ((g.mono.iterate n h).trans_eq (Function.iterate_add_apply F n i R).symm)

theorem artin_galois_prop_lem_1746 {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) (b : ContainsSpecialLinear R) (k x i j : ℕ) [CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) k i] [CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) x j] :
    CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) (absDef_436 k x) (1 + (max j i + 1)) :=
  ⟨(abs_le_lem_734 k x).trans ((ack_le_ack (by omega) le_rfl).trans (abs_sum_eq_lem_10 g b _ 1 (k := 1) (absDef _ _ _ le_rfl)))⟩
theorem artin_galois_eq_lem_8874 {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) (b : ContainsSpecialLinear R) (n x i : ℕ) [CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) x i] : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) (F^[n] x) (n + i) :=
  ⟨(g.mono.iterate n (absDef (coreArithmeticDef_1832 g b) x i le_rfl)).trans_eq (Function.iterate_add_apply F n i R).symm⟩
def IsFinrankSubmoduleExistsPred4 (F : ℕ → ℕ) : Prop := IsSubmodulePropPred4 fun D C M R => ∃ c k, PureShimuraBounds.F.IsNcardAbsExistsPred28 D M (C.θ M) (C.ζ M) c k ∧ k ≤ F^[9] R ∧
  ∀ δ, c δ 1 ≤ F^[19] (δ + R)
theorem artin_galois_eq_lem_2998 (matrixLinearDef_1320 : PureShimuraBounds.F.IsArtinGaloisLtPred6) (matrixLinearDef_1116 : PureShimuraBounds.F.IsMvpolyPolyTotDegExistsPred28) {F : ℕ → ℕ} (ok : ArtinGaloisStruct214 F) : IsFinrankSubmoduleExistsPred4 F := fun D C M R sd core_arithmetic_le_lem_4224 l => by
  obtain ⟨S, N, rfl, -⟩ := core_arithmetic_le_lem_4224.matrix_linear_ne_zero_lem_22 core_arithmetic_le_lem_4224
  obtain ⟨B, al⟩ := (S.C D).base M l.1 l.2.1
  have g := ok.matrixLinearDef_1292.1.toPolynomialRingsNs712
  refine ⟨_, _, matrixLinearDef_1116 D M _ _ _ l.1 l.2.1 B _ _ _ al (matrixLinearDef_1320 S D M l.1 l.2.1 _ (IntermediateField.mem_adjoin_simple_self ℚ _))
    (ok.matrix_linear_eq_lem_14106 D _ M R sd core_arithmetic_le_lem_4224 l) (ok.artinGaloisDef_132 D _ M R sd core_arithmetic_le_lem_4224 l) (le_trans (by decide) ((coreArithmeticDef_1832 g sd.1).abs_lt_lem_418 1))
    ((Fintype.card_fin _).trans_le ((N.nm D M R sd l).r.trans (ok.matrixLinearDef_1292.1.linear_recurrence_eq_lem_96 R))), ?_, fun δ => ?_⟩
  · have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g sd.1) (F R) 1 := ⟨le_rfl⟩
    exact absDef (coreArithmeticDef_1832 g sd.1) _ 9
  · have b : ContainsSpecialLinear (δ + R) := sd.1.trans le_add_self
    have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) (F R) 1 := ⟨g.mono le_add_self⟩
    have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) δ 0 := ⟨le_self_add⟩
    have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) D.n 0 := ⟨sd.2.1.1.trans le_add_self⟩
    have := artin_galois_prop_lem_1746 g b
    simp only [deriv_dvd_lem]
    exact absDef (coreArithmeticDef_1832 g b) _ 19

theorem artin_galois_eq_lem_2994 (fx : CoreArithmeticNs1418.SchemesCurvesNs450) (dq : MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsStruct336) (lv : F.CanonicalHeights) (matrixDef_896 : MvpolyPolyCoeffStruct26) (mvpolyPolyIdealDef_138 : IsComplexAnalyticIffPred14) (fr : MvpolyPolyCoeffStruct60) (polyIdealPrimeDef : CardStruct106) (matrixMatrixDef_114 : IsPolynomialRingsEqPred1502) (fl : IsPolyDiscrFinrankExistsPred2)
    (tensorPower : ArtinGaloisNs444) (h_eq_hyp_4306 : IsPolynomialRingsIffPred18) (par : MvpolyPolyCardStruct36) (key : PolynomialRingsNs954) {F : ℕ → ℕ} (g1 : ArtinGaloisStruct594 F) (artin_galois_eq_lem_2998 : IsFinrankSubmoduleExistsPred4 F) (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) (R : ℕ) (sd : ArtinGaloisNs818 D R)
    (core_arithmetic_le_lem_4224 : ArtinGaloisNs452 C) : IsMvpolyPolyExistsPred126 D (C.θ 3) fun d => IsCombinatoricsGraphLePred60 F (d + R) := fun d V v dg => by
  classical
  obtain ⟨finrankDef_12, rfl⟩ := core_arithmetic_le_lem_4224
  have N := finrankDef_12.choose_spec
  have core_arithmetic_le_lem_4224 : ∀ E, ArtinGaloisNs452 (finrankDef_12.choose.C E) := fun E => ⟨finrankDef_12, rfl⟩
  generalize finrankDef_12.choose = S at *
  have g := g1.toPolynomialRingsNs712
  have b : ContainsSpecialLinear (d + R) := sd.1.trans le_add_self
  have up : ∀ i {x}, x ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 i → artinGaloisDef_144 x ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 (i + 1) := fun i x l =>
    (g1.linear_recurrence_eq_lem_96 x).trans ((g.mono l).trans ((coreArithmeticDef_1832 g b).computable_eq_lem_30 i).ge)
  have core_arithmetic_le_lem_1308 : ∀ i, ConvexMeasureSitesNs 3 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 i) := fun i => ⟨three_pos, dvd_rfl, le_trans (by decide) ((coreArithmeticDef_1832 g b).abs_lt_lem_418 i)⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) d 0 := ⟨le_self_add⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) R 0 := ⟨le_add_self⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) D.n 0 := ⟨sd.2.1.1.trans le_add_self⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) ((S.C D).r 3) 1 := ⟨(N.nm D 3 _ (matrix_linear_le_lem_2262 sd le_add_self) (core_arithmetic_le_lem_1308 0)).r.trans (up 0 le_rfl)⟩
  have := artin_galois_eq_lem_8874 g b
  obtain ⟨j, hj⟩ : ∃ j, j = core_arithmetic_le_lem_90 (Fintype.card (Fin ((S.C D).r 3))) d + D.n + 1 := ⟨_, rfl⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) j 8 := ⟨by rw [hj, core_arithmetic_le_lem_90]; exact absDef _ _ _⟩
  obtain ⟨E, e, h, polynomial_rings_eq_lem_2330⟩ := tensorPower D j
  replace polynomial_rings_eq_lem_2330 := matrix_linear_le_lem_2262 (polynomial_rings_eq_lem_2330 _ (matrix_linear_le_lem_2262 sd (absDef (coreArithmeticDef_1832 g b) R 8)) (absDef _ _ _)) (absDef (coreArithmeticDef_1832 g b) _ 9)
  have ne := N.nm E 3 _ polynomial_rings_eq_lem_2330 (core_arithmetic_le_lem_1308 9)
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) ((S.C E).r 3) 10 := ⟨ne.r.trans (up 9 le_rfl)⟩
  have G : ∀ i, 14 ≤ i → IsArtinGaloisEqPred1512 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 i) (IsPolynomialRingsExistsPred280 E.X ((S.C E).θ 3) (sumDef_8 e ((S.C D).θ 3))) := fun i l => P.matrix_linear_eq_lem_5486
    (matrixLinearDef_440 matrixMatrixDef_114 h_eq_hyp_4306 N h (matrix_linear_le_lem_2262 sd (absDef _ _ _)) polynomial_rings_eq_lem_2330 (by omega) ((absDef (coreArithmeticDef_1832 g b) j 9).trans (artin_galois_le_lem_2648 _)))
      ((abs_sum_eq_lem_10 g b 10 3 (up 9 le_rfl)).trans ((coreArithmeticDef_1832 g b).up (by omega)))
  obtain ⟨⟨𝒯, m⟩, -, cl, -⟩ := h_eq_hyp_4306 D E j e (S.C D) h
  have B := ((S.C E).base 3 three_pos dvd_rfl).1
  have c1 := fun W => (matrixDef_896 E 3 _ _ _ three_pos dvd_rfl B W).trans (cl W)
  have matrix_linear_eq_lem_9940 : E.core_arithmetic_eq_of_matrix_lem_476 3 ≤ E.core_arithmetic_eq_of_matrix_lem_476 1 := fun _ u => matrix_linear_iff_lem_886 lv (polynomial_rings_eq_lem_90 lv u)
  have c2 : Closed2 E.L E.y₀ (E.core_arithmetic_eq_of_matrix_lem_476 3) = MatrixLinearNs2372.F.Closed2 E.X (polynomial_rings_iff_lem_218 (sumDef_8 e ((S.C D).θ 3))) := funext fun W => propext
    ((fr E _ matrix_linear_eq_lem_9940 W).trans (((mvpolyPolyIdealDef_138 E _ matrix_linear_eq_lem_9940).2.1 W).trans (cl W)))
  choose P k p0 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 p1 p2 using par (Fin ((S.C D).r 3)) (matrixLinearDef_510 D ((S.C D).θ 3) V) d j _ ((coreArithmeticDef_1832 g b).abs_lt_lem_418 8) (absDef _ _ _) (absDef _ _ _) (absDef _ _ _)
  have matrix_linear_mem_lem_1776 : PolynomialRingsNs2300 E.X (sumDef_8 e ((S.C D).θ 3)) univ ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 15) {z ∈ E.X | ∀ c, eval (sumDef_8 e ((S.C D).θ 3) z ∘ c) (P c) = 0} :=
    ⟨range fun c => rename c (P c), forall_mem_range.2 fun c => ⟨⟨k c, (linear_recurrence_eq_lem_486 c).trans (abs_sum_eq_lem_10 g b 10 5 (absDef _ _ _)),
      (linear_recurrence_eq_lem_500 c).rename_isHomogeneous⟩, fun _ => trivial⟩, by simp only [forall_mem_range, eval_rename]⟩
  obtain ⟨K, f1, f2, linear_recurrence_eq_lem_228⟩ := artin_galois_exists_lem_846 fl ((coreArithmeticDef_1832 g b).abs_lt_lem_418 14)
  have matrix_linear_ne_zero_lem_38 := artin_galois_prop_lem_1200 dq f2 (mvpoly_poly_tot_deg_le_lem_20 ((coreArithmeticDef_1832 g b).abs_lt_lem_418 15) (absDef _ _ _) (absDef _ _ _) polyIdealPrimeDef matrixMatrixDef_114 (PureShimuraBounds.K.P.matrix_linear_eq_lem_5486 (card_eq_lem_490 ((coreArithmeticDef_1832 g b).abs_lt_lem_418 14) (absDef _ _ _)
    (absDef _ _ _) (G 14 le_rfl)) (abs_sum_eq_lem_10 g b 14 1 le_rfl)) matrix_linear_mem_lem_1776 ((c1 _).2 (artin_galois_exists_lem_690 matrix_linear_mem_lem_1776).1)) fun σ f y u => by
    obtain ⟨y', a, -, -, t, -, o⟩ := artin_galois_exists_lem_976 (G 14 le_rfl) (fun z w => f z (linear_recurrence_eq_lem_228 z w)) u.1
    refine ⟨y', u, ⟨a.2.1, fun c => ?_⟩, a.2.2⟩
    have := (map_eval σ.toRingHom _ (P c)).symm.trans ((congrArg _ (u.2 c)).trans (map_zero _))
    rw [show map σ.toRingHom (P c) = P c from MvPolynomial.ext _ _ fun n => (coeff_map _ _ _).trans
      (p1 c σ (fun z w => f z (linear_recurrence_eq_lem_228 z (artin_galois_le_lem_3056 w (abs_sum_eq_lem_10 g b 9 5 (absDef _ _ _))))) n)] at this
    rw [o]
    exact (polynomial_rings_eq_of_mvpoly_poly_lem_856 (linear_recurrence_eq_lem_500 c) t _).trans (mul_eq_zero_of_right _ this)
  obtain ⟨c, _, artin_galois_eq_lem_2998, -, core_arithmetic_le_lem_5742⟩ := artin_galois_eq_lem_2998 E _ 3 _ polynomial_rings_eq_lem_2330 (core_arithmetic_le_lem_4224 E) (core_arithmetic_le_lem_1308 9)
  obtain ⟨abelianHeightsDef_260, ω, complexAnalyticDef_38, complexAnalyticDef_128, complexAnalyticDef_66⟩ := (artin_galois_eq_lem_2998 _ le_rfl matrix_linear_eq_lem_9940 _ (c2 ▸ (artin_galois_exists_lem_690 matrix_linear_mem_lem_1776).1)).2 _ _ 1 K one_pos f1
    (linear_recurrence_eq_lem_228 _ (artin_galois_le_lem_3056 ne.ζ ((up 9 le_rfl).trans (coreArithmeticDef_1832 g b).up))) matrix_linear_ne_zero_lem_38
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) (A 27 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 15)) 18 := ⟨abs_sum_eq_lem_10 g b 15 3 le_rfl⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) (A 1 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 14)) 15 := ⟨abs_sum_eq_lem_10 g b 14 1 le_rfl⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) (A 27 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 40)) 43 := ⟨abs_sum_eq_lem_10 g b 40 3 le_rfl⟩
  simp only [Nat.cast_one, div_one, Real.rpow_one, ← Nat.cast_mul, Nat.cast_le] at complexAnalyticDef_38
  replace complexAnalyticDef_38 := complexAnalyticDef_38.trans ((Nat.mul_le_mul_right _ (core_arithmetic_le_lem_5742 _)).trans (absDef (coreArithmeticDef_1832 g b) _ 40))
  unfold Comp2 Optimal defect dim chains_2 Subvariety at complexAnalyticDef_66
  unfold Optimal defect dim chains_2 Subvariety at abelianHeightsDef_260 complexAnalyticDef_128
  rw [c2] at abelianHeightsDef_260 complexAnalyticDef_128 complexAnalyticDef_66
  obtain ⟨Θ, t1, t2⟩ := key D E j e (S.C D) h _ ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 55) V _ ((coreArithmeticDef_1832 g b).abs_lt_lem_418 55) (absDef _ _ _) (hj ▸ Nat.lt_succ_self _) v (artin_galois_exists_lem_690 matrix_linear_mem_lem_1776).1
    (fun q u => ⟨(h.2.1 q).2 fun i => CoreArithmeticNs192.PolynomialRingsNs1144.core_arithmetic_subset_lem_24 v.1 (u i), fun c => by
      simpa only [sumDef_8, matrix_eq_lem_1832, Function.comp_def] using
        p2 c _ _ _ _ V ((S.C D).base 3 three_pos dvd_rfl).1.model v rfl dg q u⟩)
    (fun W l w => PureShimuraBounds.F.artin_galois_le_lem_2368 ⟨fx.val_fld_3218, fx.val_fld_6430, fx.val_fld_2068, fx.val_fld_1576, fx.val_fld_1230, fx.val_fld_4112, fx.val_fld_2810, fx.val_fld_3504, fx.val_fld_6206, fx.val_fld_4468, fx.val_fld_460⟩ m w
      fun c => ⟨P c, k c, p0 c, linear_recurrence_eq_lem_500 c, fun y u => (l u).2 c⟩)
    ⟨abelianHeightsDef_260, Nat.cast_le.2 (complexAnalyticDef_128.trans (complexAnalyticDef_38.trans (coreArithmeticDef_1832 g b).up)), fun W w c => by
      obtain ⟨⟨Z, core_arithmetic_le_lem_1694, y2⟩, -⟩ := complexAnalyticDef_66 W w
      obtain ⟨Q, q⟩ := (ArtinGaloisNs298.A.computable_eq_lem_1272 fx m (δ := (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 45) (mvpoly_poly_exists_lem_76 ((coreArithmeticDef_1832 g b).abs_lt_lem_418 15) (absDef _ _ _) (absDef _ _ _) polyIdealPrimeDef matrixMatrixDef_114 (G 15 (by omega)) m)
        (absDef _ _ _) (absDef _ _ _) (ArtinGaloisNs298.A.tensor_liouville_le_lem_94 (mvpoly_poly_tot_deg_le_lem_20 ((coreArithmeticDef_1832 g b).abs_lt_lem_418 40) (absDef _ _ _) (absDef _ _ _) polyIdealPrimeDef matrixMatrixDef_114 (G 40 (by omega))
          (ArtinGaloisNs298.A.tensor_liouville_le_lem_94 (artin_galois_exists_lem_690 core_arithmetic_le_lem_1694).2 complexAnalyticDef_38) ((c1 Z).1 (artin_galois_exists_lem_690 core_arithmetic_le_lem_1694).1)) (absDef _ _ _))).2 W y2 c
      exact ⟨_, Q, Nat.cast_le.2 (by rw [ArtinGaloisNs298.A.IsCoreArithmeticLePred110]; exact absDef _ _ _), q⟩⟩
  exact ⟨Θ, matrix_linear_prop_lem_1856 t1 (abs_sum_eq_lem_10 g b 55 44 le_rfl), t2⟩
theorem artin_galois_prop_lem_1194 (fx : CoreArithmeticNs1418.SchemesCurvesNs450) (dq : MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsStruct336) (lv : F.CanonicalHeights) (matrixDef_896 : MvpolyPolyCoeffStruct26) (mvpolyPolyIdealDef_138 : IsComplexAnalyticIffPred14) (fr : MvpolyPolyCoeffStruct60) (polyIdealPrimeDef : CardStruct106) (matrixMatrixDef_114 : IsPolynomialRingsEqPred1502) (fl : IsPolyDiscrFinrankExistsPred2) :
    IsPolynomialRingsEqPred710 := fun tensorPower h_eq_hyp_4306 par key matrixLinearDef_1320 matrixLinearDef_1116 _ ok => artin_galois_eq_lem_2994 fx dq lv matrixDef_896 mvpolyPolyIdealDef_138 fr polyIdealPrimeDef matrixMatrixDef_114 fl tensorPower h_eq_hyp_4306 (polynomial_rings_eq_lem_3690 par) key ok.matrixLinearDef_1292.1 (artin_galois_eq_lem_2998 matrixLinearDef_1320 matrixLinearDef_1116 ok)

end PureShimuraBounds.U.CoreArithmeticNs1482
