import Proofs.ArtinGalois.MatrixLinearNs192CoreArithmeticEq
import Proofs.AbelianHeights.ArtinGaloisNs298Mono
import Proofs.CoreArithmetic.UCoreArithmeticLe

set_option autoImplicit false
namespace OptimalSubvarieties.MatrixLinearNs192
open MatrixLinearNs2372 ArtinGaloisNs298 CoreArithmeticNs1418
open CoreArithmeticNs1418.U (core_arithmetic_le_lem_980)

theorem mvpolyPolyDef_862 {m x k n a : ℕ} (artin_galois_eq_lem_2998 : ContainsSpecialLinear x) (hn : U.A m x k n) (h : U.A m x k a) : U.A m x (k + 3) (E n a) :=
  (U.submodule_le_lem_128 n a).trans (U.A.linearRecurrenceDef artin_galois_eq_lem_2998 (Le.add (Le.coreArithmeticDef_56 h) (Le.mul Le.abelian_heights_le_lem_14 (Le.coreArithmeticDef_56 hn)))).core_arithmetic_le_lem_54
theorem card_prop_lem_92 {m x k g r M : ℕ} (artin_galois_eq_lem_2998 : ContainsSpecialLinear x) (hg : U.A m x k g) (hr : U.A m x k r) (hM : U.A m x k M) :
    U.A m x (k + 2) (Fintype.card (tensorLiouvilleDef_74 g r M)) := (ArtinGaloisNs298.PolynomialRingsNs58.mvpoly_poly_card_exists_lem_20 g r M).trans (U.A.linearRecurrenceDef artin_galois_eq_lem_2998 (Le.mul
      (Le.add (Le.mul (Le.coreArithmeticDef_56 hr) (Le.coreArithmeticDef_56 hr)) Le.abelian_heights_le_lem_14) (Le.pow (Le.coreArithmeticDef_56 hM) (Le.add (Le.coreArithmeticDef_56 hg) (Le.coreArithmeticDef_56 hg)))))

theorem core_arithmetic_prop_lem_934 (lm : ∀ g M, ConvexMeasureSitesNs 7 g M → MatrixLinearNs2280 g M ∧ IsMatrixLinearExistsPred280 g M) (eq : IsMvpolyPolyExistsPred112) (z : IsWittSubspaceEqPred242) (abelianHeightsDef_16 : IsMvpolyPolyIdealEqZeroPred12) (key : PolynomialRingsNs954) {g r M : ℕ} (lv : ConvexMeasureSitesNs 9 g M)
    (e : ℕ) (V : Set (ArtinGaloisNs1088 (g + r))) (hV : LinearRecurrenceNs128 M V) (he : ArtinGaloisNs3186 (co M) (matrixLinearDef_510 M V) e V) : CoreArithmeticNs2354 M (ack 6 (e + (M + r) + 40)) V := by
  have artin_galois_eq_lem_2998 : ContainsSpecialLinear (e + (M + r)) := lv.absProdDef_2.mono (by omega)
  have polynomialRingsDef_390 := lv.core_arithmetic_le_lem_1050
  have coreArithmeticDef_1180 : ∀ {k}, U.A 0 (e + (M + r)) k e := U.A.coreArithmeticDef_56 (by omega)
  have xM : ∀ {k}, U.A 0 (e + (M + r)) k M := U.A.coreArithmeticDef_56 (by omega)
  have coreArithmeticDef_134 : ∀ {k}, U.A 0 (e + (M + r)) k g := U.A.coreArithmeticDef_56 (by omega)
  have matrixLinearDef_1328 : ∀ {k}, U.A 0 (e + (M + r)) k r := U.A.coreArithmeticDef_56 (by omega)
  generalize e + (M + r) = x at artin_galois_eq_lem_2998 coreArithmeticDef_1180 xM coreArithmeticDef_134 matrixLinearDef_1328 ⊢
  have nm : ∀ {k} a, a ≤ 65536 → U.A 0 x k a := fun a h => U.A.coreArithmeticDef_56 (h.trans artin_galois_eq_lem_2998)
  have polynomial_rings_exists_lem_116 : U.A 0 x 2 (Fintype.card (tensorLiouvilleDef_74 g r M)) := card_prop_lem_92 artin_galois_eq_lem_2998 coreArithmeticDef_134 matrixLinearDef_1328 xM
  obtain ⟨j, hj, xj⟩ : ∃ j, core_arithmetic_le_lem_90 (Fintype.card (tensorLiouvilleDef_74 g r M)) e + (g + r) ^ 2 < j ∧ U.A 0 x 4 j :=
    ⟨_, Nat.lt_succ_self _, U.A.linearRecurrenceDef artin_galois_eq_lem_2998 (Le.add (Le.add (Le.mul (Le.coreArithmeticDef_56 polynomial_rings_exists_lem_116) (Le.pow (Le.add (Le.coreArithmeticDef_56 coreArithmeticDef_1180) Le.abelian_heights_le_lem_14)
      (Le.add (Le.coreArithmeticDef_56 polynomial_rings_exists_lem_116) Le.abelian_heights_le_lem_14))) (Le.pow (Le.add (Le.coreArithmeticDef_56 coreArithmeticDef_134) (Le.coreArithmeticDef_56 matrixLinearDef_1328)) Le.abelian_heights_le_lem_14)) (Le.abelian_heights_le_lem_14 (a := 1)))⟩
  have h_step_hyp_58310 : U.A 0 x 6 (g * j) := U.A.linearRecurrenceDef artin_galois_eq_lem_2998 (Le.mul (Le.coreArithmeticDef_56 coreArithmeticDef_134) (Le.coreArithmeticDef_56 xj))
  have xR : U.A 0 x 6 (r * j) := U.A.linearRecurrenceDef artin_galois_eq_lem_2998 (Le.mul (Le.coreArithmeticDef_56 matrixLinearDef_1328) (Le.coreArithmeticDef_56 xj))
  have IsCoreArithmeticLtPred36 : U.A 0 x 8 (g * j + r * j) := U.A.linearRecurrenceDef artin_galois_eq_lem_2998 (Le.add (Le.coreArithmeticDef_56 h_step_hyp_58310) (Le.coreArithmeticDef_56 xR))
  obtain ⟨N, h_step_hyp_48714, d1, sqrtNormIntegralDef⟩ : ∃ N, U.A 0 x 13 N ∧ M ∣ N ∧ ConvexMeasureSitesNs 9 (g * j) N :=
    ⟨M * (E 9 (g * j + 65536)).factorial, U.A.linearRecurrenceDef artin_galois_eq_lem_2998 (Le.mul (Le.coreArithmeticDef_56 xM) (Le.core_arithmetic_eq_lem_178 (Le.coreArithmeticDef_56 (mvpolyPolyDef_862 (k := 8) artin_galois_eq_lem_2998 (nm 9 (by norm_num))
      (U.A.linearRecurrenceDef artin_galois_eq_lem_2998 (Le.add (Le.coreArithmeticDef_56 h_step_hyp_58310) Le.abelian_heights_le_lem_14)))))), dvd_mul_right _ _, Nat.mul_pos lv.1 (Nat.factorial_pos _), dvd_mul_left _ _⟩
  have l1 := lv.discr_finrank_dvd_lem sqrtNormIntegralDef.1 d1
  have core_arithmetic_le_lem_310 : U.A 0 x 16 (E 95 N) := mvpolyPolyDef_862 artin_galois_eq_lem_2998 (nm 95 (by norm_num)) h_step_hyp_48714
  have q := eq g N (l1.mono (by norm_num) le_rfl) r _
    ⟨core_arithmetic_le_lem_310, (U.A.linearRecurrenceDef (k := 14) artin_galois_eq_lem_2998 (Le.add (Le.coreArithmeticDef_56 coreArithmeticDef_134) (Le.coreArithmeticDef_56 matrixLinearDef_1328)) : U.A 0 x 16 _)⟩
  have up : ∀ {a}, U.A 0 x 16 a → a ≤ E 9 (ack (0 + 6) (x + 16)) := fun h => h.trans (core_arithmetic_le_lem_4468 9 _)
  have x0 : U.A 0 x 19 (E 9 (ack (0 + 6) (x + 16))) := mvpolyPolyDef_862 artin_galois_eq_lem_2998 (nm 9 (by norm_num)) le_rfl
  generalize E 9 (ack (0 + 6) (x + 16)) = R at q up x0
  have h_step_hyp_40182 : U.A 0 x 25 (E (700 * ((g * j + r * j) ^ 2 + 3)) (E 3 R)) :=
    mvpolyPolyDef_862 (k := 22) artin_galois_eq_lem_2998 (U.A.linearRecurrenceDef (k := 20) artin_galois_eq_lem_2998 (Le.mul Le.abelian_heights_le_lem_14 (Le.add (Le.pow (Le.coreArithmeticDef_56 IsCoreArithmeticLtPred36.mono) Le.abelian_heights_le_lem_14) Le.abelian_heights_le_lem_14)))
      (mvpolyPolyDef_862 artin_galois_eq_lem_2998 (nm 3 (by norm_num)) x0)
  obtain ⟨Θ, ⟨⟨k, h1, h2⟩, h3⟩, h4⟩ := key g r j M N e R _ V (lm g M (lv.mono (by norm_num) le_rfl)).1
    (lm g M (lv.mono (by norm_num) le_rfl)).2 (lm g N (l1.mono (by norm_num) le_rfl)).1
    (fun i hi => (lm _ N (sqrtNormIntegralDef.mono (by norm_num) (Nat.mul_le_mul_left g hi))).1) d1 (up (nm _ le_rfl)) hj (up xj.mono) (up coreArithmeticDef_1180)
    (up h_step_hyp_48714.mono) (up polynomial_rings_exists_lem_116.mono) (up (card_prop_lem_92 artin_galois_eq_lem_2998 coreArithmeticDef_134 matrixLinearDef_1328 h_step_hyp_48714).mono) (up (card_prop_lem_92 artin_galois_eq_lem_2998 h_step_hyp_58310.mono xR.mono h_step_hyp_48714).mono) q
    ((core_arithmetic_le_lem_4468 3 R).trans (core_arithmetic_le_lem_4468 _ _)) hV he fun w hw => abelianHeightsDef_16 z _ N sqrtNormIntegralDef (lm _ N (sqrtNormIntegralDef.mono (by norm_num) le_rfl)).1 _ w _
      ⟨(up core_arithmetic_le_lem_310).trans (core_arithmetic_le_lem_4468 3 R), (up IsCoreArithmeticLtPred36.mono).trans (core_arithmetic_le_lem_4468 3 R)⟩ (hw.trans (core_arithmetic_le_lem_5820 (by norm_num) R))
  exact ⟨Θ, ⟨⟨k, h1.trans (mvpolyPolyDef_862 artin_galois_eq_lem_2998 (nm 6 (by norm_num)) h_step_hyp_40182).mono, h2⟩, h3⟩, h4⟩

theorem core_arithmetic_eq_lem_14870 (l : coreArithmeticDef_1042) (fb : IsFinrankExistsPred178) (polynomial_rings_eq_lem_4332 : IsPolynomialRingsExistsPred454) : IsPolynomialRingsEqPred956 := by
  intro lm eq dg z abelianHeightsDef_16 key artin_galois_eq_lem_7748 g M lv r δ V hV
  obtain ⟨bM, core_arithmetic_le_lem_1406, s⟩ := polynomial_rings_eq_lem_4332 g M lv
  have polynomialRingsDef_390 := lv.core_arithmetic_le_lem_1050
  have artin_galois_eq_lem_2998 : ContainsSpecialLinear (M + r) := bM.mono (Nat.le_add_right _ _)
  obtain ⟨D, e, submoduleDef_50, d2⟩ := artin_galois_exists_lem_476 (r := r) l fb (lm g M core_arithmetic_le_lem_1406).1 (artin_galois_eq_lem_2998.E 95)
    ⟨matrix_linear_le_lem_1746 95 (Nat.le_add_right _ _), core_arithmetic_le_lem_5026 95 (Nat.add_le_add_right polynomialRingsDef_390 r)⟩
  have val_fld_2500 := (artin_galois_eq_lem_2998.E 95).E 1
  have d := artin_galois_prop_lem_2794 e d2 ((dg g M core_arithmetic_le_lem_1406 r ⊥ D _ submoduleDef_50 _).2 _ (s r ⊥ D).1.top ((s r ⊥ D).2 _ submoduleDef_50.1))
  rw [show D.polynomial_rings_iff_lem_218 = F.polynomial_rings_iff_lem_218 (co M) from polynomial_rings_eq_lem_952 e d2 _] at d
  have t := artin_galois_eq_lem_7748 g r M _ (fun e => ack 6 (e + (M + r) + 40)) (lm g M core_arithmetic_le_lem_1406).1 (val_fld_2500.E 31)
    (core_arithmetic_le_lem_5026 31 ((Fintype.card_congr e).symm.trans_le ((Fintype.card_fin _).trans_le submoduleDef_50.2.1)))
    (A.ArtinGaloisNs3186.mono d (matrix_linear_eq_lem_192 val_fld_2500 (Le.pow (Le.add (Le.coreArithmeticDef_56 (up le_rfl)) Le.abelian_heights_le_lem_14) (Le.coreArithmeticDef_56 le_rfl))))
    (fun a b h => ack_le_ack le_rfl (by omega)) (fun x => le_trans (by omega) (lt_ack_right 6 _).le)
    (core_arithmetic_prop_lem_934 lm eq z abelianHeightsDef_16 key lv) δ V hV
  refine ⟨_, ?_, t⟩
  rw [abs_le_lem_1444, abs_le_lem_1444, add_assoc δ]
  clear t d val_fld_2500 submoduleDef_50
  generalize M + r = x at artin_galois_eq_lem_2998 ⊢
  have it : ∀ y, ContainsSpecialLinear y → x ≤ y → ∀ n, U.A 1 y (7 * n) ((fun e => E 1 (ack 6 (E 1 e + x + 40)))^[n] y) := fun y h_eq_hyp_7280 my n => by
    induction n with
    | zero => exact U.A.coreArithmeticDef_56 le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact U.A.CoreArithmeticNs3744 h_eq_hyp_7280 (U.A.linearRecurrenceDef h_eq_hyp_7280 (Le.add (Le.add (Le.coreArithmeticDef_56 (U.A.CoreArithmeticNs3744 h_eq_hyp_7280 ih)) (Le.coreArithmeticDef_56 (U.A.coreArithmeticDef_56 my))) Le.abelian_heights_le_lem_14)).core_arithmetic_le_lem_54
  have combinatoricsGraphDef_40 : ContainsSpecialLinear (δ + x) := artin_galois_eq_lem_2998.mono (Nat.le_add_left _ _)
  have coreArithmeticDef_2134 : U.A 0 (δ + x) 3 (E (31 + 1 + 95) x) :=
    mvpolyPolyDef_862 combinatoricsGraphDef_40 (U.A.coreArithmeticDef_56 (le_trans (by norm_num) combinatoricsGraphDef_40)) (U.A.coreArithmeticDef_56 (Nat.le_add_left _ _))
  have lb := core_arithmetic_le_lem_4468 (31 + 1 + 95) x
  generalize E (31 + 1 + 95) x = b at coreArithmeticDef_2134 lb ⊢
  have my : x ≤ δ + E 1 b := (lb.trans (core_arithmetic_le_lem_4468 1 b)).trans (Nat.le_add_left _ _)
  have h0 := it _ (artin_galois_eq_lem_2998.mono my) my (b + 2)
  refine (U.A.linearRecurrenceDef (artin_galois_eq_lem_2998.mono my) (Le.mul (Le.coreArithmeticDef_56 h0) (Le.coreArithmeticDef_56 h0))).trans ?_
  have h2 : U.A 0 (δ + x) 7 (δ + E 1 b + (7 * (b + 2) + 2)) :=
    U.A.linearRecurrenceDef combinatoricsGraphDef_40 (Le.add (Le.add (Le.coreArithmeticDef_56 (U.A.coreArithmeticDef_56 (Nat.le_add_right δ x))) (Le.coreArithmeticDef_56 (U.A.CoreArithmeticNs3744 combinatoricsGraphDef_40 coreArithmeticDef_2134)))
      (Le.add (Le.mul Le.abelian_heights_le_lem_14 (Le.add (Le.coreArithmeticDef_56 coreArithmeticDef_2134.mono) Le.abelian_heights_le_lem_14)) Le.abelian_heights_le_lem_14))
  generalize δ + E 1 b + (7 * (b + 2) + 2) = y at h2 ⊢
  obtain ⟨w, hw⟩ : ∃ w, δ + x = w + 1 + 1 := ⟨δ + x - 2, by have : 65536 ≤ δ + x := combinatoricsGraphDef_40; omega⟩
  rw [hw] at h2 ⊢
  refine core_arithmetic_le_lem_980 7 (h2.trans ((ack_le_ack (show 0 + 6 ≤ 7 by norm_num) le_rfl).trans (core_arithmetic_le_lem_980 7 ?_)))
  exact le_trans (by omega) (Nat.succ_le_of_lt (add_lt_ack (7 + 1) w))

end OptimalSubvarieties.MatrixLinearNs192
