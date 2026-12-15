import Proofs.MatrixLinear.MatrixLinearNs1028CoreArithmeticExists
import Proofs.CombinatoricsGraph.TensorLiouvilleNs180CombinatoricsGraphCard
import Proofs.CoreArithmetic.MatrixLinearNs1292MatrixLinearMvpoly

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1292.MatrixLinearNs1028
open PureShimura PureShimura.TensorLiouvilleNs180 Matrix Finset Polynomial PureShimuraBounds.PolynomialRingsNs274
variable {F G : Sc} {R n a c : ℕ} (g : PolynomialRingsNs712 F)
include g

theorem artin_galois_le_lem_2288 (k R : ℕ) : A (9 * k) R ≤ F^[k] R := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply', mul_add, add_comm, ← core_arithmetic_le_lem_2860]; exact (g.le _).trans (g.mono ih)
omit g in
theorem matrix_linear_le_lem_32 (j : ℕ) : F (F^[j] R) ≤ F^[j + 1] R := (Function.iterate_succ_apply' F j R).ge
variable (b : ContainsSpecialLinear R)
include b
omit g in
theorem poly_card_coeff_le_lem_4 {K : Type} [CommRing K] (l : c ≤ R) : PolynomialRingsNs410 R (c : K) := by
  simpa using polynomial_rings_le_of_abs_lem_8 (K := K) (c := c) (R := R) (by simpa using l) (polynomial_rings_eq_lem_4406 b)
section
variable (j : ℕ) {K ι : Type} [CommRing K] {x y : K} {s : Finset ι} {u v : ι → K}
theorem core_arithmetic_le_lem_90 (h : a ≤ F^[j] R) (h' : c ≤ F^[j] R) : a * c ≤ F^[j + 1] R :=
  (tensor_liouville_le_lem_8 h h').trans ((artin_galois_le_lem_2222 g (artin_galois_le_lem_900 g b j) (k := 1)).trans (matrix_linear_le_lem_32 j))
theorem core_arithmetic_eq_lem_16174 (h : a ≤ F^[j] R) (h' : c ≤ F^[j] R) : a ^ c ≤ F^[j + 1] R :=
  (artin_galois_le_of_nat_deg_lem (le_add_right h) (le_add_right h')).trans ((artin_galois_le_lem_2222 g (artin_galois_le_lem_900 g b j) (k := 1)).trans (matrix_linear_le_lem_32 j))
theorem mvpoly_poly_coeff_ne_zero_lem (h : a ≤ F^[j] R) (h' : c ≤ F^[j] R) : a + c ≤ F^[j + 1] R := (card_abs_eq_zero_lem_10 g (artin_galois_le_lem_900 g b j) h h').trans (matrix_linear_le_lem_32 j)
theorem polynomial_rings_eq_lem_6124 (h : PolynomialRingsNs410 (F^[j] R) x) (h' : PolynomialRingsNs410 (F^[j] R) y) : PolynomialRingsNs410 (F^[j + 1] R) (x + y) := polynomial_rings_le_lem_1476 (artin_galois_eq_lem_3438 g (artin_galois_le_lem_900 g b j) h h') (matrix_linear_le_lem_32 j)
theorem prod_le_lem_216 (h : PolynomialRingsNs410 (F^[j] R) x) (h' : PolynomialRingsNs410 (F^[j] R) y) : PolynomialRingsNs410 (F^[j + 1] R) (x - y) := polynomial_rings_le_lem_1476 (artin_galois_eq_lem_6822 g (artin_galois_le_lem_900 g b j) h h') (matrix_linear_le_lem_32 j)
theorem sum_prod_le_lem_14 (l : #s ≤ F^[j] R) (h : LinearRecurrenceNs128 (F^[j] R) u) : PolynomialRingsNs410 (F^[j + 1] R) (∏ i ∈ s, u i) :=
  polynomial_rings_le_lem_1476 (sum_prod_le_lem_38 g (artin_galois_le_lem_900 g b j) l fun i _ => h i) (matrix_linear_le_lem_32 j)
theorem sum_le_lem_236 (l : #s ≤ F^[j] R) (h : LinearRecurrenceNs128 (F^[j] R) u) (h' : LinearRecurrenceNs128 (F^[j] R) v) : PolynomialRingsNs410 (F^[j + 1] R) (∑ i ∈ s, u i * v i) :=
  polynomial_rings_le_lem_1476 (sum_mem_lem_512 g (artin_galois_le_lem_900 g b j) l h h') (matrix_linear_le_lem_32 j)
theorem core_arithmetic_lt_lem_556 (h : PolynomialRingsNs410 (F^[j] R) x) (l : c ≤ F^[j] R) : PolynomialRingsNs410 (F^[j + 1] R) (x ^ c) := by
  have := sum_prod_le_lem_14 g b j (s := range c) ((card_range c).trans_le l) fun _ => h
  rwa [prod_const, card_range] at this
theorem artin_galois_eq_of_abs_lem {x : ℂ} {z : ℤ} (h : PolynomialRingsNs410 (F^[j] R) x) (l : |z| ≤ (F^[j] R : ℕ)) : PolynomialRingsNs410 (F^[j + 1] R) (x ^ z) := by
  obtain ⟨k, rfl | rfl⟩ := z.eq_nat_or_neg
  · rw [zpow_natCast]; exact core_arithmetic_lt_lem_556 g b j h (by simpa using l)
  · rw [_root_.zpow_neg, zpow_natCast]; exact poly_coeff_nat_deg_ne_zero_lem (core_arithmetic_lt_lem_556 g b j h (by simpa using l))
end
theorem linear_recurrence_eq_lem_718 (l : n ≤ R) {M : CoreArithmeticNs1920 n ℚ} (h : CoreArithmeticNs3798 R M) (l' : c ≤ R) : CoreArithmeticNs3798 (F^[2] R) (M ^ c) := by
  have B := abs_lt_lem_418 g b
  have : ∀ k, CoreArithmeticNs3798 (tensorPower^[8 * k] (F R)) (M ^ k) := fun k => by
    induction k with
    | zero => exact fun i j => by rw [pow_zero, one_apply]; split_ifs; exacts [mvpoly_poly_iff_lem_86 B, polynomial_rings_le_lem_102 (polynomial_rings_eq_lem_4406 B)]
    | succ k ih =>
      have e := (witt_subspace_le_of_fin_place_ideal_lem_2 g R).trans (polynomial_rings_le_lem_384 (8 * k) _)
      intro i j
      rw [pow_succ, show 8 * (k + 1) = 4 + (4 + 8 * k) by ring, Function.iterate_add_apply, Function.iterate_add_apply, mul_apply]
      exact card_sum_prod_le_lem_10 ((card_fin n).trans_le (l.trans (e.trans (polynomial_rings_le_lem_384 4 _)))) fun t _ => card_sum_le_lem_134 (ih i t) (polynomial_rings_le_lem_1476 (h t j) e) ((polynomial_rings_eq_lem_4406 b).trans e)
  have e : 32 * c ≤ F R := (tensor_liouville_le_lem_8 (polynomial_rings_eq_lem_4406 b) l').trans (artin_galois_le_lem_2222 g b (k := 1))
  exact (this c).mono ((polynomial_rings_le_lem_660 (R := F R) (by omega)).trans ((artin_galois_le_lem_1810 g (F^[1] R)).trans (matrix_linear_le_lem_32 1)))

theorem polynomial_rings_prop_of_mvpoly_poly_lem_412 (l : n ≤ R) {M : CoreArithmeticNs1920 n ℚ} (h : CoreArithmeticNs3798 R M) : ∃ P : ℚ[X], MatrixLinearNs1734 (F^[16] R) (aeval M P) ∧ Set.InjOn (aeval · P) (IsMvpolyPolyCoeffNeZeroPred M) ∧
    ∀ x ∈ IsMvpolyPolyCoeffNeZeroPred M, aeval x P ≠ 0 ∧ ∀ y ∈ IsMvpolyPolyCoeffNeZeroPred M, x + y ∈ IsMvpolyPolyCoeffNeZeroPred M → aeval (x + y) P = aeval x P * aeval y P := by
  classical
  have B := artin_galois_le_lem_900 g b
  obtain ⟨Λ, e, lc⟩ : ∃ Λ : Finset ℂ, IsMvpolyPolyCoeffNeZeroPred M = Λ ∧ Λ.card ≤ (minpoly ℚ M).natDegree := ⟨_, rootSet_def _ _,
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)⟩
  have dg : (minpoly ℚ M).natDegree ≤ n :=
    (natDegree_le_of_dvd M.minpoly_dvd_charpoly M.charpoly_monic.ne_zero).trans_eq (by simp)
  replace lc := (lc.trans dg).trans l
  have val_fld_864 : ∀ t : Λ, PolynomialRingsNs410 (F^[5] R) (t : ℂ) := fun t => by
    obtain ⟨z, z0, matrix_linear_mem_lem_1776⟩ := linear_recurrence_ne_zero_lem_30 M (e.ge t.2)
    exact polynomial_rings_le_lem_1476 (CoreArithmeticNs98.norm_le_of_matrix_abs_lem_2 b ((Fintype.card_fin n).trans_le l) (h.map _) z0 matrix_linear_mem_lem_1776) ((mono_eq_lem_126 (by omega) R).trans (artin_galois_le_lem_2288 g 5 R))
  have polynomial_rings_eq_lem_3516 : A 1 (F^[2] R) ≤ F^[3] R := (artin_galois_le_lem_1810 g _).trans (matrix_linear_le_lem_32 2)
  obtain ⟨u, u1, χ, c1, c2, matrix_linear_eq_lem_12938⟩ := abs_prod_exists_of_card_lem Λ (A 1 (F^[2] R))
    (fun σ a ha => e.le (rootSet_mapsTo σ.toRingHom.toRatAlgHom (e.ge ha))) (fun a a' ne => by
      obtain ⟨ψ, hψ⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff ℚ (a - a' : ℂ)).1 (sub_ne_zero.2 (Subtype.coe_ne_coe.2 ne)))
      obtain ⟨x, ⟨x1, core_arithmetic_le_lem_5742⟩, core_arithmetic_le_lem_5916⟩ := (K.CoreArithmeticNs186.core_arithmetic_eq_lem_4304 Λ (F^[2] R) {v | ∃ a b c : Λ, (c : ℂ) = a + b ∧
          v = fun i => (Pi.single a 1 : Λ → ℂ) i + (Pi.single b 1 : Λ → ℂ) i - (Pi.single c 1 : Λ → ℂ) i} (B 2)
        ((Fintype.card_coe Λ).trans_le (lc.trans (up g R 0 2))) (by
          rintro _ ⟨p, q, r, -, rfl⟩
          exact matrix_linear_iff_lem_164.2 fun i => prod_le_lem_216 g b 1 (polynomial_rings_eq_lem_6124 g b 0 (matrix_eq_lem_1094 b p i) (matrix_eq_lem_1094 b q i)) (matrix_eq_lem_1094 (B 1) r i))).2
        (.X a - .X a') ((MvPolynomial.totalDegree_sub _ _).trans (le_trans (by simp) (polynomial_rings_eq_lem_4406 (B 2) (k := 1)))) ⟨fun i => ψ i, by
          rintro _ ⟨p, q, r, k, rfl⟩
          simp [dotProduct, add_mul, sub_mul, sum_add_distrib, Pi.single_apply, k], by
          rw [map_sub] at hψ
          simpa using (Rat.cast_ne_zero (α := ℂ)).2 hψ⟩
      have coreArithmeticDef_1180 : ∀ i, ((x i).num : ℚ) = x i := fun i => Rat.coe_int_num_of_den_eq_one (core_arithmetic_le_lem_5742 i).1
      refine ⟨fun i => (x i).num, fun p q r k => ?_, fun i => ?_, fun k => core_arithmetic_le_lem_5916 ?_⟩
      · have := x1 _ ⟨p, q, r, k, rfl⟩
        simp only [dotProduct, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul,
          sum_ite_eq', mem_univ, if_true, sub_eq_zero] at this
        rw [← coreArithmeticDef_1180 p, ← coreArithmeticDef_1180 q, ← coreArithmeticDef_1180 r] at this
        exact_mod_cast this.symm
      · have := (core_arithmetic_le_lem_5742 i).2
        rw [← coreArithmeticDef_1180 i] at this
        exact_mod_cast this
      · rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_X, ← coreArithmeticDef_1180 a, ← coreArithmeticDef_1180 a', show (x a).num = (x a').num from k, sub_self])
    (M := F^[7] R) (core_arithmetic_le_lem_90 g b 6 (core_arithmetic_eq_lem_16174 g b 5 (mvpoly_poly_coeff_ne_zero_lem g b 4 (core_arithmetic_le_lem_90 g b 3 (polynomial_rings_eq_lem_4406 (B 3)) polynomial_rings_eq_lem_3516) (polynomial_rings_eq_lem_4406 (B 4))) (lc.trans (up g R 0 5)))
      ((core_arithmetic_le_lem_90 g b 3 polynomial_rings_eq_lem_3516 polynomial_rings_eq_lem_3516).trans (up g R 4 6)))
  replace u1 : u ≤ F^[11] R := u1.trans (core_arithmetic_le_lem_90 g b 10 ((core_arithmetic_le_lem_90 g b 0 lc lc).trans (up g R 1 10))
    (mvpoly_poly_coeff_ne_zero_lem g b 9 (core_arithmetic_le_lem_90 g b 8 (lc.trans (up g R 0 8)) (mvpoly_poly_coeff_ne_zero_lem g b 7 le_rfl le_rfl)) (polynomial_rings_eq_lem_4406 (B 9))))
  obtain ⟨P, hP⟩ := artin_galois_eq_lem_492 (minpoly ℚ M) χ fun σ a ha => c1 σ a (e.le ha)
  have mvpolyPolyDef_182 := minpoly.monic (det_separable_ne_zero_lem M)
  obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := (matrix_linear_prop_of_mvpoly_poly_lem_16 g.le (F^[14] R) (Fin (n + 1)) Λ (of fun t k => (t : ℂ) ^ k.1) (fun t => χ t) ⊥ (B 14)
    ((Fintype.card_fin _).trans_le ((mvpoly_poly_coeff_ne_zero_lem g b 0 l (polynomial_rings_eq_lem_4406 b)).trans (up g R 1 14)))
    (fun t k => polynomial_rings_le_lem_1476 (core_arithmetic_lt_lem_556 g b 5 (val_fld_864 t) ((Nat.lt_succ_iff.1 k.2).trans (l.trans (up g R 0 5)))) (up g R 6 14)) fun t => by
      obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := (matrix_linear_eq_lem_12938 t t.2).1
      beta_reduce
      rw [linear_recurrence_eq_lem_500]
      exact sum_prod_le_lem_14 g b 13 ((Fintype.card_coe Λ).trans_le (lc.trans (up g R 0 13))) fun s => artin_galois_eq_of_abs_lem g b 12
        (polynomial_rings_eq_lem_6124 g b 11 (poly_card_coeff_le_lem_4 (B 11) u1) (polynomial_rings_le_lem_1476 (val_fld_864 s) (up g R 5 11))) ((linear_recurrence_eq_lem_486 s).trans (Nat.cast_le.2 (up g R 7 12)))).2
    (fun k => (P %ₘ minpoly ℚ M).coeff k) (funext fun t => by
      rw [← hP t (e.ge t.2), ← aeval_modByMonic_eq_self_of_root (q := minpoly ℚ M) (mem_rootSet.1 (e.ge t.2)).2,
        aeval_eq_sum_range' (Nat.lt_succ_of_le ((natDegree_modByMonic_le P mvpolyPolyDef_182).trans dg)), sum_range]
      simp only [mulVec, dotProduct, of_apply, Rat.smul_def, mul_comm])
  have ev : ∀ t ∈ Λ, aeval t (∑ k : Fin (n + 1), monomial k.1 (y k)) = χ t := fun t ht => by
    refine Eq.trans ?_ (congrFun core_arithmetic_le_lem_1694 ⟨t, ht⟩)
    simp only [map_sum, aeval_monomial, mulVec, dotProduct, of_apply, eq_ratCast, mul_comm]
  refine ⟨∑ k : Fin (n + 1), monomial k.1 (y k), fun i j => ?_, e ▸ fun s hs t ht k => c2 hs ht ((ev s hs).symm.trans (k.trans (ev t ht))),
    e ▸ fun s hs => ⟨(ev s hs).symm ▸ (matrix_linear_eq_lem_12938 s hs).2.1, fun t ht k => by rw [ev s hs, ev t ht, ev _ k, (matrix_linear_eq_lem_12938 s hs).2.2 t ht k]⟩⟩
  simp only [map_sum, aeval_monomial, ← Algebra.smul_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact sum_le_lem_236 g b 15 ((card_fin _).trans_le ((mvpoly_poly_coeff_ne_zero_lem g b 0 l (polynomial_rings_eq_lem_4406 b)).trans (up g R 1 15))) (y2.mono (matrix_linear_le_lem_32 14)) fun k =>
    polynomial_rings_le_lem_1476 (linear_recurrence_eq_lem_718 g b l h ((Nat.lt_succ_iff.1 k.2).trans l) i j) (up g R 2 15)

omit g b in
theorem sum_exists_lem_6 (h : ArtinGaloisNs3068 F G) : IsPolyCoeffNatDegNeZeroPred8 G := fun D 𝔱 x R s t m => by
  have g := h.1
  have b := s.1
  have l : D.n ≤ R := s.2.1
  refine combinatorics_graph_prop_of_card_lem_12 D 𝔱 x m (LinearRecurrenceNs128 (F^[5] R)) (MatrixLinearNs1734 (G R)) (fun i j => ?_) (fun ι V f c k => ?_) fun a ha => ?_
  · rw [one_apply]; split_ifs
    exacts [mvpoly_poly_iff_lem_86 (b.trans (h.mvpoly_poly_tot_deg_ne_zero_lem R 0)), polynomial_rings_le_lem_102 ((polynomial_rings_eq_lem_4406 b).trans (h.mvpoly_poly_tot_deg_ne_zero_lem R 0))]
  · obtain ⟨v, v1, v2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ {x ∈ 𝔱 | LinearRecurrenceNs128 R x}
    have r := ((Submodule.finrank_le (Submodule.span ℚ {x ∈ 𝔱 | LinearRecurrenceNs128 R x})).trans_eq (Module.finrank_fin_fun ℚ)).trans l
    obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := artin_galois_exists_lem_6 ((Submodule.span_range_subtype_eq_top_iff 𝔱 fun i => (v1 i).1).2
      (v2.trans (le_antisymm (Submodule.span_le.2 fun _ a => a.1) t))) V f k
    replace u1 : u ≤ F^[3] R := u1.trans (core_arithmetic_le_lem_90 g b 2 (c.trans (mvpoly_poly_coeff_ne_zero_lem g b 1 (core_arithmetic_le_lem_90 g b 0 l l) (l.trans (up g R 0 1)))) (r.trans (up g R 0 2)))
    refine ⟨_, fun i => ?_, core_arithmetic_eq_lem_20322⟩
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_le_lem_236 g b 4 ((card_fin _).trans_le (r.trans (up g R 0 4))) (fun k => core_arithmetic_lt_lem_556 g b 3 (poly_card_coeff_le_lem_4 (artin_galois_le_lem_900 g b 3) u1)
      (k.2.le.trans (r.trans (up g R 0 3)))) fun k => polynomial_rings_le_lem_1476 ((v1 k).2 i) (up g R 0 4)
  · exact (polynomial_rings_prop_of_mvpoly_poly_lem_412 g (artin_galois_le_lem_900 g b 6) (l.trans (up g R 0 6)) ((matrix_eq_lem_2300 g (s.mono (up g R 0 5)) ha).mono (matrix_linear_le_lem_32 5))).imp fun P p =>
      ⟨CoreArithmeticNs3798.mono ((Function.iterate_add_apply F 16 6 R).ge.trans (h.mvpoly_poly_tot_deg_ne_zero_lem R _)) p.1, p.2⟩

end PureShimuraBounds.MatrixLinearNs1292.MatrixLinearNs1028
