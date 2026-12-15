import Proofs.CoreArithmetic.UCoreArithmeticEqPart4

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.U
open Matrix PureShimura.L
open W (artin_galois_iff_lem_86 coreArithmeticDef_224 IsMatrixMatrixExistsPred24 MatrixLinearReductionNs SchemesCurvesNs450 ConvexMeasureGenNs IsMultiplicativeSpectrumPoint IsPolynomialRingsNeZeroPred)
open N.A (CoreArithmeticNs2378 SchemesCurvesNs156 CoreArithmeticNs2402 Dual CoreArithmeticNs632 MatrixLinearNs466 matrixLinearDef_1292 submodule_iff_lem_102 tensor_liouville_eventually_of_submodule_lem submodule_le_lem_34 tensor_liouville_mem_lem_48 matrix_linear_le_lem_2160)
open N.CoreArithmeticNs3758 (abs_ne_zero_lem_140 polynomial_rings_eq_lem_48 wittSubspaceDef_836 CombinatoricsGraphNs324 ideal_eq_lem_78 artin_galois_exists_of_prod_lem)
open scoped N.CoreArithmeticNs3758
open NormedSpace (exp)
variable {n : ℕ} {D : PolynomialRingsNs280} {x x' y u v : IsPolynomialRingsEqPred490 D.n ℝ} {P P' γ : matrixLinearDef_768 D.n} {T : ℝ}

theorem sum_ne_zero_of_abs_lem (hy : y ∈ D.X) (hu : u ∈ matrix_linear_nonempty_lem_12 D.L) (d : 𝐐[D, y] (u - y) (u - y) < 2 / 3) : u ∈ D.X := by
  have p := matrix_linear_mem_lem_2604 hy
  have C := matrix_linear_le_lem_368 hy
  obtain ⟨Y, a, z, b, t, e⟩ := matrix_linear_le_lem_378 p hu
  suffices k : z = y by
    rw [e, k]
    exact cont_mem_lem_18 Y hy
  obtain ⟨-, e1, e2, -⟩ := a.ex p
  have MatrixLinearSizeNs : matrixDef_210 D.L y *ᵥ z = z := t ▸ matrix_eq_lem_2460
  have core_arithmetic_eq_lem_19620 : exp (-ad D.L ℝ Y) *ᵥ z = polynomial_rings_eq_lem_48 D y u := by
    show _ = matrixDef_210 D.L y *ᵥ u
    rw [e, ← MatrixLinearSizeNs, mulVec_mulVec z (exp (ad D.L ℝ Y)), e1, ← mulVec_mulVec, coeff_abs_eq_zero_lem p, MatrixLinearSizeNs]
  have bu : exp (-ad D.L ℝ Y) *ᵥ u = z := by rw [e, mulVec_mulVec, mul_eq_one_comm.1 (core_arithmetic_eq_lem_19690 _), one_mulVec]
  have mvpolyPolyIdealDef_138 := e2.posSemidef.dotProduct_mulVec_nonneg (u - z)
  rw [← mulVec_mulVec, mulVec_sub, bu, core_arithmetic_eq_lem_19620] at mvpolyPolyIdealDef_138
  replace mvpolyPolyIdealDef_138 := mvpolyPolyIdealDef_138.trans_eq (ideal_eq_lem_78 y (u - z) (z - polynomial_rings_eq_lem_48 D y u)).symm
  replace MatrixLinearSizeNs : polynomial_rings_eq_lem_48 D y z = z := MatrixLinearSizeNs
  have linear_recurrence_eq_lem_486 : 𝐐[D, y] u (polynomial_rings_eq_lem_48 D y u) = 𝐐[D, y] z z := by
    rw [SchemesCurvesNs156.ideal_eq_lem_78, SchemesCurvesNs156.ideal_eq_lem_78, C.sq, MatrixLinearSizeNs, e]
    exact congrArg _ ((card_prod_eq_lem_8 D).iso Y z z)
  have linear_recurrence_eq_lem_500 := C.matrix_linear_eq_lem_3416 z u
  have linear_recurrence_eq_lem_320 := C.tensor_liouville_eq_lem_36 (u - y) (polynomial_rings_eq_lem_48 D y (u - y))
  have linear_recurrence_eq_lem_844 := C.tensor_liouville_eq_lem_36 (u - z) (u - y)
  rw [MatrixLinearSizeNs] at linear_recurrence_eq_lem_500
  rw [C.matrix_linear_eq_lem_3416, map_sub (polynomial_rings_eq_lem_48 D y), show polynomial_rings_eq_lem_48 D y y = y from matrix_eq_lem_2460, sub_sub_sub_cancel_right] at linear_recurrence_eq_lem_320
  rw [sub_sub_sub_cancel_left] at linear_recurrence_eq_lem_844
  generalize 𝐐[D, y] (u - y) (u - y) = δ at d linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844
  have linear_recurrence_eq_lem_372 : 𝐐[D, y] (y - z) (y - z) < 4 := by
    generalize 𝐐[D, y] (y - z) (y - z) = ε at linear_recurrence_eq_lem_844 ⊢
    simp only [map_sub, LinearMap.sub_apply, C.matrix_linear_eq_lem_3416, C.matrix_linear_eq_lem_10102 (polynomial_rings_eq_lem_48 D y u) u, C.matrix_linear_eq_lem_10102 u z] at mvpolyPolyIdealDef_138 linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844
    linarith
  refine statement_type_bridge p b t fun k => ?_
  obtain ⟨v, v0, k⟩ := exists_mulVec_eq_zero_iff.2 k
  rw [← matrix_linear_eq_lem_7996, add_mulVec, ofNat_mulVec, pow_two, ← mulVec_mulVec, add_comm, add_eq_zero_iff_eq_neg, ← neg_smul] at k
  have core_arithmetic_le_of_matrix_zmod_lem := C.mvpoly_poly_lin_indep_le_lem (y - z) ⁅y - z, v⁆
  rw [show ⁅y - z, ⁅y - z, v⁆⁆ = _ from k, matrix_linear_le_lem_2160] at core_arithmetic_le_of_matrix_zmod_lem
  have core_arithmetic_eq_lem_21820 := mul_le_mul_of_nonneg_left (C.mvpoly_poly_lin_indep_le_lem (y - z) v) (C.complex_analytic_le_lem_20 (y - z))
  nlinarith [mul_lt_mul_of_pos_right (mul_self_lt_mul_self (C.complex_analytic_le_lem_20 _) linear_recurrence_eq_lem_372) (C.combinatorics_graph_lt_lem v0)]

theorem polynomial_rings_prop_lem_102 {g : CoreArithmeticNs1920 D.n ℝ} (H : ∀ u v : IsPolynomialRingsEqPred490 D.n ℝ, g *ᵥ ⁅u, v⁆ = ⁅g *ᵥ u, g *ᵥ v⁆) : MatrixLinearNs2814 D.L g := fun u =>
  mulVec_injective (funext fun v => (mulVec_mulVec v _ _).symm.trans ((H u v).trans (mulVec_mulVec v _ _)))

theorem artin_galois_le_lem_2804 (H : MatrixLinearNs2814 D.L (artinGaloisDef_1108 ℝ γ)) (m : x ∈ D.X) (m' : artinGaloisDef_1108 ℝ γ *ᵥ x ∈ D.X) {M : ℕ} (c : MatrixLinearNs774 M γ.1 1) : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M :=
  Subgroup.subset_closure ⟨⟨fun a => mulVec_injective (funext fun b => inj_eq_lem_130 (by
      rw [← mulVec_mulVec, ← mulVec_mulVec, submodule_abs_exists_lem_46, ← matrix_linear_eq_lem_1802, ← matrix_linear_eq_lem_1802, submodule_abs_exists_lem_46, submodule_abs_exists_lem_46]
      exact H.matrix_linear_le_of_matrix_lem_2 _ _)),
    Set.Subset.antisymm (Set.image_subset_iff.2 fun _ k => R.core_arithmetic_mem_lem_570 H (matrix_linear_eq_lem_8980 γ).1 (matrix_linear_mem_lem_2604 m) m' ((matrix_linear_iff_lem_1008 m).ge k)) fun v k =>
      ⟨_, (matrix_linear_iff_lem_1008 m).le (R.core_arithmetic_mem_lem_732 H (matrix_linear_eq_lem_8980 γ).1 (matrix_linear_mem_lem_2604 m) m' k), by rw [arithmeticAction, mulVec_mulVec, (matrix_linear_eq_lem_8980 γ).1, one_mulVec]⟩⟩, c⟩

theorem combinatorics_graph_eq_lem_1846 (i : Fin D.n) : artinGaloisDef_1108 ℝ (P' * P⁻¹) *ᵥ combinatoricsGraphDef_40 P i = combinatoricsGraphDef_40 P' i := by rw [← card_prop_of_matrix_lem_6, inv_mul_cancel_right]
theorem combinatorics_graph_lt_lem_786 (v : IsPolynomialRingsEqPred490 D.n ℝ) (i : Fin D.n) : (combinatoricsGraphDef_40 P').repr (artinGaloisDef_1108 ℝ (P' * P⁻¹) *ᵥ v) i = (combinatoricsGraphDef_40 P).repr v i := by
  rw [matrix_linear_eq_lem_410, matrix_linear_eq_lem_410, mulVec_mulVec, ← matrix_eq_lem_940, inv_mul_cancel_left]

theorem IsAbsIffPred28 (m : x ∈ D.X) (m' : x' ∈ D.X) (h1 : ∀ i j k, (combinatoricsGraphDef_40 P').repr ⁅combinatoricsGraphDef_40 P' i, combinatoricsGraphDef_40 P' j⁆ k = (combinatoricsGraphDef_40 P).repr ⁅combinatoricsGraphDef_40 P i, combinatoricsGraphDef_40 P j⁆ k)
    (h2 : ∀ i j, P'.1 i j % 3 = P.1 i j % 3)
    (h3 : 𝐐[D, x'] (artinGaloisDef_1108 ℝ (P' * P⁻¹) *ᵥ x - x') (artinGaloisDef_1108 ℝ (P' * P⁻¹) *ᵥ x - x') < 2 / 3) : P' * P⁻¹ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 := by
  have k : ∀ i j, artinGaloisDef_1108 ℝ (P' * P⁻¹) *ᵥ ⁅combinatoricsGraphDef_40 P i, combinatoricsGraphDef_40 P j⁆ = ⁅combinatoricsGraphDef_40 P' i, combinatoricsGraphDef_40 P' j⁆ := fun i j =>
    (combinatoricsGraphDef_40 P').ext_elem fun k => (combinatorics_graph_lt_lem_786 _ k).trans (h1 i j k).symm
  have H : MatrixLinearNs2814 D.L (artinGaloisDef_1108 ℝ (P' * P⁻¹)) := polynomial_rings_prop_lem_102 fun u v => by
    rw [← (combinatoricsGraphDef_40 P).sum_repr u, ← (combinatoricsGraphDef_40 P).sum_repr v]
    simp only [sum_lie, lie_sum, smul_lie, lie_smul, mulVec_sum, mulVec_smul, k, combinatorics_graph_eq_lem_1846]
  refine artin_galois_le_lem_2804 H m (sum_ne_zero_of_abs_lem m' (H.matrix_linear_nonempty_lem_12 (matrix_linear_eq_lem_8980 _).1 (matrix_linear_mem_lem_2604 m)) h3) fun p q => ?_
  rw [Units.val_mul, ← P.mul_inv, ← sub_mul, mul_apply]
  exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_right (Int.ModEq.dvd (h2 p k).symm) _

theorem abelian_heights_eq_lem_8 {A ι : Type} [Fintype ι] (f : A → ι → ℝ) {N : ι → ℝ} (MatrixLinearNs996 : ∀ i, 0 ≤ N i) (h : ∀ a i, |f a i| ≤ N i) :
    ∃ s : Finset A, (s.card : ℝ) ≤ ∏ i, (2 * N i + 3) ∧ ∀ a, ∃ a' ∈ s, ∀ i, |f a' i - f a i| < 1 := by
  classical
  rcases isEmpty_or_nonempty A with _ | _
  · exact ⟨∅, Nat.cast_zero.trans_le (Finset.prod_nonneg fun i _ => by linarith [MatrixLinearNs996 i]), fun a => isEmptyElim a⟩
  refine ⟨(Fintype.piFinset fun i => Finset.Icc (-(⌈N i⌉₊ : ℤ)) ⌈N i⌉₊).image (Function.invFun fun a i => ⌊f a i⌋),
    (Nat.cast_le.2 Finset.card_image_le).trans ?_, fun a => ⟨_, Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 fun i => ?_),
      fun i => Int.abs_sub_lt_one_of_floor_eq_floor (congrFun (Function.invFun_eq (f := fun a i => ⌊f a i⌋) ⟨a, rfl⟩) i)⟩⟩
  · rw [Fintype.card_piFinset, Nat.cast_prod]
    gcongr with i
    rw [Int.card_Icc, show ((⌈N i⌉₊ : ℤ) + 1 - -⌈N i⌉₊).toNat = 2 * ⌈N i⌉₊ + 1 by omega]
    push_cast
    linarith [Nat.ceil_lt_add_one (MatrixLinearNs996 i)]
  · have := abs_le.1 ((h a i).trans (Nat.le_ceil _))
    exact Finset.mem_Icc.2 ⟨Int.le_floor.2 (by exact_mod_cast this.1), by exact_mod_cast (Int.floor_le _).trans this.2⟩

theorem combinatorics_graph_eq_of_abs_lem_10 {a b : ℝ} (p : ∃ m : ℤ, a = m) (q : ∃ m : ℤ, b = m) (h : |a - b| < 1) : a = b := by
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro p q
  have : |a - b| < 1 := by exact_mod_cast h
  rw [sub_eq_zero.1 (Int.abs_lt_one_iff.1 this)]
theorem matrixLinearDef_184 (t : 2 ≤ T) {r : ℝ} {i j : ℕ} (h : r ^ 2 ≤ T ^ i) (l : i ≤ j) : |r| ≤ T ^ j :=
  abs_le.2 (abs_le_of_sq_le_sq' (h.trans ((computable_le_lem_16 t (by omega)).trans_eq (pow_mul T j 2))) (by positivity))
theorem combinatorics_graph_le_lem_3122 (t : 2 ≤ T) {r : ℝ} {i : ℕ} (z : 0 ≤ r) (h : r ≤ T ^ i) : r ^ 2 ≤ T ^ (i + i) := (pow_two r).trans_le (artin_galois_le_lem_212 t h h z)
theorem combinatorics_graph_le_lem_1974 (t : 2 ≤ T) (i : ℕ) {k l : ℕ} (h : k ≤ l) : (2 * T ^ i + 3) ^ k ≤ T ^ ((i + 3) * l) := by
  have a : 1 ≤ T ^ i := one_le_pow₀ (by linarith)
  have b : 2 ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ zero_le_two t 3
  refine (pow_le_pow_left₀ (by positivity) (show _ ≤ T ^ (i + 3) by rw [pow_add]; nlinarith) k).trans ?_
  rw [← pow_mul]
  exact computable_le_lem_16 t (Nat.mul_le_mul_left _ h)

theorem abs_le_lem_2022 (m : x ∈ D.X) {A : ℝ} (PolynomialRingsNs498 : 0 ≤ A) {R : Fin D.n → ℝ} (h : ∀ i, |R i * (combinatoricsGraphDef_40 P).repr u i - R i * (combinatoricsGraphDef_40 P).repr v i| < 1)
    (k : ∀ i, D.n ^ 2 * 𝐐[D, x] (combinatoricsGraphDef_40 P i) (combinatoricsGraphDef_40 P i) ≤ A * R i ^ 2) : 𝐐[D, x] (u - v) (u - v) ≤ A ∧ 𝐐[D, x] (v - u) (v - u) ≤ A := by
  refine (and_iff_left_of_imp fun a => ?_).2 ((core_arithmetic_eq_lem_5852 m (P := P) (A := A / D.n ^ 2) fun i => ?_).trans ?_)
  · rwa [← neg_sub, ← neg_one_smul ℝ, matrix_linear_le_lem_2160, neg_one_sq, one_mul]
  · have := (sq_lt_one_iff_abs_lt_one _).2 (h i)
    rw [le_div_iff₀ (pow_pos (Nat.cast_pos.2 i.pos) 2), map_sub, Finsupp.sub_apply]
    nlinarith [mul_le_mul_of_nonneg_left (k i) (sq_nonneg ((combinatoricsGraphDef_40 P).repr u i - (combinatoricsGraphDef_40 P).repr v i)),
      mul_le_mul_of_nonneg_left this.le PolynomialRingsNs498]
  · by_cases z : (D.n : ℝ) ^ 2 = 0
    · rwa [z, zero_mul]
    · exact (mul_div_cancel₀ _ z).le

theorem MatrixLinearNs1958.mvpolyPolySuppDef_10 (s : MatrixLinearNs1958 D x P T) (l : D.n ≤ n) {j : ℕ} (h : 𝐐[D, x] v v ≤ T ^ j) (i : Fin D.n) :
    (combinatoricsGraphDef_40 P).repr v i ^ 2 ≤ T ^ (j + complexAnalyticDef_42 n) := (U.mvpolyPolySuppDef_10 s.1 v i).trans (artin_galois_le_lem_212 s.2.1 h ((s.det_sum_exists_lem l).2 i) ((matrix_linear_le_lem_368 s.1).complex_analytic_le_lem_20 _))
theorem MatrixLinearNs1958.mvpoly_poly_eq_lem (s : MatrixLinearNs1958 D x P T) (i : Fin D.n) : 𝐐[D, x] (combinatoricsGraphDef_40 P i) (combinatoricsGraphDef_40 P i) ≤ T ^ 1 := (s.2.2 i).trans_eq (pow_one T).symm
theorem MatrixLinearNs1958.IsConvexMeasureExistsPred2 (s : MatrixLinearNs1958 D x P T) (l : D.n ≤ n) (j : ℕ) (i : Fin D.n) : (T ^ j * (combinatoricsGraphDef_40 P).repr x i) ^ 2 ≤ T ^ (j + j + (n + complexAnalyticDef_42 n)) :=
  (mul_pow _ _ 2).trans_le (artin_galois_le_lem_212 s.2.1 (combinatorics_graph_le_lem_3122 s.2.1 (pow_nonneg (by linarith [s.2.1]) j) le_rfl)
    (s.mvpolyPolySuppDef_10 l ((matrix_linear_le_lem_1386 (matrix_linear_mem_lem_2604 s.1)).trans (matrix_linear_le_lem_1394 l s.2.1)) i) (sq_nonneg _))
theorem absDef (l : D.n ≤ n) (t : 2 ≤ T) {q : ℝ} (z : 0 ≤ q) (h : q ≤ T ^ 1) : D.n ^ 2 * q ≤ T ^ (n + n + 1) :=
  artin_galois_le_lem_212 t (combinatorics_graph_le_lem_3122 t (Nat.cast_nonneg _) (matrix_linear_le_lem_1394 l t)) h z

def e2 (n : ℕ) : ℕ := (complexAnalyticDef_42 n + 3 * n + 2 + 3) * (3 * (n * (n * n)))
theorem IsSubmoduleIffPred (l : D.n ≤ n) (t : 2 ≤ T) {A ι : Type} [Fintype ι] (x : A → IsPolynomialRingsEqPred490 D.n ℝ) (P : A → matrixLinearDef_768 D.n) (s : ∀ a, MatrixLinearNs1958 D (x a) (P a) T)
    (f : A → ι → ℝ) {N : ι → ℝ} (MatrixLinearNs996 : ∀ i, 0 ≤ N i) (h : ∀ a i, |f a i| ≤ N i) : ∃ S : Finset A,
      (S.card : ℝ) ≤ T ^ e2 n * ∏ i, (2 * N i + 3) ∧ ∀ a, ∃ a' ∈ S, P a' * (P a)⁻¹ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 ∧ ∀ i, |f a' i - f a i| < 1 := by
  refine (abelian_heights_eq_lem_8 (ι := (Fin 3 × Fin D.n × Fin D.n × Fin D.n) ⊕ ι) (fun a => Sum.elim (fun p =>
    ![(combinatoricsGraphDef_40 (P a)).repr ⁅combinatoricsGraphDef_40 (P a) p.2.1, combinatoricsGraphDef_40 (P a) p.2.2.1⁆ p.2.2.2, ((P a).1 p.2.1 p.2.2.1 % 3 : ℤ),
      T ^ (n + 1) * (combinatoricsGraphDef_40 (P a)).repr (x a) p.2.1] p.1) (f a)) (N := Sum.elim (fun _ => T ^ (complexAnalyticDef_42 n + 3 * n + 2)) N)
    (Sum.forall.2 ⟨fun _ => pow_nonneg (by linarith) _, MatrixLinearNs996⟩) fun a => Sum.forall.2 ⟨fun ⟨c, i, j, k⟩ => ?_, h a⟩).imp fun S =>
      And.imp (le_trans' ?_) (forall_imp fun a => Exists.imp fun a' => And.imp_right fun k => ⟨?_, fun i => k (.inr i)⟩)
  · have C := matrix_linear_le_lem_368 (s a).1
    fin_cases c
    · exact matrixLinearDef_184 t ((s a).mvpolyPolySuppDef_10 l ((C.mvpoly_poly_lin_indep_le_lem _ _).trans (artin_galois_le_lem_212 t ((s a).mvpoly_poly_eq_lem i) ((s a).mvpoly_poly_eq_lem j) (C.complex_analytic_le_lem_20 _))) k) (by omega)
    · have : |(P a).1 i j % 3| ≤ 2 := abs_le.2 (by omega)
      exact le_trans (b := 2) (show |(((P a).1 i j % 3 : ℤ) : ℝ)| ≤ 2 by exact_mod_cast this)
        (t.trans (le_self_pow₀ (by linarith) (by omega)))
    · exact matrixLinearDef_184 t ((s a).IsConvexMeasureExistsPred2 l _ i) (by omega)
  · rw [Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (combinatorics_graph_le_lem_1974 t _ (by gcongr)) (Finset.prod_nonneg fun i _ => by linarith [MatrixLinearNs996 i])
  · refine IsAbsIffPred28 (s a).1 (s a').1 (fun i j r => combinatorics_graph_eq_of_abs_lem_10 (matrix_linear_eq_lem_2812 (matrix_linear_exists_lem_448 (matrix_linear_exists_lem_610 i) (matrix_linear_exists_lem_610 j)) r) (matrix_linear_eq_lem_2812 (matrix_linear_exists_lem_448 (matrix_linear_exists_lem_610 i) (matrix_linear_exists_lem_610 j)) r)
      (k (.inl (0, i, j, r)))) (fun i j => Int.cast_injective (combinatorics_graph_eq_of_abs_lem_10 ⟨_, rfl⟩ ⟨_, rfl⟩ (k (.inl (1, i, j, j)))))
      ((abs_le_lem_2022 (s a').1 (P := P a') (A := 1 / 2) (by norm_num) (R := fun _ => T ^ (n + 1)) (fun i => ?_) fun i => ?_).2.trans_lt
        (by norm_num))
    · rw [combinatorics_graph_lt_lem_786]
      exact k (.inl (2, i, i, i))
    · have := absDef l t ((matrix_linear_le_lem_368 (s a').1).complex_analytic_le_lem_20 _) ((s a').mvpoly_poly_eq_lem i)
      linarith [core_arithmetic_eq_lem_14088 t this this, show (T ^ (n + 1)) ^ 2 = T ^ (n + n + 1 + 1) by ring]

end PureShimura.CoreArithmeticNs3740.U
