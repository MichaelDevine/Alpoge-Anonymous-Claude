import Proofs.WittSubspace.ArtinGaloisNs928ArtinGaloisNs2818
import Proofs.ArtinGalois.UniformBoundsSubmodule248
import Proofs.PolynomialRings.PolynomialRingsNs818Matrix8
import Proofs.MatrixLinear.ValProdEq308
set_option autoImplicit false

namespace ArtinGaloisNs928.PolynomialRingsNs1226
open MvPolynomial IntermediateField Set MatrixLinearNs2160.MatrixLinearNs718.J MatrixLinearNs2160.Val ArtinGaloisNs3042 UniformBounds UniformBounds.MatrixLinearNs176
variable {k K L : Type} [Field k] [CharZero k] [Field K] [Field L] [Algebra k K] [Algebra k L] {n m A : ℕ} {g : K}

theorem matrix_linear_mem_of_mvpoly_poly_lem_134 {ι : Type} [Fintype ι] (O : ValuationSubring K) {a : ι → K} (h : a ≠ 0) : ∃ l, a l ≠ 0 ∧ ∀ l', O.valuation (a l') ≤ O.valuation (a l) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have : Nonempty ι := ⟨i⟩
  obtain ⟨l, hl⟩ := Finite.exists_max fun l => O.valuation (a l)
  exact ⟨l, (Valuation.pos_iff _).1 (((Valuation.pos_iff O.valuation).2 (show a i ≠ 0 from hi)).trans_le (hl i)), hl⟩

section
variable {z u w : Fin n → K} {D : Fin n → Derivation k K K}

theorem mvpolyPolyDef_42 (h : IsInfPlaceFinPlaceExistsPred4 D u ≠ 0) (j : Fin n) : u j ≠ 0 := fun e => h (Matrix.det_eq_zero_of_column_eq_zero j fun a => by simp [e])

theorem matrix_det_prod_ne_zero_lem (h : ∀ j, u j ≠ 0) : IsDerivExistsPred14 D u = (∏ j, u j) * IsInfPlaceFinPlaceExistsPred4 D u := by
  rw [prod_eq_lem_308]
  exact PolynomialRingsNs818.matrix_det_prod_ne_zero_lem h

theorem val_exists_lem_192 {O : ValuationSubring K} (h : ∀ j, O.valuation (u j) = 1) : O.valuation (IsInfPlaceFinPlaceExistsPred4 D u) = O.valuation (IsDerivExistsPred14 D u) := by
  rw [matrix_det_prod_ne_zero_lem fun j => (Valuation.pos_iff _).1 (one_pos.trans_eq (h j).symm), map_mul, map_prod, Finset.prod_eq_one fun j _ => h j, one_mul]

theorem zmodDef_304 {O : ValuationSubring K} (h : ∀ j, u j ∈ O) (h0 : IsDerivExistsPred14 D u ≠ 0) :
    ∃ y : Fin n → K, IsInfPlaceFinPlaceExistsPred4 D y ≠ 0 ∧ (∀ j, O.valuation (y j) = 1) ∧ O.valuation (IsInfPlaceFinPlaceExistsPred4 D y) = O.valuation (IsDerivExistsPred14 D u) := by
  have : ∀ j, ∃ y, O.valuation y = 1 ∧ ∀ a, D a y = D a (u j) := fun j => by
    rcases ((O.valuation_le_one_iff _).2 (h j)).lt_or_eq with l | l
    · exact ⟨1 + u j, O.valuation.map_one_add_of_lt l, fun a => by simp⟩
    · exact ⟨u j, l, fun _ => rfl⟩
  choose y core_arithmetic_le_lem_1694 primeDef_78 using this
  have e : IsDerivExistsPred14 D y = IsDerivExistsPred14 D u := congrArg Matrix.det (Matrix.ext fun a b => primeDef_78 b a)
  have t : O.valuation (IsInfPlaceFinPlaceExistsPred4 D y) = O.valuation (IsDerivExistsPred14 D u) := (val_exists_lem_192 core_arithmetic_le_lem_1694).trans (congrArg _ e)
  exact ⟨y, (Valuation.pos_iff _).1 (((Valuation.pos_iff _).2 h0).trans_eq t.symm), core_arithmetic_le_lem_1694, t⟩

theorem polynomial_rings_exists_lem_308 (f : UniformBounds.ArtinGaloisNs1316 z D) (O : ValuationSubring K) : ∃ u : Fin n → K, (∀ j, u j ∈ O) ∧ IsDerivExistsPred14 D u ≠ 0 := by
  have : ∀ j, ∃ y, y ∈ O ∧ ∃ c : K, c ≠ 0 ∧ ∀ a, D a y = c * D a (z j) := fun j => by
    rcases O.mem_or_inv_mem (z j) with h | h
    · exact ⟨z j, h, 1, one_ne_zero, fun a => (one_mul _).symm⟩
    · exact ⟨(z j)⁻¹, h, -(z j)⁻¹ ^ 2, neg_ne_zero.2 (pow_ne_zero _ (inv_ne_zero (f.tb.1.ne_zero j))), fun a => by
        rw [Derivation.leibniz_inv, smul_eq_mul]⟩
  choose y polynomial_rings_eq_lem_7340 c c0 e using this
  refine ⟨y, polynomial_rings_eq_lem_7340, ?_⟩
  have d : (Matrix.of fun a b => D a (y b)) = Matrix.diagonal c := Matrix.ext fun a b => by
    rw [Matrix.of_apply, e, f.dual, Matrix.diagonal_apply]
    split_ifs with h
    · rw [h, mul_one]
    · rw [mul_zero]
  rw [IsDerivExistsPred14, d, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun j _ => c0 j

theorem artin_galois_exists_lem_16 (matrixLinearDef_1116 : MvpolyPolyCoeffStruct60) (val_abs_ne_zero_lem_4 : IsMatrixLinearExistsPred558) (val_iff_lem_404 : IsMatrixLinearExistsPred654) (f : UniformBounds.ArtinGaloisNs1316 z D) {V : ValuationSubring K} (IsConvexMeasureLePred102 : MatrixLinearRingNs4 k V) (w : Fin n → K) {y : K}
    (hy : 1 < V.valuation y) : ArtinGaloisNs1958 D V 1 (IsInfPlaceFinPlaceExistsPred4 D w) (V.valuation y) := by
  obtain h | ⟨u, i, val_iff_lem_160, un⟩ := val_iff_lem_404 k K f.fg _ z D f V IsConvexMeasureLePred102
  · exact (h _).mono hy.le
  by_cases polynomial_rings_lt_lem_158 : IsInfPlaceFinPlaceExistsPred4 D w = 0
  · exact ⟨0, fun _ => zero_mem V, by rw [polynomial_rings_lt_lem_158, map_zero]; exact zero_le⟩
  obtain ⟨-, artinGaloisDef_1218, -, -, j, -⟩ := val_abs_ne_zero_lem_4 k K f.fg _ V u i val_iff_lem_160
  obtain ⟨E, d⟩ := (matrixLinearDef_1116 k K f.fg _ u val_iff_lem_160.1).1.exists
  have c : IsDerivExistsPred14 D w = IsDerivExistsPred14 D u * IsDerivExistsPred14 E w := ((matrixLinearDef_1116 k K f.fg _ u val_iff_lem_160.1).2 z D f).2 E d w
  have l : V.valuation (IsDerivExistsPred14 E w * u i) ≤ ∏ j, V.valuation (w j) := (j E d w).1
  have sumDef_200 : 0 < V.valuation y := one_pos.trans hy
  have t : 1 ≤ V.valuation y * V.valuation (u i) := by
    have s := un.2.2 y⁻¹ (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hy)
    rw [map_inv₀] at s
    exact (mul_inv_cancel₀ sumDef_200.ne').symm.trans_le (mul_le_mul' le_rfl s)
  rw [← map_prod, map_mul] at l
  refine ⟨u, artinGaloisDef_1218, le_of_mul_le_mul_left ?_ ((Valuation.pos_iff V.valuation).2 (Finset.prod_ne_zero_iff.2 fun j (_ : j ∈ Finset.univ) => mvpolyPolyDef_42 polynomial_rings_lt_lem_158 j))⟩
  calc V.valuation (∏ j, w j) * V.valuation (IsInfPlaceFinPlaceExistsPred4 D w) = V.valuation (IsDerivExistsPred14 D u) * V.valuation (IsDerivExistsPred14 E w) := by
        rw [← map_mul, ← matrix_det_prod_ne_zero_lem (mvpolyPolyDef_42 polynomial_rings_lt_lem_158), c, map_mul]
    _ ≤ V.valuation (IsDerivExistsPred14 D u) * V.valuation (IsDerivExistsPred14 E w) * (V.valuation y * V.valuation (u i)) := le_mul_of_one_le_right' t
    _ = V.valuation (IsDerivExistsPred14 E w) * V.valuation (u i) * (V.valuation y * V.valuation (IsDerivExistsPred14 D u) ^ 1) := by
        rw [pow_one]
        ac_rfl
    _ ≤ _ := mul_le_mul' l le_rfl

variable {ι α : Type} [Fintype ι] [Fintype α] {J : Set ι} {x : ι → K} {a : α → K} {j : ι}

omit [Fintype ι] in
theorem val_exists_lem_36 {V : ValuationSubring K} (hj : j ∈ J) (o : ¬ MatrixLinearNs2764 J V.valuation x) : ∃ i, V.valuation (x j) < V.valuation (x i) := by
  by_contra! H
  exact o ⟨j, hj, H⟩

theorem tac_step_4 (matrixLinearDef_1116 : MvpolyPolyCoeffStruct60) (val_abs_ne_zero_lem_4 : IsMatrixLinearExistsPred558) (val_iff_lem_404 : IsMatrixLinearExistsPred654) (f : UniformBounds.ArtinGaloisNs1316 z D) (hL : Log2 D J x m a g) (hj : j ∈ J) (xj : x j ≠ 0) (l : α) :
    ArtinGaloisNs636 D m (fun V => UniformBounds.ht (Sum.elim (fun i => x i / x j) fun l' => a l' / a l) V ^ (m + 1)) (g / a l) := by
  intro V IsConvexMeasureLePred102
  obtain ⟨l', w, abs_lt_lem_228, h⟩ := hL V IsConvexMeasureLePred102.1 IsConvexMeasureLePred102.2
  replace h : V.valuation g ≤ V.valuation (a l' * IsInfPlaceFinPlaceExistsPred4 D w ^ m) := h
  have key : ArtinGaloisNs1958 D V 1 (IsInfPlaceFinPlaceExistsPred4 D w) (UniformBounds.ht (Sum.elim (fun i => x i / x j) fun l' => a l' / a l) V) := by
    by_cases o : MatrixLinearNs2764 J V.valuation x
    · refine ⟨w, fun i => (V.valuation_le_one_iff _).1 (abs_lt_lem_228 o i).le, ?_⟩
      rw [pow_one, val_exists_lem_192 (abs_lt_lem_228 o)]
      exact le_mul_of_one_le_left' (artin_galois_le_lem_100 _ _)
    · obtain ⟨i, hi⟩ := val_exists_lem_36 hj o
      refine (artin_galois_exists_lem_16 matrixLinearDef_1116 val_abs_ne_zero_lem_4 val_iff_lem_404 f IsConvexMeasureLePred102 w (y := x i / x j) ?_).mono (val_le_lem_190 (Sum.elim (fun i => x i / x j) fun l' => a l' / a l) V (Sum.inl i))
      rwa [map_div₀, one_lt_div₀ ((Valuation.pos_iff _).2 xj)]
  obtain ⟨u, h_step_hyp_23610, e⟩ := key
  refine ⟨u, h_step_hyp_23610, ?_⟩
  rw [pow_one] at e
  calc V.valuation (g / a l) = V.valuation g * V.valuation (a l)⁻¹ := by rw [div_eq_mul_inv, map_mul]
    _ ≤ V.valuation (a l' * IsInfPlaceFinPlaceExistsPred4 D w ^ m) * V.valuation (a l)⁻¹ := mul_le_mul' h le_rfl
    _ = V.valuation (a l' / a l) * V.valuation (IsInfPlaceFinPlaceExistsPred4 D w) ^ m := by
        rw [div_eq_mul_inv, map_mul, map_mul, map_pow, mul_right_comm]
    _ ≤ _ * (_ * V.valuation (IsDerivExistsPred14 D u)) ^ m :=
        mul_le_mul' (val_le_lem_190 (Sum.elim (fun i => x i / x j) fun l' => a l' / a l) V (Sum.inr l')) (pow_le_pow_left' e m)
    _ = _ := by rw [mul_pow, ← mul_assoc, ← pow_succ']

omit [Fintype ι] [Fintype α] in
theorem matrix_linear_prop_of_matrix_lem {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {ν : Valuation K Γ} {M : Γ} {V : ValuationSubring K} (IsConvexMeasureLePred102 : MatrixLinearRingNs4 k V)
    (e : V.valuation.IsEquiv ν) (h : ∀ w : Fin n → K, ∃ t, ν (IsDerivExistsPred14 D w) = M * t ∧ t ≤ ν (∏ j, w j) ∧ ((∀ j, w j ∈ V) → t < 1))
    (hL : Log2 D J x m a g) (hj : j ∈ J) (xj : x j ≠ 0) (matrixLinearDef_936 : g ≠ 0) (m0 : 0 < m) (PolynomialRingsNs498 : 0 < A) :
    ∃ l i, ν (g ^ A * x j) < M ^ (m * A) * ν (a l ^ A * x i) := by
  obtain ⟨l, w, abs_lt_lem_228, hw⟩ := hL V IsConvexMeasureLePred102.1 IsConvexMeasureLePred102.2
  replace hw : ν g ≤ ν (a l * IsInfPlaceFinPlaceExistsPred4 D w ^ m) := (e _ _).1 hw
  have nz : a l * IsInfPlaceFinPlaceExistsPred4 D w ^ m ≠ 0 := (Valuation.pos_iff ν).1 (((Valuation.pos_iff ν).2 matrixLinearDef_936).trans_le hw)
  have al : 0 < ν (a l) := (Valuation.pos_iff ν).2 (left_ne_zero_of_mul nz)
  have lw : IsInfPlaceFinPlaceExistsPred4 D w ≠ 0 := ne_zero_pow m0.ne' (right_ne_zero_of_mul nz)
  have convexMeasureDef_642 : 0 < ν (IsInfPlaceFinPlaceExistsPred4 D w) := (Valuation.pos_iff ν).2 lw
  obtain ⟨t, t1, t2, matrix_linear_le_lem_2088⟩ := h w
  rw [matrix_det_prod_ne_zero_lem (mvpolyPolyDef_42 lw), map_mul] at t1
  have P0 : 0 < ν (∏ j, w j) := (Valuation.pos_iff ν).2 (Finset.prod_ne_zero_iff.2 fun j _ => mvpolyPolyDef_42 lw j)
  have le : ν (IsInfPlaceFinPlaceExistsPred4 D w) ≤ M := le_of_mul_le_mul_left (t1.trans_le ((mul_le_mul' le_rfl t2).trans_eq (mul_comm _ _))) P0
  obtain ⟨i, hi⟩ : ∃ i, ν (IsInfPlaceFinPlaceExistsPred4 D w) ^ (m * A) * ν (x j) < M ^ (m * A) * ν (x i) := by
    by_cases o : MatrixLinearNs2764 J V.valuation x
    · have p1 : ν (∏ j, w j) = 1 := by
        rw [map_prod]
        exact Finset.prod_eq_one fun j _ => e.eq_one_iff_eq_one.1 (abs_lt_lem_228 o j)
      rw [p1, one_mul] at t1
      have lt : ν (IsInfPlaceFinPlaceExistsPred4 D w) < M := t1.trans_lt (mul_lt_of_lt_one_right (convexMeasureDef_642.trans_le le) (matrix_linear_le_lem_2088 fun j => (V.valuation_le_one_iff _).1 (abs_lt_lem_228 o j).le))
      exact ⟨j, mul_lt_mul_of_pos_right (pow_lt_pow_left₀ lt zero_le (mul_pos m0 PolynomialRingsNs498).ne') ((Valuation.pos_iff ν).2 xj)⟩
    · obtain ⟨i, hi⟩ := val_exists_lem_36 hj o
      exact ⟨i, (mul_lt_mul_of_pos_left (e.lt_iff_lt.1 hi) (pow_pos convexMeasureDef_642 _)).trans_le (mul_le_mul' (pow_le_pow_left' le _) le_rfl)⟩
  refine ⟨l, i, ?_⟩
  calc ν (g ^ A * x j) = ν g ^ A * ν (x j) := by rw [map_mul, map_pow]
    _ ≤ ν (a l * IsInfPlaceFinPlaceExistsPred4 D w ^ m) ^ A * ν (x j) := mul_le_mul' (pow_le_pow_left' hw A) le_rfl
    _ = ν (a l) ^ A * (ν (IsInfPlaceFinPlaceExistsPred4 D w) ^ (m * A) * ν (x j)) := by rw [map_mul, map_pow, mul_pow, ← pow_mul, mul_assoc]
    _ < ν (a l) ^ A * (M ^ (m * A) * ν (x i)) := mul_lt_mul_of_pos_left hi (pow_pos al A)
    _ = _ := by rw [map_mul, map_pow, mul_left_comm]

end

theorem val_iff_of_mvpoly_poly_lem_4 (matrixLinearDef_1116 : MvpolyPolyCoeffStruct60) (val_abs_ne_zero_lem_4 : IsMatrixLinearExistsPred558) [Algebra K L] [IsScalarTower k K L] [Algebra.IsAlgebraic K L] {z : Fin (n + 1) → K} {D : Fin (n + 1) → Derivation k K K}
    (f : UniformBounds.ArtinGaloisNs1316 z D) {D' : Fin (n + 1) → Derivation k L L} (c : ∀ b a, D' b (algebraMap K L a) = algebraMap K L (D b a))
    (U : ValuationSubring L) (u : Fin (n + 1) → L) (u0 : u 0 ≠ 0)
    (p : U.valuation (u 0) < 1) (q : ∀ P : MvPolynomial (Fin n) k, P ≠ 0 → U.valuation (aeval (fun i => u i.succ) P) = 1) :
    ∃ V : ValuationSubring K, MatrixLinearRingNs4 k V ∧ (∀ a b, V.valuation a ≤ V.valuation b ↔ U.valuation (algebraMap K L a) ≤ U.valuation (algebraMap K L b)) ∧
      ∀ w : Fin (n + 1) → K, ∃ t, U.valuation (algebraMap K L (IsDerivExistsPred14 D w)) = U.valuation (matrix_det_prod_eq_lem_42 D' u) * t ∧
        t ≤ U.valuation (algebraMap K L (∏ j, w j)) ∧ ((∀ j, w j ∈ V) → t < 1) := by
  obtain ⟨R, artinGaloisDef_1580, submodule_iff_lem_122⟩ : ∃ R : IntermediateField K L, FiniteDimensional K R ∧ ∀ i, u i ∈ R :=
    ⟨adjoin K (range u), finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, fun i => subset_adjoin K _ ⟨i, rfl⟩⟩
  have := IsScalarTower.of_algebraMap_eq (R := k) (S := R) (A := L) fun _ => rfl
  obtain ⟨v, rfl⟩ : ∃ v : Fin (n + 1) → R, IsScalarTower.toAlgHom k R L ∘ v = u := ⟨fun i => ⟨_, submodule_iff_lem_122 i⟩, rfl⟩
  have := fg_top_iff.1 f.fg
  have fg : ArtinGaloisNs k R := fg_top_iff.2 (.comp k K R)
  have e := PolynomialRingsNs818.val_mem_lem_58 (algebraMap R L) U
  have p' := (e.lt_one_iff_lt_one (x := v 0)).2 p
  obtain ⟨a, b⟩ := PolynomialRingsNs818.propIndicator (k := k) _ (fun h => u0 (congrArg Subtype.val h)) p' fun P h =>
    e.eq_one_iff_eq_one.2 ((congrArg _ (comp_aeval_apply _ (IsScalarTower.toAlgHom k R L) P)).trans (q P h))
  have tb := a.isTranscendenceBasis_of_trdeg_le_of_finite (f.tb.algebraMap_comp (A := R)).cardinalMk_eq_trdeg.ge
  obtain ⟨IsConvexMeasureLePred102, -, -, -, j, -⟩ := val_abs_ne_zero_lem_4 k R fg _ _ v 0 ⟨tb, p', b⟩
  obtain ⟨E, d⟩ := (matrixLinearDef_1116 k R fg _ v tb).1.exists
  have := tb.isAlgebraic_field
  have := charZero_of_injective_algebraMap (algebraMap k R).injective
  have s : ∀ i : Fin n, U.valuation ((IsScalarTower.toAlgHom k R L ∘ v) i.succ) = 1 := fun i => (congrArg _ (aeval_X _ i).symm).trans (q _ (X_ne_zero i))
  refine ⟨(U.comap (algebraMap R L)).comap (algebraMap K R), ⟨GT.MatrixLinearNs1344.val_exists_of_mvpoly_poly_lem (K := K) _ IsConvexMeasureLePred102.1, fun c =>
      show algebraMap K R _ ∈ U.comap _ from IsScalarTower.algebraMap_apply k K R c ▸ IsConvexMeasureLePred102.2 c⟩,
    fun a b => (PolynomialRingsNs818.val_mem_lem_58 (algebraMap K R) (U.comap (algebraMap R L)) a b).trans (e (algebraMap K R a) (algebraMap K R b)),
    fun w => ⟨U.valuation (IsScalarTower.toAlgHom k R L (IsDerivExistsPred14 E (algebraMap K R ∘ w) * v 0)), ?_, ?_,
      fun h_mem_hyp_434 => e.lt_one_iff_lt_one.1 ((j E d _).2 h_mem_hyp_434)⟩⟩
  · rw [(schemes_curves_eq_lem_1144 c w).symm.trans (matrix_det_eq_lem_118 d.dual (IsScalarTower.toAlgHom k R L) D' (algebraMap K R ∘ w)), PolynomialRingsNs818.matrix_det_prod_ne_zero_lem (Fin.forall_fin_succ.2 ⟨u0, fun i =>
      (Valuation.pos_iff _).1 (one_pos.trans_eq (s i).symm)⟩), Fin.prod_univ_succ, map_mul, map_mul, map_mul, map_prod, Finset.prod_eq_one fun i _ => s i,
      mul_one, map_mul, map_mul]
    exact (mul_assoc _ _ _).trans ((mul_comm _ _).trans (mul_assoc _ _ _))
  · have r : (∏ i, (U.comap (algebraMap R L)).valuation ((algebraMap K R ∘ w) i)) =
        (U.comap (algebraMap R L)).valuation (algebraMap K R (∏ i, w i)) := by
      rw [map_prod, map_prod]
      rfl
    exact (e (IsDerivExistsPred14 E (algebraMap K R ∘ w) * v 0) (algebraMap K R (∏ i, w i))).1 ((j E d (algebraMap K R ∘ w)).1.trans_eq r)

end ArtinGaloisNs928.PolynomialRingsNs1226
