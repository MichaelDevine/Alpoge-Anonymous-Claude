import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace26
import Proofs.IntermediateField.IntermediateFieldDerivationSubmodule
import Proofs.IntermediateField.IntermediateFieldValuationDerivationLt
import Proofs.IntermediateField.IntermediateFieldDerivationMatrixEq9
set_option autoImplicit false

namespace aux_sym_3197.IntermediateFieldValuationNs36
open MvPolynomial IntermediateField Set AuxNs5267.aux_sym_2504.J AuxNs5267.Val aux_sym_10583 aux_sym_9017 aux_sym_9017.AuxNs572
variable {k K L : Type} [Field k] [CharZero k] [Field K] [Field L] [Algebra k K] [Algebra k L] {n m A : ℕ} {g : K}

theorem aux_sym_7269 {ι : Type} [Fintype ι] (O : ValuationSubring K) {a : ι → K} (h : a ≠ 0) : ∃ l, a l ≠ 0 ∧ ∀ l', O.valuation (a l') ≤ O.valuation (a l) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have : Nonempty ι := ⟨i⟩
  obtain ⟨l, hl⟩ := Finite.exists_max fun l => O.valuation (a l)
  exact ⟨l, (Valuation.pos_iff _).1 (((Valuation.pos_iff O.valuation).2 (show a i ≠ 0 from hi)).trans_le (hl i)), hl⟩

section
variable {z u w : Fin n → K} {D : Fin n → Derivation k K K}

theorem aux_decl_292 (h : auxDef_7729 D u ≠ 0) (j : Fin n) : u j ≠ 0 := fun e => h (Matrix.det_eq_zero_of_column_eq_zero j fun a => by simp [e])

theorem aux_sym_6436 (h : ∀ j, u j ≠ 0) : aux_sym_7980 D u = (∏ j, u j) * auxDef_7729 D u := by
  rw [eq_of_derivation_lem_431]
  exact AuxNs2560.aux_sym_6436 h

theorem aux_eq_lem_15790 {O : ValuationSubring K} (h : ∀ j, O.valuation (u j) = 1) : O.valuation (auxDef_7729 D u) = O.valuation (aux_sym_7980 D u) := by
  rw [aux_sym_6436 fun j => (Valuation.pos_iff _).1 (one_pos.trans_eq (h j).symm), map_mul, map_prod, Finset.prod_eq_one fun j _ => h j, one_mul]

theorem aux_decl_863 {O : ValuationSubring K} (h : ∀ j, u j ∈ O) (h0 : aux_sym_7980 D u ≠ 0) :
    ∃ y : Fin n → K, auxDef_7729 D y ≠ 0 ∧ (∀ j, O.valuation (y j) = 1) ∧ O.valuation (auxDef_7729 D y) = O.valuation (aux_sym_7980 D u) := by
  have : ∀ j, ∃ y, O.valuation y = 1 ∧ ∀ a, D a y = D a (u j) := fun j => by
    rcases ((O.valuation_le_one_iff _).2 (h j)).lt_or_eq with l | l
    · exact ⟨1 + u j, O.valuation.map_one_add_of_lt l, fun a => by simp⟩
    · exact ⟨u j, l, fun _ => rfl⟩
  choose y aux_sym_2778 aux_sym_3206 using this
  have e : aux_sym_7980 D y = aux_sym_7980 D u := congrArg Matrix.det (Matrix.ext fun a b => aux_sym_3206 b a)
  have t : O.valuation (auxDef_7729 D y) = O.valuation (aux_sym_7980 D u) := (aux_eq_lem_15790 aux_sym_2778).trans (congrArg _ e)
  exact ⟨y, (Valuation.pos_iff _).1 (((Valuation.pos_iff _).2 h0).trans_eq t.symm), aux_sym_2778, t⟩

theorem aux_ne_zero_lem_437 (f : aux_sym_9017.AuxStruct153 z D) (O : ValuationSubring K) : ∃ u : Fin n → K, (∀ j, u j ∈ O) ∧ aux_sym_7980 D u ≠ 0 := by
  have : ∀ j, ∃ y, y ∈ O ∧ ∃ c : K, c ≠ 0 ∧ ∀ a, D a y = c * D a (z j) := fun j => by
    rcases O.mem_or_inv_mem (z j) with h | h
    · exact ⟨z j, h, 1, one_ne_zero, fun a => (one_mul _).symm⟩
    · exact ⟨(z j)⁻¹, h, -(z j)⁻¹ ^ 2, neg_ne_zero.2 (pow_ne_zero _ (inv_ne_zero (f.tb.1.ne_zero j))), fun a => by
        rw [Derivation.leibniz_inv, smul_eq_mul]⟩
  choose y aux_sym_10865 c c0 e using this
  refine ⟨y, aux_sym_10865, ?_⟩
  have d : (Matrix.of fun a b => D a (y b)) = Matrix.diagonal c := Matrix.ext fun a b => by
    rw [Matrix.of_apply, e, f.dual, Matrix.diagonal_apply]
    split_ifs with h
    · rw [h, mul_one]
    · rw [mul_zero]
  rw [aux_sym_7980, d, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun j _ => c0 j

theorem aux_sym_308 (aux_sym_7649 : auxDef_12162) (aux_sym_1466 : ringHomAlgHomProdDef) (aux_sym_9242 : auxDef_14280) (f : aux_sym_9017.AuxStruct153 z D) {V : ValuationSubring K} (aux_sym_8177 : aux_sym_10287 k V) (w : Fin n → K) {y : K}
    (hy : 1 < V.valuation y) : aux_sym_6738 D V 1 (auxDef_7729 D w) (V.valuation y) := by
  obtain h | ⟨u, i, aux_sym_3308, un⟩ := aux_sym_9242 k K f.fg _ z D f V aux_sym_8177
  · exact (h _).mono hy.le
  by_cases aux_sym_6643 : auxDef_7729 D w = 0
  · exact ⟨0, fun _ => zero_mem V, by rw [aux_sym_6643, map_zero]; exact zero_le⟩
  obtain ⟨-, aux_sym_8300, -, -, j, -⟩ := aux_sym_1466 k K f.fg _ V u i aux_sym_3308
  obtain ⟨E, d⟩ := (aux_sym_7649 k K f.fg _ u aux_sym_3308.1).1.exists
  have c : aux_sym_7980 D w = aux_sym_7980 D u * aux_sym_7980 E w := ((aux_sym_7649 k K f.fg _ u aux_sym_3308.1).2 z D f).2 E d w
  have l : V.valuation (aux_sym_7980 E w * u i) ≤ ∏ j, V.valuation (w j) := (j E d w).1
  have aux_sym_3129 : 0 < V.valuation y := one_pos.trans hy
  have t : 1 ≤ V.valuation y * V.valuation (u i) := by
    have s := un.2.2 y⁻¹ (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hy)
    rw [map_inv₀] at s
    exact (mul_inv_cancel₀ aux_sym_3129.ne').symm.trans_le (mul_le_mul' le_rfl s)
  rw [← map_prod, map_mul] at l
  refine ⟨u, aux_sym_8300, le_of_mul_le_mul_left ?_ ((Valuation.pos_iff V.valuation).2 (Finset.prod_ne_zero_iff.2 fun j (_ : j ∈ Finset.univ) => aux_decl_292 aux_sym_6643 j))⟩
  calc V.valuation (∏ j, w j) * V.valuation (auxDef_7729 D w) = V.valuation (aux_sym_7980 D u) * V.valuation (aux_sym_7980 E w) := by
        rw [← map_mul, ← aux_sym_6436 (aux_decl_292 aux_sym_6643), c, map_mul]
    _ ≤ V.valuation (aux_sym_7980 D u) * V.valuation (aux_sym_7980 E w) * (V.valuation y * V.valuation (u i)) := le_mul_of_one_le_right' t
    _ = V.valuation (aux_sym_7980 E w) * V.valuation (u i) * (V.valuation y * V.valuation (aux_sym_7980 D u) ^ 1) := by
        rw [pow_one]
        ac_rfl
    _ ≤ _ := mul_le_mul' l le_rfl

variable {ι α : Type} [Fintype ι] [Fintype α] {J : Set ι} {x : ι → K} {a : α → K} {j : ι}

omit [Fintype ι] in
theorem aux_lt_lem_267 {V : ValuationSubring K} (hj : j ∈ J) (o : ¬ aux_sym_10349 J V.valuation x) : ∃ i, V.valuation (x j) < V.valuation (x i) := by
  by_contra! H
  exact o ⟨j, hj, H⟩

theorem aux_sym_1573 (aux_sym_7649 : auxDef_12162) (aux_sym_1466 : ringHomAlgHomProdDef) (aux_sym_9242 : auxDef_14280) (f : aux_sym_9017.AuxStruct153 z D) (hL : AuxNs376 D J x m a g) (hj : j ∈ J) (xj : x j ≠ 0) (l : α) :
    AuxStruct77 D m (fun V => aux_sym_9017.ht (Sum.elim (fun i => x i / x j) fun l' => a l' / a l) V ^ (m + 1)) (g / a l) := by
  intro V aux_sym_8177
  obtain ⟨l', w, aux_sym_4892, h⟩ := hL V aux_sym_8177.1 aux_sym_8177.2
  replace h : V.valuation g ≤ V.valuation (a l' * auxDef_7729 D w ^ m) := h
  have key : aux_sym_6738 D V 1 (auxDef_7729 D w) (aux_sym_9017.ht (Sum.elim (fun i => x i / x j) fun l' => a l' / a l) V) := by
    by_cases o : aux_sym_10349 J V.valuation x
    · refine ⟨w, fun i => (V.valuation_le_one_iff _).1 (aux_sym_4892 o i).le, ?_⟩
      rw [pow_one, aux_eq_lem_15790 (aux_sym_4892 o)]
      exact le_mul_of_one_le_left' (aux_le_lem_338 _ _)
    · obtain ⟨i, hi⟩ := aux_lt_lem_267 hj o
      refine (aux_sym_308 aux_sym_7649 aux_sym_1466 aux_sym_9242 f aux_sym_8177 w (y := x i / x j) ?_).mono (aux_le_lem_7029 (Sum.elim (fun i => x i / x j) fun l' => a l' / a l) V (Sum.inl i))
      rwa [map_div₀, one_lt_div₀ ((Valuation.pos_iff _).2 xj)]
  obtain ⟨u, h_step_20920, e⟩ := key
  refine ⟨u, h_step_20920, ?_⟩
  rw [pow_one] at e
  calc V.valuation (g / a l) = V.valuation g * V.valuation (a l)⁻¹ := by rw [div_eq_mul_inv, map_mul]
    _ ≤ V.valuation (a l' * auxDef_7729 D w ^ m) * V.valuation (a l)⁻¹ := mul_le_mul' h le_rfl
    _ = V.valuation (a l' / a l) * V.valuation (auxDef_7729 D w) ^ m := by
        rw [div_eq_mul_inv, map_mul, map_mul, map_pow, mul_right_comm]
    _ ≤ _ * (_ * V.valuation (aux_sym_7980 D u)) ^ m :=
        mul_le_mul' (aux_le_lem_7029 (Sum.elim (fun i => x i / x j) fun l' => a l' / a l) V (Sum.inr l')) (pow_le_pow_left' e m)
    _ = _ := by rw [mul_pow, ← mul_assoc, ← pow_succ']

omit [Fintype ι] [Fintype α] in
theorem aux_sym_216 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {ν : Valuation K Γ} {M : Γ} {V : ValuationSubring K} (aux_sym_8177 : aux_sym_10287 k V)
    (e : V.valuation.IsEquiv ν) (h : ∀ w : Fin n → K, ∃ t, ν (aux_sym_7980 D w) = M * t ∧ t ≤ ν (∏ j, w j) ∧ ((∀ j, w j ∈ V) → t < 1))
    (hL : AuxNs376 D J x m a g) (hj : j ∈ J) (xj : x j ≠ 0) (aux_sym_6713 : g ≠ 0) (m0 : 0 < m) (aux_sym_2105 : 0 < A) :
    ∃ l i, ν (g ^ A * x j) < M ^ (m * A) * ν (a l ^ A * x i) := by
  obtain ⟨l, w, aux_sym_4892, hw⟩ := hL V aux_sym_8177.1 aux_sym_8177.2
  replace hw : ν g ≤ ν (a l * auxDef_7729 D w ^ m) := (e _ _).1 hw
  have nz : a l * auxDef_7729 D w ^ m ≠ 0 := (Valuation.pos_iff ν).1 (((Valuation.pos_iff ν).2 aux_sym_6713).trans_le hw)
  have al : 0 < ν (a l) := (Valuation.pos_iff ν).2 (left_ne_zero_of_mul nz)
  have lw : auxDef_7729 D w ≠ 0 := ne_zero_pow m0.ne' (right_ne_zero_of_mul nz)
  have aux_sym_7933 : 0 < ν (auxDef_7729 D w) := (Valuation.pos_iff ν).2 lw
  obtain ⟨t, t1, t2, aux_sym_9222⟩ := h w
  rw [aux_sym_6436 (aux_decl_292 lw), map_mul] at t1
  have P0 : 0 < ν (∏ j, w j) := (Valuation.pos_iff ν).2 (Finset.prod_ne_zero_iff.2 fun j _ => aux_decl_292 lw j)
  have le : ν (auxDef_7729 D w) ≤ M := le_of_mul_le_mul_left (t1.trans_le ((mul_le_mul' le_rfl t2).trans_eq (mul_comm _ _))) P0
  obtain ⟨i, hi⟩ : ∃ i, ν (auxDef_7729 D w) ^ (m * A) * ν (x j) < M ^ (m * A) * ν (x i) := by
    by_cases o : aux_sym_10349 J V.valuation x
    · have p1 : ν (∏ j, w j) = 1 := by
        rw [map_prod]
        exact Finset.prod_eq_one fun j _ => e.eq_one_iff_eq_one.1 (aux_sym_4892 o j)
      rw [p1, one_mul] at t1
      have lt : ν (auxDef_7729 D w) < M := t1.trans_lt (mul_lt_of_lt_one_right (aux_sym_7933.trans_le le) (aux_sym_9222 fun j => (V.valuation_le_one_iff _).1 (aux_sym_4892 o j).le))
      exact ⟨j, mul_lt_mul_of_pos_right (pow_lt_pow_left₀ lt zero_le (mul_pos m0 aux_sym_2105).ne') ((Valuation.pos_iff ν).2 xj)⟩
    · obtain ⟨i, hi⟩ := aux_lt_lem_267 hj o
      exact ⟨i, (mul_lt_mul_of_pos_left (e.lt_iff_lt.1 hi) (pow_pos aux_sym_7933 _)).trans_le (mul_le_mul' (pow_le_pow_left' le _) le_rfl)⟩
  refine ⟨l, i, ?_⟩
  calc ν (g ^ A * x j) = ν g ^ A * ν (x j) := by rw [map_mul, map_pow]
    _ ≤ ν (a l * auxDef_7729 D w ^ m) ^ A * ν (x j) := mul_le_mul' (pow_le_pow_left' hw A) le_rfl
    _ = ν (a l) ^ A * (ν (auxDef_7729 D w) ^ (m * A) * ν (x j)) := by rw [map_mul, map_pow, mul_pow, ← pow_mul, mul_assoc]
    _ < ν (a l) ^ A * (M ^ (m * A) * ν (x i)) := mul_lt_mul_of_pos_left hi (pow_pos al A)
    _ = _ := by rw [map_mul, map_pow, mul_left_comm]

end

theorem alg_hom_prod_iff_of_derivation_lem (aux_sym_7649 : auxDef_12162) (aux_sym_1466 : ringHomAlgHomProdDef) [Algebra K L] [IsScalarTower k K L] [Algebra.IsAlgebraic K L] {z : Fin (n + 1) → K} {D : Fin (n + 1) → Derivation k K K}
    (f : aux_sym_9017.AuxStruct153 z D) {D' : Fin (n + 1) → Derivation k L L} (c : ∀ b a, D' b (algebraMap K L a) = algebraMap K L (D b a))
    (U : ValuationSubring L) (u : Fin (n + 1) → L) (u0 : u 0 ≠ 0)
    (p : U.valuation (u 0) < 1) (q : ∀ P : MvPolynomial (Fin n) k, P ≠ 0 → U.valuation (aeval (fun i => u i.succ) P) = 1) :
    ∃ V : ValuationSubring K, aux_sym_10287 k V ∧ (∀ a b, V.valuation a ≤ V.valuation b ↔ U.valuation (algebraMap K L a) ≤ U.valuation (algebraMap K L b)) ∧
      ∀ w : Fin (n + 1) → K, ∃ t, U.valuation (algebraMap K L (aux_sym_7980 D w)) = U.valuation (aux_sym_6083 D' u) * t ∧
        t ≤ U.valuation (algebraMap K L (∏ j, w j)) ∧ ((∀ j, w j ∈ V) → t < 1) := by
  obtain ⟨R, aux_sym_10732, aux_sym_6506⟩ : ∃ R : IntermediateField K L, FiniteDimensional K R ∧ ∀ i, u i ∈ R :=
    ⟨adjoin K (range u), finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, fun i => subset_adjoin K _ ⟨i, rfl⟩⟩
  have := IsScalarTower.of_algebraMap_eq (R := k) (S := R) (A := L) fun _ => rfl
  obtain ⟨v, rfl⟩ : ∃ v : Fin (n + 1) → R, IsScalarTower.toAlgHom k R L ∘ v = u := ⟨fun i => ⟨_, aux_sym_6506 i⟩, rfl⟩
  have := fg_top_iff.1 f.fg
  have fg : AuxNs15 k R := fg_top_iff.2 (.comp k K R)
  have e := AuxNs2560.aux_sym_7829 (algebraMap R L) U
  have p' := (e.lt_one_iff_lt_one (x := v 0)).2 p
  obtain ⟨a, b⟩ := AuxNs2560.aux_sym_294 (k := k) _ (fun h => u0 (congrArg Subtype.val h)) p' fun P h =>
    e.eq_one_iff_eq_one.2 ((congrArg _ (comp_aeval_apply _ (IsScalarTower.toAlgHom k R L) P)).trans (q P h))
  have tb := a.isTranscendenceBasis_of_trdeg_le_of_finite (f.tb.algebraMap_comp (A := R)).cardinalMk_eq_trdeg.ge
  obtain ⟨aux_sym_8177, -, -, -, j, -⟩ := aux_sym_1466 k R fg _ _ v 0 ⟨tb, p', b⟩
  obtain ⟨E, d⟩ := (aux_sym_7649 k R fg _ v tb).1.exists
  have := tb.isAlgebraic_field
  have := charZero_of_injective_algebraMap (algebraMap k R).injective
  have s : ∀ i : Fin n, U.valuation ((IsScalarTower.toAlgHom k R L ∘ v) i.succ) = 1 := fun i => (congrArg _ (aeval_X _ i).symm).trans (q _ (X_ne_zero i))
  refine ⟨(U.comap (algebraMap R L)).comap (algebraMap K R), ⟨GT.IntermediateFieldDerivationNs28.aux_sym_7164 (K := K) _ aux_sym_8177.1, fun c =>
      show algebraMap K R _ ∈ U.comap _ from IsScalarTower.algebraMap_apply k K R c ▸ aux_sym_8177.2 c⟩,
    fun a b => (AuxNs2560.aux_sym_7829 (algebraMap K R) (U.comap (algebraMap R L)) a b).trans (e (algebraMap K R a) (algebraMap K R b)),
    fun w => ⟨U.valuation (IsScalarTower.toAlgHom k R L (aux_sym_7980 E (algebraMap K R ∘ w) * v 0)), ?_, ?_,
      fun h_step_5050 => e.lt_one_iff_lt_one.1 ((j E d _).2 h_step_5050)⟩⟩
  · rw [(alg_hom_eq_of_derivation_lem_14 c w).symm.trans (eq_of_derivation_lem_281 d.dual (IsScalarTower.toAlgHom k R L) D' (algebraMap K R ∘ w)), AuxNs2560.aux_sym_6436 (Fin.forall_fin_succ.2 ⟨u0, fun i =>
      (Valuation.pos_iff _).1 (one_pos.trans_eq (s i).symm)⟩), Fin.prod_univ_succ, map_mul, map_mul, map_mul, map_prod, Finset.prod_eq_one fun i _ => s i,
      mul_one, map_mul, map_mul]
    exact (mul_assoc _ _ _).trans ((mul_comm _ _).trans (mul_assoc _ _ _))
  · have r : (∏ i, (U.comap (algebraMap R L)).valuation ((algebraMap K R ∘ w) i)) =
        (U.comap (algebraMap R L)).valuation (algebraMap K R (∏ i, w i)) := by
      rw [map_prod, map_prod]
      rfl
    exact (e (aux_sym_7980 E (algebraMap K R ∘ w) * v 0) (algebraMap K R (∏ i, w i))).1 ((j E d (algebraMap K R ∘ w)).1.trans_eq r)

end aux_sym_3197.IntermediateFieldValuationNs36
