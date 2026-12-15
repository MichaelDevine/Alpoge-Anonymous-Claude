import Proofs.SchemesCurves.MatrixLinearNs2430MatrixLinearNs2112
import Proofs.MatrixLinear.CoreArithmeticNs2522DiscrFinrankDvdPart2

section

open ExplicitBounds.LinearRecurrenceNatNs
namespace CoreArithmeticNs2522

open Matrix MatrixLinearNs2430 RealInnerProductSpace

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {j U U' V : Matrix κ κ ℝ} {E E' a b : Matrix κ κ ℤ}
    {k : ℕ}

private abbrev matrixDef_18 : Matrix κ κ ℤ →+* Matrix κ κ ℝ := (Int.castRingHom ℝ).mapMatrix

private theorem artin_galois_eq_lem_1156 (ha : a ∈ matrixMatrixDef_220 j) (E : Matrix κ κ ℤ) :
    jᵀ * matrixDef_18 (aᵀ * E) = (matrixDef_18 a)ᵀ * (jᵀ * matrixDef_18 E) := by
  rw [map_mul, ← mul_assoc, ← mul_assoc, ← transpose_mul,
    show j * matrixDef_18 a = matrixDef_18 a * j from (matrix_linear_iff_lem_530.2 ha).symm,
    transpose_mul]
  rfl

private theorem tensor_liouville_exists_of_matrix_lem (h : MatrixLinearNs780 j E k) (X : Matrix κ κ ℤ) :
    ∃ b, E * b = k • X := by
  obtain ⟨D, hD⟩ := h.exponent
  refine ⟨-Dᵀ * X, ?_⟩
  rw [← mul_assoc, mul_neg, ← neg_mul, ← h.alternating, ← transpose_mul, hD, transpose_smul,
    transpose_one,
    smul_mul_assoc, one_mul]

open scoped MatrixOrder in
private theorem factor_zeros_in_closed_ball (h : MatrixLinearNs780 j E k) : ∃ U, IsUnit U ∧ jᵀ * matrixDef_18 E = Uᵀ * U :=
  CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 h.positive.isStrictlyPositive

private theorem tensor_liouville_eq_lem_270 (hU : jᵀ * matrixDef_18 E = Uᵀ * U) (hU' : jᵀ * matrixDef_18 E' = U'ᵀ * U')
    (hV : U * V = 1)
    (ha : a ∈ matrixMatrixDef_220 j) (hb : E * b = k • (aᵀ * E')) :
      U * matrixDef_18 b = k • ((U' * matrixDef_18 a * V)ᵀ * U') := by
  have e := congrArg (fun X => Vᵀ * (jᵀ * matrixDef_18 X)) hb
  simp only [map_nsmul, mul_smul_comm, artin_galois_eq_lem_1156 ha, hU'] at e
  rw [map_mul, ← mul_assoc jᵀ, hU, ← mul_assoc, ← mul_assoc, ← transpose_mul, hV, transpose_one,
    one_mul] at e
  simp only [e, transpose_mul, mul_assoc]

omit [DecidableEq κ] in
private theorem tensor_liouville_prop_of_matrix_lem_4 {c : ℝ} (h : (V * Vᵀ).trace ≤ c) (U : Matrix κ κ ℝ) :
    (c • (Uᵀ * U) - (V * U)ᵀ * (V * U)).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg (by simp [IsHermitian, mul_assoc]) fun z => ?_
  rw [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, ← mulVec_mulVec,
    ← mulVec_mulVec,
    dotProduct_mulVec, dotProduct_mulVec z, vecMul_transpose, vecMul_transpose, ← mulVec_mulVec,
      sub_nonneg]
  generalize U *ᵥ z = y
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun i _ =>
    mul_self_nonneg (y i)))
  simp only [trace, diag, mul_apply, transpose_apply, dotProduct, mulVec,
    Finset.sum_mul Finset.univ (fun i => ∑ _l, _),
    ← sq]
  exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _

private theorem tensor_liouville_prop_of_card_lem (hU : jᵀ * matrixDef_18 E = Uᵀ * U)
    (hU' : jᵀ * matrixDef_18 E' = U'ᵀ * U') (hV : U * V = 1)
    (k₀ : k ≠ 0) (ha : a ∈ matrixMatrixDef_220 j) {c t : ℕ} (ht : Fintype.card κ ≤ t)
    (h : (k • (U' * matrixDef_18 a * V) * (k • (U' * matrixDef_18 a * V))ᵀ).trace ≤
      c * (k • (U * matrixDef_18 1 * V) * (k • (U * matrixDef_18 1 * V))ᵀ).trace) :
    (jᵀ * ((c * t) • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef := by
  rw [show ∀ X : Matrix κ κ ℤ, X.map ((↑) : ℤ → ℝ) = matrixDef_18 X from fun _ => rfl]
  have k₁ : (0 : ℝ) < k := Nat.cast_pos.2 k₀.bot_lt
  rw [map_one, mul_one, hV] at h
  generalize hW : U' * matrixDef_18 a * V = W at h
  simp only [transpose_smul, smul_mul_assoc, mul_smul_comm, trace_smul, transpose_one, mul_one,
    trace_one] at h
  simp only [nsmul_eq_mul, mul_le_mul_iff_right₀ k₁] at h
  have e : W * U = U' * matrixDef_18 a := by rw [← hW, mul_assoc, mul_eq_one_comm.1 hV, mul_one]
  have key := tensor_liouville_prop_of_matrix_lem_4 (h.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 ht) c.cast_nonneg))
    U
  rw [e, ← Nat.cast_mul, Nat.cast_smul_eq_nsmul, transpose_mul, ← mul_assoc, mul_assoc _ U'ᵀ] at key
  rwa [map_sub, map_nsmul, mul_sub, mul_smul_comm, hU, map_mul, ← mul_assoc, artin_galois_eq_lem_1156 ha, hU']

private theorem tensor_liouville_prop_of_euclid_matrix_lem {R : Subring (Matrix κ κ ℤ)} (le : R ≤ matrixMatrixDef_220 j)
    (h : MatrixLinearNs780 j E k)
    (h' : MatrixLinearNs780 j E' k) (k₀ : k ≠ 0) (hU : jᵀ * matrixDef_18 E = Uᵀ * U)
      (hU' : jᵀ * matrixDef_18 E' = U'ᵀ * U')
    (unit : IsUnit U') (hV : U * V = 1) (closed : ∀ a ∈ R, ∀ b, E' * b = aᵀ * E → b ∈ R)
    (dual : ∀ φ : R →+ ℤ, ∃ b : R, ∀ a : R, (a * b : Matrix κ κ ℤ).trace = k * φ a)
    {e : Matrix κ κ ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (κ × κ)} (inner : ∀ A B, ⟪e A, e B⟫ = (A * Bᵀ).trace)
    {ι : R →+ EuclideanSpace ℝ (κ × κ)} (hι : ∀ a, ι a = e (k • (U' * matrixDef_18 a * V))) :
    MatrixLinearNs2112 ι (k ^ 4) := by
  have value (x y : R) (b) (hb : E * b = k • (y.1ᵀ * E')) :
    ⟪ι x, ι y⟫ = (k * (x.1 * b).trace : ℤ) := by
    rw [hι, hι, inner, smul_mul_assoc, trace_smul, mul_assoc, mul_assoc, trace_mul_comm, mul_assoc,
      mul_assoc,
      transpose_smul, smul_mul_assoc, ← tensor_liouville_eq_lem_270 hU hU' hV (le y.2) hb, ← mul_assoc V,
        mul_eq_one_comm.1 hV, one_mul,
      ← map_mul, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
    exact congrArg _ (AddMonoidHom.map_trace (Int.castRingHom ℝ) _).symm
  refine ⟨(injective_iff_map_eq_zero ι).2 fun a ha => ?_, fun x y => ?_, fun φ => ?_⟩
  · rw [hι, e.map_eq_zero_iff, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_eq_zero_iff_right (Nat.cast_ne_zero.2 k₀),
      (IsUnit.of_mul_eq_one_right U hV).mul_left_eq_zero, unit.mul_right_eq_zero] at ha
    exact Subtype.ext (map_injective Int.cast_injective (ha.trans (map_zero matrixDef_18).symm))
  · exact (tensor_liouville_exists_of_matrix_lem h _).elim fun b hb => ⟨_, value x y b hb⟩
  obtain ⟨b, hb⟩ := dual φ
  obtain ⟨y, hy⟩ := tensor_liouville_exists_of_matrix_lem h' (b.1ᵀ * E)
  refine ⟨⟨y, closed _ (nsmul_mem b.2 k) y (by rw [hy, transpose_smul, smul_mul_assoc])⟩, fun x =>
    ?_⟩
  rw [value x _ (k • k • b.1) (by
    have t := congrArg transpose hy
    rw [transpose_mul, transpose_smul, transpose_mul, transpose_transpose, h.alternating,
      h'.alternating, mul_neg,
      neg_mul, smul_neg, neg_inj] at t
    rw [t, mul_smul_comm, mul_smul_comm]), mul_smul_comm, mul_smul_comm, trace_smul, trace_smul, hb]
  simp only [nsmul_eq_mul]
  push_cast
  ring

end

private theorem tensor_liouville_eq_of_sum_lem_8 {R : Type} [Ring R] [Module.IsTorsionFree ℤ R] {u : R ≃+ R}
    {k n r : ℕ} (h : k * n ≠ 0)
    {x : Fin r → R} (span : ∀ m, ∃ c : Fin r → ℤ, n • m = ∑ i, c i • x i) (one : ∀ i,
      u (k • x i) = u 1 * k • x i)
    (m : R) : u m = u 1 * m := by
  obtain ⟨c, hc⟩ := span m
  refine smul_right_injective R (r := ((k * n : ℕ) : ℤ)) (Nat.cast_ne_zero.2 h) ?_
  simp only [natCast_zsmul, ← map_nsmul, ← mul_smul_comm, mul_smul, hc, Finset.smul_sum,
    smul_comm k (c _), map_sum,
    map_zsmul, one, Finset.mul_sum]

private theorem computable_eq_lem_614 : Computable computableDef_40 :=
  have s : Computable fun t : ℕ => t * t := LinearRecurrenceNatNs4.computable_eq_lem_1212 .id .id
  have f : Computable fun t : ℕ => t.factorial ^ 4 :=
    LinearRecurrenceNatNs4.computable_eq_lem_512 (LinearRecurrenceNatNs4.computable_eq_lem_1208 .id) (.const 4)
  have c : Computable fun t : ℕ => matrixLinearDef_866 (t * t) := computable_eq_lem_864.comp s
  LinearRecurrenceNatNs4.computable_eq_lem_1048 (LinearRecurrenceNatNs4.computable_eq_lem_1048 s s)
    (LinearRecurrenceNatNs4.computable_eq_lem_1048 f (LinearRecurrenceNatNs4.computable_eq_lem_1212 f c))

theorem computable_eq_lem_918 : Computable computableDef_2 :=
  have h : Computable fun t => computableDef_34 (computableDef_40 t) :=
    computable_eq_lem_728.comp computable_eq_lem_614
  LinearRecurrenceNatNs4.computable_eq_lem_1212 h .id

theorem MatrixCardStruct12 : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ)
    (R : Subring (Matrix κ κ ℤ)) (E E' : Matrix κ κ ℤ) (t : ℕ), Fintype.card κ ≤ t → R ≤ matrixMatrixDef_220 j →
    MatrixLinearNs780 j E t.factorial → MatrixLinearNs780 j E' t.factorial →
    (∀ a ∈ R, ∀ b, E * b = aᵀ * E → b ∈ R) → (∀ a ∈ R, ∀ b, E' * b = aᵀ * E → b ∈ R) →
    (∀ φ : R →+ ℤ, ∃ b : R, ∀ a : R, (a * b : Matrix κ κ ℤ).trace = t.factorial * φ a) →
    ∃ u ∈ R, IsUnit u ∧ (jᵀ * (computableDef_2 t • E - uᵀ * E' * u).map ((↑) : ℤ → ℝ)).PosSemidef := by
  intro κ _ _ j R E E' t hκ le h h' closed closed' dual
  unfold computableDef_2
  have k₀ := t.factorial_ne_zero
  generalize hk : t.factorial = k at *
  obtain ⟨e, inner, norm⟩ := polynomial_rings_prop_lem_1754 κ
  obtain ⟨U, unit, hU⟩ := factor_zeros_in_closed_ball h
  obtain ⟨U', unit', hU'⟩ := factor_zeros_in_closed_ball h'
  obtain ⟨V, hV, hV'⟩ := isUnit_iff_exists.1 unit
  let ρ (X : Matrix κ κ ℝ) : R →+ Matrix κ κ ℝ :=
    .mk' (fun a => k • (X * matrixDef_18 a * V)) fun a b => by
    rw [Subring.coe_add, map_add, mul_add, add_mul, smul_add]
  obtain ⟨ι, hι⟩ : ∃ ι : Matrix κ κ ℝ → R →+ EuclideanSpace ℝ (κ × κ), ∀ X a,
    ι X a = e (k • (X * matrixDef_18 a * V)) :=
    ⟨fun X => e.toAddEquiv.toAddMonoidHom.comp (ρ X), fun _ _ => rfl⟩
  have emb := tensor_liouville_prop_of_euclid_matrix_lem le h h k₀ hU hU unit hV closed dual inner (hι U)
  have dim : Module.finrank ℝ (EuclideanSpace ℝ (κ × κ)) ≤ t * t := by
    rw [finrank_euclideanSpace, Fintype.card_prod]
    gcongr
  obtain ⟨r, hr, x, basis, n, n₀, span⟩ := emb.artin_galois_exists_lem_144 (pow_ne_zero 4 k₀) dim
  choose y hy using fun i => tensor_liouville_exists_of_matrix_lem h ((x i).1ᵀ * E)
  let w : Fin r ⊕ Fin r → R := Sum.elim (fun i => k • x i) fun i =>
    ⟨y i, closed _ (nsmul_mem (x i).2 k) _ (by rw [hy, transpose_smul, smul_mul_assoc])⟩
  have left (i) : U * matrixDef_18 (w (.inl i)) * V = k • (U * matrixDef_18 (x i) * V) := by
    rw [show (w (.inl i)).1 = k • (x i).1 from rfl, map_nsmul, mul_smul_comm, smul_mul_assoc]
  have right (i) : U * matrixDef_18 (w (.inr i)) * V = (U * matrixDef_18 (w (.inl i)) * V)ᵀ := by
    rw [left, show (w (.inr i)).1 = y i from rfl, tensor_liouville_eq_lem_270 hU hU hV (le (x i).2) (hy i),
      smul_mul_assoc, mul_assoc, hV,
      mul_one, transpose_smul]
  have star (a) : U * matrixDef_18 (w a.swap) * V = (U * matrixDef_18 (w a) * V)ᵀ := by
    rcases a with i | i
    exacts [right i, by rw [right, transpose_transpose]; rfl]
  have small (a) : ‖e (U * matrixDef_18 (w a) * V)‖ ≤ computableDef_40 t := by
    have s (i) : ‖e (U * matrixDef_18 (w (.inl i)) * V)‖ ≤ computableDef_40 t := by
      rw [left, ← hι]
      exact (basis.short i).trans (Nat.cast_le.2 (hk ▸ le_add_left le_add_self))
    rcases a with i | i
    · exact s i
    · refine le_of_eq_of_le ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_) (s i)
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner, inner, right,
        transpose_transpose,
        trace_mul_comm]
  have act (X a) (m : R) :
    ι X (m * w a) = e.conj (LinearMap.mulRight ℝ (U * matrixDef_18 (w a) * V)) (ι X m) := by
    simp only [hι, LinearEquiv.conj_apply_apply, e.symm_apply_apply, LinearMap.mulRight_apply,
      Subring.coe_mul, map_mul,
      smul_mul_assoc, mul_assoc]
    rw [← mul_assoc V U, hV', one_mul]
  have : Module.Finite ℤ R :=
    .of_injective R.subtype.toAddMonoidHom.toIntLinearMap Subtype.val_injective
  have : Module.IsTorsionFree ℤ R :=
    Function.Injective.moduleIsTorsionFree R.subtype Subtype.val_injective fun _ _ =>
      map_zsmul R.subtype _ _
  obtain ⟨u, comm, bound⟩ :=
    FinrankCardNormStruct R _ _ (fun a => AddMonoidHom.mulRight (w a)) _ Sum.swap (ι U) (ι U') _
    (computableDef_40 t)
    (dim.trans (le_add_right le_self_add)) (by
      rw [Fintype.card_sum, Fintype.card_fin]
      exact le_add_right (add_le_add hr hr)) (pow_ne_zero 4 k₀) (hk ▸ le_add_left le_self_add) emb
    (tensor_liouville_prop_of_euclid_matrix_lem le h h' k₀ hU hU' unit' hV closed' dual inner (hι U')) (act U) (act U')
    (fun a p q => by
      obtain ⟨p, rfl⟩ := e.surjective p
      obtain ⟨q, rfl⟩ := e.surjective q
      simp only [LinearEquiv.conj_apply_apply, e.symm_apply_apply, LinearMap.mulRight_apply, inner,
        star]
      rw [transpose_mul q, transpose_transpose, mul_assoc p])
    fun a p => by
      obtain ⟨p, rfl⟩ := e.surjective p
      rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply, LinearMap.mulRight_apply, mul_comm]
      exact (norm _ _).trans (mul_le_mul_of_nonneg_left (small a) (norm_nonneg _))
  have mul := tensor_liouville_eq_of_sum_lem_8 (u := u) (mul_ne_zero k₀ n₀) span
    fun i => (congrArg u (one_mul _)).symm.trans (comm (.inl i) 1)
  generalize computableDef_34 (computableDef_40 t) = c at bound
  refine ⟨u 1, (u 1).2,
    .of_mul_eq_one (u.symm 1).1 (congrArg Subtype.val ((mul _).symm.trans (u.apply_symm_apply 1))),
      ?_⟩
  have key := bound 1
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hι, hι, inner, inner] at key
  exact tensor_liouville_prop_of_card_lem hU hU' hV k₀ (le (u 1).2) hκ key

end CoreArithmeticNs2522

end

namespace CoreArithmeticNs2522

open Matrix

section
variable {κ G : Type} [Fintype κ] [DecidableEq κ] [Group G] {j : Matrix κ κ ℝ}

private def IsMatrixIffPred14 (α : G →* RingAut (matrixMatrixDef_220 j)) : Subring (Matrix κ κ ℤ) :=
  (⨅ s, RingHom.eqLocus (α s).toRingHom (RingHom.id _)).map (matrixMatrixDef_220 j).subtype

private theorem core_arithmetic_mem_of_matrix_lem_8 {α : G →* RingAut (matrixMatrixDef_220 j)} {a : Matrix κ κ ℤ} :
    a ∈ IsMatrixIffPred14 α ↔ ∃ h : a ∈ matrixMatrixDef_220 j, ∀ s, α s ⟨a, h⟩ = ⟨a, h⟩ := by
  simp [IsMatrixIffPred14, Subring.mem_iInf, RingHom.mem_eqLocus]

private theorem matrix_card_eq_lem_8 [Fintype G] (α : G →* RingAut (matrixMatrixDef_220 j)) {d : ℕ}
    (dual : CoreArithmeticNs522 j d)
    (trace : ∀ s a, (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace)
      (φ : IsMatrixIffPred14 α →+ ℤ) :
    ∃ b : IsMatrixIffPred14 α, ∀ a : IsMatrixIffPred14 α,
      (a * b : Matrix κ κ ℤ).trace = (Fintype.card G ^ 2 * d : ℕ) * φ a := by
  have mem (a : matrixMatrixDef_220 j) : ((∑ s, α s a : matrixMatrixDef_220 j) : Matrix κ κ ℤ) ∈ IsMatrixIffPred14 α :=
    core_arithmetic_mem_of_matrix_lem_8.2 ⟨(∑ s, α s a).2, fun u => by
      change α u (∑ s, α s a) = ∑ s, α s a
      rw [map_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun s => by simp⟩
  let T : matrixMatrixDef_220 j →+ IsMatrixIffPred14 α := .mk' (fun a => ⟨_, mem a⟩) fun a b => by
    ext1
    simp [Finset.sum_add_distrib]
  obtain ⟨b, hb⟩ := dual (φ.comp T)
  refine ⟨T b, fun a => ?_⟩
  obtain ⟨ha, fix⟩ := core_arithmetic_mem_of_matrix_lem_8.1 a.2
  have one : T ⟨a, ha⟩ = Fintype.card G • a := by
    ext1
    simp [T, fix]
  have two (s : G) :
    ((a : Matrix κ κ ℤ) * (α s b : Matrix κ κ ℤ)).trace = d * (Fintype.card G * φ a) := by
    have := trace s (⟨a, ha⟩ * b)
    rw [map_mul, fix, Subring.coe_mul, Subring.coe_mul, hb, AddMonoidHom.comp_apply, one,
      map_nsmul] at this
    simpa using this
  change ((a : Matrix κ κ ℤ) * ((∑ s, α s b : matrixMatrixDef_220 j) : Matrix κ κ ℤ)).trace = _
  rw [AddSubmonoidClass.coe_finsetSum, Finset.mul_sum, trace_sum]
  simp only [two]
  simp
  ring

end

theorem computable_eq_lem_1036 : Computable computableDef_14 :=
  computable_eq_lem_918.comp (g := fun t : ℕ => t + ((16 ^ t) ^ t) ^ 2 * t.factorial) (by fun_prop)

theorem MatrixCardStruct18 : ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
    (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ MatrixLinearNs726) (χ : G →* MatrixLinearNs726) (E E' : Matrix κ κ ℤ)
      (t : ℕ),
    Fintype.card κ ≤ t → CoreArithmeticNs522 j t.factorial → MatrixLinearNs780 j E t.factorial →
      MatrixLinearNs780 j E' t.factorial →
    (∀ s, MatrixLinearNs1224 (ρ s) (χ s) E E) → (∀ s, MatrixLinearNs1224 (ρ s) (χ s) E' E') →
    (∀ s a, CombinatoricsGraphNs14 j j a → ∃ a', CombinatoricsGraphNs14 j j a' ∧ MatrixLinearNs944 (ρ s) (ρ s) a a') →
    ∃ u, IsUnit u ∧ CombinatoricsGraphNs14 j j u ∧ (∀ s, MatrixLinearNs944 (ρ s) (ρ s) u u) ∧
      (jᵀ * (computableDef_14 t • E - uᵀ * E' * u).map ((↑) : ℤ → ℝ)).PosSemidef := by
  intro κ G _ _ _ j ρ χ E E' t hκ dual matrix_linear_eq_of_mvpoly_poly_lem_274 witt_subspace_eq_of_computable_lem_6 conj conj' lin
  obtain ⟨α, hα⟩ := matrix_eq_lem_1300 lin
  have trace (s a) : (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace := by
    refine sub_eq_zero.1 (zero_dvd_iff.1 (MatrixLinearNs726.discr_finrank_dvd_lem (Dvd.intro 0 ?_)))
    have t (X : Matrix κ κ ℤ) : ((X.trace : ℤ) : MatrixLinearNs726) = (X.map (↑)).trace := by
      simp [Matrix.trace]
    rw [Int.cast_sub, t, t, hα, trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul,
      sub_self, mul_zero]
  have adjoint {F} (hF : ∀ s, MatrixLinearNs1224 (ρ s) (χ s) F F) (s) (a b : matrixMatrixDef_220 j)
      (e : F * b = (a : Matrix κ κ ℤ)ᵀ * E) : F * α s b = (α s a : Matrix κ κ ℤ)ᵀ * E :=
        MatrixLinearNs726.matrix_linear_eq_lem_104 (by
    rw [matrix_linear_eq_of_matrix_lem_366, matrix_linear_eq_of_matrix_lem_366, transpose_map, hα, hα, matrix_linear_iff_lem_462.1 (hF s),
      matrix_linear_iff_lem_462.1 (conj s), ← matrix_linear_eq_of_matrix_lem_888, ← matrix_linear_eq_of_matrix_lem_834, ← transpose_map,
      ← matrix_linear_eq_of_matrix_lem_366, ← matrix_linear_eq_of_matrix_lem_366, e])
  let π : MatrixLinearNs726 →+* ZMod 16 := Pi.evalRingHom (fun N : ℕ+ => ZMod N) 16
  let φ := (π.mapMatrix.toMonoidHom.comp ρ).toHomUnits
  have ker {s} (hs : s ∈ φ.ker) : π.mapMatrix (ρ s) = 1 := congrArg Units.val hs
  have one (u) (hu : u ∈ φ.ker) : α u = 1 :=
    matrix_linear_eq_of_mvpoly_poly_lem_274.matrix_linear_eq_of_matrix_zmod_lem_28 t.factorial_ne_zero (trace u) (adjoint conj u) fun a => by
      have := congrArg π.mapMatrix (hα u a)
      rw [map_mul, map_mul, ker hu, ker (inv_mem hu), one_mul, mul_one] at this
      exact this.symm
  have inj := Units.val_injective.comp (QuotientGroup.kerLift_injective φ)
  let _ := Fintype.ofInjective _ inj
  have card : Fintype.card (G ⧸ φ.ker) ≤ (16 ^ t) ^ t :=
    (Fintype.card_le_of_injective _ inj).trans (by
    rw [← Fintype.card_congr of, Fintype.card_fun, Fintype.card_fun, ZMod.card]
    exact (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hκ) _).trans
      (Nat.pow_le_pow_right (by positivity) hκ))
  have d := Nat.factorial_dvd_factorial (le_self_add (a := t)
    (b := ((16 ^ t) ^ t) ^ 2 * t.factorial))
  let β := QuotientGroup.lift _ α one
  have closed {F} (polynomial_rings_eq_lem_4284 : MatrixLinearNs780 j F t.factorial) (hF : ∀ s,
    MatrixLinearNs1224 (ρ s) (χ s) F F) :
      ∀ a ∈ IsMatrixIffPred14 β, ∀ b, F * b = aᵀ * E → b ∈ IsMatrixIffPred14 β := fun a ha b e => by
    obtain ⟨ha, fix⟩ := core_arithmetic_mem_of_matrix_lem_8.1 ha
    refine core_arithmetic_mem_of_matrix_lem_8.2 ⟨polynomial_rings_eq_lem_4284.matrix_linear_mem_lem_506 matrix_linear_eq_of_mvpoly_poly_lem_274 ha e, ?_⟩
    rintro ⟨s⟩
    have := adjoint hF s ⟨a, ha⟩ ⟨b, polynomial_rings_eq_lem_4284.matrix_linear_mem_lem_506 matrix_linear_eq_of_mvpoly_poly_lem_274 ha e⟩ e
    rw [show α s ⟨a, ha⟩ = ⟨a, ha⟩ from fix s, ← e] at this
    obtain ⟨D, hD⟩ := polynomial_rings_eq_lem_4284.exponent
    have q := congrArg (D * ·) this
    simp only [← mul_assoc, hD, smul_mul_assoc, one_mul] at q
    exact Subtype.ext (Matrix.ext fun x y =>
      nsmul_right_injective t.factorial_ne_zero (congrFun₂ q x y))
  obtain ⟨u, hu, unit, pos⟩ := MatrixCardStruct12 κ j (IsMatrixIffPred14 β) E E' _ (hκ.trans le_self_add)
    (fun a ha => (core_arithmetic_mem_of_matrix_lem_8.1 ha).1)
    (matrix_linear_eq_of_mvpoly_poly_lem_274.polynomial_rings_eq_lem_88 d) (witt_subspace_eq_of_computable_lem_6.polynomial_rings_eq_lem_88 d) (closed matrix_linear_eq_of_mvpoly_poly_lem_274 conj) (closed witt_subspace_eq_of_computable_lem_6 conj') fun ψ => by
      obtain ⟨m, hm⟩ : Fintype.card (G ⧸ φ.ker) ^ 2 * t.factorial ∣
          (t + ((16 ^ t) ^ t) ^ 2 * t.factorial).factorial :=
        Nat.dvd_factorial (Nat.mul_pos (pow_pos Fintype.card_pos _) t.factorial_pos)
          (le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left card _)))
      refine (matrix_card_eq_lem_8 β dual (by rintro ⟨s⟩; exact trace s) (m • ψ)).imp fun b e a =>
        (e a).trans ?_
      simp [hm, mul_assoc]
  obtain ⟨hu, fix⟩ := core_arithmetic_mem_of_matrix_lem_8.1 hu
  refine ⟨u, unit, matrix_linear_iff_lem_530.2 hu, fun s => ?_, pos⟩
  have := hα s ⟨u, hu⟩
  rw [show α s ⟨u, hu⟩ = ⟨u, hu⟩ from fix s] at this
  rw [MatrixLinearNs944]
  conv_rhs => rw [show u.map ((↑) : ℤ → MatrixLinearNs726) = _ from this, mul_assoc, ← map_mul,
    inv_mul_cancel, map_one, mul_one]

end CoreArithmeticNs2522
