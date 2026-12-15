import Proofs.MatrixLinear.CoreArithmeticNs2522DiscrFinrankDvd
import Proofs.TensorLiouville.MatrixLinearNs2430PolynomialRings1754
import Proofs.MatrixLinear.MatrixLinearNs2430MatrixLinearLePart2
import Proofs.MatrixLinear.MatrixLinearNs2430NormExistsSubmodule

namespace CoreArithmeticNs2522

open Matrix MatrixLinearNs2430 RealInnerProductSpace LinearRecurrenceNs142

variable {κ G : Type} [Fintype κ] [DecidableEq κ] [Group G] [Fintype G] [DecidableEq G] {j : Matrix κ κ ℝ}
  {α : G →* RingAut (matrixMatrixDef_220 j)} {E : G → Matrix κ κ ℤ} {k : ℕ}

omit [Fintype κ] [DecidableEq κ] in
private theorem tendsto_eq_lem_538 {X Y : Matrix κ κ ℤ} (k₀ : k ≠ 0) (e : k • X = k • Y) : X = Y :=
  Matrix.ext fun i l => nsmul_right_injective k₀ (congrFun (congrFun e i) l)

private theorem witt_subspace_prop_lem_2 {E X Y : Matrix κ κ ℤ} (h : MatrixLinearNs780 j E k) (k₀ : k ≠ 0) (e : E * X = E * Y) : X = Y := by
  obtain ⟨E', hE⟩ := h.exponent
  have c := congrArg (E' * ·) e
  simp only [← mul_assoc, hE, smul_mul_assoc, one_mul] at c
  exact tendsto_eq_lem_538 k₀ c

private theorem tensor_liouville_eq_of_matrix_lem_46 {E E' : Matrix κ κ ℤ} (h : MatrixLinearNs780 j E k) (k₀ : k ≠ 0) (hE : E' * E = k • 1) :
    E * E' = k • 1 := by
  refine transpose_injective (witt_subspace_prop_lem_2 h k₀ (neg_injective ?_))
  rw [← neg_mul, ← neg_mul, ← h.alternating, ← transpose_mul, ← transpose_mul, mul_assoc, hE, mul_smul_comm,
    smul_mul_assoc, mul_one, one_mul]

private theorem tensor_liouville_eq_of_matrix_lem_32 {a : Matrix κ κ ℤ} (ha : a ∈ matrixMatrixDef_220 j) (E : Matrix κ κ ℤ) :
    jᵀ * (aᵀ * E).map ((↑) : ℤ → ℝ) = (a.map ((↑) : ℤ → ℝ))ᵀ * (jᵀ * E.map (↑)) := by
  rw [← mul_assoc, ← transpose_mul, ← matrix_linear_iff_lem_530.2 ha, transpose_mul, mul_assoc]
  exact congrArg (jᵀ * ·) (Matrix.map_mul (f := Int.castRingHom ℝ))

variable (E) in
private def IsMatrixMatrixEqPred10 (A B : Matrix G G (matrixMatrixDef_220 j)) : Prop :=
  ∀ s u, E u * B u s = (A s u : Matrix κ κ ℤ)ᵀ * E s

variable (α E) in
private def matrixDef_922 : Subring (Matrix G G (matrixMatrixDef_220 j)) where
  carrier := {A | (∀ γ s u, A (γ * s) (γ * u) = α γ (A s u)) ∧ ∃ B, IsMatrixMatrixEqPred10 E A B}
  mul_mem' := by
    rintro A A' ⟨h, B, hB⟩ ⟨h', B', hB'⟩
    refine ⟨fun γ s u => ?_, B' * B, fun s u => ?_⟩
    · rw [mul_apply, mul_apply, map_sum, ← Equiv.sum_comp (Equiv.mulLeft γ)]
      simp [h, h']
    · simp only [mul_apply, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, transpose_sum, Finset.mul_sum,
        Finset.sum_mul, transpose_mul]
      exact Finset.sum_congr rfl fun v _ => by rw [← mul_assoc, hB', mul_assoc, hB, mul_assoc]
  one_mem' := ⟨fun γ s u => by simp [one_apply, apply_ite (α γ)], 1, fun s u => by
    rcases eq_or_ne s u with rfl | h
    · simp
    · simp [h, h.symm]⟩
  add_mem' := by
    rintro A A' ⟨h, B, hB⟩ ⟨h', B', hB'⟩
    exact ⟨fun γ s u => by simp [h, h'], B + B', fun s u => by simp [mul_add, add_mul, hB s u, hB' s u]⟩
  zero_mem' := ⟨by simp, 0, fun s u => by simp⟩
  neg_mem' := by
    rintro A ⟨h, B, hB⟩
    exact ⟨fun γ s u => by simp [h], -B, fun s u => by simp [hB s u]⟩

private theorem convex_measure_prop_lem_20 (hE : ∀ s, MatrixLinearNs780 j (E s) k) (k₀ : k ≠ 0) :
    ∃ L : (G → matrixMatrixDef_220 j) →+ matrixDef_922 α E, ∀ y s u, (L y).1 s u = k • α s (y (s⁻¹ * u)) := by
  choose E' h_exp_le_hyp_114 using fun s => (hE s).exponent
  have e : ∀ s u (a : matrixMatrixDef_220 j), E u * (E' u * a.1ᵀ * E s) = (k • a).1ᵀ * E s := fun s u a => by
    rw [← mul_assoc, ← mul_assoc, tensor_liouville_eq_of_matrix_lem_46 (hE u) k₀ (h_exp_le_hyp_114 u), smul_mul_assoc, one_mul]
    rfl
  refine ⟨.mk' (fun y => ⟨of fun s u => k • α s (y (s⁻¹ * u)), fun γ s u => by simp [mul_assoc],
    of fun u s => ⟨_, (hE u).matrix_linear_mem_lem_506 (hE s) (k • α s (y (s⁻¹ * u))).2 (e s u _)⟩, fun s u => e s u _⟩)
    fun y y' => Subtype.ext (Matrix.ext fun s u => ?_), fun _ _ _ => rfl⟩
  simp

omit [Group G] [DecidableEq κ] in
private theorem tensor_liouville_prop_of_matrix_lem_2 {P : G → Matrix κ κ ℝ} (h : ∀ s, (P s).PosDef) :
    (comp G G κ κ ℝ (diagonal P)).PosDef := by
  refine .of_dotProduct_mulVec_pos (Matrix.ext fun ⟨s, i⟩ ⟨u, l⟩ => ?_) fun x hx => ?_
  · rcases eq_or_ne s u with rfl | c
    · simpa using (h s).1.apply i l
    · simp [c, c.symm]
  obtain ⟨⟨s, i⟩, hi⟩ := Function.ne_iff.1 hx
  refine (Finset.sum_pos' (fun u _ => (h u).posSemidef.dotProduct_mulVec_nonneg fun l => x (u, l))
    ⟨s, Finset.mem_univ s, (h s).dotProduct_mulVec_pos (Function.ne_iff.2 ⟨i, hi⟩)⟩).trans_eq ?_
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, star_trivial]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun l _ => congrArg _ ?_
  rw [Finset.sum_eq_single u (fun v _ c => by simp [c.symm]) (by simp)]
  simp

private theorem sum_exists_lem_64 (hE : ∀ s, MatrixLinearNs780 j (E s) k) (k₀ : k ≠ 0)
    (tr : ∀ s a, (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace)
    (move : ∀ γ s u (a b : matrixMatrixDef_220 j), E u * b = (a : Matrix κ κ ℤ)ᵀ * E s →
      E (γ * u) * α γ b = (α γ a : Matrix κ κ ℤ)ᵀ * E (γ * s)) :
    ∃ F : MatrixLinearNs50 (matrixDef_922 α E) (EuclideanSpace ℝ ((G × κ) × G × κ)), (∀ A, IsMatrixMatrixEqPred10 E A.1 (F.adjoint A).1) ∧
      ∀ A C, ⟪F.embed A, F.embed (F.adjoint C)⟫ =
        (Fintype.card G * ∑ u, (A.1 1 u * C.1 u 1 : Matrix κ κ ℤ).trace : ℤ) := by
  choose B hB using fun A : matrixDef_922 α E => A.2.2
  have back : ∀ A, IsMatrixMatrixEqPred10 E (B A) A.1 := fun A u s => neg_injective <| by
    rw [← neg_mul, ← mul_neg, ← (hE s).alternating, ← (hE u).alternating, ← transpose_mul, hB, transpose_mul,
      transpose_transpose]
  have mem : ∀ A, B A ∈ matrixDef_922 α E := fun A => ⟨fun γ u s => Subtype.ext <| witt_subspace_prop_lem_2 (hE (γ * u)) k₀ <| by
    rw [hB, A.2.1, move γ s u _ _ (hB A s u)], _, back A⟩
  let r : matrixDef_922 α E →+* Matrix (G × κ) (G × κ) ℤ :=
    (compRingEquiv G κ ℤ).toRingHom.comp ((matrixMatrixDef_220 j).subtype.mapMatrix.comp (matrixDef_922 α E).subtype)
  obtain ⟨F, adjoint, inner⟩ := euclid_eq_of_matrix_inj_lem r
    (fun A A' e => Subtype.ext (Matrix.ext fun s u => Subtype.ext (Matrix.ext fun i l =>
      congrFun (congrFun e (s, i)) (u, l))))
    (tensor_liouville_prop_of_matrix_lem_2 fun s => (hE s).positive) (fun A => ⟨B A, mem A⟩) fun A => by
      refine ((compRingEquiv G κ ℝ).map_mul _ (of fun u s => (B A u s).1.map (↑))).symm.trans
        (Eq.trans (congrArg _ (Matrix.ext fun u s => ?_))
          ((compRingEquiv G κ ℝ).map_mul (of fun u s => ((A.1 s u).1.map (↑))ᵀ) _))
      rw [diagonal_mul, mul_diagonal, of_apply, of_apply, ← tensor_liouville_eq_of_matrix_lem_32 (A.1 s u).2, ← hB, mul_assoc]
      exact congrArg (jᵀ * ·) (Matrix.map_mul (f := Int.castRingHom ℝ)).symm
  refine ⟨F, fun A => adjoint ▸ hB A, fun A C => ?_⟩
  have val_exists_of_sum_lem_8 : (⟨B ⟨B C, mem C⟩, mem _⟩ : matrixDef_922 α E) = C :=
    Subtype.ext (Matrix.ext fun u s => Subtype.ext (witt_subspace_prop_lem_2 (hE u) k₀ ((hB _ s u).trans (back C s u).symm)))
  rw [inner, adjoint, val_exists_of_sum_lem_8, ← map_mul, trace, Fintype.sum_prod_type, Int.cast_inj]
  have diagonal : ∀ s, ((A * C).1 s s : Matrix κ κ ℤ).trace = ((A * C).1 1 1 : Matrix κ κ ℤ).trace := fun s => by
    rw [← tr s ((A * C).1 1 1), ← (A * C).2.1, mul_one]
  refine (Finset.sum_congr rfl fun s _ => diagonal s).trans ?_
  simp [mul_apply, trace_sum]

private theorem polynomial_rings_eq_lem_2502 {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MatrixLinearNs50 (matrixDef_922 α E) V}
    (inner : ∀ A C, ⟪F.embed A, F.embed (F.adjoint C)⟫ =
      (Fintype.card G * ∑ u, (A.1 1 u * C.1 u 1 : Matrix κ κ ℤ).trace : ℤ))
    {L : (G → matrixMatrixDef_220 j) →+ matrixDef_922 α E} (hL : ∀ y s u, (L y).1 s u = k • α s (y (s⁻¹ * u))) (dual : CoreArithmeticNs522 j k)
    (φ : matrixDef_922 α E →+ ℤ) : ∃ C, ∀ A, ⟪F.embed A, F.embed C⟫ = (Fintype.card G * k * k * k : ℕ) * φ A := by
  choose b hb using fun u => dual ((φ.comp L).comp (AddMonoidHom.single (fun _ => matrixMatrixDef_220 j) u))
  refine ⟨F.adjoint (L fun v => α v (b v⁻¹)), fun A => ?_⟩
  have row : L (A.1 1) = k • A := Subtype.ext (Matrix.ext fun s u => by
    rw [hL, ← A.2.1, mul_one, mul_inv_cancel_left]
    rfl)
  have one : ∀ u, (A.1 1 u * (L fun v => α v (b v⁻¹)).1 u 1 : Matrix κ κ ℤ).trace =
      k * (k * φ (L (Pi.single u (A.1 1 u)))) := fun u => by
    rw [hL, mul_one, inv_inv, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, RingAut.one_apply,
      AddSubmonoidClass.coe_nsmul, mul_smul_comm, trace_smul, hb, nsmul_eq_mul]
    rfl
  rw [inner, Finset.sum_congr rfl fun u _ => one u, ← Finset.mul_sum, ← Finset.mul_sum, ← map_sum, ← map_sum,
    Finset.univ_sum_single, row, map_nsmul, nsmul_eq_mul]
  push_cast
  ring

private theorem inj_exists_lem_2 (hE : ∀ s, MatrixLinearNs780 j (E s) k) (k₀ : k ≠ 0) {r m : ℕ}
    {x y : Fin r → matrixDef_922 α E} {w ε : matrixDef_922 α E} (hε : ∀ s u, ε.1 s u = k • 1)
    (hy : ∀ i, IsMatrixMatrixEqPred10 E (x i).1 (y i).1) (hx : ∀ i, x i * ε = (Fintype.card G * k) • x i)
    (hw : w * ∑ i, y i * x i = m • ε) : ∃ X : Matrix κ κ ℤ,
      X * ∑ i, ∑ s, (α s ((x i).1 1 1) : Matrix κ κ ℤ)ᵀ * E s * α s ((x i).1 1 1) = (m * k * k) • 1 := by
  have const : ∀ i s u, (x i).1 s u = α s ((x i).1 1 1) := fun i s u => by
    have e : ∀ u, ∑ v, k • (x i).1 s v = (Fintype.card G * k) • (x i).1 s u := fun u => by
      refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) (congrFun (congrFun (congrArg Subtype.val (hx i)) s) u)
      change _ = (x i).1 s v * ε.1 v u
      rw [hε, mul_smul_comm, mul_one]
    rw [← (x i).2.1, mul_one]
    exact Subtype.ext (tendsto_eq_lem_538 (mul_ne_zero Fintype.card_ne_zero k₀)
      (congrArg Subtype.val ((e u).symm.trans (e s))))
  generalize hS : ∑ i, ∑ s, (α s ((x i).1 1 1) : Matrix κ κ ℤ)ᵀ * E s * α s ((x i).1 1 1) = S
  choose E' h_exp_le_hyp_114 using fun s => (hE s).exponent
  have coreArithmeticDef_2130 : ∀ u, E u * (∑ i, y i * x i).1 u 1 = S := fun u => by
    simp only [← hS, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, Matrix.sum_apply, mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => by
      rw [← mul_assoc, hy, const i s u, const i s 1]
  generalize ∑ i, y i * x i = h at hw coreArithmeticDef_2130
  have e : ∑ u, (w.1 1 u).1 * (h.1 u 1).1 = m • k • (1 : Matrix κ κ ℤ) := by
    have e := congrArg (fun A : matrixDef_922 α E => (A.1 1 1).1) hw
    simpa only [Subring.coe_mul, mul_apply, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_nsmul,
      Matrix.smul_apply, hε, OneMemClass.coe_one] using e
  refine ⟨∑ u, w.1 1 u * E' u, ?_⟩
  rw [Finset.sum_mul, mul_comm, mul_smul, mul_smul, ← e, Finset.smul_sum]
  exact Finset.sum_congr rfl fun u _ => by
    rw [← coreArithmeticDef_2130 u, mul_assoc, ← mul_assoc (E' u), h_exp_le_hyp_114, smul_mul_assoc, one_mul, mul_smul_comm]

omit [DecidableEq G] in
private theorem matrix_sum_prop_lem_2 (hE : ∀ s, MatrixLinearNs780 j (E s) k) {r m : ℕ} (m₀ : 0 < m)
    {y : Fin r → G → matrixMatrixDef_220 j} {X : Matrix κ κ ℤ}
    (key : X * ∑ i, ∑ s, (y i s : Matrix κ κ ℤ)ᵀ * E s * y i s = m • 1) :
    MatrixLinearNs780 j (∑ i, ∑ s, (y i s : Matrix κ κ ℤ)ᵀ * E s * y i s) m.factorial := by
  refine ⟨?_, (PosSemidef.posDef_iff_det_ne_zero ?_).2 ?_, ?_⟩
  · simp [transpose_sum, (hE _).alternating, mul_assoc]
  · change (jᵀ * (Int.castRingHom ℝ).mapMatrix _).PosSemidef
    simp only [map_sum, Finset.mul_sum]
    refine posSemidef_sum _ fun i _ => posSemidef_sum _ fun s _ => ?_
    rw [map_mul, ← mul_assoc, show jᵀ * (Int.castRingHom ℝ).mapMatrix _ = _ from tensor_liouville_eq_of_matrix_lem_32 (y i s).2 _]
    exact (hE s).positive.posSemidef.conjTranspose_mul_mul_same _
  · rw [det_mul]
    refine mul_ne_zero (left_ne_zero_of_mul ((det_mul jᵀ _).symm.trans_ne (hE 1).positive.det_pos.ne')) ?_
    rw [← Int.cast_det, Int.cast_ne_zero]
    refine right_ne_zero_of_mul (a := X.det) ?_
    rw [← det_mul, key, ← Nat.cast_smul_eq_nsmul ℤ, det_smul, det_one]
    positivity
  · obtain ⟨q, hq⟩ := Nat.dvd_factorial m₀ le_rfl
    exact ⟨q • X, by rw [smul_mul_assoc, key, smul_smul, mul_comm, ← hq]⟩

private def abelianHeightsDef_196 (t : ℕ) : ℕ :=
  t * t.factorial * t.factorial * t.factorial * matrixLinearDef_866 (t * t * (t * t)) + (t * t * (t * t) + t * t.factorial)

private theorem computable_eq_lem_84 : Computable abelianHeightsDef_196 :=
  have hf : Computable fun t : ℕ => t.factorial := LinearRecurrenceNatNs8.factorial_2 .id
  have h4 : Computable fun t : ℕ => t * t * (t * t) := LinearRecurrenceNatNs8.mul (LinearRecurrenceNatNs8.mul .id .id) (LinearRecurrenceNatNs8.mul .id .id)
  have hc : Computable fun t : ℕ => matrixLinearDef_866 (t * t * (t * t)) := computable_eq_lem_864.comp h4
  LinearRecurrenceNatNs8.add (LinearRecurrenceNatNs8.mul (LinearRecurrenceNatNs8.mul (LinearRecurrenceNatNs8.mul (LinearRecurrenceNatNs8.mul .id hf) hf) hf) hc) (LinearRecurrenceNatNs8.add h4 (LinearRecurrenceNatNs8.mul .id hf))

theorem MatrixCardStruct10 : IsMatrixComputableCardExistsPred4 := by
  have hf : Computable fun t : ℕ => t.factorial := LinearRecurrenceNatNs8.factorial_2 .id
  have hs : Computable fun t : ℕ => IsMatrixLinearLePred74 (abelianHeightsDef_196 t) := computable_eq_lem_940.comp computable_eq_lem_84
  refine ⟨_, LinearRecurrenceNatNs8.mul (LinearRecurrenceNatNs8.mul (LinearRecurrenceNatNs8.factorial_2 hs) hf) hf, fun κ G _ _ _ _ j α E t hκ hG dual hE tr move => ?_⟩
  classical
  have k₀ := t.factorial_ne_zero
  have G₀ : Fintype.card G ≠ 0 := Fintype.card_ne_zero
  obtain ⟨L, hL⟩ := convex_measure_prop_lem_20 (α := α) hE k₀
  obtain ⟨F, adjoint, inner⟩ := sum_exists_lem_64 hE k₀ tr move
  have dim : Module.finrank ℝ (EuclideanSpace ℝ ((G × κ) × G × κ)) ≤ t * t * (t * t) := by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_prod]
    gcongr
  have abelian_heights_prop_lem_706 : F.AbelianHeightsNs130 (abelianHeightsDef_196 t) := fun A => by
    obtain ⟨n, n₀, hn⟩ := norm_abs_ne_zero_of_finrank_lem dim MatrixLinearNs50.matrix_linear_eq_lem_202 (by positivity) (polynomial_rings_eq_lem_2502 inner hL dual) A
    refine ⟨n, n₀, AddSubgroup.closure_mono (fun b hb => ?_) hn⟩
    refine LE.le.trans (α := ℝ) hb (Nat.cast_le.2 (le_add_right ?_))
    gcongr
  have hε : ∀ s u, (L 1).1 s u = t.factorial • 1 := fun s u => by rw [hL, Pi.one_apply, map_one]
  obtain ⟨r, x, w, hx, hw⟩ := abelian_heights_prop_lem_706.sum_exists_of_finrank_lem_4 (dim.trans (le_add_left le_self_add))
    (mul_ne_zero G₀ k₀) (le_add_left (le_add_left (Nat.mul_le_mul_right _ hG))) (e := L 1)
    (Subtype.ext (Matrix.ext fun s u => by
      rw [Subring.coe_mul, mul_apply, AddSubmonoidClass.coe_nsmul, Matrix.smul_apply]
      simp [hε, mul_assoc]))
  obtain ⟨X, key⟩ := inj_exists_lem_2 hE k₀ hε (fun i => adjoint (x i)) hx hw
  exact ⟨r, fun i => (x i).1 1 1, matrix_sum_prop_lem_2 hE (by positivity) key⟩

end CoreArithmeticNs2522
