import Proofs.Matrix.MatrixLinearMapRingHomEq12
import Proofs.Matrix.MatrixSubmoduleLinearMapEq38

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace AuxNs1671.AuxNs31
open Matrix aux_sym_6671 aux_sym_6671.L AuxNs1671.S
open aux_sym_9078 (AuxNs196 aux_sym_2941 aux_sym_5808 aux_sym_822 AuxNs382 aux_sym_3628)
open aux_sym_2832 (aux_sym_241 aux_sym_6869 auxDef_11792 aux_sym_8656 AuxNs4330)
variable {n g r : ℕ} {𝔲 : aux_sym_2832.Sub r} {D : aux_sym_2482 n} {ρ : aux_sym_3583 n ℚ →ₗ[ℚ] AuxNs196 (g + r) ℚ} {τ : aux_sym_3628 g} {x y : aux_sym_3583 n ℝ} {a : AuxNs196 g ℝ}

theorem trace_lt_of_matrix_lem_2 {ι κ : Type} [Fintype ι] [Fintype κ] {Q : Matrix ι ι ℝ} (h : Q.PosDef) {V : Matrix ι κ ℝ} (z : V ≠ 0) :
    0 < (Vᵀ * Q * V).trace := by
  obtain ⟨j, c⟩ : ∃ j, V.col j ≠ 0 := by_contra fun c => z (Matrix.ext fun i j => congrFun (not_not.1 fun q => c ⟨j, q⟩) i)
  rw [Matrix.mul_assoc]
  exact Finset.sum_pos' (fun j _ => h.posSemidef.dotProduct_mulVec_nonneg (V.col j)) ⟨j, Finset.mem_univ j, h.dotProduct_mulVec_pos c⟩
theorem aux_lem_25008 (h : aux_sym_2941 a) (c : ∀ b, aux_sym_2941 b → a * b = b * a) : a = 0 := aux_eq_lem_4159 fun u => by
  have j := J_squared (Fin g) ℝ
  have e := c (vecMulVec u u * J (Fin g) ℝ) (by simp [aux_sym_2941, J_transpose, mul_assoc])
  have e' : a * vecMulVec u u + vecMulVec u u * aᵀ = 0 := by
    rw [aux_sym_2941] at h
    linear_combination (norm := noncomm_ring) (a * vecMulVec u u + vecMulVec u u * aᵀ) * j - e * J (Fin g) ℝ - vecMulVec u u * h * J (Fin g) ℝ
  have := congrArg (fun A => u ⬝ᵥ A *ᵥ a *ᵥ u) e'
  simp only [add_mulVec, ← mulVec_mulVec, vecMulVec_mulVec, op_smul_eq_smul, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul,
    zero_mulVec, dotProduct_zero, dotProduct_mulVec u aᵀ, vecMul_transpose] at this
  have p : ∀ w : aux_sym_9078.aux_sym_6975 g → ℝ, 0 ≤ w ⬝ᵥ w := fun w => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  obtain q | q := mul_eq_zero.1 (show (a *ᵥ u) ⬝ᵥ (a *ᵥ u) * (u ⬝ᵥ u) = 0 by
    nlinarith [mul_nonneg (p (a *ᵥ u)) (p u), mul_self_nonneg (u ⬝ᵥ a *ᵥ u)]) <;> simp [dotProduct_self_eq_zero.1 q]
theorem aux_lem_24679 (c : ℝ) (a : AuxNs196 g ℝ) : aux_sym_241 c a (0 : aux_sym_8656 g r ℝ) 0 =
    reindex (aux_sym_2832.aux_sym_7858 g r) (aux_sym_2832.aux_sym_7858 g r) (fromBlocks a 0 0 (fromBlocks (-c • 1) 0 0 (c • 1))) := by simp [aux_sym_241, aux_sym_2832.aux_sym_7739]
theorem aux_lem_5179 {q a' : AuxNs196 g ℝ} (e : aᵀ * q = -(q * a')) (c : ℝ) :
    (aux_sym_241 c a (0 : aux_sym_8656 g r ℝ) 0)ᵀ * reindex (aux_sym_2832.aux_sym_7858 g r) (aux_sym_2832.aux_sym_7858 g r) (fromBlocks q 0 0 1) =
      -(reindex (aux_sym_2832.aux_sym_7858 g r) (aux_sym_2832.aux_sym_7858 g r) (fromBlocks q 0 0 1) * aux_sym_241 (-c) a' 0 0) := by
  simp only [aux_lem_24679, transpose_submatrix, reindex_apply, submatrix_mul_equiv, fromBlocks_transpose, fromBlocks_multiply]
  ext i j
  obtain ⟨i | i | i, rfl⟩ := (aux_sym_2832.aux_sym_7858 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (aux_sym_2832.aux_sym_7858 g r).surjective j <;> simp [e]
def aux_sym_9424 (ρ : aux_sym_3583 n ℚ →ₗ[ℚ] AuxNs196 (g + r) ℚ) (τ : aux_sym_3628 g) (y : aux_sym_3583 n ℝ) : Prop := τ ∈ aux_sym_5808 g ∧ aux_sym_332 ρ ℝ y = aux_sym_241 0 ((2 : ℝ)⁻¹ • aux_sym_822 τ) 0 0
namespace aux_sym_5800
variable (P : aux_sym_5800 𝔲 D ρ)
include P
theorem aux_sym_198 {Q : AuxNs196 (g + r) ℝ} (h : Q.PosDef) : ∃ H : aux_sym_5046 n ℝ, H.PosDef ∧
    ∀ x x', (aux_sym_332 ρ ℝ x)ᵀ * Q = -(Q * aux_sym_332 ρ ℝ x') → (ad D.L ℝ x)ᵀ * H = -(H * ad D.L ℝ x') := by
  obtain ⟨H, e⟩ : ∃ H : aux_sym_5046 n ℝ, ∀ u v, u ⬝ᵥ H *ᵥ v = ((aux_sym_332 ρ ℝ u)ᵀ * Q * aux_sym_332 ρ ℝ v * Q⁻¹).trace :=
    ⟨of fun i j => ((aux_sym_3042 ℝ (ρ (Pi.single i 1)))ᵀ * Q * aux_sym_3042 ℝ (ρ (Pi.single j 1)) * Q⁻¹).trace, fun u v => by
      simp only [aux_eq_lem_9286, transpose_sum, transpose_smul, Finset.sum_mul, smul_mul_assoc, trace_sum, trace_smul]
      simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, trace_sum, trace_smul, dotProduct, mulVec, of_apply,
        smul_eq_mul, mul_comm (v _)]⟩
  have s : Qᵀ = Q := h.1
  have s' : Q⁻¹ᵀ = Q⁻¹ := h.inv.1
  have i := mul_nonsing_inv Q h.det_pos.ne'.isUnit
  have i' := mul_eq_one_comm.1 i
  refine ⟨H, PosDef.of_dotProduct_mulVec_pos ((conjTranspose_eq_transpose_of_trivial _).trans (aux_lem_10768 fun u v => ?_)) fun u z => ?_,
    fun x x' q => aux_lem_10768 fun u v => ?_⟩
  · rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm, e, e, ← trace_transpose]
    simp only [transpose_mul, transpose_transpose, s, s']
    rw [trace_mul_comm, mul_assoc _ Q]
  · let f := reindexAlgEquiv ℝ ℝ (finSumFinEquiv (m := g + r) (n := g + r))
    have := LT.A.aux_sym_8424 (Q := f Q) (A := f (aux_sym_332 ρ ℝ u)) (B := f (-(Q⁻¹ * (aux_sym_332 ρ ℝ u)ᵀ * Q))) (h.submatrix finSumFinEquiv.symm.injective)
      (by rw [show (f (aux_sym_332 ρ ℝ u))ᵀ = f (aux_sym_332 ρ ℝ u)ᵀ from rfl, ← map_mul, ← map_mul, ← map_neg, mul_neg, neg_neg, ← mul_assoc, ← mul_assoc, i,
        one_mul]) fun c => z (P.aux_injective_lem_224 ((f.map_eq_zero_iff.1 c).trans (map_zero _).symm))
    rw [← map_mul, show ∀ A, (f A).trace = A.trace from fun A => Equiv.sum_comp finSumFinEquiv.symm fun i => A i i, mul_neg, trace_neg,
      neg_neg_iff_pos, mul_assoc, ← mul_assoc, trace_mul_comm, ← mul_assoc] at this
    rwa [star_trivial, e]
  · rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, e, e, P.aux_eq_lem_12519, P.aux_eq_lem_12519,
      eq_neg_iff_add_eq_zero, ← trace_add, ← sub_eq_zero.2 (trace_mul_comm ((aux_sym_332 ρ ℝ u)ᵀ * Q * aux_sym_332 ρ ℝ v * Q⁻¹) (aux_sym_332 ρ ℝ x)ᵀ), ← trace_sub,
      transpose_sub, transpose_mul, transpose_mul]
    generalize (aux_sym_332 ρ ℝ u)ᵀ = U, (aux_sym_332 ρ ℝ x)ᵀ = X, Q⁻¹ = Q' at *
    refine congrArg trace ?_
    linear_combination (norm := noncomm_ring) U * q * aux_sym_332 ρ ℝ v * Q' - U * Q * aux_sym_332 ρ ℝ v * (Q' * q * Q' - Q' * X * i - i' * aux_sym_332 ρ ℝ x' * Q')
theorem aux_lem_276 (M : auxDef_11792) (l : AuxNs382) (h : aux_sym_9424 ρ τ y) : AuxNs94 D y := by
  obtain ⟨aux_sym_9368, xs, aux_sym_6377, -⟩ := (l g).1 τ h.1
  have e := h.2
  rw [aux_sym_9078.aux_sym_9137] at aux_sym_6377
  generalize aux_sym_822 τ = X at aux_sym_9368 xs aux_sym_6377 e
  have aux_sym_4166 : ∀ {κ : Type} (B : Matrix (aux_sym_9078.aux_sym_6975 g) κ ℝ), X * (X * B) = -B := fun B => by
    rw [← Matrix.mul_assoc, aux_sym_9368, Matrix.neg_mul, Matrix.one_mul]
  have aux_sym_3389 : ∀ {x c a v S}, aux_sym_332 ρ ℝ x = aux_sym_241 c a v S →
      aux_sym_332 ρ ℝ (ad D.L ℝ y *ᵥ x) = aux_sym_241 0 ((2 : ℝ)⁻¹ • (X * a - a * X)) ((2 : ℝ)⁻¹ • (X * v)) 0 := fun q => by
    rw [P.aux_lem_8877 M e q]; simp [aux_sym_6869, smul_sub]
  have aux_sym_5344 : ∀ {x c a}, aux_sym_332 ρ ℝ x = aux_sym_241 c a 0 0 → aux_sym_332 ρ ℝ (aux_sym_2332 D.L y *ᵥ x) = aux_sym_241 c (-(X * a * X)) 0 0 := fun q => by
    rw [aux_sym_2332, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, map_add, map_smul, aux_sym_3389 (aux_sym_3389 q), q, aux_sym_7385 M,
      aux_sym_7463 M, aux_lem_4175 M]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, aux_sym_4166, aux_sym_9368]
    exact ⟨by simp, by rw [mul_neg_one]; module, by simp, by simp⟩
  have aux_sym_3129 := (P.aux_sym_6713 M).2 ⟨_, _, e⟩
  refine ⟨aux_sym_3129, fun x m => ?_, ⟨fun i => ∑ j, aux_sym_3042 ℝ (ρ (Pi.single i 1)) (aux_sym_2832.aux_sym_7858 g r (.inr (.inl j))) (aux_sym_2832.aux_sym_7858 g r (.inr (.inr j))),
    fun v m => ?_⟩, fun s m => P.aux_injective_lem_224 ?_⟩
  · obtain ⟨c, a, q⟩ := (P.aux_sym_6713 M).1 m
    refine ⟨P.aux_injective_lem_224 ?_, fun x0 k => ?_⟩
    · rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, map_neg, aux_sym_3389 (aux_sym_3389 (aux_sym_3389 q)), aux_sym_3389 q, aux_eq_lem_14900 M,
        aux_lem_4175 M]
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, aux_sym_4166, aux_sym_9368, mul_neg, neg_mul, mul_one]
      exact ⟨by simp, by module, by simp, by simp⟩
    obtain ⟨H, hp, ha⟩ := P.aux_sym_198 (Q := reindex (aux_sym_2832.aux_sym_7858 g r) (aux_sym_2832.aux_sym_7858 g r) (fromBlocks (-(J (Fin g) ℝ * X)) 0 0 1)) (PosDef.submatrix
      (PosDef.of_dotProduct_mulVec_pos (isHermitian_fromBlocks_iff.2 ⟨aux_sym_6377.1, by simp, by simp, isHermitian_one⟩) fun u z => by
        rw [star_trivial, fromBlocks_mulVec, dotProduct_block]
        simp only [zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
        by_cases c : u ∘ Sum.inl = 0
        · simpa [c] using PosDef.one.dotProduct_mulVec_pos (x := u ∘ Sum.inr) fun d => z (funext (Sum.rec (congrFun c) (congrFun d)))
        · exact add_pos_of_pos_of_nonneg (aux_sym_6377.dotProduct_mulVec_pos c) (PosDef.one.posSemidef.dotProduct_mulVec_nonneg _))
      (aux_sym_2832.aux_sym_7858 g r).symm.injective)
    have aux_sym_6198 := (P.aux_sym_251 M q).1
    obtain ⟨z, rfl, q'⟩ : ∃ z, x = z - c • aux_decl_221 ℝ D.w ∧ aux_sym_332 ρ ℝ z = aux_sym_241 0 a 0 0 := ⟨x + c • aux_decl_221 ℝ D.w, by simp, by
      rw [map_add, map_smul, q, P.aux_sym_7274 M, aux_sym_7385 M, aux_sym_7463 M]; simp⟩
    have a1 := ha z (aux_sym_2332 D.L y *ᵥ z) (by
      rw [q', aux_sym_5344 q']
      simpa using aux_lem_5179 (r := r) (a' := -(X * a * X)) (by
        rw [aux_sym_2941] at aux_sym_6198; linear_combination (norm := noncomm_ring) J (Fin g) ℝ * aux_sym_9368 * a * X - aux_sym_6198 * X) 0)
    have a2 := ha (aux_decl_221 ℝ D.w) (-aux_decl_221 ℝ D.w) (by
      rw [map_neg, P.aux_sym_7274 M, aux_eq_lem_14900 M]; simpa using aux_lem_5179 (r := r) (a := 0) (a' := 0) (by simp) (-1))
    have t : ∀ u, (aux_sym_2332 D.L y *ᵥ u) ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ aux_decl_221 ℝ D.w = u ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ aux_decl_221 ℝ D.w := fun u => by
      rw [aux_sym_2332, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, add_dotProduct, smul_dotProduct, aux_eq_zero_lem_839, smul_zero, add_zero]
    have aux_sym_5336 : z ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ aux_decl_221 ℝ D.w = 0 := by
      have u := hp.det_pos.ne'.isUnit
      have := t z
      rw [trace_eq_lem_82 z, ← trace_transpose, transpose_mul, ← mul_nonsing_inv_cancel_right H (_ * _) u, mul_assoc _ _ H, a1, mul_neg,
        ← mul_assoc, a2, aux_eq_lem_14178, mul_neg, neg_neg, neg_mul, trace_neg, mul_assoc H, trace_mul_comm, nonsing_inv_mul_cancel_left _ _ u,
        ← trace_eq_lem_82, aux_eq_lem_3627 (aux_decl_221 ℝ D.w), t] at this
      linarith
    have aux_sym_5555 : c * (aux_decl_221 ℝ D.w ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ aux_decl_221 ℝ D.w) = 0 := by simpa [aux_sym_5336] using k
    have aux_sym_8248 : aux_sym_2332 D.L y *ᵥ aux_decl_221 ℝ D.w = aux_decl_221 ℝ D.w := P.aux_injective_lem_224 (by rw [aux_sym_5344 (P.aux_sym_7274 M), P.aux_sym_7274 M]; simp)
    have := LT.A.aux_sym_8424 hp a1 fun c0 => x0 (by
      obtain rfl : a = 0 := aux_lem_25008 aux_sym_6198 fun b hb => by
        obtain ⟨u, p⟩ := P.aux_sym_1139 M 0 hb 0 isSymm_zero
        have := P.aux_lem_8877 M q' p
        rw [c0, zero_mulVec, map_zero, ← aux_eq_zero_lem_727 M, aux_lem_4175 M] at this
        exact sub_eq_zero.1 this.2.1.symm
      refine P.aux_injective_lem_224 (q.trans (.trans ((aux_lem_4175 M).2 ⟨(mul_eq_zero.1 aux_sym_5555).symm.imp_left fun aux_sym_3657 => ?_, rfl, rfl, rfl⟩)
        ((aux_eq_zero_lem_727 M).trans (map_zero _).symm)))
      obtain ⟨u, p⟩ := P.aux_sym_1139 M (0 : ℝ) aux_sym_8210 0 isSymm_one
      have := P.aux_lem_8877 M (P.aux_sym_7274 M) p
      rw [show ad D.L ℝ (aux_decl_221 ℝ D.w) = 0 from by_contra fun c1 => (LT.A.aux_sym_8424 hp a2 c1).ne (by
        rw [← trace_eq_lem_82, mulVec_neg, dotProduct_neg, aux_sym_3657, neg_zero]), zero_mulVec, map_zero, ← aux_eq_zero_lem_727 M, aux_lem_4175 M] at this
      exact by_contra fun aux_sym_6612 => by simpa [aux_sym_6869] using congrFun (congrFun this.2.2.2 ⟨0, Nat.pos_of_ne_zero aux_sym_6612⟩) ⟨0, Nat.pos_of_ne_zero aux_sym_6612⟩)
    rw [← trace_eq_lem_82] at this
    change _ ⬝ᵥ (_ * aux_sym_2332 D.L y) *ᵥ _ < 0
    rw [← mulVec_mulVec, mulVec_sub, mulVec_smul, aux_sym_8248, mulVec_sub, dotProduct_sub, mulVec_smul, dotProduct_smul, k, sub_dotProduct,
      smul_dotProduct, aux_eq_lem_3627 (aux_decl_221 ℝ D.w), t, aux_sym_5336]
    simpa using this
  · obtain ⟨V, q⟩ := (P.aux_decl_137 M).1 m
    refine ⟨P.aux_injective_lem_224 ?_, fun v0 => ?_⟩
    · rw [smul_mulVec, pow_two, ← mulVec_mulVec, map_smul, map_neg, aux_sym_3389 (aux_sym_3389 q), q, aux_eq_lem_14900 M, aux_sym_7385 M, aux_lem_4175 M]
      exact ⟨by simp, by simp, by rw [Matrix.mul_smul, aux_sym_4166]; module, by simp⟩
    have := trace_lt_of_matrix_lem_2 aux_sym_6377 (V := V) fun c => v0 (P.aux_injective_lem_224 (by rw [q, c, aux_eq_zero_lem_727 M, map_zero]))
    refine this.trans_eq (.trans ?_ (?_ : ∑ j, aux_sym_332 ρ ℝ (ad D.L ℝ v *ᵥ ad D.L ℝ y *ᵥ v) (aux_sym_2832.aux_sym_7858 g r (.inr (.inl j)))
      (aux_sym_2832.aux_sym_7858 g r (.inr (.inr j))) = _))
    · simp only [P.aux_lem_8877 M q (aux_sym_3389 q), aux_eq_lem_3653]
      refine congrArg trace ?_
      simp only [aux_sym_6869, transpose_smul, transpose_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc Vᵀ,
        eq_neg_of_add_eq_zero_left xs, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc (J _ _)]
      module
    · simp only [aux_eq_lem_9286, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, dotProduct, Finset.sum_mul]
      exact Finset.sum_comm.trans (by simp only [mul_comm])
  · obtain ⟨S, q⟩ := (P.aux_decl_48 M).1 m
    rw [aux_sym_3389 q, map_zero, ← aux_eq_zero_lem_727 M]; simp
end aux_sym_5800
end AuxNs1671.AuxNs31
