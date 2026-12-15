import Proofs.LinearRecurrence.CoreArithmeticNs2402MultiplicativeSpectrumPoint

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402
open Matrix
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open Lie (MatrixLinearNs34)
variable {n l p : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k : CoreArithmeticNs1920 n A} {x y Z Z' : IsPolynomialRingsEqPred490 n A}

theorem polynomial_rings_exists_lem {ι : Type} (I : Ideal A) [IsAdicComplete I A] (T : (ι → A) → ι → A)
    (h : ∀ k v v', (∀ i, v i - v' i ∈ I ^ k) → ∀ i, T v i - T v' i ∈ I ^ (k + 1)) : ∃! v, T v = v := by
  have m : ∀ k (a b : A), a ≡ b [SMOD (I ^ k • ⊤ : Submodule A A)] ↔ a - b ∈ I ^ k := fun k a b => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  have z : ∀ v v' : ι → A, (∀ k i, v i - v' i ∈ I ^ k) → v = v' := fun v v' e => funext fun i => sub_eq_zero.1
    (IsHausdorff.haus (I := I) inferInstance _ fun k => (m k _ _).2 ((sub_zero (v i - v' i)).symm ▸ e k i))
  have it : ∀ k v v' i, T^[k] v i - T^[k] v' i ∈ I ^ k := fun k v v' => by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact h k _ _ ih
  choose v core_arithmetic_eq_lem_15176 using fun i => IsPrecomplete.prec (I := I) inferInstance (f := fun k => T^[k] 0 i) fun {a b} e => (m _ _ _).2 (by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le e
    rw [Function.iterate_add_apply]; exact it a _ _ i)
  have e : T v = v := z _ _ fun k i => Ideal.pow_le_pow_right k.le_succ (by
    have := sub_mem ((m _ _ _).1 (core_arithmetic_eq_lem_15176 i (k + 1))) (h k _ _ (fun i => (m _ _ _).1 (core_arithmetic_eq_lem_15176 i k)) i)
    rwa [Function.iterate_succ_apply', sub_sub_sub_cancel_left] at this)
  exact ⟨v, e, fun w q => z _ _ fun k i => by
    simpa only [Function.iterate_fixed q, Function.iterate_fixed e] using it k w v i⟩
theorem det_sum_exists_lem {K P P' Q Q' : CoreArithmeticNs1920 n A} (u : IsUnit K.det) (hP : Pᵀ * K = K * P') (hQ : Qᵀ * K = K * Q') (hg : gᵀ * K = K * g') :
    Q * (g * P) = g * P ↔ P' * g' * Q' = P' * g' := by
  have e1 : (g * P)ᵀ * K = K * (P' * g') := by rw [transpose_mul, mul_assoc, hg, ← mul_assoc, hP, mul_assoc]
  have e2 : (Q * (g * P))ᵀ * K = K * (P' * g' * Q') := by rw [transpose_mul, mul_assoc, hQ, ← mul_assoc, e1, mul_assoc]
  have v := (isUnit_iff_isUnit_det K).2 u
  exact ⟨fun h => v.mul_left_cancel (by rw [← e2, ← e1, h]), fun h => transpose_injective (v.mul_right_cancel (by rw [e2, e1, h]))⟩
theorem matrix_linear_eq_lem_11010 (a : IsArtinGaloisNeZeroPred6 H Λ g) : gᵀ * matrix_linear_mem_lem_2370 H.L A = matrix_linear_mem_lem_2370 H.L A * g⁻¹ :=
  (mul_nonsing_inv_cancel_right g _ (det_eq_of_matrix_lem_126 a)).symm.trans (congrArg (· * g⁻¹) (L.MatrixLinearNs2814.matrix_linear_mem_lem_2370 a.1.2 (mul_nonsing_inv _ (det_eq_of_matrix_lem_126 a))))
theorem matrix_linear_eq_zero_lem_504 (a : AbelianHeightsNs112 H μ Λ Z) : MatrixLinearNs16 H μ A *ᵥ Z = Z := funext fun i => by
  by_cases z : Z i = 0
  · simp [MatrixLinearNs16, mulVec_diagonal, z]
  · simp [MatrixLinearNs16, mulVec_diagonal, (a i z).1]
theorem matrix_linear_eq_lem_9566 (e : MatrixLinearNs16 H μ A *ᵥ Z = Z) (a : LinearRecurrenceNs128 H Λ Z) : AbelianHeightsNs112 H μ Λ Z := fun i z =>
  ⟨by_contra fun c => z (by rw [← e]; simp [MatrixLinearNs16, mulVec_diagonal, c]), a i z⟩
theorem matrix_linear_eq_lem_8450 : computable_eq_lem_48 H μ g * MatrixLinearNs16 H μ A = MatrixLinearNs16 H μ A * g * MatrixLinearNs16 H μ A ∧ MatrixLinearNs16 H μ A * computable_eq_lem_48 H μ g = MatrixLinearNs16 H μ A * g * MatrixLinearNs16 H μ A := by
  rw [computable_eq_lem_48, add_mul, mul_add, sub_mul, mul_sub, mul_assoc _ _ (MatrixLinearNs16 H μ A), ← mul_assoc (MatrixLinearNs16 H μ A) (_ * g), ← mul_assoc _ _ g, CoreArithmeticNs170]
  simp
theorem matrix_linear_eq_lem_10640 (τ : A →+* B) : (MatrixLinearNs16 H μ A).map τ = MatrixLinearNs16 H μ B := (diagonal_map (map_zero τ)).trans (by simp [MatrixLinearNs16, apply_ite τ])
theorem sum_eq_of_matrix_lem_222 (τ : A →+* B) : (computable_eq_lem_48 H μ g).map τ = computable_eq_lem_48 H μ (g.map τ) := by
  have : τ.mapMatrix (MatrixLinearNs16 H μ A) = MatrixLinearNs16 H μ B := matrix_linear_eq_lem_10640 τ
  show τ.mapMatrix _ = _
  rw [computable_eq_lem_48, map_add, map_mul, map_mul, map_sub, map_one, this]; rfl
theorem ideal_matrix_le_lem (u : IsUnit (computable_eq_lem_48 H μ g)) (τ : A →+* B) : IsUnit (computable_eq_lem_48 H μ (g.map τ)) := by
  rw [← sum_eq_of_matrix_lem_222]; exact u.map τ.mapMatrix
theorem val_mem_lem_76 {I : Ideal A} (j : I ≤ Ideal.jacobson ⊥) {a : A} (h : IsUnit (Ideal.Quotient.mk I a)) : IsUnit a := by
  obtain ⟨b, e⟩ := h.exists_right_inv
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  have := Ideal.mem_jacobson_bot.1 (j (Ideal.Quotient.eq.1 (show Ideal.Quotient.mk I (a * b) = Ideal.Quotient.mk I 1 from e))) 1
  exact isUnit_of_mul_isUnit_left (y := b) (by simpa using this)
variable (p H μ) in
def mvpolyPolyDef_12 (f : CoreArithmeticNs1920 n A) : CoreArithmeticNs1920 n A := of fun i j => (p : A) ^ (H.wt i ⬝ᵥ μ - H.wt j ⬝ᵥ μ).toNat * f i j
theorem matrix_inj_mem_lem (τ : A →+* B) : (mvpolyPolyDef_12 p H μ f).map τ = mvpolyPolyDef_12 p H μ (f.map τ) := Matrix.ext fun _ _ => by simp [mvpolyPolyDef_12]
theorem det_eq_lem_188 {S} (a : IsMultiplicativeSpectrumPoint H S f) : IsMultiplicativeSpectrumPoint H S (mvpolyPolyDef_12 p H μ f) := fun i j e => a i j (right_ne_zero_of_mul e)
theorem matrix_det_eq_lem_372 : artin_galois_exists_of_poly_lem H μ (coeffDef_30 p H μ A * g) = (computable_eq_lem_48 H (-μ) g).det := by
  rw [twoBlockTriangular_det _ (fun i => H.wt i ⬝ᵥ μ = 1) fun i a j b => by
    simp [computable_eq_lem_48, MatrixLinearNs16, a, one_apply_ne (ne_of_apply_ne (H.wt · ⬝ᵥ μ) (b ▸ a)), diagonal_apply_ne _ (ne_of_apply_ne (H.wt · ⬝ᵥ μ) (b ▸ a))],
    show toSquareBlockProp (computable_eq_lem_48 H (-μ) g) (fun i => ¬ H.wt i ⬝ᵥ μ = 1) = 1 from Matrix.ext fun i j => by
      simp [computable_eq_lem_48, MatrixLinearNs16, toSquareBlockProp_def, i.2, one_apply, diagonal_apply, Subtype.ext_iff], det_one, mul_one]
  exact congrArg det (Matrix.ext fun i j => by
    simp [computable_eq_lem_48, MatrixLinearNs16, coeffDef_30, toSquareBlockProp_def, i.2, j.2, one_apply, diagonal_apply])

namespace ArtinGaloisNs636
variable (G : ArtinGaloisNs636 H μ A)
include G
theorem matrix_iff_lem_112 : CoreArithmeticNs3732 H μ f ↔ MatrixLinearNs16 H μ A * f * MatrixLinearNs16 H μ A = MatrixLinearNs16 H μ A * f ∧ MatrixLinearNs16 H (-μ) A * (f * MatrixLinearNs16 H (-μ) A) = f * MatrixLinearNs16 H (-μ) A := by
  simp only [CoreArithmeticNs3732, ← Matrix.ext_iff, ← forall_and, MatrixLinearNs16, diagonal_mul, mul_diagonal, dotProduct_neg, neg_inj]
  refine forall₂_congr fun i j => ?_
  obtain ⟨a, b⟩ := abs_le.1 (G.w i)
  obtain ⟨c, d⟩ := abs_le.1 (G.w j)
  generalize H.wt i ⬝ᵥ μ = u at *
  generalize H.wt j ⬝ᵥ μ = v at *
  interval_cases u <;> interval_cases v <;> simp [eq_comm]
theorem matrix_linear_eq_zero_lem_1294 : MatrixLinearNs16 H μ A *ᵥ G.h = 0 := funext fun i => by
  by_cases z : G.h i = 0
  · simp [MatrixLinearNs16, mulVec_diagonal, z]
  · simp [MatrixLinearNs16, mulVec_diagonal, show H.wt i = 0 from G.linear_recurrence_eq_lem_362 i z]
theorem matrix_linear_eq_zero_lem_1332 (a : CoreArithmeticNs3732 H μ f) : MatrixLinearNs16 H μ A *ᵥ f *ᵥ G.h = 0 := by
  rw [mulVec_mulVec, ← (G.matrix_iff_lem_112.1 a).1, ← mulVec_mulVec, matrix_linear_eq_zero_lem_1294, mulVec_zero]
theorem matrix_linear_le_lem_170 (a : IsArtinGaloisNeZeroPred6 H Λ f) (u : IsUnit (computable_eq_lem_48 H μ f)) (z : MatrixLinearNs16 H μ A *ᵥ f *ᵥ G.h = 0) : CoreArithmeticNs3732 H μ f := by
  have y : CoreArithmeticNs3732 H μ (ad H.L A (f *ᵥ G.h)) := matrix_linear_iff_of_matrix_lem_60.2 (LinearRecurrenceNs128.ad fun i e => by
    have : H.wt i ⬝ᵥ μ ≠ -1 := fun c => e (by simpa [MatrixLinearNs16, mulVec_diagonal, c] using congrFun z i)
    have := abs_le.1 (G.w i)
    show 0 ≤ _ ⬝ᵥ μ
    omega)
  have core_arithmetic_le_lem_1694 := (G.matrix_iff_lem_112.1 y).1
  have e := a.1.2 G.h
  rw [G.linear_recurrence_eq_lem_392] at e
  have d : PolynomialRingsNs1498 H μ A * MatrixLinearNs16 H μ A = -MatrixLinearNs16 H μ A := by
    rw [PolynomialRingsNs1498, MatrixLinearNs16, diagonal_mul_diagonal, diagonal_neg]; congr; ext i; split_ifs with c <;> simp [*]
  have y2 : MatrixLinearNs16 H μ A * ad H.L A (f *ᵥ G.h) = -MatrixLinearNs16 H μ A := u.mul_right_cancel (by
    rw [← core_arithmetic_le_lem_1694, mul_assoc, neg_mul, matrix_linear_eq_lem_8450.2, ← mul_assoc, ← mul_assoc, core_arithmetic_le_lem_1694, mul_assoc _ _ f, ← e, mul_assoc, mul_assoc, d,
      mul_neg, mul_neg, mul_assoc])
  have h_val_hyp_172 : MatrixLinearNs16 H μ A * f * PolynomialRingsNs1498 H μ A = -(MatrixLinearNs16 H μ A * f) := by rw [mul_assoc, e, ← mul_assoc, y2, neg_mul]
  have IsWittSubspaceLtPred50 : MatrixLinearNs16 H μ A * f * MatrixLinearNs16 H μ A = MatrixLinearNs16 H μ A * f := by
    generalize MatrixLinearNs16 H μ A * f = M at h_val_hyp_172
    ext i j
    have := congrFun₂ h_val_hyp_172 i j
    obtain ⟨c, d⟩ := abs_le.1 (G.w j)
    simp only [PolynomialRingsNs1498, MatrixLinearNs16, mul_diagonal, Matrix.neg_apply] at this ⊢
    generalize H.wt j ⬝ᵥ μ = v at *
    interval_cases v
    · simp
    · simpa [eq_comm] using this
    · rw [Int.cast_one] at this
      simp only [Int.reduceNeg, reduceCtorEq, reduceIte]
      linear_combination (-Ring.inverse 2) * this + M i j * G.IsCoreArithmeticEqPred2
  refine G.matrix_iff_lem_112.2 ⟨IsWittSubspaceLtPred50, (det_sum_exists_lem G.k matrix_eq_zero_lem_24 matrix_eq_zero_lem_24 (matrix_linear_eq_lem_11010 a)).2 (u.mul_left_cancel ?_)⟩
  rw [← mul_assoc, ← mul_assoc, matrix_linear_eq_lem_8450.1, IsWittSubspaceLtPred50, mul_nonsing_inv_cancel_right _ _ (det_eq_of_matrix_lem_126 a), CoreArithmeticNs170]
theorem matrix_exists_lem_12 (a : AbelianHeightsNs112 H μ Λ Z) : ex H Z * MatrixLinearNs16 H μ A = MatrixLinearNs16 H μ A := Matrix.ext_of_mulVec_single fun j => by
  rw [← mulVec_mulVec]
  exact G.combinatorics_graph_eq_lem_158 (Λ := ⊤) (fun i e => ⟨(a i e).1, trivial⟩) (matrix_linear_eq_lem_9566 (by rw [mulVec_mulVec, CoreArithmeticNs170]) fun _ _ => trivial)
theorem val_iff_lem_348 (a : IsArtinGaloisNeZeroPred6 H Λ g) (u : IsUnit (computable_eq_lem_48 H μ g)) (z : AbelianHeightsNs112 H μ Λ Z) :
    CoreArithmeticNs3732 H μ (g * ex H Z) ↔ computable_eq_lem_48 H μ g *ᵥ Z = -(MatrixLinearNs16 H μ A *ᵥ g *ᵥ G.h) := by
  have e : MatrixLinearNs16 H μ A *ᵥ (g * ex H Z) *ᵥ G.h = computable_eq_lem_48 H μ g *ᵥ Z + MatrixLinearNs16 H μ A *ᵥ g *ᵥ G.h := by
    rw [← mulVec_mulVec, G.linear_recurrence_eq_lem_610 z, mulVec_add, mulVec_add, add_comm, ← matrix_linear_eq_zero_lem_504 z, mulVec_mulVec Z (computable_eq_lem_48 H μ g), matrix_linear_eq_lem_8450.1,
      ← mulVec_mulVec, ← mulVec_mulVec]
  rw [eq_neg_iff_add_eq_zero, ← e]
  exact ⟨G.matrix_linear_eq_zero_lem_1332, G.matrix_linear_le_lem_170 (linear_recurrence_eq_lem_954 a (G.linear_recurrence_eq_lem_116 z)) (by rwa [computable_eq_lem_48, mul_assoc, mul_assoc, G.matrix_exists_lem_12 z, ← mul_assoc])⟩
theorem coeff_exists_of_poly_lem_2 (a : IsMultiplicativeSpectrumPoint H Λ g) (u : IsUnit (computable_eq_lem_48 H μ g)) (b : IsMultiplicativeSpectrumPoint H Λ k) : AbelianHeightsNs112 H μ Λ ((computable_eq_lem_48 H μ g)⁻¹ *ᵥ MatrixLinearNs16 H μ A *ᵥ k *ᵥ G.h) := by
  have d := (isUnit_iff_isUnit_det _).1 u
  have s : IsMultiplicativeSpectrumPoint H Λ (MatrixLinearNs16 H μ A) := linear_recurrence_eq_lem_772 Λ.zero_mem _
  have q : ∀ a ∈ (Λ : Set (Fin l → ℤ)), ∀ b ∈ (Λ : Set (Fin l → ℤ)), a + b ∈ (Λ : Set (Fin l → ℤ)) :=
    fun _ s _ t => Λ.add_mem s t
  have s1 : IsMultiplicativeSpectrumPoint H Λ (1 - MatrixLinearNs16 H μ A) := by rw [MatrixLinearNs16, ← diagonal_one, diagonal_sub]; exact linear_recurrence_eq_lem_772 Λ.zero_mem _
  have witt_subspace_le_lem_560 : IsMultiplicativeSpectrumPoint H Λ (computable_eq_lem_48 H μ g) := ((s.mul a q).mul s q).add s1
  have s2 : IsMultiplicativeSpectrumPoint H Λ (computable_eq_lem_48 H μ g)⁻¹ := IsMultiplicativeSpectrumPoint.core_arithmetic_eq_lem_90 Λ.toAddSubmonoid witt_subspace_le_lem_560 d
  have witt_subspace_eq_lem_2272 : LinearRecurrenceNs128 H Λ G.h := fun i h => by rw [show H.wt i = 0 from G.linear_recurrence_eq_lem_362 i h]; exact Λ.zero_mem
  have e : MatrixLinearNs16 H μ A * ((computable_eq_lem_48 H μ g)⁻¹ * MatrixLinearNs16 H μ A) = (computable_eq_lem_48 H μ g)⁻¹ * MatrixLinearNs16 H μ A := u.mul_left_cancel (by
    rw [← mul_assoc, matrix_linear_eq_lem_8450.1.trans matrix_linear_eq_lem_8450.2.symm, mul_assoc, mul_nonsing_inv_cancel_left _ _ d, CoreArithmeticNs170])
  refine matrix_linear_eq_lem_9566 ?_ (s2.matrix_linear_eq_lem_120 (s.matrix_linear_eq_lem_120 (b.matrix_linear_eq_lem_120 witt_subspace_eq_lem_2272 q) q) q)
  generalize k *ᵥ G.h = v
  rw [mulVec_mulVec v, mulVec_mulVec v, e]
theorem matrix_linear_mem_of_mvpoly_poly_lem_134 (a : IsArtinGaloisNeZeroPred6 H Λ g) (u : IsUnit (computable_eq_lem_48 H μ g)) : ∃! Z, AbelianHeightsNs112 H μ Λ Z ∧ CoreArithmeticNs3732 H μ (g * ex H Z) := by
  have d := (isUnit_iff_isUnit_det _).1 u
  have z : AbelianHeightsNs112 H μ Λ _ := LinearRecurrenceNs128.mvpoly_poly_eq_lem_14 (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) (G.coeff_exists_of_poly_lem_2 a.2 u a.2)
  have b := fun Z => G.val_iff_lem_348 (Z := Z) a u
  generalize MatrixLinearNs16 H μ A *ᵥ g *ᵥ G.h = v at z b
  refine ⟨_, ⟨z, (b _ z).2 (by rw [mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ d, one_mulVec])⟩, fun Z h => ?_⟩
  rw [← mulVec_neg, ← (b Z h.1).1 h.2, mulVec_mulVec, nonsing_inv_mul _ d, one_mulVec]
theorem ideal_det_abs_le_lem (a : IsArtinGaloisNeZeroPred6 H Λ g) (h : CoreArithmeticNs3732 H μ g) : IsUnit (computable_eq_lem_48 H μ g) := (isUnit_iff_isUnit_det _).2 <| isUnit_det_of_right_inverse (B := computable_eq_lem_48 H μ g⁻¹) (by
  rw [computable_eq_lem_48, computable_eq_lem_48, (G.matrix_iff_lem_112.1 h).1, add_mul, mul_add, mul_add, ← mul_assoc, ← mul_assoc, (G.matrix_iff_lem_112.1 h).1,
    mul_nonsing_inv_cancel_right _ _ (det_eq_of_matrix_lem_126 a), ← (G.matrix_iff_lem_112.1 h).1]
  simp only [mul_sub, sub_mul, one_mul, mul_one, ← mul_assoc, CoreArithmeticNs170, (G.matrix_iff_lem_112.1 h).1]
  abel)
theorem matrix_det_eq_of_ideal_lem {I : Ideal A} (j : I ≤ Ideal.jacobson ⊥) (h : IsUnit (computable_eq_lem_48 H μ (g.map (Ideal.Quotient.mk I)))) : IsUnit (computable_eq_lem_48 H μ g) :=
  (isUnit_iff_isUnit_det _).2 (val_mem_lem_76 j (by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, sum_eq_of_matrix_lem_222]; exact (isUnit_iff_isUnit_det _).1 h))
theorem matrix_linear_eq_of_det_lem_24 (a : IsArtinGaloisNeZeroPred6 H Λ g) (u : IsUnit (computable_eq_lem_48 H (-μ) g).det) : IsUnit (computable_eq_lem_48 H μ g⁻¹) := by
  have : (computable_eq_lem_48 H (-μ) g)ᵀ * matrix_linear_mem_lem_2370 H.L A = matrix_linear_mem_lem_2370 H.L A * computable_eq_lem_48 H μ g⁻¹ := by
    rw [computable_eq_lem_48, computable_eq_lem_48, transpose_add, transpose_mul, transpose_mul, transpose_sub, transpose_one, add_mul, sub_mul, mul_assoc, mul_assoc,
      matrix_eq_zero_lem_24, ← mul_assoc gᵀ, matrix_linear_eq_lem_11010 a, ← mul_assoc, ← mul_assoc, matrix_eq_zero_lem_24, mul_add, mul_sub, one_mul, mul_one, mul_assoc, mul_assoc, mul_assoc]
  have := congrArg det this
  rw [det_mul, det_mul, det_transpose, mul_comm] at this
  exact (isUnit_iff_isUnit_det _).2 (G.k.mul_left_cancel this ▸ u)
theorem matrix_linear_exists_of_ideal_lem_2 {π : A} (r : IsRegular π) (j : π ∈ Ideal.jacobson ⊥) (a : IsArtinGaloisNeZeroPred6 H Λ g)
    (h : ∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → π ∣ g i j) : ∃! Z, AbelianHeightsNs112 H μ Λ Z ∧ CoreArithmeticNs3732 H μ (g * ex H (π • Z)) := by
  have G' := G.map (Ideal.Quotient.mk (Ideal.span {π}))
  have h' : CoreArithmeticNs3732 H μ (g.map (Ideal.Quotient.mk (Ideal.span {π}))) := fun i j e =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (h i j e))
  have u' := G'.ideal_det_abs_le_lem (polynomial_rings_prop_lem_392 a _) h'
  obtain ⟨Z, ⟨z, e⟩, u⟩ := G.matrix_linear_mem_of_mvpoly_poly_lem_134 a (G.matrix_det_eq_of_ideal_lem ((Ideal.span_singleton_le_iff_mem _).2 j) u')
  have := (G'.matrix_linear_mem_of_mvpoly_poly_lem_134 (polynomial_rings_prop_lem_392 a _) u').unique (y₂ := 0) ⟨LinearRecurrenceNs128.map (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) z _, by
    rw [← G.linear_recurrence_eq_lem_504, ← Matrix.map_mul]; exact IsCoreArithmeticEqPred1214 e _⟩ ⟨fun _ e => (e rfl).elim, by rwa [torus_fourier_ne_zero_lem, mul_one]⟩
  choose Y hY using fun i => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 (congrFun this i))
  obtain rfl : Z = π • Y := funext hY
  exact ⟨Y, ⟨fun i c => z i fun q => c (r.left.mul_left_eq_zero_iff.1 q), e⟩, fun Y' h => funext fun i => r.left
    (congrFun (u (π • Y') ⟨LinearRecurrenceNs128.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) h.1 π, h.2⟩) i)⟩
theorem matrix_linear_eq_lem_6780 (x : IsPolynomialRingsEqPred490 n A) : (p : A) • (coeffDef_30 p H μ A * ad H.L A x) = ad H.L A (coeffDef_30 p H μ A *ᵥ x) * coeffDef_30 p H μ A := by
  rw [← smul_mul_assoc, coeffDef_30, ← diagonal_smul]
  refine convexMeasureDef_422 (μ := μ) _ _ _ (fun q i j e => ?_) x
  have := abs_le.1 (G.w q); have := abs_le.1 (G.w i); have := abs_le.1 (G.w j)
  rw [Pi.smul_apply, smul_eq_mul, ← pow_succ', ← pow_add]
  congr 1; omega
theorem matrix_linear_eq_lem_506 : coeffDef_30 p H μ A * coeffDef_30 p H (-μ) A = (p : A) ^ 2 • 1 := by
  rw [coeffDef_30, coeffDef_30, diagonal_mul_diagonal, smul_one_eq_diagonal]
  congr; ext i
  have := abs_le.1 (G.w i)
  rw [← pow_add, dotProduct_neg]; congr 1; omega
theorem matrix_linear_eq_of_abs_lem_18 {s : ℤ} {a b : ℕ} (z : LinearRecurrenceNs128 H {v | v ⬝ᵥ μ = s} Z) (e : s + b = a) :
    (p : A) ^ a • (coeffDef_30 p H μ A * ad H.L A Z) = (p : A) ^ b • (ad H.L A Z * coeffDef_30 p H μ A) := Matrix.ext fun i j => by
  by_cases c : ad H.L A Z i j = 0
  · simp [coeffDef_30, c]
  have := z.ad i j c
  have := abs_le.1 (G.w i); have := abs_le.1 (G.w j)
  simp only [Set.mem_setOf, sub_dotProduct, coeffDef_30, Matrix.smul_apply, diagonal_mul, mul_diagonal, smul_eq_mul] at *
  rw [mul_comm (ad H.L A Z i j), ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
  congr 2; omega
theorem matrix_linear_eq_lem_830 (z : AbelianHeightsNs112 H μ Λ Z) : coeffDef_30 p H μ A * ex H Z = ex H ((p : A) • Z) * coeffDef_30 p H μ A := by
  have := G.matrix_linear_eq_of_abs_lem_18 (p := p) (a := 0) (b := 1) (fun i e => (z i e).1) rfl
  rw [pow_zero, one_smul, pow_one, ← smul_mul_assoc, ← L.matrix_linear_eq_zero_lem_1314] at this
  simp only [ex, sq, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc, this]
  rw [mul_assoc _ (coeffDef_30 p H μ A), this, mul_assoc]
theorem matrix_linear_eq_lem_6806 (z : AbelianHeightsNs112 H (-μ) Λ Z) : ex H Z * coeffDef_30 p H μ A = coeffDef_30 p H μ A * ex H ((p : A) • Z) := by
  have := G.matrix_linear_eq_of_abs_lem_18 (p := p) (s := 1) (a := 1) (b := 0) (fun i e => neg_inj.1 ((dotProduct_neg _ _).symm.trans (z i e).1)) rfl
  rw [pow_zero, one_smul, pow_one, ← mul_smul_comm, ← L.matrix_linear_eq_zero_lem_1314] at this
  simp only [ex, sq, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc, this]
  rw [mul_assoc _ (coeffDef_30 p H μ A), this, mul_assoc]
theorem witt_subspace_eq_lem_622 (a : CoreArithmeticNs3732 H μ f) : f * coeffDef_30 p H μ A = coeffDef_30 p H μ A * mvpolyPolyDef_12 p H μ f := Matrix.ext fun i j => by
  rw [coeffDef_30, mul_diagonal, diagonal_mul, mvpolyPolyDef_12, of_apply]
  by_cases c : H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ
  · simp [a i j c]
  have := abs_le.1 (G.w i); have := abs_le.1 (G.w j)
  rw [mul_comm, ← mul_assoc, ← pow_add]
  congr 2; omega
theorem matrix_linear_eq_lem_12074 (r : IsRegular (p : A)) (a : IsArtinGaloisNeZeroPred6 H Λ g) (e : g * coeffDef_30 p H μ A = coeffDef_30 p H μ A * g') : IsArtinGaloisNeZeroPred6 H Λ g' := by
  have d := congrArg det e
  rw [det_mul, det_mul, mul_comm, coeffDef_30, det_diagonal, Finset.prod_pow_eq_pow_sum] at d
  refine ⟨⟨(isUnit_iff_isUnit_det _).2 ((r.pow _).left d ▸ det_eq_of_matrix_lem_126 a), fun x => matrix_eq_lem_2368 (H := H) (μ := μ) r (matrix_eq_lem_2352 r ?_)⟩,
    fun i j c => a.2 i j fun z => c ((r.pow _).left.mul_left_eq_zero_iff.1 ((diagonal_mul _ g' i j).symm.trans
      ((congrFun₂ e i j).symm.trans ((mul_diagonal _ g i j).trans (by rw [z, zero_mul])))))⟩
  rw [← mul_assoc, ← e, mul_assoc, ← mul_smul_comm, G.matrix_linear_eq_lem_6780, ← mul_assoc, a.1.2, mulVec_mulVec, mul_assoc, e, ← mul_assoc,
    ← mulVec_mulVec, ← G.matrix_linear_eq_lem_6780, smul_mul_assoc, mul_assoc]
theorem matrix_linear_exists_lem_1506 (r : IsRegular (p : A)) (j : (p : A) ∈ Ideal.jacobson ⊥) (a : IsArtinGaloisNeZeroPred6 H Λ g)
    (h : ∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → (p : A) ∣ g i j) : ∃ g', IsArtinGaloisNeZeroPred6 H Λ g' ∧ g * coeffDef_30 p H μ A = coeffDef_30 p H μ A * g' := by
  obtain ⟨Z, ⟨z, e⟩, -⟩ := G.matrix_linear_exists_of_ideal_lem_2 r j a h
  have := G.witt_subspace_eq_lem_622 (p := p) e
  rw [mul_assoc, ← G.matrix_linear_eq_lem_830 z, ← mul_assoc] at this
  have := (mul_nonsing_inv_cancel_right _ _ (det_eq_of_matrix_lem_126 (G.linear_recurrence_eq_lem_116 z))).symm.trans ((congrArg (· * (ex H Z)⁻¹) this).trans (mul_assoc _ _ _))
  exact ⟨_, G.matrix_linear_eq_lem_12074 r a this, this⟩
end ArtinGaloisNs636

end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402
