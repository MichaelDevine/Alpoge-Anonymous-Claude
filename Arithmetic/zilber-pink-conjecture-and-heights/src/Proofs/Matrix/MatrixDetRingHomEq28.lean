import Proofs.Convex.ConvexMvpolyMatrix7
import Proofs.MvPolynomial.MvpolyMatrixDet48

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace AuxNs1671.aux_sym_2591
open Matrix Complex aux_sym_6671
open aux_sym_9078 (aux_sym_6975 AuxNs196 aux_sym_3628 aux_sym_2941 aux_sym_5808 aux_sym_822 AuxNs382 aux_sym_9036 aux_sym_1179)
open aux_sym_9078.aux_sym_5475 (aux_sym_1184 sym)
open aux_sym_2832 (aux_sym_241 aux_sym_6869 auxDef_11792 auxDef_13014 auxDef_11251 aux_sym_267 aux_sym_358 aux_sym_4028 aux_sym_9323 aux_sym_10858 aux_sym_8656 AuxNs4330 aux_sym_7858)
section
variable {g r : ℕ} {R R' : Type} [Field R] [Field R'] (f : R →+* R')
theorem aux_sym_9735 : (J (Fin g) R).map f = J (Fin g) R' := by ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]
theorem aux_sym (c : R) (a : AuxNs196 g R) (v : aux_sym_8656 g r R) (S : AuxNs4330 r R) : (aux_sym_241 c a v S).map f = aux_sym_241 (f c) (a.map f) (v.map f) (S.map f) := by
  have := fun i j => show f (J (Fin g) R i j) = _ from congrFun (congrFun (aux_sym_9735 f) i) j
  ext i j
  obtain ⟨i | i | i, rfl⟩ := (aux_sym_7858 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (aux_sym_7858 g r).surjective j <;>
    simp [aux_sym_241, aux_sym_2832.aux_sym_7739, this, mul_apply, one_apply, apply_ite f]
theorem aux_sym_5985 {a b c : Type} [Fintype b] (A : Matrix a b ℝ) (B : Matrix b c ℝ) : aux_sym_267 (A * B) = aux_sym_267 A * aux_sym_267 B := Matrix.map_mul (f := ofRealHom)
end
section
variable {𝒜 : Type} [Ring 𝒜] [Algebra ℂ 𝒜] {H H₀ X : 𝒜}
theorem aux_sym_5270 (h : H * H = -1) : (H - I • 1) * H = -I • (H - I • 1) ∧ H * (H + I • 1) = I • (H + I • 1) ∧
    (H - I • 1) * (H + I • 1) = 0 ∧ (H + I • 1) * (H - I • 1) = 0 := by
  simp only [sub_mul, mul_add, add_mul, mul_sub, h, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> match_scalars <;> simp
theorem aux_sym_5336 (h : H * H = -1) (Z : 𝒜) : (H - I • 1) * (H * Z - Z * H + (2 * I) • Z) * (H + I • 1) = 0 := by
  obtain ⟨a, b, -⟩ := aux_sym_5270 h
  generalize H - I • 1 = P at *
  generalize H + I • 1 = Q at *
  rw [mul_add, mul_sub, ← mul_assoc, a, add_mul, sub_mul, mul_assoc P (Z * H), mul_assoc Z, b]
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
  module
theorem aux_sym_5555 (h : H * H = -1) (e : H * X - X * H = -(2 * I) • X) : H * X = -I • X ∧ X * H = I • X := by
  have a : H * _ = H * _ := congrArg (H * ·) e
  have b : _ * H = _ * H := congrArg (· * H) e
  rw [mul_sub, ← mul_assoc, h, mul_smul_comm, neg_one_mul] at a
  rw [sub_mul, mul_assoc X, h, smul_mul_assoc, mul_neg_one, mul_assoc] at b
  have s : H * X + X * H = 0 := (smul_eq_zero_iff_right (mul_ne_zero two_ne_zero I_ne_zero)).1
    (by linear_combination (norm := module) a + b)
  exact ⟨by linear_combination (norm := module) (2 : ℂ)⁻¹ • e + (2 : ℂ)⁻¹ • s,
    by linear_combination (norm := module) (2 : ℂ)⁻¹ • s - (2 : ℂ)⁻¹ • e⟩
theorem aux_sym_3657 (h : H * H = -1) (h₀ : H₀ * H₀ = -1) (u : IsUnit (H + H₀)) (x : X * H₀ = I • X) {c : ℂ}
    (e : (H - I • 1) * (c • H₀ + X) * (H + I • 1) = 0) : (H - I • 1) * (c • (H₀ + I • 1) + X) = 0 := u.mul_left_eq_zero.1 (by
  rw [show H + H₀ = (H + I • 1) + (H₀ - I • 1) by abel, mul_add _ (H + I • 1), mul_assoc _ _ (H₀ - I • 1), add_mul _ X, smul_mul_assoc,
    (aux_sym_5270 h₀).2.2.2, mul_sub X, x, mul_smul_comm, mul_one, sub_self, smul_zero, add_zero, mul_zero, add_zero, smul_add, add_right_comm,
    mul_add _ _ (c • I • 1), add_mul _ _ (H + I • 1), e, mul_smul_comm, mul_smul_comm, mul_one, smul_mul_assoc, smul_mul_assoc,
    (aux_sym_5270 h).2.2.1, smul_zero, smul_zero, add_zero])
end
variable {g r : ℕ} {T T' : aux_sym_3628 (g + r)}
section
variable {R : Type} [Field R] {c : R} {a : AuxNs196 g R} {v : aux_sym_8656 g r R} {S : AuxNs4330 r R} {X : AuxNs196 (g + r) R}
def aux_sym_6682 {R : Type} (X : AuxNs196 (g + r) R) : AuxNs4330 r R := X.submatrix (fun i => aux_sym_7858 g r (.inr (.inl i))) fun j => aux_sym_7858 g r (.inr (.inr j))
theorem aux_eq_lem_11288 : aux_sym_6682 (aux_sym_241 c a v S) = S := by ext; simp [aux_sym_6682, aux_sym_241, aux_sym_2832.aux_sym_7739]
theorem aux_eq_lem_2899 (i j) : aux_sym_241 c a v S (aux_sym_7858 g r (.inl i)) (aux_sym_7858 g r (.inl j)) = a i j := by simp [aux_sym_241, aux_sym_2832.aux_sym_7739]
theorem aux_eq_lem_16263 (i j) : aux_sym_241 c a v S (aux_sym_7858 g r (.inl i)) (aux_sym_7858 g r (.inr (.inr j))) = v i j := by simp [aux_sym_241, aux_sym_2832.aux_sym_7739]
theorem det_ne_zero_lem_11 (hc : c ≠ 0) (ha : a.det ≠ 0) : (aux_sym_241 c a v S).det ≠ 0 := by
  rw [aux_sym_241, aux_sym_2832.aux_sym_7739, det_reindex_self]
  intro e
  obtain ⟨u, ne, h⟩ := exists_mulVec_eq_zero_iff.2 e
  obtain ⟨p, l, t, rfl⟩ : ∃ p l t, u = Sum.elim p (Sum.elim l t) :=
    ⟨u ∘ .inl, u ∘ .inr ∘ .inl, u ∘ .inr ∘ .inr, by ext (i | i | i) <;> rfl⟩
  simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, fromCols_mulVec_sumElim, fromRows_mulVec, zero_mulVec, zero_add,
    smul_mulVec, one_mulVec] at h
  obtain rfl : t = 0 := funext fun j => by simpa [hc] using congrFun h (.inr (.inr j))
  obtain rfl : p = 0 := eq_zero_of_mulVec_eq_zero ha (funext fun i => by simpa using congrFun h (.inl i))
  obtain rfl : l = 0 := funext fun j => by simpa [hc] using congrFun h (.inr (.inl j))
  exact ne (by simp)
theorem aux_sym_92 [CharZero R] : X * aux_sym_241 1 0 0 0 - aux_sym_241 1 0 0 0 * X = (2 : R) • X ↔ X = aux_sym_241 0 0 0 (aux_sym_6682 X) := by
  rw [show (aux_sym_241 1 0 0 0 : AuxNs196 (g + r) R) = diagonal (Sum.elim 0 (Sum.elim (-1) 1) ∘ (aux_sym_7858 g r).symm) by
    ext i j
    obtain ⟨i | i | i, rfl⟩ := (aux_sym_7858 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (aux_sym_7858 g r).surjective j <;>
      simp [aux_sym_241, aux_sym_2832.aux_sym_7739, diagonal_apply, one_apply, apply_ite (Neg.neg : R → R)], ← Matrix.ext_iff, ← Matrix.ext_iff]
  refine forall₂_congr fun i j => ?_
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul, mul_comm (X i j), ← sub_mul, mul_eq_mul_right_iff]
  obtain ⟨i | i | i, rfl⟩ := (aux_sym_7858 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (aux_sym_7858 g r).surjective j <;>
    simp [aux_sym_241, aux_sym_2832.aux_sym_7739, aux_sym_6682] <;> norm_num
end
section
variable (l : AuxNs382) (M : auxDef_11792) (aux_sym_9823 : auxDef_11251) (h : T ∈ aux_sym_10858 g r)
include aux_sym_9823 h
theorem aux_eq_lem_4713 : aux_sym_2832.aux_sym_8744 T * aux_sym_2832.aux_sym_8744 T = -1 ∧ aux_sym_2832.aux_sym_8744 T * aux_sym_1179 T = I • aux_sym_1179 T ∧ aux_sym_9036 T * aux_sym_2832.aux_sym_8744 T = -I • aux_sym_9036 T := by
  have u := (aux_sym_9823 g r T h).1.isUnit
  refine ⟨?_, (((aux_sym_9823 g r T h).2.1 _).2 rfl).1, ?_⟩
  · rw [aux_sym_2832.aux_sym_8744, mul_assoc, mul_assoc (aux_sym_2832.aux_sym_7649 T), mul_assoc (aux_sym_2832.aux_sym_7649 T), nonsing_inv_mul_cancel_left _ _ u, ← mul_assoc _ _ (aux_sym_2832.aux_sym_7649 T)⁻¹,
      show fromBlocks (I • 1) 0 0 (-I • 1) * fromBlocks (I • 1) 0 0 (-I • 1) = (-1 : AuxNs196 (g + r) ℂ) by
        simp [fromBlocks_multiply, smul_smul, ← fromBlocks_one, fromBlocks_neg], neg_one_mul, mul_neg, mul_nonsing_inv _ u]
  · rw [aux_sym_2832.aux_sym_8744, ← Matrix.mul_assoc, ← Matrix.mul_assoc, show aux_sym_9036 T * aux_sym_2832.aux_sym_7649 T * (fromBlocks (I • 1) 0 0 (-I • 1) : AuxNs196 (g + r) ℂ) =
      -I • (aux_sym_9036 T * aux_sym_2832.aux_sym_7649 T) by
      rw [aux_sym_2832.aux_sym_7649, mul_fromCols, show aux_sym_9036 T * aux_sym_1179 T = 0 by simp [aux_sym_9036, aux_sym_1179, fromCols_mul_fromRows], fromCols_mul_fromBlocks]
      ext i (j | j) <;> simp, Matrix.smul_mul, Matrix.mul_assoc, mul_nonsing_inv _ u, Matrix.mul_one]
include M
theorem aux_eq_lem_2539 : (aux_sym_2832.aux_sym_8744 T).map re = aux_sym_241 0 (aux_sym_822 (aux_sym_358 T)) (-(aux_sym_822 (aux_sym_358 T) * aux_sym_4028 T))
    (-((2 : ℝ) • (aux_sym_9323 T).map im) - (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4028 T) (aux_sym_822 (aux_sym_358 T) * aux_sym_4028 T)) ∧ (aux_sym_2832.aux_sym_8744 T).map im = aux_sym_241 1 0 (aux_sym_4028 T) ((2 : ℝ) • (aux_sym_9323 T).map re) := by
  suffices e : aux_sym_2832.aux_sym_8744 T = aux_sym_267 _ + I • aux_sym_267 _ by rw [e]; constructor <;> ext <;> simp [aux_sym_267] <;> rfl
  rw [(aux_sym_9823 g r T h).2.2.1, show ∀ c a v S, aux_sym_267 (aux_sym_241 c a v S : AuxNs196 (g + r) ℝ) = _ from aux_sym ofRealHom,
    show ∀ c a v S, aux_sym_267 (aux_sym_241 c a v S : AuxNs196 (g + r) ℝ) = _ from aux_sym ofRealHom, ((M g r).1 ℂ _ _ _ _ _ _ _ _ _).1]
  generalize aux_sym_822 (aux_sym_358 T) * aux_sym_4028 T = w
  generalize aux_sym_6869 (aux_sym_4028 T) w = b
  congr 1
  · simp
  all_goals ext; apply Complex.ext <;> simp [aux_sym_267]
include l
theorem aux_eq_lem_10648 : (aux_sym_2832.aux_sym_8744 T).map im * (aux_sym_2832.aux_sym_8744 T).map re - (aux_sym_2832.aux_sym_8744 T).map re * (aux_sym_2832.aux_sym_8744 T).map im = aux_sym_241 0 0 0 ((4 : ℝ) • (aux_sym_9323 T).map im) := by
  rw [(aux_eq_lem_2539 M aux_sym_9823 h).1, (aux_eq_lem_2539 M aux_sym_9823 h).2, ((M g r).1 ℝ _ _ 0 _ _ _ _ _ _).2.2.2.2 (by simp [aux_sym_2941]) ((l g).1 (aux_sym_358 T) h.2).2.1,
    show ∀ w, aux_sym_6869 (aux_sym_4028 T) (-w) = -aux_sym_6869 (aux_sym_4028 T) w from fun w => by simp [aux_sym_6869, sub_eq_add_neg, add_comm]]
  congr 1
  · simp
  · simp
  · module
variable (h' : T' ∈ aux_sym_10858 g r)
include h'
theorem aux_lem_15906 : IsUnit (aux_sym_2832.aux_sym_8744 T + aux_sym_2832.aux_sym_8744 T') := by
  rw [(aux_sym_9823 g r T h).2.2.1, (aux_sym_9823 g r T' h').2.2.1, ← one_smul ℂ (aux_sym_241 I (aux_sym_267 (aux_sym_822 (aux_sym_358 T'))) _ _), ((M g r).1 ℂ _ _ _ _ _ _ _ _ _).1,
    isUnit_iff_isUnit_det]
  refine (det_ne_zero_lem_11 (by simp [← two_mul]) ?_).isUnit
  have p := (((l g).1 (aux_sym_358 T) h.2).2.2.1.add ((l g).1 (aux_sym_358 T') h'.2).2.2.1).det_pos.ne'
  rw [aux_sym_9078.aux_sym_9137, aux_sym_9078.aux_sym_9137, ← neg_add, ← mul_add, ← neg_mul, det_mul] at p
  rw [one_smul, show aux_sym_267 (aux_sym_822 (aux_sym_358 T)) + aux_sym_267 (aux_sym_822 (aux_sym_358 T')) = ofRealHom.mapMatrix (aux_sym_822 (aux_sym_358 T) + aux_sym_822 (aux_sym_358 T')) from
    (map_add ofRealHom.mapMatrix _ _).symm,
    ← RingHom.map_det]
  exact ofReal_ne_zero.2 (right_ne_zero_of_mul p)
theorem eq_of_complex_lem_618 {S : AuxNs4330 r ℂ} (e : aux_sym_2832.aux_sym_8744 T' = aux_sym_2832.aux_sym_8744 T + (aux_sym_241 0 0 0 S * aux_sym_2832.aux_sym_8744 T - aux_sym_2832.aux_sym_8744 T * aux_sym_241 0 0 0 S)) :
    aux_sym_358 T' = aux_sym_358 T ∧ aux_sym_4028 T' = aux_sym_4028 T ∧ aux_sym_9323 T' = aux_sym_9323 T + S := by
  have p : aux_sym_2941 (aux_sym_267 (aux_sym_822 (aux_sym_358 T))) := by
    have := congrArg ofRealHom.mapMatrix ((l g).1 _ h.2).2.1
    rwa [map_add, map_mul, map_mul, map_zero, RingHom.mapMatrix_apply _ (J _ _), aux_sym_9735] at this
  rw [(aux_sym_9823 g r T h).2.2.1, (aux_sym_9823 g r T' h').2.2.1, ((M g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 (by simp [aux_sym_2941]) p, ← one_smul ℂ (aux_sym_241 0 _ _ _),
    ((M g r).1 ℂ _ _ _ _ _ _ _ _ _).1, ((M g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.1] at e
  have a : aux_sym_358 T' = aux_sym_358 T := (l g).2.1 h'.2 h.2 (Matrix.map_injective ofReal_injective
    (show aux_sym_267 (aux_sym_822 (aux_sym_358 T')) = aux_sym_267 (aux_sym_822 (aux_sym_358 T)) by simpa using e.2.1))
  have b : aux_sym_4028 T' = aux_sym_4028 T := Matrix.ext fun i j => by simpa [aux_sym_267] using congrArg im (congrFun (congrFun e.2.2.1 i) j)
  have c := e.2.2.2
  rw [a, b, show ∀ w : aux_sym_8656 g r ℂ, aux_sym_6869 0 w = 0 from fun w => by simp [aux_sym_6869]] at c
  exact ⟨a, b, smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) (by linear_combination (norm := module) c)⟩
end
theorem row (aux_sym_9823 : auxDef_11251) (h : T ∈ aux_sym_10858 g r) (h' : T' ∈ aux_sym_10858 g r) {X : AuxNs196 (g + r) ℂ} (p1 : (aux_sym_2832.aux_sym_8744 T' + I • 1) * X = 0)
    (p2 : (aux_sym_2832.aux_sym_8744 T - I • 1) * (aux_sym_2832.aux_sym_8744 T' + I • 1 + X) = 0) (i) : let V := (aux_sym_2832.aux_sym_8744 T' + I • 1 + X) * aux_sym_1179 T'
    V.toRows₂ᵀ.det ≠ 0 ∧ V.toRows₂ᵀ *ᵥ T i = V.toRows₁ i := by
  have aux_sym_1323 := congrArg (fun P : AuxNs196 (g + r) ℂ => aux_sym_9036 T * P * aux_sym_1179 T') p2
  beta_reduce at aux_sym_1323
  have aux_sym_1492 : (aux_sym_2832.aux_sym_8744 T' + I • 1) * aux_sym_1179 T' = (I + I) • aux_sym_1179 T' := by
    rw [Matrix.add_mul, (aux_eq_lem_4713 aux_sym_9823 h').2.1, Matrix.smul_mul, Matrix.one_mul, add_smul]
  have aux_sym_4257 : (aux_sym_2832.aux_sym_8744 T' + I • 1) * ((aux_sym_2832.aux_sym_8744 T' + I • 1 + X) * aux_sym_1179 T') = ((I + I) * (I + I)) • aux_sym_1179 T' := by
    rw [← Matrix.mul_assoc, mul_add _ _ X, p1, add_zero, Matrix.mul_assoc, aux_sym_1492, Matrix.mul_smul, aux_sym_1492, smul_smul]
  rw [← Matrix.mul_assoc, Matrix.mul_sub, (aux_eq_lem_4713 aux_sym_9823 h).2.2, Matrix.mul_smul, Matrix.mul_one, ← sub_smul, Matrix.mul_assoc, Matrix.smul_mul,
    Matrix.mul_zero, Matrix.zero_mul, smul_eq_zero_iff_right (by simp [Complex.ext_iff]; norm_num)] at aux_sym_1323
  generalize (aux_sym_2832.aux_sym_8744 T' + I • 1 + X) * aux_sym_1179 T' = V at *
  rw [← fromRows_toRows V, aux_sym_9036, fromCols_mul_fromRows, one_mul, neg_mul, add_neg_eq_zero] at aux_sym_1323
  refine ⟨fun d => ?_, by rw [aux_sym_1323, mulVec_transpose]; rfl⟩
  obtain ⟨c, ne, q⟩ := exists_mulVec_eq_zero_iff.2 ((det_transpose _).symm.trans d)
  have := congrArg (· *ᵥ c) aux_sym_4257
  beta_reduce at this
  rw [← mulVec_mulVec, ← fromRows_toRows V, fromRows_mulVec, aux_sym_1323, ← mulVec_mulVec, q, mulVec_zero, Sum.elim_zero_zero, mulVec_zero] at this
  exact ne (funext fun j => by simpa [aux_sym_1179, smul_mulVec, fromRows_mulVec, ← two_mul] using congrFun this (.inr j))
end AuxNs1671.aux_sym_2591
