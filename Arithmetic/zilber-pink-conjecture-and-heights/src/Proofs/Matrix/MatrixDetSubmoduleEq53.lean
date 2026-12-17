import Proofs.Matrix.MatrixTraceFinrank15

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_6662
open Matrix aux_sym_9078
open aux_sym_2832.aux_sym_2594 (aux_sym_2926)
variable {ι k : Type} [Fintype ι] [Fintype k] [DecidableEq k]

theorem matrix_det_eq_lem_6 {G : Matrix k k ℤ} (h : Gᵀ = -G) :
    ∃ K, K * G = G.det ^ 2 • (1 : Matrix k k ℤ) ∧ G * K = G.det ^ 2 • (1 : Matrix k k ℤ) ∧ Kᵀ = -K := by
  have t : (G * G.adjugate)ᵀ * G.adjugate = (G.det • 1)ᵀ * G.adjugate := by rw [mul_adjugate]
  rw [transpose_mul, h, mul_neg, neg_mul, mul_assoc, mul_adjugate, transpose_smul, transpose_one,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at t
  exact ⟨G.det • G.adjugate, by rw [smul_mul_assoc, adjugate_mul, smul_smul, sq],
    by rw [mul_smul_comm, mul_adjugate, smul_smul, sq], neg_eq_iff_eq_neg.1 t⟩

theorem matrix_det_ne_zero_of_ring_hom_lem {E : Matrix ι ι ℤ} {j : Matrix ι ι ℝ} {C : Matrix ι k ℤ} {A : Matrix k k ℝ} (f : ℤ →+* ℝ)
    (hE : Eᵀ = -E) (aux_sym_5952 : jᵀ * E.map f = -(E.map f * j)) (hd : ∀ x, x ⬝ᵥ (E.map f * j) *ᵥ x = 0 → x = 0)
    (hC : ∀ a, C *ᵥ a = 0 → a = 0) (hA : j * C.map f = C.map f * A) : (Cᵀ * E * C).det ≠ 0 ∧ ∃ K : Matrix k ι ℤ,
      C * K * C = (Cᵀ * E * C).det ^ 2 • C ∧ (C * K)ᵀ * E = E * (C * K) ∧ j * (C * K).map f = (C * K).map f * j := by
  obtain ⟨K, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := matrix_det_eq_lem_6 (G := Cᵀ * E * C) (by simp [transpose_mul, hE, Matrix.mul_assoc])
  have aux_sym_7426 : (Cᵀ * E * C).map f = (C.map f)ᵀ * E.map f * C.map f :=
    (Matrix.map_mul (f := f)).trans (congrArg (· * C.map f) (Matrix.map_mul (f := f)))
  have hA' : (C.map f)ᵀ * jᵀ = Aᵀ * (C.map f)ᵀ := by rw [← transpose_mul, hA, transpose_mul]
  have g1 : (C.map f)ᵀ * (E.map f * j * C.map f) = (Cᵀ * E * C).map f * A := by
    rw [aux_sym_7426]
    simp only [Matrix.mul_assoc, hA]
  have ga : (Cᵀ * E * C).map f * A = -(Aᵀ * (Cᵀ * E * C).map f) := by
    rw [← g1, aux_sym_7426, ← Matrix.mul_assoc Aᵀ, ← Matrix.mul_assoc Aᵀ, ← hA', Matrix.mul_assoc _ jᵀ, aux_sym_5952]
    simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul, _root_.neg_neg]
  have d0 : (Cᵀ * E * C).det ≠ 0 := fun h => by
    obtain ⟨a, a0, ha⟩ := exists_mulVec_eq_zero_iff.2 h
    refine a0 (hC a (funext fun i => f.injective_int (((f.map_mulVec C a i).trans (congrFun (hd _ ?_) i)).trans
      (map_zero f).symm)))
    rw [mulVec_mulVec, ← vecMul_transpose (C.map f), ← dotProduct_mulVec, mulVec_mulVec, g1, ga, neg_mulVec,
      ← mulVec_mulVec, show (Cᵀ * E * C).map f *ᵥ (f ∘ a) = 0 from funext fun i =>
        (f.map_mulVec _ a i).symm.trans ((congrArg f (congrFun ha i)).trans (map_zero f)), mulVec_zero, neg_zero,
      dotProduct_zero]
  refine ⟨d0, K * (Cᵀ * E), by rw [Matrix.mul_assoc, Matrix.mul_assoc, aux_sym_5336, Matrix.mul_smul, Matrix.mul_one],
    by simp [transpose_mul, hE, aux_sym_3657, Matrix.mul_assoc], ?_⟩
  replace aux_sym_5336 := congrArg f.mapMatrix aux_sym_5336
  replace aux_sym_5555 := congrArg f.mapMatrix aux_sym_5555
  replace ga := congrArg (K.map f * · * K.map f) ga
  rw [map_mul, map_zsmul, map_one, f.mapMatrix_apply, f.mapMatrix_apply] at aux_sym_5336 aux_sym_5555
  beta_reduce at ga
  rw [← mul_assoc, aux_sym_5336, mul_neg, neg_mul, mul_assoc (K.map f), mul_assoc Aᵀ, aux_sym_5555, smul_mul_assoc, smul_mul_assoc, one_mul,
    mul_smul_comm, mul_smul_comm, mul_one, ← smul_neg] at ga
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, ← Matrix.mul_assoc, hA, Matrix.mul_assoc, ← Matrix.mul_assoc A,
    show A * K.map f = -(K.map f * Aᵀ) from smul_right_injective (k → k → ℝ) (pow_ne_zero 2 d0) ga, Matrix.neg_mul, Matrix.mul_assoc _ Aᵀ, ← Matrix.mul_assoc Aᵀ,
    transpose_map, ← hA', Matrix.mul_assoc _ jᵀ, aux_sym_5952]
  simp only [Matrix.mul_assoc, Matrix.mul_neg, _root_.neg_neg]

theorem eq_of_matrix_lem_890 {R : Type} [CommRing R] (A : Matrix ι ι R) (x : ι × k → R) (i j) :
    (aux_sym_2926 k A *ᵥ x) (i, j) = (A *ᵥ fun i => x (i, j)) i := by
  simp [aux_sym_2926, mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply]

theorem aux_le_lem_4495 {a b : Type} {A : Matrix a ι ℤ} {B : Matrix ι b ℤ} {x y : ℤ} (h : ∀ i j, |A i j| ≤ x)
    (h' : ∀ i j, |B i j| ≤ y) (i j) : |(A * B) i j| ≤ Fintype.card ι • (x * y) :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun l _ => (abs_mul _ _).trans_le
    (mul_le_mul (h i l) (h' l j) (abs_nonneg _) ((abs_nonneg _).trans (h i l))))

theorem aux_sym_3763 (l1 : AuxNs382) : auxDef_3040 := fun g r => by
  classical
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (aux_sym_6975 g × Fin r) = n := ⟨_, rfl⟩
  refine ⟨(n.factorial + (n + (n + 1 + 1)) * n) * 2, fun τ hτ B Y hB aux_sym_5952 => ?_⟩
  obtain ⟨-, sp, pd, -⟩ := (l1 g).1 τ hτ
  obtain ⟨b, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := exists_linearIndependent ℚ
    {A ∈ B | ∃ z : aux_sym_2832.aux_sym_8656 g r ℤ, (∀ i j, |z i j| ≤ Y) ∧ z.map (Int.cast : ℤ → ℚ) = A}
  have := aux_sym_5404.setFinite.fintype
  have aux_sym_3546 : Fintype.card b ≤ n := aux_sym_5404.fintype_card_le_finrank.trans_eq (by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, ← hn, Fintype.card_prod])
  choose z aux_sym_7014 aux_sym_619 using fun l : b => (aux_sym_8407 l.2).2
  obtain ⟨C, hC⟩ : ∃ C : Matrix (aux_sym_6975 g × Fin r) b ℤ, ∀ p l, C p l = z l p.1 p.2 := ⟨of _, fun _ _ => rfl⟩
  have c1 : ∀ a : b → ℚ, C.map (Int.castRingHom ℚ) *ᵥ a = aux_sym_5049 (∑ l, a l • l.1) := fun a => funext fun p => by
    simp [mulVec, dotProduct, aux_sym_5049, hC, ← aux_sym_619, Matrix.sum_apply, mul_comm]
  have c2 : ∀ w ∈ B, ∃ a, C.map (Int.castRingHom ℚ) *ᵥ a = aux_sym_5049 w := fun w hw =>
    ((Submodule.mem_span_range_iff_exists_fun ℚ (v := fun l : b => l.1) (x := w)).1 (by
      rw [Subtype.range_coe, aux_sym_6691]; exact hB hw)).imp fun a h => (c1 a).trans (congrArg aux_sym_5049 h)
  have aux_sym_10146 : ∀ y ∈ aux_sym_9204 ℝ B, ∃ a, C.map (Int.castRingHom ℝ) *ᵥ a = aux_sym_5049 y := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨w, hw, rfl⟩ := h
      obtain ⟨a, e⟩ := c2 w hw
      exact ⟨fun l => a l, funext fun p => by
        simpa [mulVec, dotProduct, aux_sym_5049] using congrArg (Rat.cast : ℚ → ℝ) (congrFun e p)⟩
    | zero => exact ⟨0, mulVec_zero _⟩
    | add _ _ _ _ h h' => exact h.elim fun a e => h'.elim fun a' e' => ⟨a + a', by rw [mulVec_add, e, e']; rfl⟩
    | smul t _ _ h => exact h.elim fun a e => ⟨t • a, by rw [mulVec_smul, e]; rfl⟩
  choose A hA using fun l : b => aux_sym_10146 _ (aux_sym_5952 _ (aux_sym_8407 l.2).1)
  have e : (aux_sym_2926 (Fin r) (J (Fin g) ℤ)).map (Int.castRingHom ℝ) = aux_sym_2926 (Fin r) (J (Fin g) ℝ) :=
    (blockDiagonal_map _ _ (map_zero _)).trans (congrArg blockDiagonal (funext fun _ => by
      ext (i | i) (j | j) <;> simp [J, one_apply]))
  obtain ⟨d0, K, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := matrix_det_ne_zero_of_ring_hom_lem (E := aux_sym_2926 (Fin r) (J (Fin g) ℤ)) (j := aux_sym_2926 (Fin r) (aux_sym_822 τ)) (C := C) (A := (of A)ᵀ)
    (Int.castRingHom ℝ) (by rw [aux_sym_2926, blockDiagonal_transpose, ← blockDiagonal_neg, J_transpose]; rfl) (by
      rw [e, aux_sym_2926, aux_sym_2926, blockDiagonal_transpose, ← blockDiagonal_mul, ← blockDiagonal_mul, ← blockDiagonal_neg]
      exact congrArg _ (funext fun _ => eq_neg_of_add_eq_zero_left sp)) (fun x h => by
      rw [e, ← neg_eq_zero, ← dotProduct_neg, ← neg_mulVec, aux_sym_2926, aux_sym_2926, ← blockDiagonal_mul, ← blockDiagonal_neg,
        dotProduct, Fintype.sum_prod_type_right] at h
      replace h : ∑ j, (fun i => x (i, j)) ⬝ᵥ aux_sym_9137 τ *ᵥ (fun i => x (i, j)) = 0 := by
        simp only [dotProduct, ← eq_of_matrix_lem_890]; exact h
      exact funext fun p => by_contra fun m => (pd.dotProduct_mulVec_pos (Function.ne_iff.2 ⟨p.1, m⟩)).ne'
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => pd.posSemidef.dotProduct_mulVec_nonneg _).1 h p.2
          (Finset.mem_univ _))) (fun a h => funext fun l => Int.cast_eq_zero.1 (Fintype.linearIndependent_iff.1 aux_sym_5404
      (Int.castRingHom ℚ ∘ a) (Matrix.ext fun i j => (congrFun (c1 _) (i, j)).symm.trans
        ((RingHom.map_mulVec _ C a _).symm.trans (by rw [h]; rfl))) l)) (Matrix.ext fun p l =>
      ((eq_of_matrix_lem_890 (aux_sym_822 τ) (fun q => C q l) p.1 p.2).trans (by
        simp [mulVec, dotProduct, aux_sym_5049, mul_apply, hC, ← aux_sym_619, aux_sym_4062, -Fintype.sum_sum_type])).trans (congrFun (hA l) p).symm)
  have dl := det_le (abv := AbsoluteValue.abs) (aux_le_lem_4495 (aux_le_lem_4495 (A := Cᵀ) (B := aux_sym_2926 (Fin r) (J (Fin g) ℤ)) (y := 1)
    (fun l p => (congrArg abs (hC p l)).trans_le (aux_sym_7014 _ _ _)) (by
      rintro ⟨i | i, a⟩ ⟨j | j, a'⟩ <;> simp [aux_sym_2926, blockDiagonal_apply, J, one_apply, apply_ite abs] <;>
        split_ifs <;> simp)) fun p l => (congrArg abs (hC p l)).trans_le (aux_sym_7014 _ _ _))
  generalize (Cᵀ * aux_sym_2926 (Fin r) (J (Fin g) ℤ) * C).det = d at d0 aux_sym_5336 dl
  rw [← Int.natAbs_sq, ← Nat.cast_pow] at aux_sym_5336
  have aux_sym_1531 := pow_pos (Int.natAbs_pos.2 d0) 2
  refine ⟨d.natAbs ^ 2, C * K, ?_, ⟨aux_sym_1531, by rw [← Matrix.mul_assoc, aux_sym_5336, Matrix.smul_mul], aux_sym_5555, ?_⟩, fun w => ⟨fun h => ?_,
    fun h => ?_⟩⟩
  · have p : ∀ m, m ≤ (Y + 2) ^ m := fun m => (Nat.lt_pow_self (by omega)).le
    rw [AbsoluteValue.abs_apply, hn, Int.abs_eq_natAbs, mul_one, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul] at dl
    norm_cast at dl
    rw [pow_mul, pow_add, pow_mul]
    refine Nat.pow_le_pow_left (dl.trans (Nat.mul_le_mul ((Nat.factorial_le aux_sym_3546).trans (p _))
      ((Nat.pow_le_pow_left ?_ _).trans (Nat.pow_le_pow_right (by positivity) aux_sym_3546)))) 2
    rw [pow_add, pow_succ, pow_succ, mul_comm n Y, mul_comm Y n]
    gcongr <;> first | exact p n | omega
  · change _ * aux_sym_2859.aux_sym_4062 _ = aux_sym_2859.aux_sym_4062 _ * _
    rwa [show aux_sym_2859.aux_sym_4062 (aux_sym_2859.aux_sym_3395 (C * K)) = (C * K).map (Int.castRingHom ℝ) from Matrix.ext fun _ _ => Rat.cast_intCast _]
  · obtain ⟨a, e⟩ := c2 w h
    rw [aux_sym_4831, ← e, mulVec_mulVec, ← smul_mulVec]
    congr 1
    refine (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans ?_
    rw [aux_sym_5336]
    exact Matrix.ext fun _ _ => by simp
  · have := (c1 (K.map (Int.castRingHom ℚ) *ᵥ aux_sym_5049 w)).symm.trans ((mulVec_mulVec _ _ _).trans
      ((congrArg (· *ᵥ aux_sym_5049 w) Matrix.map_mul.symm).trans h))
    rw [← B.smul_mem_iff (Nat.cast_ne_zero.2 aux_sym_1531.ne' : (_ : ℚ) ≠ 0), ← show _ = _ • w from
      Matrix.ext fun i j => congrFun this (i, j)]
    exact sum_mem fun l _ => B.smul_mem _ (aux_sym_8407 l.2).1

end aux_sym_2832.aux_sym_6662
