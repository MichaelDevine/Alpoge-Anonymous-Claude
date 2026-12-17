import Proofs.Polynomial.PolyMatrixTraceLe2
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.AuxNs644
open Matrix Finset Polynomial

def auxDef_5618 (m c : ℕ) : Prop := ∀ (ψ e : Matrix (Fin m) (Fin m) ℚ) g B, ψᵀ = -ψ → ψ.det ≠ 0 → aux_sym_9049 B ψ → aux_sym_9049 B ψ⁻¹ → aux_sym_9049 B e → e * e = e →
  eᵀ * ψ = ψ * e → e.rank = 2 * g → ∃ (σ : Matrix (Fin g ⊕ Fin g) (Fin m) ℚ) (σ' : Matrix (Fin m) (Fin g ⊕ Fin g) ℚ), σ * σ' = 1 ∧
    σ' * σ = e ∧ σ'ᵀ * ψ * σ' = J (Fin g) ℚ ∧ aux_sym_9049 ((B + 2) ^ c) σ ∧ aux_sym_9049 ((B + 2) ^ c) σ'
variable {m c g d T T' : ℕ} {a π ψ : Matrix (Fin m) (Fin m) ℚ} {Q j : Matrix (Fin m) (Fin m) ℝ}
theorem aux_eq_lem_9059 : R (J (Fin g) ℚ) = J (Fin g) ℝ := map_J (Fin g) (Rat.castHom ℝ)
theorem aux_sym_6736 {n n' : Type} [Fintype n] [DecidableEq n'] {Y : Matrix n' n ℚ} {K : Matrix n n' ℚ} (h : Y * K = 1) : R Y * R K = 1 := by
  simpa using congrArg R h
theorem aux_decl_336 {n n' : Type} [Fintype n] [Fintype n'] [DecidableEq n'] {Y : Matrix n' n ℝ} {K : Matrix n n' ℝ} (h : Y * K = 1)
    {A B : Matrix n' n' ℝ} (e : K * A = K * B) : A = B := by
  simpa [← Matrix.mul_assoc, h] using congrArg (Y * ·) e
theorem aux_sym_3866.aux_decl_11 {F n n' : Type} [CommRing F] [Fintype n] [Fintype n'] {G A : Matrix n n F} {K : Matrix n n' F} {C : Matrix n' n' F}
    (s : aux_sym_3866 G A (-A)) (e : A * K = K * C) : aux_sym_3866 (Kᵀ * G * K) C (-C) := by
  rw [aux_sym_3866, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, ← e, transpose_mul, Matrix.mul_assoc Kᵀ, s, mul_neg, mul_neg,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc _ K, ← e]
  simp only [Matrix.mul_assoc]
theorem aux_sym_215 [NeZero (aux_sym_92 a)] {C : Matrix (Fin (aux_sym_92 a)) (Fin (aux_sym_92 a)) ℚ} (aux_sym_4960 : auxDef_5618 m c) (ir : Irreducible (minpoly ℚ a)) (aux_sym_572 : aux_sym_9049 1 a) (k : ψᵀ = -ψ)
    (u : ψ.det ≠ 0) (aux_sym_6198 : aux_sym_3866 ψ a (-a)) (g2 : aux_sym_92 a = 2 * g) (aux_sym_5653 : ∀ v, a * matrixDef_186 a v = matrixDef_186 a v * C) (aux_sym_1371 : aux_sym_1921 (R C))
    (t : -(R C * R C).trace ≤ T) (h_step_36976 : aux_sym_9049 T ψ) (h_step_3323 : aux_sym_9049 T ψ⁻¹) (l1 : aux_sym_92 a * 4 ≤ T) (aux_sym_1247 : (aux_sym_92 a).factorial ≤ T) (ja : j * R a = R a * j) (h : aux_sym_6279 Q)
    (x : AuxNs176 ψ a Q j T π) (p0 : 0 < π.rank) (l : π.rank ≤ aux_sym_92 a) : ∃ (K : Matrix (Fin m) (Fin (aux_sym_92 a)) ℚ) (Y : Matrix (Fin (aux_sym_92 a)) (Fin m) ℚ)
      (t : Matrix (Fin (aux_sym_92 a)) (Fin (aux_sym_92 a)) ℝ), aux_sym_5109 (((T + 2) ^ (c + (aux_sym_92 a + 2))) ^ (6 * aux_sym_92 a + 8)) ψ π K Y ∧
      a * K = K * C ∧ Commute t (R C) ∧ j * R K = R K * t ∧ R Y * j = t * R Y := by
  have d0 := NeZero.pos (aux_sym_92 a)
  obtain ⟨v, v0⟩ := not_forall.1 fun z : ∀ v, π *ᵥ v = 0 => p0.ne' (by rw [eq_zero_of_matrix_lem_28 z, rank_zero])
  obtain ⟨-, -, r, -⟩ := aux_sym_3240 ir x.i x.c v0 (by rw [mulVec_mulVec, x.i])
  obtain ⟨σ, σ', s1, s2, aux_sym_7098, -, aux_sym_9858⟩ := aux_sym_4960 ψ π g T k u h_step_36976 h_step_3323 x.d x.i x.s (by omega)
  obtain ⟨U, u1, aux_sym_8753, -⟩ := x.aux_sym_81 s1 s2
  have : Nonempty (Fin g ⊕ Fin g) := ⟨.inl ⟨0, by omega⟩⟩
  obtain ⟨w, aux_sym_6643, aux_sym_3055⟩ := (h.pull (aux_sym_6736 s1)).aux_lem_14144 (by
    rw [aux_sym_8753, aux_sym_7098, aux_eq_lem_9059, det_mul, mul_pow, sq, sq, ← det_mul, ← det_mul, J_squared, u1, ← det_mul]; simp)
  obtain ⟨Y, aux_sym_2778, -, y2⟩ := aux_sym_3240 ir x.i x.c (v := σ' *ᵥ fun i => w i) (fun z => aux_sym_6643 (funext fun i => by
    simpa [s1] using congrFun (congrArg (σ *ᵥ ·) z) i)) (by rw [mulVec_mulVec, ← s2, Matrix.mul_assoc, s1, Matrix.mul_one])
  have aux_sym_6987 : aux_sym_9049 ((T + 2) ^ c) (matrixDef_186 a (σ' *ᵥ fun i => w i)) := aux_iff_lem_501.2 ((aux_iff_lem_501.1 aux_sym_9858).imp fun q z => ⟨z.1, z.2.1, fun i l => by
    simp only [matrixDef_186, of_apply, mulVec, dotProduct, Finset.mul_sum]
    exact sum_mem fun r _ => sum_mem fun s _ => by
      rw [mul_left_comm, ← mul_assoc (q : ℚ)]; exact mul_mem (subring_iff_lem_5.1 (aux_sym_572.pow l) i r) (mul_mem (z.2.2 r s) (intCast_mem _ _))⟩)
  have aux_sym_5270 : R (matrixDef_186 a (σ' *ᵥ fun i => w i)) *ᵥ Pi.single 0 1 = R σ' *ᵥ fun i => w i := funext fun i => by
    rw [mulVec_single_one]; simp [R, matrixDef_186, -mulVec_mulVec]; simp [mulVec, dotProduct]
  have aux_sym_5653 := aux_sym_5653 (σ' *ᵥ fun i => w i)
  generalize matrixDef_186 a (σ' *ᵥ fun i => w i) = K at *
  obtain ⟨s, t1, t2, aux_sym_9222, aux_sym_8421⟩ := x.aux_sym_81 aux_sym_2778 (y2 l)
  have aux_sym_6806 : R a * R K = R K * R C := by simpa using congrArg R aux_sym_5653
  have cm : Commute s (R C) := aux_decl_336 (aux_sym_6736 aux_sym_2778) (by
    rw [← Matrix.mul_assoc, ← aux_sym_9222, Matrix.mul_assoc, ← aux_sym_6806, ← Matrix.mul_assoc, ja, Matrix.mul_assoc, aux_sym_9222, ← Matrix.mul_assoc, aux_sym_6806, Matrix.mul_assoc])
  have p := h.pull (aux_sym_6736 aux_sym_2778)
  have b : aux_sym_3866 ((R K)ᵀ * Q * R K) (R C) (-R C) := by
    rw [t2, aux_sym_3866, ← mul_assoc, (aux_sym_6198.aux_decl_11 aux_sym_5653).R, aux_eq_lem_1385, mul_assoc, mul_assoc, cm.neg_right.eq]
  have aux_sym_3388 : (4 : ℝ) ≤ T := by exact_mod_cast (by omega : 4 ≤ T)
  have aux_sym_2187 : T ≤ (T + 2) ^ (c + (aux_sym_92 a + 2)) := (Nat.le_add_right T 2).trans (Nat.le_self_pow (by omega) _)
  refine ⟨K, Y, s, aux_lem_19533 ((isUnit_iff_isUnit_det ψ).2 u.isUnit) x.s aux_sym_2778 (y2 l) (h_step_36976.mono aux_sym_2187) (aux_sym_6987.mono (Nat.pow_le_pow_right (by omega) (by omega)))
    (fun i i' => ?_) (aux_sym_1247.trans aux_sym_2187), aux_sym_5653, cm, aux_sym_9222, aux_sym_8421⟩
  have := aux_sym_1371.aux_sym_6188 p b (by linarith) t (aux_sym_6279.aux_sym_369 (aux_sym_1371.aux_decl_120 p b cm t1).1 t1).aux_sym_191 zero_le_one (E := T) (by
    rw [aux_sym_6188 (_ * R K), pull, aux_sym_5270, ← pull]
    exact aux_sym_3055.trans (by rw [Fintype.card_sum, Fintype.card_fin]; exact_mod_cast (by omega : (g + g) * 4 ≤ T))) i i'
  rw [t2, mul_assoc, mul_neg, t1, neg_neg, mul_one] at this
  have f : (1 + 1) * ((T : ℝ) ^ aux_sym_92 a * T) ≤ ((T + 2) ^ (c + (aux_sym_92 a + 2)) : ℕ) := by
    push_cast
    calc _ ≤ (T + 2 : ℝ) * ((T + 2) ^ aux_sym_92 a * (T + 2)) := by gcongr <;> linarith
      _ = (T + 2 : ℝ) ^ (aux_sym_92 a + 2) := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  exact_mod_cast (show |(((Kᵀ * ψ * K) i i' : ℚ) : ℝ)| ≤ _ from this.trans f)

theorem eq_of_matrix_lem_581 {C : Matrix (Fin d) (Fin d) ℚ} (k : ℕ) : R (AuxStruct4 C k) = AuxStruct4 (R C) k := by unfold AuxStruct4; split_ifs <;> simp
theorem of_matrix_lem_41 {C : Matrix (Fin d) (Fin d) ℚ} (h : aux_sym_9049 1 C) (k : ℕ) : aux_sym_9049 1 (AuxStruct4 C k) := by
  unfold AuxStruct4
  split_ifs
  exacts [h.pow k, subring_iff_lem_5.2 fun _ _ => zero_mem _]
theorem aux_decl_200 [NeZero d] {C : Matrix (Fin d) (Fin d) ℚ} {G : Matrix (Fin d) (Fin d) ℝ} (aux_sym_4960 : auxDef_5618 d c) (g2 : d = 2 * g) (aux_sym_9486 : aux_sym_9049 1 C)
    (aux_sym_1371 : aux_sym_1921 (R C)) (h : aux_sym_6279 G) (b : aux_sym_3866 G (R C) (-R C)) (t : -(R C * R C).trace ≤ T) (l1 : d * 4 ≤ T) (aux_sym_1247 : d.factorial ≤ T)
    (u : Matrix (Fin d) (Fin d) ℝ) (e : Commute u (R C) ∧ u * u = -1) : ∃ (σ : Matrix (Fin g ⊕ Fin g) (Fin d) ℚ)
      (σ' : Matrix (Fin d) (Fin g ⊕ Fin g) ℚ), aux_sym_5109 (((((T ^ d) ^ 7) ^ (2 * d + 2) + 2) ^ (c + 1)) ^ (6 * d + 8))
      (-J (Fin g) ℚ) 1 σ σ' ∧ aux_sym_6279 (-(J (Fin g) ℝ * (R σ * u * R σ'))) ∧ ∀ k, aux_sym_3866 (J (Fin g) ℚ) (σ * AuxStruct4 C k * σ') (-(σ * AuxStruct4 C k * σ')) := by
  have d0 := NeZero.pos d
  obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := aux_sym_1371.aux_decl_503 h b (by exact_mod_cast (by omega : 1 ≤ T)) t (by exact_mod_cast (by omega : 2 ≤ T))
    (by exact_mod_cast (by omega : d ≤ T)) e.1 e.2
  obtain ⟨h, b⟩ := aux_sym_1371.aux_sym_6746 h b
  have r1 : R (aux_sym_6746 C) = aux_sym_6746 (R C) := Matrix.ext fun k l => (trace_eq_lem (a := (-C) ^ k.1 * C ^ l.1)).symm.trans (by simp [aux_sym_6746])
  have r2 : R (∑ k : Fin d, (z k : ℚ) • AuxStruct4 C k) = ∑ k : Fin d, (z k : ℝ) • AuxStruct4 (R C) k :=
    (map_sum (Rat.castHom ℝ).mapMatrix _ _).trans (sum_congr rfl fun k _ => (aux_eq_lem_12419 _).trans (by simp [eq_of_matrix_lem_581]))
  have h' : (aux_sym_6746 C)ᵀ = aux_sym_6746 C := aux_eq_lem_1492 (by simpa [r1] using h.1)
  have b' : aux_sym_3866 (aux_sym_6746 C) C (-C) := aux_eq_lem_1492 (by simpa [r1, aux_sym_3866] using b)
  have cm : Commute C (∑ k : Fin d, (z k : ℚ) • AuxStruct4 C k) := Commute.sum_right _ _ _ fun k _ => (aux_lem_15657 (Commute.refl C) k).smul_right _
  have k : (aux_sym_6746 C * ∑ k : Fin d, (z k : ℚ) • AuxStruct4 C k)ᵀ = -(aux_sym_6746 C * ∑ k : Fin d, (z k : ℚ) • AuxStruct4 C k) := by
    rw [transpose_mul, h', aux_sym_3866.aux_sym_39 fun k : Fin d => (aux_lem_24485 b' k).smul (z k : ℚ)]; simp
  have s : aux_sym_3866 (aux_sym_6746 C * ∑ k : Fin d, (z k : ℚ) • AuxStruct4 C k) C (-C) := by rw [aux_sym_3866, ← mul_assoc, b', mul_assoc, mul_assoc, cm.neg_left.eq]
  have h_step_19559 : aux_sym_9049 1 (aux_sym_6746 C * ∑ k : Fin d, (z k : ℚ) • AuxStruct4 C k) := aux_sym_9049.mul (T := 1) (T' := 1)
    (subring_iff_lem_5.2 fun k l => sum_mem (t := univ) fun i _ => subring_iff_lem_5.1 ((aux_sym_9486.aux_sym_191.pow k).mul (aux_sym_9486.pow l)) i i) (subring_iff_lem_5.2 fun i j => by
      rw [Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (intCast_mem _ _) (subring_iff_lem_5.1 (of_matrix_lem_41 aux_sym_9486 k) i j))
  rw [← r1, ← r2, ← aux_lem_500] at aux_sym_7014 aux_sym_619
  generalize aux_sym_6746 C * ∑ k : Fin d, (z k : ℚ) • AuxStruct4 C k = Ω at *
  have u0 : Ω.det ≠ 0 := fun z => (aux_iff_lem_898.2 aux_sym_7014).det_pos.ne' (by
    rw [← mul_neg, det_mul, show (R Ω).det = (Ω.det : ℚ) from ((Rat.castHom ℝ).map_det Ω).symm, z, Rat.cast_zero, zero_mul])
  have aux_sym_2187 : T ≤ (T ^ d) ^ 7 := (Nat.le_self_pow d0.ne' T).trans (Nat.le_self_pow (by omega) _)
  have aux_sym_2634 : ∀ i j, |Ω i j| ≤ ((T ^ d) ^ 7 : ℕ) := fun i j => by exact_mod_cast (show |((Ω i j : ℚ) : ℝ)| ≤ _ from aux_sym_619 i j)
  have i := ((h_step_19559.mono (by omega)).aux_decl_130 (mul_nonsing_inv Ω u0.isUnit) aux_sym_2634 (by simpa using aux_sym_1247.trans aux_sym_2187)).1
  rw [Fintype.card_fin] at i
  have aux_sym_3490 := Nat.le_self_pow (n := 2 * d + 2) (by omega) ((T ^ d) ^ 7)
  generalize ((T ^ d) ^ 7) ^ (2 * d + 2) = B at *
  have aux_sym_10256 := Nat.le_self_pow (n := c + 1) (by omega) (B + 2)
  obtain ⟨σ, σ', s1, s2, aux_sym_7098, aux_sym_9858, -⟩ := aux_sym_4960 Ω 1 g B k u0 (h_step_19559.mono (by omega)) i (aux_sym_10179.mono (by omega)) (mul_one 1) aux_sym_3866.aux_sym_62 (by simpa using g2)
  refine ⟨σ, σ', aux_lem_19533 ((isUnit_iff_isUnit_det _).2 (isUnit_det_J _ _)).neg aux_sym_3866.aux_sym_62 s2 s1 ((map_J (Fin g) (algebraMap ℤ ℚ) ▸ alg_hom_of_matrix_lem_3 (J (Fin g) ℤ) : aux_sym_9049 1 (J (Fin g) ℚ)).aux_sym_191.mono (by omega))
    (aux_sym_9858.mono (Nat.pow_le_pow_right (by omega) (by omega))) (fun i j => ?_) (by omega), ?_, fun k => aux_sym_7098 ▸ (aux_lem_24485 s k).aux_decl_11 (by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, s2, one_mul])⟩
  · rw [show σᵀ * -J (Fin g) ℚ * σ = -Ω by
      rw [← aux_sym_7098, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, Matrix.mul_assoc, s2]; simp,
      Matrix.neg_apply, abs_neg]
    exact (aux_sym_2634 i j).trans (Nat.cast_le.2 (by omega))
  · convert aux_sym_7014.pull (aux_sym_6736 s1) using 1
    simp only [← aux_eq_lem_9059, ← aux_sym_7098, aux_lem_500, aux_eq_lem_11315, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (R σ') (R σ), aux_sym_6736 s2, Matrix.one_mul]
end aux_sym_6671.aux_sym_6529.AuxNs644
