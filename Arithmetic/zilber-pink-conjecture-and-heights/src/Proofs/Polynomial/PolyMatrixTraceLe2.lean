import Proofs.Polynomial.PolyMatrixDet75
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.AuxNs644
open Matrix Finset Polynomial

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {T T' B d : ℕ} {a π ψ e e' : Matrix n n ℚ} {Q j : Matrix n n ℝ}
theorem aux_decl_110 {p p' : Matrix n n ℝ} (h : aux_sym_6279 Q) (s : aux_sym_3866 Q p p) (s' : aux_sym_3866 Q p' p') (i : p * p = p) (i' : p' * p' = p') :
    (p * p').trace ≤ Fintype.card n ∧ ((1 - p + p') * (1 - p + p')).trace ≤ 4 * Fintype.card n := by
  have a := (h.aux_decl_381 (aux_sym_3866.aux_sym_62.aux_sym_60 s)).1
  have b := (h.aux_decl_381 (aux_sym_3866.aux_sym_62.aux_sym_60 s')).1
  have c := (h.aux_decl_381 (s.aux_sym_60 s')).1
  have d := (h.aux_decl_381 ((aux_sym_3866.aux_sym_62.aux_sym_60 s).aux_sym_60 s')).1
  have f := (h.aux_decl_381 s).1
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, i, i', trace_sub, trace_add, trace_one, trace_mul_comm p' p] at *
  constructor <;> linarith
structure AuxNs176 (ψ a : Matrix n n ℚ) (Q j : Matrix n n ℝ) (B : ℕ) (e : Matrix n n ℚ) : Prop where
  i : e * e = e
  s : aux_sym_3866 ψ e e
  c : a * e = e * a
  d : aux_sym_9049 B e
  aux_sym_4629 : j * R e = R e * j
  aux_sym_4775 : j ^ 2 * R e = -R e
  aux_sym_9685 : Q * R e = R ψ * j * R e
theorem AuxNs176.aux_sym_273 (x : AuxNs176 ψ a Q j B e) (h : aux_sym_6279 Q) (k : ψᵀ = -ψ) (s : aux_sym_3866 (R ψ) j (-j)) : aux_sym_3866 Q (R e) (R e) := by
  have := congrArg transpose x.aux_sym_9685
  rw [transpose_mul, h.1, transpose_mul, transpose_mul, ← aux_eq_lem_11315 (A := ψ), k, aux_eq_lem_1385, mul_neg, s, mul_neg (R ψ), neg_neg, ← mul_assoc, x.s.R,
    mul_assoc, ← x.aux_sym_4629, ← mul_assoc, ← x.aux_sym_9685] at this
  exact this
theorem aux_sym_297 (h : aux_sym_6279 Q) (k : ψᵀ = -ψ) (u : IsUnit ψ) (s : aux_sym_3866 (R ψ) j (-j)) (x : AuxNs176 ψ a Q j B e) (x' : AuxNs176 ψ a Q j B e') (T1 : 1 ≤ T)
    (l : 4 * Fintype.card n ≤ T) (l' : B * B ≤ T) : ∃ π s, AuxNs176 ψ a Q j ((T ^ 2 * 2) ^ Fintype.card n) π ∧ e * π = π ∧ π * e = π ∧ e' * π = 0 ∧
      π * e' = 0 ∧ s * (e' * e) = e - π ∧ e * e' * s = e - π ∧ π.rank + (e' * e).rank = e.rank ∧ π.rank + (e * e').rank = e.rank := by
  obtain ⟨q, q0, aux_sym_1981, d⟩ := ((aux_sym_10179.add x.d.aux_sym_191).add x'.d).aux_sym_5205
  rw [← sub_eq_add_neg] at d
  have i : R e * R e = R e := aux_lem_500.symm.trans (congrArg R x.i)
  have i' : R e' * R e' = R e' := aux_lem_500.symm.trans (congrArg R x'.i)
  have t := x.aux_sym_273 h k s
  have t' := x'.aux_sym_273 h k s
  obtain ⟨p, p1, p2⟩ := aux_sym_10645 (T := T ^ 2) h (by simpa using ((aux_sym_3866.aux_sym_62.aux_sym_60 t).add t').smul (q : ℝ)) d (one_le_pow₀ T1) (by
    have a : (q : ℝ) ≤ T := by exact_mod_cast aux_sym_1981.trans (by rwa [one_mul])
    have b : (4 * Fintype.card n : ℝ) ≤ T * T := by exact_mod_cast l.trans (Nat.le_mul_self T)
    simp only [aux_eq_lem_12419, aux_eq_lem_11255, aux_eq_lem_11643, aux_lem_7785, smul_mul_smul_comm, trace_smul, smul_eq_mul, Rat.cast_natCast]
    calc _ ≤ (q * q : ℝ) * (T * T) := by gcongr; exact (aux_decl_110 h t t' i i').2.trans b
      _ ≤ T * T * (T * T) := by gcongr
      _ = _ := by push_cast; ring)
  have H1 := ((aux_sym_3866.aux_sym_62.aux_sym_60 x.s).add x'.s).smul (q : ℚ)
  have H2 : Commute a ((q : ℚ) • (1 - e + e')) := (((Commute.one_right a).sub_right x.c).add_right x'.c).smul_right _
  have aux_sym_5587 : Commute j (R ((q : ℚ) • (1 - e + e'))) := by
    simpa using (((Commute.one_right j).sub_right x.aux_sym_4629).add_right x'.aux_sym_4629).smul_right (q : ℝ)
  have aux_sym_9345 : (q : ℚ) • (1 - e + e') * e = (q : ℚ) • (e' * e) := by simp [add_mul, sub_mul, x.i]
  have aux_sym_7683 : e * (q : ℚ) • (1 - e + e') = (q : ℚ) • (e * e') := by simp [mul_add, mul_sub, x.i]
  have z : (1 - R e + R e') * R (1 - aeval ((q : ℚ) • (1 - e + e')) p * (q : ℚ) • (1 - e + e')) = 0 := by
    rw [smul_mul_assoc, smul_eq_zero_iff_right (by positivity)] at p1
    simpa only [aux_eq_lem_11255, aux_eq_lem_11643, aux_lem_7785, aux_sym_8734, aux_lem_500] using congrArg R p1
  generalize (q : ℚ) • (1 - e + e') = H at *
  have c : aeval H p * H = H * aeval H p := aux_sym_1933 rfl p
  have c2 : Commute a (aeval H p) := (aux_sym_1933 H2.symm p).symm
  have aux_sym_10146 : Commute j (R (aeval H p)) := by rw [alg_hom_aeval_eq_of_poly_lem_16]; exact (aux_sym_1933 aux_sym_5587.symm _).symm
  have s1 := aux_sym_3866.aux_sym_62.aux_sym_60 ((H1.aux_sym_5331 p).mul H1)
  rw [← c] at s1
  have aux_sym_10046 := (Commute.one_right a).sub_right (c2.mul_right H2)
  have aux_sym_4544 : Commute j (R (1 - aeval H p * H)) := by simpa using (Commute.one_right j).sub_right (aux_sym_10146.mul_right aux_sym_5587)
  have f1 : (q : ℚ) • aeval H p * (e' * e) = e - (1 - aeval H p * H) * e := by simp [sub_mul, mul_assoc, aux_sym_9345]
  have f2 : e * e' * (q : ℚ) • aeval H p = e - e * (1 - aeval H p * H) := by simp [mul_sub, c, ← mul_assoc, aux_sym_7683]
  have ii : (1 - aeval H p * H) * (1 - aeval H p * H) = 1 - aeval H p * H := by rw [sub_mul, mul_assoc, p1]; simp
  generalize 1 - aeval H p * H = π, (q : ℚ) • aeval H p = σ at *
  have i0 : (1 - R e) * (1 - R e) = 1 - R e := by simp [mul_sub, sub_mul, i]
  have e1 : e * π = π := aux_eq_lem_1492 (Eq.symm (by simpa [sub_mul, sub_eq_zero] using h.aux_sym_105 (aux_sym_3866.aux_sym_62.aux_sym_60 t) t' i0 i' z))
  have e2 : e' * π = 0 := aux_eq_lem_1492 (by simpa using h.aux_sym_105 t' (aux_sym_3866.aux_sym_62.aux_sym_60 t) i' i0 (add_comm _ (R e') ▸ z))
  have aux_sym_7858 : π * e = π := u.mul_left_cancel ((Eq.symm (x.s.mul s1)).trans (e1.symm ▸ s1))
  have aux_sym_755 : π * e' = 0 := u.mul_left_cancel ((Eq.symm (x'.s.mul s1)).trans (by simp [e2]))
  have r1 : R e * R π = R π := aux_lem_500.symm.trans (congrArg R e1)
  rw [aux_sym_7858] at f1
  rw [e1] at f2
  have r : π.rank + (e - π).rank = e.rank := by
    have := aux_sym_332 (π := e - π) (by simp [mul_sub, sub_mul, x.i, e1, aux_sym_7858, ii])
    rw [trace_sub, aux_sym_332 ii, aux_sym_332 x.i, sub_eq_iff_eq_add'] at this
    exact_mod_cast this.symm
  refine ⟨π, σ, ⟨ii, s1, aux_sym_10046, p2, aux_sym_4544, by rw [← r1, ← mul_assoc, x.aux_sym_4775, neg_mul], by rw [← r1, ← mul_assoc, x.aux_sym_9685, mul_assoc]⟩, e1, aux_sym_7858, e2, aux_sym_755,
    f1, f2, r ▸ congrArg _ (le_antisymm ?_ (f1 ▸ rank_mul_le_right _ _)), r ▸ congrArg _ (le_antisymm ?_ (f2 ▸ rank_mul_le_left _ _))⟩
  · simpa [mul_sub, e2] using rank_mul_le_right e' (e - π)
  · simpa [sub_mul, aux_sym_755] using rank_mul_le_left (e - π) e'

structure aux_sym_5109 (T : ℕ) (ψ π : Matrix n n ℚ) (K : Matrix n (Fin d) ℚ) (Y : Matrix (Fin d) n ℚ) : Prop where
  aux_sym_7281 : Y * K = 1
  aux_sym_10871 : K * Y = π
  aux_sym_6987 : aux_sym_9049 T K
  aux_sym_8322 : aux_sym_9049 T Y
  g : ∀ i j, |(Kᵀ * ψ * K) i j| ≤ T
  g' : ∀ i j, |(Y * ψ⁻¹ * Yᵀ) i j| ≤ T
variable {K : Matrix n (Fin d) ℚ} {Y : Matrix (Fin d) n ℚ}
theorem aux_sym_5109.mono (x : aux_sym_5109 T ψ π K Y) (l : T ≤ T') : aux_sym_5109 T' ψ π K Y :=
  ⟨x.aux_sym_7281, x.aux_sym_10871, x.aux_sym_6987.mono l, x.aux_sym_8322.mono l, fun i j => (x.g i j).trans (Nat.cast_le.2 l), fun i j => (x.g' i j).trans (Nat.cast_le.2 l)⟩
theorem aux_lem_19533 (u : IsUnit ψ) (s : aux_sym_3866 ψ π π) (aux_sym_7281 : Y * K = 1) (aux_sym_10871 : K * Y = π) (h_step_36976 : aux_sym_9049 T ψ) (aux_sym_6987 : aux_sym_9049 T K) (g : ∀ i j, |(Kᵀ * ψ * K) i j| ≤ T)
    (f : d.factorial ≤ T) : aux_sym_5109 (T ^ (6 * d + 8)) ψ π K Y := by
  have T1 : 1 ≤ T := d.factorial_pos.trans_le f
  have l : T ≤ T * T * T := (Nat.le_mul_self T).trans (Nat.le_mul_of_pos_right _ T1)
  have a : Kᵀ * ψ * K * Y = Kᵀ * ψ := by
    rw [Matrix.mul_assoc, aux_sym_10871, Matrix.mul_assoc, ← s, ← Matrix.mul_assoc, ← transpose_mul, ← aux_sym_10871, Matrix.mul_assoc K, aux_sym_7281, Matrix.mul_one]
  have b : Kᵀ * ψ * K * (Y * ψ⁻¹ * Yᵀ) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, a, mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det ψ).1 u), ← transpose_mul, aux_sym_7281, transpose_one]
  obtain ⟨c, c'⟩ := ((aux_sym_6987.aux_sym_5862.mul h_step_36976).mul aux_sym_6987).aux_decl_130 b (fun i j => (g i j).trans (Nat.cast_le.2 l)) (by simpa using f.trans l)
  have e : (T * T * T) ^ (2 * Fintype.card (Fin d) + 2) * (T * T) = T ^ (6 * d + 8) := by rw [Fintype.card_fin]; ring
  have l' : T ≤ T ^ (6 * d + 8) := Nat.le_self_pow (by omega) T
  refine ⟨aux_sym_7281, aux_sym_10871, aux_sym_6987.mono l', ?_, fun i j => (g i j).trans (Nat.cast_le.2 l'), fun i j => (c' i j).trans (Nat.cast_le.2
    (e ▸ Nat.le_mul_of_pos_right _ (mul_pos T1 T1)))⟩
  have := c.mul (aux_sym_6987.aux_sym_5862.mul h_step_36976)
  rwa [← a, ← Matrix.mul_assoc, mul_eq_one_comm.1 b, Matrix.one_mul, e] at this
theorem aux_sym_5109.aux_decl_777 {ψ' π' : Matrix n' n' ℚ} {K' : Matrix n' (Fin d) ℚ} {Y'} (x : aux_sym_5109 T ψ π K Y) (x' : aux_sym_5109 T ψ' π' K' Y') :
    (ψ⁻¹ * (K' * Y)ᵀ * ψ' * (K' * Y)).trace ≤ d * (d * (T * T)) := by
  rw [← Matrix.mul_assoc, trace_mul_comm, show Y * (ψ⁻¹ * (K' * Y)ᵀ * ψ' * K') = Y * ψ⁻¹ * Yᵀ * (K'ᵀ * ψ' * K') by
    simp only [transpose_mul, Matrix.mul_assoc]]
  simp only [trace, diag_apply, mul_apply (M := Y * ψ⁻¹ * Yᵀ)]
  refine le_trans (sum_le_card_nsmul _ _ (d * (T * T) : ℚ) fun i _ => le_trans (sum_le_card_nsmul _ _ (T * T : ℚ) fun l _ =>
    (le_abs_self _).trans ?_) (by simp)) (by simp)
  rw [abs_mul]
  exact mul_le_mul (x.g' _ _) (x'.g _ _) (abs_nonneg _) T.cast_nonneg
theorem AuxNs176.aux_sym_81 (x : AuxNs176 ψ a Q j B π) {K : Matrix n n' ℚ} {Y : Matrix n' n ℚ} (aux_sym_7281 : Y * K = 1) (aux_sym_10871 : K * Y = π) :
    ∃ t : Matrix n' n' ℝ, t * t = -1 ∧ (R K)ᵀ * Q * R K = R (Kᵀ * ψ * K) * t ∧ j * R K = R K * t ∧ R Y * j = t * R Y := by
  obtain ⟨-, -, -, -, a, b, c⟩ := x
  replace aux_sym_7281 := congrArg R aux_sym_7281
  simp only [← aux_sym_10871, aux_lem_500, aux_lem_7785, aux_eq_lem_11315] at *
  generalize R K = K, R Y = Y at *
  have k : K * Y * K = K := by rw [Matrix.mul_assoc, aux_sym_7281, Matrix.mul_one]
  have e : j * K = K * (Y * j * K) := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← a, Matrix.mul_assoc j, k]
  refine ⟨Y * j * K, ?_, ?_, e, ?_⟩
  · rw [Matrix.mul_assoc, ← e, Matrix.mul_assoc, ← Matrix.mul_assoc j, ← _root_.sq, ← k, ← Matrix.mul_assoc (j ^ 2), b, Matrix.neg_mul, k,
      Matrix.mul_neg, aux_sym_7281]
  · rw [Matrix.mul_assoc _ K, ← e, Matrix.mul_assoc, Matrix.mul_assoc, ← k, ← Matrix.mul_assoc Q, c, k, Matrix.mul_assoc, k, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, a, ← Matrix.mul_assoc, ← Matrix.mul_assoc, aux_sym_7281, Matrix.one_mul]
end aux_sym_6671.aux_sym_6529.AuxNs644
