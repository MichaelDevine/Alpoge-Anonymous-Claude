import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix26
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly31
import Proofs.MvPolynomial.MvpolyMatrixTrace7
import Proofs.Matrix.MatrixSubmoduleLinearMap79
import Proofs.Matrix.MatrixComplexFilter8

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs475.AuxNs1197
open aux_sym_6671 aux_sym_6671.AuxStruct54 aux_sym_6671.L Matrix Finset
open Complex (I ofReal)
variable {n a X k k' : ℕ}

theorem aux_eq_lem_7971 (j k x : ℕ) : aux_sym_8248 (j + k) x = aux_sym_8248 j (aux_sym_8248 k x) := by
  induction j with
  | zero => rw [zero_add]; rfl
  | succ j ih => rw [Nat.succ_add, aux_sym_8248, ih, aux_sym_8248]
theorem aux_le_lem_6580 (k : ℕ) {a b : ℕ} (l : a ≤ b) : aux_sym_8248 k a ≤ aux_sym_8248 k b := k.rec l fun _ => Nat.pow_le_pow_right two_pos
theorem aux_le_lem_8309 (k x : ℕ) : x ≤ aux_sym_8248 k x := k.rec le_rfl fun _ h => h.trans Nat.lt_two_pow_self.le
theorem aux_sym_9482 (b : aux_sym_6058 X) : X ^ 8 ≤ 2 ^ X := by
  have h := @Nat.lt_two_pow_self (X / 16)
  refine (Nat.pow_le_pow_left (show X ≤ 2 ^ (X / 16) * 2 ^ (X / 16) from ?_) 8).trans ?_
  · generalize 2 ^ (X / 16) = y at h
    unfold aux_sym_6058 at b
    exact le_trans (by omega : X ≤ 16 * y) (Nat.mul_le_mul_right _ (by omega))
  · rw [← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by omega)
theorem aux_sym_8905 (b : aux_sym_6058 X) (h : k ≤ k') : X ^ k ≤ X ^ k' := Nat.pow_le_pow_right (lt_of_lt_of_le (by decide) b) h
theorem aux_decl_287 (b : aux_sym_6058 X) (h : k ≤ 9 * X ^ 2) : (X : ℝ) ^ k ≤ aux_sym_8248 2 X := by
  have : X * k ≤ 2 ^ X := le_trans (le_trans (Nat.mul_le_mul_left X (h.trans (Nat.mul_le_mul_right _ (le_trans (by decide) b))))
    ((show _ = X ^ 4 by ring).trans_le (aux_sym_8905 b (by decide)))) (aux_sym_9482 b)
  exact_mod_cast ((Nat.pow_le_pow_left Nat.lt_two_pow_self.le k).trans_eq (pow_mul ..).symm).trans (Nat.pow_le_pow_right two_pos this)
theorem aux_le_lem_7395 (h : k ≤ 7 * X) : aux_sym_8248 k X ≤ ack 6 X := by
  have t : ∀ k, aux_sym_8248 k X ≤ ack 4 (X + k) := fun k => by
    induction k with
    | zero => exact (lt_ack_right 4 X).le
    | succ k ih =>
      rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, aux_sym_8248, pow_add]
      have h1 : 2 ^ aux_sym_8248 k X ≤ 2 ^ ack (3 + 1) (X + k) := Nat.pow_le_pow_right two_pos ih
      have h2 := Nat.two_pow_pos (ack (3 + 1) (X + k))
      generalize 2 ^ ack (3 + 1) (X + k) = y at h1 h2 ⊢
      omega
  refine (t k).trans ((ack_mono_right 4 (show _ ≤ ack 3 X from ?_)).trans (ack_ack_lt_ack_max_add_two 4 3 X).le)
  have := @Nat.lt_two_pow_self X
  rw [ack_three, pow_add]
  omega

theorem aux_sym_332 {ι α : Type} [Fintype ι] [Preorder α] (μ : ι → α) {x : ι → ℝ} {C K : ℝ} (k : 1 ≤ K) (c : 0 ≤ C)
    (h : ∀ i M, C ≤ M → (∀ j, μ j < μ i → x j ≤ M) → x i ≤ K * M) (i : ι) : x i ≤ K ^ Fintype.card ι * C := by
  classical
  have : ∀ r i, (univ.filter fun j => μ j < μ i).card < r → x i ≤ K ^ r * C := fun r => by
    induction r with
    | zero => intro i l; omega
    | succ r ih =>
      intro i l
      rw [pow_succ', mul_assoc]
      refine h i _ (le_mul_of_one_le_left c (one_le_pow₀ k)) fun j e =>
        ih j (lt_of_lt_of_le (card_lt_card ((ssubset_iff_of_subset fun p m => ?_).2 ⟨j, by simpa using e, by simp⟩)) (Nat.le_of_lt_succ l))
      simp only [mem_filter, mem_univ, true_and] at m ⊢
      exact m.trans e
  exact this _ i (card_lt_card (filter_ssubset.2 ⟨i, mem_univ _, lt_irrefl _⟩))
theorem aux_sym_10448 {b x : aux_sym_3583 n ℝ} {S M : ℝ} (h : ∀ j, |b j| ≤ S) (h' : ∀ j, b j ≠ 0 → |x j| ≤ M) (m : 0 ≤ M) : |∑ j, b j * x j| ≤ n * (S * M) := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (S * M) fun j _ => ?_).trans_eq (by simp))
  have s := (abs_nonneg _).trans (h j)
  by_cases e : b j = 0
  · rw [e, zero_mul, abs_zero]; positivity
  · rw [abs_mul]; exact mul_le_mul (h j) (h' j e) (abs_nonneg _) s

def aux_sym_5701 (X k : ℕ) (M : aux_sym_5046 n ℝ) : Prop := ∀ i j, |M i j| ≤ (X : ℝ) ^ k
def aux_sym_1942 (X k : ℕ) (v : aux_sym_3583 n ℝ) : Prop := ∀ i, |v i| ≤ (X : ℝ) ^ k
section
variable {M M' Q : aux_sym_5046 n ℝ} {v v' : aux_sym_3583 n ℝ}
theorem aux_sym_105 (b : aux_sym_6058 X) : (2 : ℝ) ≤ X := by exact_mod_cast le_trans (by decide) b
theorem aux_sym_297 (b : aux_sym_6058 X) (h : k ≤ k') : (X : ℝ) ^ k ≤ X ^ k' := by exact_mod_cast aux_sym_8905 b h
theorem aux_decl_262 (l : n ≤ X) (h : aux_sym_1942 X k v) (h' : aux_sym_1942 X k' v') : |v ⬝ᵥ v'| ≤ (X : ℝ) ^ (k + k' + 1) :=
  (aux_sym_10448 h (fun j _ => h' j) (by positivity)).trans (by rw [pow_succ', pow_add]; gcongr)
theorem aux_sym_4811 (b : aux_sym_6058 X) {x y : ℝ} (h : |x| ≤ (X : ℝ) ^ k) (h' : |y| ≤ (X : ℝ) ^ k) : |x| + |y| ≤ (X : ℝ) ^ (k + 1) := by
  have := mul_le_mul_of_nonneg_left (aux_sym_105 b) (show 0 ≤ (X : ℝ) ^ k by positivity)
  rw [pow_succ]; linarith
theorem aux_sym_5701.mul (l : n ≤ X) (h : aux_sym_5701 X k M) (h' : aux_sym_5701 X k' M') : aux_sym_5701 X (k + k' + 1) (M * M') := fun i j => aux_decl_262 l (h i) fun r => h' r j
theorem aux_sym_5701.aux_sym_192 (l : n ≤ X) (h : aux_sym_5701 X k M) (h' : aux_sym_1942 X k' v) : aux_sym_1942 X (k + k' + 1) (M *ᵥ v) := fun i => aux_decl_262 l (h i) h'
theorem aux_sym_5701.aux_sym_79 (h : aux_sym_5701 X k M) : aux_sym_5701 X k Mᵀ := fun i j => h j i
theorem aux_sym_5701.add (b : aux_sym_6058 X) (h : aux_sym_5701 X k M) (h' : aux_sym_5701 X k M') : aux_sym_5701 X (k + 1) (M + M') := fun i j => (abs_add_le _ _).trans (aux_sym_4811 b (h i j) (h' i j))
theorem aux_sym_5701.up {Y : ℕ} (h : aux_sym_5701 X k M) (l : (X : ℝ) ^ k ≤ Y) : aux_sym_5701 Y 1 M := fun i j => (h i j).trans (l.trans_eq (pow_one _).symm)
theorem aux_decl_460 (h : ‖v‖ ≤ X) : aux_sym_1942 X 1 v := fun i => (norm_le_pi_norm v i).trans (h.trans_eq (pow_one _).symm)
theorem aux_sym_5701.aux_decl_130 {P : aux_sym_5046 n ℤ} (b : aux_sym_6058 X) (l : n ≤ X) (d : P.det ≠ 0) (h : aux_sym_5701 X k (aux_sym_9078.matrixDef_73 P)) : aux_sym_5701 X (n + k * n) (aux_sym_9078.matrixDef_73 P)⁻¹ := fun i j => by
  have d1 : 1 ≤ |(aux_sym_9078.matrixDef_73 P).det| := by
    rw [show (aux_sym_9078.matrixDef_73 P).det = P.det from ((Int.castRingHom ℝ).map_det P).symm]
    exact_mod_cast Int.one_le_abs d
  have := det_le (A := (aux_sym_9078.matrixDef_73 P).updateRow j (Pi.single i 1)) (abv := AbsoluteValue.abs) (x := (X : ℝ) ^ k) fun r s => by
    have := aux_sym_297 b k.zero_le
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    exacts [by simpa using this, by simp, h r s]
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, abs_mul, Ring.inverse_eq_inv', abs_inv, adjugate_apply, pow_add, pow_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ d1)).trans (this.trans ?_)
  rw [Fintype.card_fin, nsmul_eq_mul]
  gcongr
  exact_mod_cast (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left l n)
theorem aux_sym_13 (h : Q.PosSemidef) (u v : aux_sym_3583 n ℝ) : (u ⬝ᵥ Q *ᵥ v) ^ 2 ≤ (u ⬝ᵥ Q *ᵥ u) * (v ⬝ᵥ Q *ᵥ v) := by
  have s : v ⬝ᵥ Q *ᵥ u = u ⬝ᵥ Q *ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show Qᵀ = Q from h.1, dotProduct_comm]
  have := discrim_le_zero (a := u ⬝ᵥ Q *ᵥ u) (b := 2 * (u ⬝ᵥ Q *ᵥ v)) (c := v ⬝ᵥ Q *ᵥ v) fun t =>
    (h.dotProduct_mulVec_nonneg (t • u + v)).trans_eq (by
      simp only [star_trivial, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, s, smul_eq_mul]
      ring)
  rw [discrim] at this
  linarith
theorem aux_sym_10312 (h : Q.PosSemidef) {i j} {C : ℝ} (p : Q i i ≤ C) (q : Q j j ≤ C) : |Q i j| ≤ C := by
  have := aux_sym_13 h (Pi.single i 1) (Pi.single j 1)
  have c := h.diag_nonneg (i := j)
  simp only [mulVec_single_one, single_dotProduct, one_mul, col_apply] at this
  exact abs_le_of_sq_le_sq' (this.trans ((mul_le_mul p q c (c.trans q)).trans_eq (sq C).symm)) (c.trans q) |> abs_le.2
theorem aux_lem_16909 (h : Q.PosSemidef) (e : Q * M = 1) (i) : v i ^ 2 ≤ M i i * (v ⬝ᵥ Q *ᵥ v) := by
  have := aux_sym_13 h v (M *ᵥ Pi.single i 1)
  rw [mulVec_mulVec, e, one_mulVec] at this
  simpa only [dotProduct_single, mul_one, mulVec_single_one, col_apply, mul_comm] using this

variable (l : Fin n → Fin a → ℤ)
def AuxNs2662 (M : aux_sym_5046 n ℝ) : Prop := ∀ r j, ¬ l j < l r → M r j = 0
def aux_sym_92 (m : Fin a) : aux_sym_5046 n ℝ := diagonal fun i => l i m
variable {l}
theorem AuxNs2662.add (h : AuxNs2662 l M) (h' : AuxNs2662 l M') : AuxNs2662 l (M + M') := fun r j e => by rw [Matrix.add_apply, h r j e, h' r j e, add_zero]
theorem AuxNs2662.aux_sym_60 (h : AuxNs2662 l M) (h' : AuxNs2662 l M') : AuxNs2662 l (M - M') := fun r j e => by rw [Matrix.sub_apply, h r j e, h' r j e, sub_zero]
theorem AuxNs2662.mul (h : AuxNs2662 l M) (h' : AuxNs2662 l M') : AuxNs2662 l (M * M') := fun r j e => mul_apply.trans <| sum_eq_zero fun s _ => by
  by_cases c : l s < l r
  · rw [h' s j fun c' => e (c'.trans c), mul_zero]
  · rw [h r s c, zero_mul]
theorem AuxNs2662.aux_sym_297 (h : AuxNs2662 l M) (h' : AuxNs2662 l M') (m m') : AuxNs2662 l ((aux_sym_92 l m + M) * (aux_sym_92 l m' + M') - diagonal fun i => (l i m : ℝ) * l i m') := by
  rw [show _ - _ = aux_sym_92 l m * M' + M * aux_sym_92 l m' + M * M' by rw [← diagonal_mul_diagonal, aux_sym_92, aux_sym_92]; noncomm_ring]
  exact AuxNs2662.add (fun r j e => by simp [aux_sym_92, h r j e, h' r j e]) (h.mul h')
theorem AuxNs2662.aux_sym_79 (h : AuxNs2662 l M) : M.trace = 0 := sum_eq_zero fun i _ => h i i (lt_irrefl _)
theorem aux_sym_95 {x : ℝ} {z : ℤ} (h : z ≠ 0) : |x| ≤ |z * x| := by
  rw [abs_mul]; exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast Int.one_le_abs h)
theorem aux_decl_255 (b : aux_sym_6058 X) (x : n ≤ X) (T : Fin a → Prop) (h : ∀ m, T m → ∃ B, AuxNs2662 l B ∧ aux_sym_5701 X 1 B ∧ (aux_sym_92 l m + B) *ᵥ v = 0)
    (h0 : ∀ i, (∀ m, T m → l i m = 0) → |v i| ≤ (X : ℝ) ^ k) : aux_sym_1942 X (2 * n + k) v := fun i => by
  have aux_sym_5336 : 1 ≤ (X : ℝ) ^ 2 := (pow_zero _).symm.trans_le (aux_sym_297 b (by decide))
  refine (aux_sym_332 l (x := fun i => |v i|) aux_sym_5336 (C := (X : ℝ) ^ k) (by positivity) (fun i M c ih => ?_) i).trans_eq (by rw [Fintype.card_fin]; ring)
  have m0 : 0 ≤ M := le_trans (by positivity) c
  by_cases e : ∀ m, T m → l i m = 0
  · exact ((h0 i e).trans c).trans (le_mul_of_one_le_left m0 aux_sym_5336)
  push Not at e
  obtain ⟨m, t, e⟩ := e
  obtain ⟨B, s, d, z⟩ := h m t
  have := congrFun z i
  rw [add_mulVec, Pi.add_apply, aux_sym_92, mulVec_diagonal, Pi.zero_apply, add_eq_zero_iff_eq_neg] at this
  refine (aux_sym_95 e).trans ?_
  rw [this, abs_neg]
  refine (aux_sym_10448 (d i) (fun j u => ih j (not_not.1 fun w => u (s i j w))) m0).trans ?_
  rw [sq, pow_one, mul_assoc]; gcongr
theorem aux_sym_90 (b : aux_sym_6058 X) (x : n ≤ X) {χ : aux_sym_3583 n ℝ} (c0 : ∀ i, 0 < χ i) (aux_sym_5420 : ∀ i j, l i ≤ l j → χ j ≤ χ i)
    (h : ∀ m, ∃ B, AuxNs2662 l B ∧ aux_sym_5701 X 1 B ∧ (aux_sym_92 l m + B)ᵀ * Q = Q * (aux_sym_92 l m + B))
    (h0 : ∀ i j, l i = l j → |Q i j| ≤ X * χ i) (i j) : |Q i j| ≤ (X : ℝ) ^ (3 * (n * n) + 1) * χ i := by
  have aux_sym_5336 : 1 ≤ (X : ℝ) ^ 3 := (pow_zero _).symm.trans_le (aux_sym_297 b (by decide))
  refine (div_le_iff₀ (c0 i)).1 ((aux_sym_332 (fun p : Fin n × Fin n => -(l p.1 + l p.2)) (x := fun p => |Q p.1 p.2| / χ p.1) aux_sym_5336 (C := X)
    (by positivity) (fun ⟨i, j⟩ M c ih => (div_le_iff₀ (c0 i)).2 ?_) (i, j)).trans_eq (by simp [pow_succ, pow_mul]))
  have m0 : 0 ≤ M * χ i := mul_nonneg (le_trans (by positivity) c) (c0 i).le
  rw [mul_assoc]
  by_cases e : l i = l j
  · exact ((h0 i j e).trans (mul_le_mul_of_nonneg_right c (c0 i).le)).trans (le_mul_of_one_le_left m0 aux_sym_5336)
  obtain ⟨m, e⟩ := Function.ne_iff.1 e
  obtain ⟨B, s, d, z⟩ := h m
  have := congrFun (congrFun z i) j
  rw [transpose_add, add_mul, mul_add, Matrix.add_apply, Matrix.add_apply, aux_sym_92, diagonal_transpose, diagonal_mul, mul_diagonal] at this
  have u1 := aux_sym_10448 (x := fun r => Q r j) (d · i) (fun r u => have w := not_not.1 fun w => u (s r i w)
    ((div_le_iff₀ (c0 r)).1 (ih (r, j) (neg_lt_neg (add_lt_add_left w _)))).trans
      (mul_le_mul_of_nonneg_left (aux_sym_5420 _ _ w.le) (le_trans (by positivity) c))) m0
  have aux_sym_8753 := aux_sym_10448 (x := fun r => Q i r) (d · j) (fun r u =>
    (div_le_iff₀ (c0 i)).1 (ih (i, r) (neg_lt_neg (add_lt_add_right (not_not.1 fun w => u (s r j w)) _)))) m0
  refine (aux_sym_95 (sub_ne_zero.2 e)).trans ?_
  rw [show ((l i m - l j m : ℤ) : ℝ) * Q i j = ∑ r, B r j * Q i r - ∑ r, B r i * Q r j by
    simp only [mul_apply, transpose_apply, mul_comm (Q i _)] at this; push_cast; linarith]
  refine (abs_sub _ _).trans ((add_le_add aux_sym_8753 u1).trans ?_)
  rw [← two_mul, pow_one, pow_three, mul_assoc, mul_assoc]
  gcongr
  exact aux_sym_105 b
end

variable {D : AuxStruct54} {x y w w' : aux_sym_3583 D.n ℝ}
theorem aux_sym_364 {z : ℤ} (h : |z| ≤ X) : |(z : ℝ)| ≤ (X : ℝ) ^ 1 := by rw [pow_one]; exact_mod_cast h
theorem aux_lem_16413 {Y : ℕ} (s : aux_sym_270 D.L X) (u : X ≤ Y) : aux_sym_270 D.L Y := ⟨s.1.trans u, fun i j k => (s.2 i j k).trans (Nat.cast_le.2 u)⟩
theorem aux_sym_8494 (s : aux_sym_270 D.L X) (h : aux_sym_1942 X k w) : aux_sym_5701 X (k + 1 + 1) (ad D.L ℝ w) := fun i j => by
  rw [ad, Matrix.sum_apply]
  exact aux_decl_262 s.1 h (v' := fun r => D.L.c r i j) fun r => aux_sym_364 (s.2 r i j)
theorem aux_lem_6183 (s : aux_sym_270 D.L X) : aux_sym_5701 X 4 (aux_sym_9261 D.L ℝ) := fun i j => by
  have c : ∀ i, aux_sym_5701 X 1 (aux_sym_9078.matrixDef_73 (D.L.c i)) := fun i j r => aux_sym_364 (s.2 i j r)
  simpa [aux_sym_9261, trace, aux_sym_9078.matrixDef_73, dotProduct, mul_apply] using
    aux_decl_262 s.1 (k' := 0) (v' := 1) (fun r => (c i).mul s.1 (c j) r r) fun r => by simp

variable (X) (N h : Fin a → aux_sym_3583 D.n ℝ) (p p' : aux_sym_5046 D.n ℝ) (l : Fin D.n → Fin a → ℤ) (ℓ : Fin a → ℝ)
def U (r : Fin a → ℝ) : aux_sym_3583 D.n ℝ := ∑ j, r j • N j
def aux_sym_5961 (r : Fin a → ℝ) (x y : aux_sym_3583 D.n ℝ) : Prop := D.aux_sym_1065 (I • aux_sym_135 (U N r)) x y
def aux_sym_78 (k j : Fin a) : ℝ := if j ≤ k then 1 else 0
abbrev aux_sym_7418 (h : aux_sym_3583 D.n ℝ) (c : ℤ) (w : aux_sym_3583 D.n ℝ) : Prop := ad D.L ℝ h *ᵥ w = (c : ℝ) • w
def q (y : aux_sym_3583 D.n ℝ) : aux_sym_5046 D.n ℝ := pᵀ * D.aux_sym_6532 y * p
def aux_decl_274 (w : aux_sym_3583 D.n ℝ) : aux_sym_5046 D.n ℝ := p' * ad D.L ℝ w * p
def aux_sym_8265 : aux_sym_5046 D.n ℝ := NormedSpace.exp (ad D.L ℝ (∑ m, ℓ m • h m))
def E (i : Fin D.n) : ℝ := Real.exp (∑ m, ℓ m * l i m)
def aux_sym_10408 (y : aux_sym_3583 D.n ℝ) : Prop := ∀ i, q p y i i ≤ X * E l ℓ i ^ 2
structure AuxStruct50 : Prop where
  b : aux_sym_6058 X
  sl : aux_sym_270 D.L X
  e : p * p' = 1
  aux_sym_9138 : ∀ m i, aux_sym_7418 (h m) (l i m) (pᵀ i)
  dom : ∀ i k j, 0 < l i k → 0 ≤ l i j
  two : ∀ k, ∀ j ≤ k, aux_sym_7418 (h k) 2 (N j)
  sz : aux_sym_5701 X 1 p ∧ aux_sym_5701 X 1 p' ∧ aux_sym_5701 X 1 (aux_sym_9261 D.L ℝ)⁻¹ ∧ ∀ k, ‖h k‖ ≤ X
  fl : ∀ x ∈ D.X, ∀ r, (0 ≤ r → ∃ y, aux_sym_5961 N r x y) ∧ ∀ y, aux_sym_5961 N r x y → ∀ r' y', aux_sym_5961 N r' y y' ↔ aux_sym_5961 N (r' + r) x y'
  aux_sym_1211 : ∀ Y, X ≤ Y → ∀ k, ∀ x ∈ D.X, aux_sym_5701 Y 5 (D.aux_sym_6532 x) → ∀ t, 0 ≤ t → ∀ y, aux_sym_5961 N (t • aux_sym_78 k) x y → ∀ i, q p y i i * (1 + t) ^ l i k ≤ aux_sym_8248 6 Y
  hg : ∀ k, ∀ x ∈ D.X, ∃ w₁ w₂, aux_sym_7418 (h k) 1 w₁ ∧ aux_sym_7418 (h k) 2 w₂ ∧ ∀ u y, aux_sym_7418 (h k) 2 u → D.aux_sym_1065 (I • aux_sym_135 u) x y → aux_sym_8204 D.L y (h k + w₁ + w₂)
def AuxNs262 (k : ℕ) (y : aux_sym_3583 D.n ℝ) : Prop := y ∈ D.X ∧ (∃ ℓ ≤ 0, (∀ m : Fin a, m < k → ℓ m = 0) ∧ aux_sym_10408 X p l ℓ y) ∧
  ∀ m : Fin a, k ≤ m → ∃ w, AuxNs2662 l (aux_decl_274 p p' w) ∧ aux_sym_5701 X 1 (aux_decl_274 p p' w) ∧ ∀ r : Fin a → ℝ, (∀ j : Fin a, k ≤ j → r j = 0) →
    ∀ y', aux_sym_5961 N r y y' → aux_sym_8204 D.L y' (h m + w)
variable {N X h p p' l ℓ}
theorem aux_sym_7358 (b : Fin a → ℤ) (e : ∀ m, ℓ m ≠ 0 → aux_sym_7418 (h m) (b m) w) : aux_sym_8265 h ℓ *ᵥ w = Real.exp (∑ m, ℓ m * b m) • w :=
  (aux_sym_6671.N.MatrixComplexNs6.aux_lem_21744.1 _ _).1 _ _ (by
    rw [sum_eq_of_finset_lem_161, sum_mulVec, sum_smul]
    refine sum_congr rfl fun m _ => ?_
    by_cases c : ℓ m = 0
    · simp [c, aux_eq_zero_lem_1359]
    · rw [aux_sym_8511, smul_mulVec, e m c, smul_smul])
theorem aux_sym_9275 (c : aux_sym_3583 D.n ℝ) : c ⬝ᵥ q p y *ᵥ c = (p *ᵥ c) ⬝ᵥ D.aux_sym_6532 y *ᵥ p *ᵥ c := by
  rw [q, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
theorem aux_sym_1035 (hy : y ∈ D.X) : (q p y).PosSemidef := (aux_sym_10142 hy).2.posSemidef.conjTranspose_mul_mul_same p
theorem aux_sym_8633 (w : aux_sym_3583 D.n ℝ) : w ⬝ᵥ D.aux_sym_6532 y *ᵥ w = -(ad D.L ℝ w * ad D.L ℝ (aux_sym_2332 D.L y *ᵥ w)).trace := by
  rw [← trace_eq_lem_82, mulVec_mulVec, ← dotProduct_neg, ← neg_mulVec]; rfl
theorem aux_decl_79 (t : ℝ) (r : Fin a → ℝ) : U N (t • r) = t • U N r := by simp only [U, smul_sum, smul_assoc, Pi.smul_apply]
theorem aux_sym_390 : D.e2 (I • aux_sym_135 (U N 0)) = 1 := by
  rw [show I • aux_sym_135 (U N 0) = 0 from funext fun i => by simp [U, aux_sym_135]]; simp [e2, aux_eq_zero_lem_1359]
theorem aux_decl_148 (hx : x ∈ D.X) : aux_sym_5961 N 0 x x := ⟨hx, by simp [aux_sym_390]⟩
namespace AuxStruct50
variable (s : AuxStruct50 X N h p p' l)
include s
theorem up {Y : ℕ} (u : X ≤ Y) : AuxStruct50 Y N h p p' l :=
  have c : (X : ℝ) ≤ Y := Nat.cast_le.2 u
  have d := (pow_one _).trans_le c
  { s with
    b := le_trans s.b u, sl := aux_lem_16413 s.sl u
    sz := ⟨s.sz.1.up d, s.sz.2.1.up d, s.sz.2.2.1.up d, fun k => (s.sz.2.2.2 k).trans c⟩, aux_sym_1211 := fun Z z => s.aux_sym_1211 Z (u.trans z) }
theorem e' : p' * p = 1 := mul_eq_one_comm.1 s.e
theorem aux_sym_4369 : p'ᵀ * pᵀ = 1 := by rw [← transpose_mul, s.e, transpose_one]
theorem aux_decl_43 : aux_decl_274 p p' w * aux_decl_274 p p' w' = p' * (ad D.L ℝ w * ad D.L ℝ w') * p := by
  simp only [aux_decl_274, Matrix.mul_assoc]; rw [← Matrix.mul_assoc p, s.e, Matrix.one_mul]
theorem aux_lem_20041 : (ad D.L ℝ w * ad D.L ℝ w').trace = (aux_decl_274 p p' w * aux_decl_274 p p' w').trace := by
  rw [s.aux_decl_43, trace_mul_cycle p', s.e, Matrix.one_mul]
theorem aux_sym_7835 : aux_decl_274 p p' w *ᵥ p' *ᵥ w' = p' *ᵥ ad D.L ℝ w *ᵥ w' := by
  simp only [aux_decl_274, mulVec_mulVec, Matrix.mul_assoc, s.e, Matrix.mul_one]
theorem aux_sym_9766 (m) : aux_decl_274 p p' (h m + w) = aux_sym_92 l m + aux_decl_274 p p' w := by
  have : ad D.L ℝ (h m) * p = p * aux_sym_92 l m := Matrix.ext fun r i => (congrFun (s.aux_sym_9138 m i) r).trans (by simp [aux_sym_92, mul_comm])
  rw [aux_decl_274, aux_sym_5935, mul_add, add_mul, Matrix.mul_assoc, this, ← Matrix.mul_assoc, s.e', Matrix.one_mul]; rfl
theorem aux_decl_275 (m) : aux_decl_274 p p' (h m) = aux_sym_92 l m := by simpa [aux_decl_274, aux_eq_zero_lem_1359] using s.aux_sym_9766 (w := 0) m
theorem wt {m i} {c : ℤ} (e : aux_sym_7418 (h m) c w) (u : (p' *ᵥ w) i ≠ 0) : l i m = c := by
  have := congrFun (s.aux_sym_7835 (w := h m) (w' := w)) i
  rw [s.aux_decl_275, aux_sym_92, mulVec_diagonal, e, mulVec_smul] at this
  exact_mod_cast mul_right_cancel₀ u this
theorem aux_sym_6786 {m} {c : ℤ} (e : aux_sym_7418 (h m) c w) (c0 : 0 < c) : AuxNs2662 l (aux_decl_274 p p' w) := fun r j u => by
  have : w = ∑ i, (p' *ᵥ w) i • pᵀ i := by
    rw [← vecMul_eq_sum, vecMul_transpose, mulVec_mulVec, s.e, one_mulVec]
  rw [aux_decl_274, this, sum_eq_of_finset_lem_161, mul_sum, sum_mul, Matrix.sum_apply]
  refine sum_eq_zero fun i _ => ?_
  rw [aux_sym_8511, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun v => not_not.1 fun v' => u ?_)
  have z : ∀ m, l r m = l i m + l j m := fun m =>
    s.wt (w := ad D.L ℝ (pᵀ i) *ᵥ pᵀ j) ((aux_eq_lem_9069 (s.aux_sym_9138 m i) (s.aux_sym_9138 m j)).trans (by rw [Int.cast_add])) v'
  have o := c0.trans_eq (s.wt e v).symm
  exact Pi.lt_def.2 ⟨fun m' => (le_add_of_nonneg_left (s.dom _ _ m' o)).trans_eq (z m').symm, m, (lt_add_of_pos_left _ o).trans_eq (z m).symm⟩
theorem sym (hy : y ∈ D.X) (e : aux_sym_8204 D.L y w) : (aux_decl_274 p p' w)ᵀ * q p y = q p y * aux_decl_274 p p' w := by
  have : (ad D.L ℝ w)ᵀ * D.aux_sym_6532 y = D.aux_sym_6532 y * ad D.L ℝ w := aux_sym_8204.sym (aux_sym_10142 hy) e
  simp only [aux_decl_274, q, transpose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc p'ᵀ, s.aux_sym_4369, Matrix.one_mul, ← Matrix.mul_assoc p, s.e, Matrix.one_mul, ← Matrix.mul_assoc _ (D.aux_sym_6532 y), this, Matrix.mul_assoc]
theorem aux_sym_1126 (hy : y ∈ D.X) {m m'} (e : aux_sym_8204 D.L y (h m + w)) (e' : aux_sym_8204 D.L y (h m' + w')) (u : AuxNs2662 l (aux_decl_274 p p' w)) (u' : AuxNs2662 l (aux_decl_274 p p' w')) :
    (aux_sym_92 l m + aux_decl_274 p p' w) *ᵥ p' *ᵥ (h m' + w') = 0 := by
  rw [← s.aux_sym_9766, s.aux_sym_7835, show ad D.L ℝ _ *ᵥ _ = 0 from not_not.1 fun z => ((aux_sym_10142 hy).2.dotProduct_mulVec_pos z).ne' ?_, mulVec_zero]
  have v : AuxNs2662 l (aux_decl_274 p p' (ad D.L ℝ (h m + w) *ᵥ (h m' + w'))) := by
    rw [aux_decl_274, aux_eq_lem_5927, mul_sub, sub_mul, ← s.aux_decl_43, ← s.aux_decl_43, s.aux_sym_9766, s.aux_sym_9766]
    simpa [mul_comm] using (u.aux_sym_297 u' m m').aux_sym_60 (u'.aux_sym_297 u m' m)
  refine (aux_sym_8633 (ad D.L ℝ _ *ᵥ _)).trans ?_
  rw [(aux_lem_19859 (aux_sym_10142 hy).1).aux_sym_1028, e, e', aux_eq_lem_14178, neg_mulVec, mulVec_neg, neg_neg, s.aux_lem_20041, (v.mul v).aux_sym_79, neg_zero]
theorem aux_lem_81 (u : aux_sym_1942 X k w) : aux_sym_5701 X (k + 6) (aux_decl_274 p p' w) := fun i j =>
  ((s.sz.2.1.mul s.sl.1 (aux_sym_8494 s.sl u)).mul s.sl.1 s.sz.1 i j).trans (aux_sym_297 s.b (by omega))
theorem aux_sym_7115 {m} (e : aux_sym_8204 D.L y (h m + w)) (u : AuxNs2662 l (aux_decl_274 p p' w)) : (h m + w) ⬝ᵥ D.aux_sym_6532 y *ᵥ (h m + w) ≤ (X : ℝ) ^ 15 := by
  have v : aux_sym_1942 X 7 fun i => l i m := fun i => by simpa [s.aux_decl_275, aux_sym_92] using s.aux_lem_81 (aux_decl_460 (s.sz.2.2.2 m)) i i
  rw [aux_sym_8633, e, aux_eq_lem_14178, mul_neg, trace_neg, neg_neg, s.aux_lem_20041, s.aux_sym_9766, sub_eq_zero.1 ((trace_sub _ _).symm.trans (u.aux_sym_297 u m m).aux_sym_79), trace_diagonal]
  exact (le_abs_self _).trans (aux_decl_262 s.sl.1 v v)
theorem aux_sym_192 (ℓ) (y : aux_sym_3583 D.n ℝ) : q p y = diagonal (E l ℓ) * q p (aux_sym_8265 h ℓ *ᵥ y) * diagonal (E l ℓ) := by
  have g : aux_sym_10576 D.L (aux_sym_8265 h ℓ) := exp_lem_16 _
  have i : aux_sym_8265 h ℓ * _ = 1 := exp_eq_lem_88 _
  have e : aux_sym_8265 h ℓ * p = p * diagonal (E l ℓ) := Matrix.ext fun r i => (congrFun (aux_sym_7358 (l i) fun m _ => s.aux_sym_9138 m i) r).trans (by simp [E, mul_comm])
  have m : D.aux_sym_6532 y = (aux_sym_8265 h ℓ)ᵀ * D.aux_sym_6532 (aux_sym_8265 h ℓ *ᵥ y) * aux_sym_8265 h ℓ := by
    show -(_ * aux_sym_2332 D.L y) = _ * -(_ * aux_sym_2332 D.L _) * _
    rw [g.aux_sym_2332 i, mul_neg, neg_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, g.aux_sym_9261 i, Matrix.mul_assoc,
      mul_eq_one_comm.1 i, Matrix.mul_one]
  rw [q, m, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, Matrix.mul_assoc, e, transpose_mul, diagonal_transpose]
  simp only [q, Matrix.mul_assoc]
theorem aux_sym_1433 (ℓ) (y : aux_sym_3583 D.n ℝ) (i) : q p y i i = q p (aux_sym_8265 h ℓ *ᵥ y) i i * E l ℓ i ^ 2 := by
  rw [s.aux_sym_192 ℓ y, mul_diagonal, diagonal_mul]; ring
theorem aux_sym_283 (hy : y ∈ D.X) (u : aux_sym_10408 X p l ℓ y) : aux_sym_5701 X 5 (D.aux_sym_6532 (aux_sym_8265 h ℓ *ᵥ y)) := by
  have v : ∀ i, q p (aux_sym_8265 h ℓ *ᵥ y) i i ≤ X ^ 1 := fun i =>
    le_of_mul_le_mul_right (((s.aux_sym_1433 ℓ y i).symm.trans_le (u i)).trans_eq (by rw [pow_one])) (pow_pos (Real.exp_pos _) 2)
  have := (s.sz.2.1.aux_sym_79.mul s.sl.1 (fun i j => aux_sym_10312 (aux_sym_1035 (exp_mem_lem_9 _ hy)) (v i) (v j))).mul s.sl.1 s.sz.2.1
  rwa [q, ← Matrix.mul_assoc, ← Matrix.mul_assoc, s.aux_sym_4369, Matrix.one_mul, Matrix.mul_assoc, s.e, Matrix.mul_one] at this
theorem low (hy : y ∈ D.X) (u : aux_sym_10408 X p l ℓ y) (c : aux_sym_3583 D.n ℝ) (i) : E l ℓ i ^ 2 * c i ^ 2 ≤ (X : ℝ) ^ 13 * (c ⬝ᵥ q p y *ᵥ c) := by
  have z : aux_sym_8265 h ℓ *ᵥ y ∈ D.X := exp_mem_lem_9 _ hy
  have n := s.sl.1
  have κ := s.sz.2.2.1
  have B := s.sz.2.1.mul n (((κ.mul n (s.aux_sym_283 hy u)).mul n κ).mul n s.sz.2.1.aux_sym_79) i i
  have d : IsUnit (aux_sym_9261 D.L ℝ).det := (det_ne_zero_lem_7 D.mem).isUnit
  have := aux_lem_16909 (v := diagonal (E l ℓ) *ᵥ c) (aux_sym_1035 (p := p) z) (M := p' * ((aux_sym_9261 D.L ℝ)⁻¹ * D.aux_sym_6532 (aux_sym_8265 h ℓ *ᵥ y) * (aux_sym_9261 D.L ℝ)⁻¹ * p'ᵀ)) (by
    show _ * -(_ * aux_sym_2332 D.L _) * _ * (_ * (_ * -(_ * aux_sym_2332 D.L _) * _ * _)) = _
    simp only [mul_neg, neg_mul, neg_neg, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ d]
    rw [← Matrix.mul_assoc p, s.e, Matrix.one_mul, ← Matrix.mul_assoc (aux_sym_2332 _ _), aux_eq_lem_5418 (aux_sym_10142 z).1, Matrix.one_mul,
      mul_nonsing_inv_cancel_left _ _ d, mul_eq_one_comm.1 s.aux_sym_4369]) i
  rw [mulVec_diagonal, mul_pow] at this
  rw [s.aux_sym_192 ℓ y, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec c, ← mulVec_transpose, diagonal_transpose]
  exact this.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans B) ((aux_sym_1035 z).dotProduct_mulVec_nonneg (diagonal (E l ℓ) *ᵥ c)))
theorem aux_sym_7998 {m} {r : Fin a → ℝ} (z : ∀ j, m < j → r j = 0) : aux_sym_7418 (h m) 2 (U N r) := by
  rw [aux_sym_7418, U, mulVec_sum, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rcases le_or_gt j m with c | c
  · rw [mulVec_smul, s.two m j c, smul_comm]
  · simp [z j c]
theorem aux_decl_567 (k : Fin a) (hx : x ∈ D.X) (z : ∀ m : Fin a, m < k.1 + 1 → ℓ m = 0) (u : aux_sym_10408 X p l ℓ x) {t : ℝ} (t0 : 0 ≤ t)
    (tr : aux_sym_5961 N (t • aux_sym_78 k) x y) : ∃ c ≤ 0, aux_sym_10408 (aux_sym_8248 6 X) p l (ℓ + Pi.single k c) y := by
  have mv : D.aux_sym_1065 (I • aux_sym_135 (aux_sym_8265 h ℓ *ᵥ _)) (aux_sym_8265 h ℓ *ᵥ x) (aux_sym_8265 h ℓ *ᵥ y) := aux_sym_6671.N.aux_sym_10325.aux_sym_8472 _ _ _ _ tr
  rw [aux_decl_79, mulVec_smul, aux_sym_7358 (h := h) (w := U N (aux_sym_78 k)) (fun _ => 2) fun m c => s.aux_sym_7998 fun j v => ite_eq_right fun v' => c (z m (by omega)), smul_smul, ← aux_decl_79] at mv
  generalize e : t * _ = t' at mv
  have t1 : 0 ≤ t' := e ▸ mul_nonneg t0 (Real.exp_pos _).le
  refine ⟨-Real.log (1 + t') / 2, by have := Real.log_nonneg (le_add_of_nonneg_right t1); linarith, fun i => ?_⟩
  have S' := s.aux_sym_1211 X le_rfl k _ (exp_mem_lem_9 _ hx) (s.aux_sym_283 hx u) t' t1 _ mv i
  rw [← Real.rpow_intCast,
    Real.rpow_def_of_pos (by positivity), ← le_mul_inv_iff₀ (Real.exp_pos _), ← Real.exp_neg] at S'
  rw [s.aux_sym_1433 ℓ y]
  refine (mul_le_mul_of_nonneg_right S' (sq_nonneg _)).trans_eq ?_
  simp only [E, Pi.add_apply, add_mul, sum_add_distrib, Pi.single_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true, sq,
    mul_assoc, ← Real.exp_add]
  congr 2; ring
theorem aux_eq_zero_lem_613 (k : Fin a) (v : AuxNs262 X N h p p' l (k + 1) x) : ∃ w, AuxNs2662 l (aux_decl_274 p p' w) ∧ aux_sym_5701 (aux_sym_8248 2 X) 1 (aux_decl_274 p p' w) ∧
    ∀ r : Fin a → ℝ, (∀ j : Fin a, k.1 + 1 ≤ j → r j = 0) → ∀ y', aux_sym_5961 N r x y' → aux_sym_8204 D.L y' (h k + w) := by
  obtain ⟨hx, ⟨ℓ, -, z, u⟩, v⟩ := v
  obtain ⟨w₁, w₂, a1, a2, H⟩ := s.hg k x hx
  have aux_sym_6786 : AuxNs2662 l (aux_decl_274 p p' (w₁ + w₂)) := by
    rw [aux_decl_274, aux_sym_5935, mul_add, add_mul]; exact (s.aux_sym_6786 a1 one_pos).add (s.aux_sym_6786 a2 two_pos)
  rw [add_assoc] at H
  generalize w₁ + w₂ = w at aux_sym_6786 H
  have P := fun (r : Fin a → ℝ) (c : ∀ j : Fin a, k.1 + 1 ≤ j → r j = 0) y' (t : aux_sym_5961 N r x y') =>
    H _ y' (s.aux_sym_7998 c) t
  have P0 := P 0 (fun _ _ => rfl) x (aux_decl_148 hx)
  have e : p *ᵥ p' *ᵥ (h k + w) = h k + w := by rw [mulVec_mulVec, s.e, one_mulVec]
  have n := s.sl.1
  have B := s.sz.1.aux_sym_192 n (aux_decl_255 (k := 14) (v := p' *ᵥ (h k + w)) s.b n (k.1 + 1 ≤ ·) (fun m c => let ⟨w', a, b, c⟩ := v m c
    ⟨_, a, b, s.aux_sym_1126 hx (c 0 (fun _ _ => rfl) x (aux_decl_148 hx)) P0 a aux_sym_6786⟩) fun i c => abs_le_of_sq_le_sq (by
      have := s.low hx u (p' *ᵥ (h k + w)) i
      rw [E, sum_eq_zero fun m _ => by rcases lt_or_ge m.1 (k + 1) with d | d <;> simp [z m, c m, d], Real.exp_zero, one_pow, one_mul, aux_sym_9275, e] at this
      exact this.trans ((mul_le_mul_of_nonneg_left (s.aux_sym_7115 P0 aux_sym_6786) (by positivity)).trans_eq (by ring))) (by positivity))
  rw [e] at B
  refine ⟨w, aux_sym_6786, (s.aux_lem_81 (k := 1 + (2 * D.n + 14) + 1 + 1) fun i => ?_).up (aux_decl_287 s.b ?_), P⟩
  · rw [show w i = (h k + w) i - h k i by simp]
    exact (abs_sub _ _).trans (aux_sym_4811 s.b (B i) ((aux_decl_460 (s.sz.2.2.2 k) i).trans (aux_sym_297 s.b (by omega))))
  · have : 65536 ≤ X := s.b
    nlinarith
theorem aux_sym_212 (k : Fin a) (v : AuxNs262 X N h p p' l (k + 1) x) {t : ℝ} (t0 : 0 ≤ t)
    (tr : aux_sym_5961 N (t • aux_sym_78 k) x y) : AuxNs262 (aux_sym_8248 6 X) N h p p' l k y := by
  have W : ∀ m : Fin a, k.1 ≤ m → ∃ w, AuxNs2662 l (aux_decl_274 p p' w) ∧ aux_sym_5701 (aux_sym_8248 6 X) 1 (aux_decl_274 p p' w) ∧ _ := fun m c =>
    (eq_or_lt_of_le c).elim (fun e => Fin.ext e ▸ (s.aux_eq_zero_lem_613 k v).imp fun _ => .imp_right (.imp_left fun b => b.up (by
      rw [pow_one, aux_eq_lem_7971 4 2]; exact_mod_cast aux_le_lem_8309 4 _)))
    fun e => (v.2.2 m e).imp fun _ => .imp_right (.imp_left fun b => b.up (by rw [pow_one]; exact_mod_cast aux_le_lem_8309 6 _))
  obtain ⟨hx, ⟨ℓ, aux_sym_7933, z, u⟩, -⟩ := v
  obtain ⟨c, c0, u'⟩ := s.aux_decl_567 k hx z u t0 tr
  refine ⟨tr.1, ⟨_, add_nonpos aux_sym_7933 (Pi.single_nonpos.2 c0), fun m e => ?_, u'⟩, fun m c => (W m c).imp fun w => .imp_right (.imp_right
    fun P r aux_sym_6612 y' t' => P (r + t • aux_sym_78 k) (fun j e => ?_) y' (((s.fl x hx _).2 y tr _ _).1 t'))⟩
  · rw [Pi.add_apply, z m (by omega), Pi.single_eq_of_ne (by omega), add_zero]
  · simp [aux_sym_6612 j (by omega), aux_sym_78, show ¬ j ≤ k by omega]
theorem fin (v : AuxNs262 X N h p p' l 0 y) {Y : ℕ} (c : aux_sym_8248 2 X ≤ Y) : ∃ χ, aux_sym_9078.aux_sym_7418 (1 / Y) (q p y) χ := by
  obtain ⟨hy, ⟨ℓ, aux_sym_7933, -, u⟩, v⟩ := v
  have n := s.sl.1
  have b : 65536 ≤ X := s.b
  have c' : ∀ k ≤ 9 * X ^ 2, (X : ℝ) ^ k ≤ Y := fun k e => (aux_decl_287 s.b e).trans (Nat.cast_le.2 c)
  have aux_sym_3129 : (0 : ℝ) < Y := (pow_pos (two_pos.trans_le (AuxNs1197.aux_sym_105 s.b)) 0).trans_le (c' 0 (Nat.zero_le _))
  have c0 : ∀ i, 0 < E l ℓ i ^ 2 := fun i => pow_pos (Real.exp_pos _) 2
  refine ⟨_, (aux_sym_1035 hy).1, c0, fun i j => ?_, fun m => ?_⟩ <;> rw [one_div, inv_mul_le_iff₀ aux_sym_3129]
  · refine (aux_sym_90 s.b n c0 (fun i j e => pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (sum_le_sum fun m _ =>
      mul_le_mul_of_nonpos_left (Int.cast_le.2 (e m)) (aux_sym_7933 m))) 2) (fun m => ?_) (fun i j e => aux_sym_10312 (aux_sym_1035 hy) (u i)
        ((u j).trans_eq (by rw [E, E, e]))) i j).trans (mul_le_mul_of_nonneg_right (c' _ (by nlinarith)) (c0 i).le)
    obtain ⟨w, a, b, c⟩ := v m (Nat.zero_le _)
    exact ⟨_, a, b, s.aux_sym_9766 m ▸ s.sym hy (c 0 (fun _ _ => rfl) y (aux_decl_148 hy))⟩
  · refine (sum_le_card_nsmul _ _ _ fun i _ => s.low hy u m i).trans ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (c' 14 (by nlinarith))) ((aux_sym_1035 hy).dotProduct_mulVec_nonneg m)
    rw [pow_succ' _ 13]; gcongr
theorem all (hx : x ∈ D.X) (b : aux_sym_5701 X 1 (q p x)) {T : ℕ → ℝ} (aux_sym_5420 : Antitone T) (z : ∀ k, a ≤ k → T k = 0)
    (j : ℕ) : ∀ k, k + j = a → ∀ y, aux_sym_5961 N (fun i => T (max i k)) x y → AuxNs262 (aux_sym_8248 (6 * j) X) N h p p' l k y := by
  have aux_sym_8380 : ∀ k, 0 ≤ T k := fun k => (z _ (le_max_left a k)).symm.trans_le (aux_sym_5420 (le_max_right a k))
  induction j with
  | zero =>
    rintro k rfl y t
    rw [show (fun i : Fin (k + 0) => T (max i k)) = 0 from funext fun i => z _ (le_max_right _ _)] at t
    obtain rfl : y = x := (((aux_lem_11768 D).2.2 x hx).2.2.2 _ x (aux_sym_390 (N := N) ▸ ⟨by simp, by simp⟩) (aux_decl_148 hx)).1 y t
    exact ⟨hx, ⟨0, le_rfl, fun _ _ => rfl, fun i => by simpa [E, aux_sym_8248] using (le_abs_self _).trans (b i i)⟩, fun m c => by omega⟩
  | succ j ih =>
    intro k e y t
    obtain ⟨y₁, t₁⟩ := (s.fl x hx fun i => T (max i (k + 1))).1 fun i => aux_sym_8380 _
    rw [mul_add, add_comm, aux_eq_lem_7971]
    refine (s.up (aux_le_lem_8309 _ X)).aux_sym_212 ⟨k, by omega⟩ (ih (k + 1) (by omega) _ t₁) (sub_nonneg.2 (aux_sym_5420 k.le_succ)) (((s.fl x hx _).2 _ t₁ _ _).2 ?_)
    convert t using 1
    ext i
    rcases le_or_gt i.1 k with c | c
    · simp [aux_sym_78, Fin.le_def, c, max_eq_right (c.trans k.le_succ)]
    · simp [aux_sym_78, Fin.le_def, c, c.le]
end AuxStruct50


end aux_sym_4729.AuxNs475.AuxNs1197
