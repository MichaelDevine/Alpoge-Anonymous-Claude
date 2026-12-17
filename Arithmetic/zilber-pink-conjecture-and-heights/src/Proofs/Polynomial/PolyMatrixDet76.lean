import Proofs.Polynomial.PolyMatrixComplex4
import Proofs.Matrix.MatrixDetSubmodule36
import Proofs.MvPolynomial.MvpolyPolyFinsetLe2
set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.PolyMatrixNs29
def aux_sym_2926 {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
end aux_sym_4729.PolyMatrixNs29
namespace aux_sym_6671.aux_sym_10278
open Matrix
theorem _root_.aux_sym_4729.PolyMatrixNs29.aux_lem_26986 (m : ℕ) : aux_sym_4729.PolyMatrixNs29.aux_sym_2926 (fun h : auxDef_3028 => h m) (2 * m + 3) := by
  intro ψ e g B hψ hd h_step_13476 h_step_25946 heB aux_sym_5187 heψ hr
  obtain ⟨aux_sym_1323, aux_sym_1386, h_step_20724, h_step_34426⟩ := h_step_13476
  obtain ⟨aux_sym_1492, aux_sym_5010, h_step_54457, h_step_54934⟩ := h_step_25946
  obtain ⟨aux_sym_8398, h_step_12378, h_step_52618, h_step_29518⟩ := heB
  have h1 : ∀ i j, auxDef_1671 aux_sym_1323 (ψ i j) := fun i j => aux_lem_7966 (h_step_34426 i j)
  have h2 : ∀ i j, auxDef_1671 aux_sym_1492 (ψ⁻¹ i j) := fun i j => aux_lem_7966 (h_step_54934 i j)
  have he : ∀ i j, auxDef_1671 aux_sym_8398 (e i j) := fun i j => aux_lem_7966 (h_step_29518 i j)
  have hrm : e.rank ≤ m := by simpa using Matrix.rank_le_card_width e
  obtain ⟨k, x, y, hxi, hyi, hxx, h_step_17688, hxy, hex, h_step_38403, hsum⟩ :=
    matrix_sum_eq_zero_of_det_lem ψ aux_sym_1323 aux_sym_1492 aux_sym_1386 aux_sym_5010 hψ hd h1 h2 m e aux_sym_8398 h_step_12378 hrm aux_sym_5187 heψ he
  obtain ⟨σ', hσ'⟩ : ∃ σ' : Matrix (Fin m) (Fin k ⊕ Fin k) ℚ,
      σ' = Matrix.of fun i a => Sum.elim (fun l => y l i) (fun l => x l i) a := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Matrix (Fin k ⊕ Fin k) (Fin m) ℚ,
      σ = Matrix.of fun a j => Sum.elim (fun l => (x l ᵥ* ψ) j) (fun l => -(y l ᵥ* ψ) j) a := ⟨_, rfl⟩
  have h_step_11541 : σ * σ' = 1 := by
    ext a b
    rcases a with l | l <;> rcases b with l' | l' <;>
      simp only [hσ, hσ', Matrix.mul_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, neg_mul,
        Finset.sum_neg_distrib, sum_eq_of_matrix_lem_68, Matrix.one_apply]
    · simp [hxy]
    · simp [hxx]
    · simp [h_step_17688]
    · rw [eq_of_matrix_lem_726 hψ, neg_neg, hxy]; simp [eq_comm]
  have h_step_11716 : σ' * σ = e := by
    ext i j
    conv_rhs => rw [hsum]
    simp only [hσ, hσ', Matrix.mul_apply, Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.sum_apply, matrixDef_44, Matrix.sub_apply, vecMulVec_apply, mul_neg, Finset.sum_neg_distrib,
      Finset.sum_sub_distrib]
    ring
  have h_step_32283 : σ'ᵀ * ψ * σ' = J (Fin k) ℚ := by
    have aux_sym_5952 : J (Fin k) ℚ = Matrix.fromBlocks 0 (-1) 1 0 := rfl
    rw [aux_sym_5952]
    ext a b
    rw [eq_of_matrix_lem_688]
    rcases a with l | l <;> rcases b with l' | l' <;>
      simp only [hσ', Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    · simpa using h_step_17688 l l'
    · rw [eq_of_matrix_lem_726 hψ, hxy]; simp [Matrix.one_apply, eq_comm]
    · rw [hxy]; simp [Matrix.one_apply]
    · simpa using hxx l l'
  have hk : k = g := by
    have r1 : (σ * σ').rank = k + k := by rw [h_step_11541, Matrix.rank_one]; simp
    have r2 : (σ * σ').rank ≤ e.rank := by
      calc (σ * σ').rank = (σ * σ' * (σ * σ')).rank := by rw [h_step_11541, Matrix.one_mul]
        _ = (σ * e * σ').rank := by rw [← h_step_11716]; simp only [Matrix.mul_assoc]
        _ ≤ (σ * e).rank := Matrix.rank_mul_le_left _ _
        _ ≤ e.rank := Matrix.rank_mul_le_right _ _
    have aux_sym_1252 : e.rank ≤ k + k := by
      calc e.rank = (σ' * σ).rank := by rw [h_step_11716]
        _ ≤ σ'.rank := Matrix.rank_mul_le_left _ _
        _ ≤ Fintype.card (Fin k ⊕ Fin k) := Matrix.rank_le_card_width _
        _ = k + k := by simp
    omega
  subst hk
  have h_step_27044 : 0 < aux_sym_8398 * (aux_sym_1323 * aux_sym_1492) ^ m * aux_sym_1492 * aux_sym_1323 := by positivity
  have h_step_40234 : aux_sym_8398 * (aux_sym_1323 * aux_sym_1492) ^ m * aux_sym_1492 * aux_sym_1323 ≤ (B + 2) ^ (2 * m + 3) := by
    calc aux_sym_8398 * (aux_sym_1323 * aux_sym_1492) ^ m * aux_sym_1492 * aux_sym_1323 ≤ B * (B * B) ^ m * B * B := by gcongr
      _ = B ^ (2 * m + 3) := by ring
      _ ≤ (B + 2) ^ (2 * m + 3) := Nat.pow_le_pow_left (by omega) _
  refine ⟨σ, σ', h_step_11541, h_step_11716, h_step_32283, ⟨_, h_step_27044, h_step_40234, fun a j => ?_⟩, ⟨_, h_step_27044, h_step_40234, fun i a => ?_⟩⟩
  · apply aux_lem_11231 h_step_27044
    rcases a with l | l <;> simp only [hσ, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    · exact aux_lem_13081 ⟨aux_sym_8398 * (aux_sym_1323 * aux_sym_1492) ^ m * aux_sym_1492, by ring⟩ (of_matrix_lem_317 (x l) ψ (hxi l) h1 j)
    · exact aux_lem_19542 (of_matrix_lem_317 (y l) ψ (hyi l) h1 j)
  · apply aux_lem_11231 h_step_27044
    rcases a with l | l <;> simp only [hσ', Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    · exact aux_lem_13081 ⟨aux_sym_1323, rfl⟩ (hyi l i)
    · exact aux_lem_13081 (one_dvd _) (hxi l i)
end aux_sym_6671.aux_sym_10278
namespace aux_sym_4729.PolyMatrixNs29
open aux_sym_6671 aux_sym_6671.aux_sym_6529 aux_sym_6671.aux_sym_6529.AuxNs644 Matrix Finset Polynomial
def aux_sym_8100 (c : ℕ) (f : ℕ → ℕ) : Prop := ∀ Y, 2 ≤ Y → f Y ≤ Y ^ c
section
variable {f g : ℕ → ℕ} {a b : ℕ}
theorem aux_sym_8100.const (n : ℕ) : aux_sym_8100 n fun _ => n := fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h n)
theorem aux_sym_8100.aux_decl_6 : aux_sym_8100 1 fun Y => Y := fun _ _ => (pow_one _).ge
theorem aux_sym_8100.mul (ha : aux_sym_8100 a f) (hb : aux_sym_8100 b g) : aux_sym_8100 (a + b) fun Y => f Y * g Y := fun Y h => pow_add Y a b ▸ Nat.mul_le_mul (ha Y h) (hb Y h)
theorem aux_sym_8100.add (ha : aux_sym_8100 a f) (hb : aux_sym_8100 b g) : aux_sym_8100 (a + b + 1) fun Y => f Y + g Y := fun Y h => by
  have := (ha Y h).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have := (hb Y h).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  have := Nat.mul_le_mul_left (Y ^ (a + b)) h
  simp only [pow_succ]
  omega
theorem aux_sym_8100.pow (n : ℕ) (ha : aux_sym_8100 a f) : aux_sym_8100 (a * n) fun Y => f Y ^ n := fun Y h => pow_mul Y a n ▸ Nat.pow_le_pow_left (ha Y h) n
end
def aux_sym_2730 (m d : ℕ) : ℕ := ((m.factorial + 4 * m + (1 + 1)) * d * 7 * (2 * d + 2) + 2 + 1) * (2 * d + 3 + 1) * (6 * d + 8) +
  (m.factorial + 4 * m + (1 + 1)) * d + 1 + ((((m.factorial + 4 * m + (1 + 1)) * 2 + 2) * m + 2 + 1) * (2 * m + 3 + (d + 2)) * (6 * d + 8) +
    (m.factorial + 4 * m + (1 + 1)) + 1) + 1

end aux_sym_4729.PolyMatrixNs29
namespace aux_sym_6671.aux_sym_6529.AuxNs644
open aux_sym_4729.PolyMatrixNs29 Matrix Finset Polynomial
theorem _root_.aux_sym_4729.PolyMatrixNs29.matrix_det_ne_zero_lem_10 (m d : ℕ) : ∀ c ≥ aux_sym_2730 m d * 5 * 4, ∀ (ψ a : Matrix (Fin m) (Fin m) ℚ) (X : ℕ) (u : Fin 2 → Matrix (Fin m) (Fin m) ℝ),
    aux_sym_92 a = d → ψᵀ = -ψ → ψ.det ≠ 0 → aux_sym_3866 ψ a (-a) → Irreducible (minpoly ℚ a) → aux_sym_9049 X ψ → aux_sym_9049 X ψ⁻¹ → aux_sym_9049 1 a → -(a * a).trace ≤ X →
    (∀ i, u i ∈ Algebra.adjoin ℝ {R a} ∧ u i ^ 2 = -1) → (∃ Q, aux_sym_6279 Q ∧ aux_sym_3866 Q (R a) (-R a)) →
    ∃ g ≤ m, ∃ (U : Fin 2 → Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) (Z : Fin 2 → Set (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)),
      (∀ i, (U i * U i = -1 ∧ aux_sym_6279 (-(J (Fin g) ℝ * U i))) ∧ U i ∈ Submodule.span ℝ ((·.map (Int.cast : ℤ → ℝ)) '' Z i) ∧ ∀ A ∈ Z i,
        -(J (Fin g) ℤ * Aᵀ * J (Fin g) ℤ * A).trace ≤ (X + 2) ^ c ∧ Aᵀ * J (Fin g) ℤ + J (Fin g) ℤ * A = 0 ∧ ∀ A' ∈ Z i, A * A' = A' * A) ∧
      ∀ Q j (e : Fin 2 → Matrix (Fin m) (Fin m) ℚ) (B : ℕ), aux_sym_6279 Q → j * R a = R a * j → aux_sym_3866 (R ψ) j (-j) → (∀ i, AuxNs176 ψ a Q j B (e i)) →
        (e 0).rank = (e 1).rank → (e 0).rank ≤ (e 1 * e 0).rank + aux_sym_92 a →
        ((u 0 = u 1 ∧ ∀ b ∈ Algebra.adjoin ℚ {a}, (R (b * (e 0 - e 1)) * j).trace = 0) ∨ (e 1 * e 0).rank < (e 0).rank ∧
          ∀ i v, R (e i) *ᵥ v = v → R (e (i + 1)) *ᵥ v = 0 → j *ᵥ v = u (i + 1) *ᵥ v) →
        AuxStruct21 ((X + B + 2) ^ c) ψ (e 0) (e 1) (-J (Fin g) ℚ) j (U 0) (U 1) := by
  have s1 : auxDef_5618 d (2 * d + 3) := aux_lem_26986 d
  have s2 : auxDef_5618 m (2 * m + 3) := aux_lem_26986 m
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℕ, t = fun Y => (m.factorial + 4 * m) * (Y * Y) := ⟨_, rfl⟩
  have pt : aux_sym_8100 (m.factorial + 4 * m + (1 + 1)) t := ht ▸ (aux_sym_8100.const _).mul (aux_sym_8100.aux_decl_6.mul aux_sym_8100.aux_decl_6)
  have hk : aux_sym_8100 (aux_sym_2730 m d) _ := (((((((pt.pow d).pow 7).pow (2 * d + 2)).add (.const 2)).pow (2 * d + 3 + 1)).pow (6 * d + 8)).add (pt.pow d)).add
    (((((((pt.pow 2).mul (.const 2)).pow m).add (.const 2)).pow (2 * m + 3 + (d + 2))).pow (6 * d + 8)).add pt)
  replace hk := fun Y h => aux_sym_9828 (hk Y h)
  generalize aux_sym_2730 m d = k, 2 * d + 3 = c₁, 2 * m + 3 = c₂ at *
  rintro c hc ψ a X u rfl hψ u0 aux_sym_6198 ir h_step_36976 h_step_3323 aux_sym_572 ta hu ⟨Q₀, q0, aux_sym_1323⟩
  have d0 : 0 < aux_sym_92 a := ir.natDegree_pos
  have : NeZero (aux_sym_92 a) := ⟨d0.ne'⟩
  have aux_sym_3558 : aux_sym_92 a ≤ m := (natDegree_le_of_dvd (minpoly_dvd_charpoly a) a.charpoly_monic.ne_zero).trans_eq (by simp)
  have aux_sym_1305 := m.factorial_pos
  have tb : ∀ Y, X + 2 ≤ Y → m.factorial + 4 * m ≤ t Y ∧ Y * Y ≤ t Y ∧ m * (1 + X * X) ≤ t Y := fun Y h => ht ▸
    ⟨Nat.le_mul_of_pos_right _ (by nlinarith), Nat.le_mul_of_pos_left _ (by omega), Nat.mul_le_mul (by omega) (by nlinarith)⟩
  have aux_sym_3724 := Nat.factorial_le aux_sym_3558
  obtain ⟨C, aux_sym_9486, aux_sym_5653⟩ := comp ir aux_sym_572
  obtain ⟨Y₀, aux_sym_3129, -⟩ := aux_sym_3240 ir (mul_one 1) (Commute.one_right a) (v := 1) (fun z => one_ne_zero (congrFun z ⟨0, by omega⟩)) (one_mulVec _)
  have aux_sym_6806 : R a * R (matrixDef_186 a 1) = R (matrixDef_186 a 1) * R C := by simpa using congrArg R (aux_sym_5653 1)
  have aux_sym_1371 : aux_sym_1921 (R C) := fun l => by
    have e : ∀ l : Fin (aux_sym_92 a), R (matrixDef_186 a 1) *ᵥ Pi.single l 1 = R a ^ l.1 *ᵥ 1 := fun l => funext fun i => by
      rw [mulVec_single_one, ← aux_lem_26723]; simp [R, matrixDef_186, mulVec, dotProduct]
    rw [← one_mulVec (Pi.single l 1), ← aux_sym_6736 aux_sym_3129, ← mulVec_mulVec, e, ← show _ = (1 : Fin m → ℝ) from (e 0).trans (one_mulVec _),
      mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, show R a ^ l.1 * R (matrixDef_186 a 1) = R (matrixDef_186 a 1) * R C ^ l.1 by
        simpa using aux_sym_1933 aux_sym_6806 (Polynomial.X ^ l.1), ← Matrix.mul_assoc,
      aux_sym_6736 aux_sym_3129, Matrix.one_mul]
  have hG := q0.pull (aux_sym_6736 aux_sym_3129)
  have b := aux_sym_1323.aux_decl_11 aux_sym_6806
  have o : AuxNs231 ((R (matrixDef_186 a 1))ᵀ * Q₀ * R (matrixDef_186 a 1)) (R C) X := fun x => by
    rw [q, q, pull, pull, mulVec_mulVec x, ← aux_sym_6806, ← mulVec_mulVec]
    exact (q0.aux_decl_381 aux_sym_1323).2.mono q0 (by rw [neg_mul, trace_neg, ← aux_lem_500, trace_eq_lem]; exact_mod_cast ta) _
  have aux_sym_6077 : ∀ T, m * (1 + X * X) ≤ T → -(R C * R C).trace ≤ T := fun T l => (neg_le_abs _).trans ((hG.aux_sym_1026 (o.mul o X.cast_nonneg)).trans (by
    rw [Fintype.card_fin]; exact_mod_cast (Nat.mul_le_mul_right _ aux_sym_3558).trans l))
  choose P hP using fun i => (Algebra.adjoin_singleton_eq_range_aeval ℝ (R a)).le (hu i).1
  have aux_sym_5271 : ∀ i, u i * R (matrixDef_186 a 1) = R (matrixDef_186 a 1) * aeval (R C) (P i) := fun i => hP i ▸ aux_sym_1933 aux_sym_6806 _
  have hp : ∀ i, Commute (aeval (R C) (P i)) (R C) ∧ aeval (R C) (P i) * aeval (R C) (P i) = -1 := fun i => ⟨aux_sym_1933 rfl _, aux_decl_336 (aux_sym_6736 aux_sym_3129) (by
    rw [← Matrix.mul_assoc, ← aux_sym_5271, Matrix.mul_assoc, ← aux_sym_5271, ← Matrix.mul_assoc, ← sq, (hu i).2]; simp)⟩
  obtain ⟨g, g2⟩ : Even (aux_sym_92 a) := Nat.not_odd_iff_even.1 fun z => by
    have := congrArg det (hp 0).2
    rw [det_mul, det_neg, Fintype.card_fin, z.neg_one_pow, det_one] at this
    nlinarith [mul_self_nonneg (aeval (R C) (P 0)).det]
  obtain ⟨t1, t2, aux_sym_9222⟩ := tb _ le_rfl
  have aux_sym_5270 := (hk (X + 2) (by omega)).2.2.2
  choose! σ σ' m1 aux_sym_1112 aux_sym_9946 using aux_decl_200 s1 (g2.trans (two_mul g).symm) aux_sym_9486 aux_sym_1371 hG b (aux_sym_6077 _ aux_sym_9222) (by omega) (by omega)
  refine ⟨g, by omega, fun i => R (σ (aeval (R C) (P i))) * aeval (R C) (P i) * R (σ' (aeval (R C) (P i))), 
    fun i => aux_sym_4529 ((X + 2) ^ k) C (σ (aeval (R C) (P i))) (σ' (aeval (R C) (P i))), fun i => ?_,
    fun Q j e B h ja sj x r r' ty => ?_⟩
  · exact (aux_sym_9462 aux_sym_9486 aux_sym_1371 hG b (aux_sym_6077 _ aux_sym_9222) (by omega) (by omega) (by omega) (hk _ (by omega)).2.1 (hp i) ((m1 _ (hp i)).mono (hk _ (by omega)).1) (aux_sym_1112 _ (hp i))
      (aux_sym_9946 _ (hp i))).imp_right (.imp_right fun z A m => (z A m).imp_left (·.trans (by
        exact_mod_cast (pow_mul (X + 2) k 8).ge.trans (Nat.pow_le_pow_right (by omega) (by omega)))))
  obtain ⟨aux_sym_8421, aux_sym_9739, aux_sym_7625⟩ := tb (X + B + 2) (by omega)
  have aux_sym_5336 := (hk (X + B + 2) (by omega)).2.2.2
  have aux_sym_5555 := Nat.pow_le_pow_left (by omega : X + 2 ≤ X + B + 2) k
  have aux_sym_1493 : t (X + B + 2) ≤ (t (X + B + 2) ^ 2 * 2) ^ m := le_trans (by nlinarith) (Nat.le_self_pow (by omega) _)
  have t8 : X ≤ t (X + B + 2) := le_trans (by nlinarith) aux_sym_9739
  obtain ⟨φ, φ', a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ := aux_sym_216 (W := (X + B + 2) ^ k) (T := t (X + B + 2)) aux_sym_1371 hG b hψ u0.isUnit
    ((isUnit_iff_isUnit_det _).1 ((isUnit_iff_isUnit_det _).2 (isUnit_det_J (Fin g) ℚ)).neg) (by omega) (P 0) (P 1) ((m1 _ (hp 0)).mono ((hk _ (by omega)).1.trans aux_sym_5555))
    ((m1 _ (hp 1)).mono ((hk _ (by omega)).1.trans aux_sym_5555)) (by simp; omega) (le_trans (by nlinarith) aux_sym_9739) (by omega) (by omega) (by omega) (by simp; omega) h sj (x 0) (x 1)
    (fun π y p0 p1 => by
      rw [Fintype.card_fin] at y
      obtain ⟨K, Y, s, z, z'⟩ := aux_sym_215 s2 ir aux_sym_572 hψ u0 aux_sym_6198 (g2.trans (two_mul g).symm) aux_sym_5653 aux_sym_1371 (aux_sym_6077 _ (aux_sym_7625.trans aux_sym_1493)) (h_step_36976.mono (t8.trans aux_sym_1493))
        (h_step_3323.mono (t8.trans aux_sym_1493)) (by omega) (by omega) ja h y p0 p1
      exact ⟨K, Y, s, z.mono (hk _ (by omega)).2.2.1, z'⟩) r r' (ty.imp (fun z => ⟨by rw [aux_decl_336 (aux_sym_6736 aux_sym_3129) ((aux_sym_5271 0).symm.trans (z.1 ▸ aux_sym_5271 1))],
        fun l => z.2 _ (pow_mem (Algebra.self_mem_adjoin_singleton ℚ a) l)⟩) fun z => ⟨z.1, fun v a b => (z.2 0 v a b).trans (congrArg (· *ᵥ v) (hP 1).symm),
          fun v a b => (z.2 1 v a b).trans (congrArg (· *ᵥ v) (hP 0).symm)⟩) rfl rfl
  have l : (((X + B + 2) ^ k) ^ 5) ^ 4 ≤ (X + B + 2) ^ c := by rw [← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
  exact ⟨φ, φ', a1.mono l, a2, a3, aux_sym_6438, aux_sym_6135.trans (Nat.cast_le.2 l)⟩

end aux_sym_6671.aux_sym_6529.AuxNs644
namespace aux_sym_4729.PolyMatrixNs29
open aux_sym_6671 aux_sym_6671.aux_sym_6529 aux_sym_6671.aux_sym_6529.AuxNs644 Matrix
theorem aux_lem_15744 (m : ℕ) : aux_sym_2926 (fun h : auxDef_11075 => h m) (aux_sym_2730 m m * 5 * 4) := fun ψ a X u h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256 ⟨Q₀, q0, aux_sym_1323⟩ => by
  have l : aux_sym_92 a ≤ m := (Polynomial.natDegree_le_of_dvd (minpoly_dvd_charpoly a) a.charpoly_monic.ne_zero).trans_eq
    ((charpoly_natDegree_eq_dim a).trans (Fintype.card_fin m))
  obtain ⟨g, aux_sym_7426, U, Z, z, k⟩ := matrix_det_ne_zero_lem_10 m (aux_sym_92 a) (aux_sym_2730 m m * 5 * 4) (by unfold aux_sym_2730; gcongr) ψ a X u rfl h1 h2
    ((eq_neg_of_add_eq_zero_left h3).trans (mul_neg _ _).symm) h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256 ⟨Q₀, aux_iff_lem_898.1 q0, aux_sym_1323.trans (mul_neg _ _).symm⟩
  have : ∀ i, ∃ τ ∈ aux_sym_9078.aux_sym_5808 g, aux_sym_9078.aux_sym_822 τ = U i := fun i => by
    obtain ⟨x, y, a, b, e⟩ := aux_sym_807 (z i).1.1 (z i).1.2
    exact ⟨of fun i j => ⟨x i j, y i j⟩, ⟨Matrix.ext fun i j => Complex.ext (congrFun₂ a i j) (congrFun₂ (aux_iff_lem_898.1 b).1 i j), b⟩, e.symm⟩
  choose τ t1 t2 using this
  refine ⟨g, aux_sym_7426, τ, Z, fun i => ⟨t1 i, (t2 i).symm ▸ (z i).2.1, (z i).2.2⟩, fun Q j e B p1 p2 aux_sym_838 aux_sym_2364 aux_sym_7726 aux_sym_8279 aux_sym_9678 => ?_⟩
  obtain ⟨φ, φ', a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ := k Q j e B (aux_iff_lem_898.1 p1) p2 ((eq_neg_of_add_eq_zero_left aux_sym_838).trans (mul_neg _ _).symm)
    (fun i => have ⟨a, b, c, d, f, g, h⟩ := aux_sym_2364 i; ⟨a, b, c, d, f, g, h⟩) aux_sym_7726 aux_sym_8279 aux_sym_9678
  exact ⟨φ, φ', a1, a2, a3, by rw [t2, t2]; exact aux_sym_6438, by exact_mod_cast aux_sym_6135⟩

section
open AuxNs924
variable {j S a b : ℕ}
def AuxNs34 (j S a : ℕ) : Prop := a ≤ aux_sym_9569^[j] S
theorem AuxNs34.at (h : a ≤ S) : AuxNs34 j S a := h.trans (aux_sym_2349 j S)
theorem AuxNs34.mul (h : AuxNs34 j S a) (k : AuxNs34 j S b) : AuxNs34 (j + 1) S (a * b) := (aux_sym_351 h k).trans_eq (Function.iterate_succ_apply' _ _ _).symm
theorem AuxNs34.add (h : AuxNs34 j S a) (k : AuxNs34 j S b) : AuxNs34 (j + 1) S (a + b) :=
  (le_trans (by unfold AuxNs34 at h k; nlinarith) (AuxNs924.aux_le_lem_4 _)).trans_eq (Function.iterate_succ_apply' _ _ _).symm
theorem AuxNs34.aux_sym_111 (h : a ≤ S) : AuxNs34 (j + 1) S a.factorial := ((aux_lem_14268 a).trans (aux_sym_4375 h)).trans (aux_sym_2349 j _)
theorem aux_le_lem_175 {m : ℕ} (b : aux_sym_6058 S) (l : m ≤ S) : aux_sym_2730 m m * 5 * 4 ≤ A 1 S := by
  refine le_trans (?_ : AuxNs34 30 S _) (aux_le_lem_5047 b)
  unfold aux_sym_2730
  unfold aux_sym_6058 at b
  repeat' first | exact AuxNs34.at (by omega) | exact AuxNs34.aux_sym_111 l | apply AuxNs34.mul | apply AuxNs34.add
theorem aux_sym_8229 (m S : ℕ) (b : aux_sym_6058 S) (l : m ≤ S) : ∃ c ≤ A 1 S, aux_sym_2926 (fun h : auxDef_11075 => h m) c := ⟨_, aux_le_lem_175 b l, aux_lem_15744 m⟩
end
end aux_sym_4729.PolyMatrixNs29
