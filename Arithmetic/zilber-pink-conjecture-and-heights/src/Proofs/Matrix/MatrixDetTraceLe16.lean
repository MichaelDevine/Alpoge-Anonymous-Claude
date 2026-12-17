import Proofs.MvPolynomial.MvpolyMatrixDet245
import Proofs.Finset.ExpLogFinset14
import Proofs.MvPolynomial.MvpolyMatrixComplex62

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs475.aux_sym_9386
open aux_sym_6671 aux_sym_6671.aux_sym_4730.aux_sym_5800 Matrix Metric
variable {D : AuxStruct54} {x y : aux_sym_3583 D.n ℝ} {R : ℕ}

theorem aux_sym_2804 (s : aux_sym_270 D.L R) (r : 3 ≤ R) (hy : y ∈ D.X) (hx : x ∈ D.X) (b : ‖y‖ ≤ R) {κ : ℝ} (aux_sym_5336 : 1 ≤ κ) (e : H.Eqv D κ y x) :
    ‖x‖ ≤ κ * R ^ (10 * R + 15) := by
  have aux_sym_1252 : (3 : ℝ) ≤ R := by exact_mod_cast r
  have r1 : (1 : ℝ) ≤ R := by linarith
  have dl : ∀ {u v : aux_sym_3583 D.n ℝ} {a b : ℕ}, (∀ i, |u i| ≤ R ^ a) → (∀ i, |v i| ≤ R ^ b) → |u ⬝ᵥ v| ≤ R ^ (a + b + 1) := fun h h' =>
    (aux_le_lem_5930 h h').trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 s.1) (by positivity)).trans_eq (by ring))
  have c : ∀ i j k, |(D.L.c i j k : ℝ)| ≤ R ^ 1 := fun i j k => by rw [pow_one]; exact_mod_cast s.2 i j k
  have aux_sym_2778 : ∀ i, |y i| ≤ R ^ 1 := fun i => (norm_le_pi_norm y i).trans (b.trans_eq (pow_one _).symm)
  have a1 : ∀ i j, |ad D.L ℝ y i j| ≤ R ^ 3 := fun i j => by
    simpa [ad, Matrix.sum_apply, dotProduct] using dl aux_sym_2778 fun l => c l i j
  have a2 : ∀ i j, |aux_sym_9261 D.L ℝ i j| ≤ R ^ 4 := fun i j => by
    simpa [aux_sym_9261, trace, Matrix.mul_apply, dotProduct] using dl (u := 1) (a := 0) (fun _ => by simp) fun p => dl (c i p) fun l => c j l p
  have a3 : ∀ i j, |L.aux_sym_2332 D.L y i j| ≤ R ^ 8 := fun i j => by
    have h1 : |(ad D.L ℝ y ^ 2) i j| ≤ R ^ 7 := sq (ad D.L ℝ y) ▸ dl (a1 i) fun l => a1 l j
    have h2 : |(1 : aux_sym_5046 D.n ℝ) i j| ≤ R ^ 7 := le_trans (by rw [one_apply]; split_ifs <;> simp) (one_le_pow₀ r1)
    refine (abs_add_le ((1 : aux_sym_5046 D.n ℝ) i j) (2 * (ad D.L ℝ y ^ 2) i j)).trans ?_
    rw [abs_mul, abs_two, pow_succ (R : ℝ) 7]
    nlinarith [(abs_nonneg _).trans h1]
  have q : ∀ {u : aux_sym_3583 D.n ℝ} {a : ℕ}, a ≤ 5 * R → (∀ i, |u i| ≤ R ^ a) → u ⬝ᵥ D.aux_sym_6532 y *ᵥ u ≤ R ^ (10 * R + 15) := fun l h =>
    (le_abs_self _).trans ((dl h fun i => dl (fun j => (abs_neg _).trans_le (dl (a2 i) fun l => a3 l j)) h).trans
      (pow_le_pow_right₀ r1 (by omega)))
  have aux_sym_6438 : ∀ i j, |(aux_sym_9261 D.L ℝ).adjugate i j| ≤ R ^ (5 * R) := fun i j => by
    rw [adjugate_apply]
    refine (det_le (abv := AbsoluteValue.abs) (x := (R : ℝ) ^ 4) fun k l => ?_).trans ?_
    · rw [updateRow_apply, Pi.single_apply]
      split_ifs
      exacts [abs_one.trans_le (one_le_pow₀ r1), abs_zero.trans_le (by positivity), a2 k l]
    · rw [Fintype.card_fin, nsmul_eq_mul, ← pow_mul]
      exact (mul_le_mul ((Nat.cast_le.2 ((Nat.factorial_le s.1).trans R.factorial_le_pow)).trans_eq (Nat.cast_pow _ _))
        (pow_le_pow_right₀ r1 (Nat.mul_le_mul_left 4 s.1)) (by positivity) (by positivity)).trans_eq (by ring)
  have aux_sym_6135 : 1 ≤ |(aux_sym_9261 D.L ℝ).det| := by
    have n := L.det_ne_zero_lem_7 (R := ℝ) D.mem
    rw [show (aux_sym_9261 D.L ℝ).det = ((aux_sym_9261 D.L ℤ).det : ℤ) from ((Int.castRingHom ℝ).map_det _).symm] at n ⊢
    exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.1 n)
  have q0 : ∀ z ∈ D.X, z ⬝ᵥ D.aux_sym_6532 z *ᵥ z = D.y₀ ⬝ᵥ D.aux_sym_6532 D.y₀ *ᵥ D.y₀ := fun z u => by
    obtain ⟨a, h, rfl⟩ := aux_sym_79 u
    rw [aux_eq_lem_6306 h.1, (aux_eq_lem_111 h.1 _).1]
  have aux_sym_1323 := (e x).2.trans (mul_le_mul_of_nonneg_left (((q0 x hx).trans (q0 y hy).symm).trans_le (q (by omega) aux_sym_2778)) (by linarith))
  have e1 : D.aux_sym_6532 y *ᵥ L.aux_sym_2332 D.L y *ᵥ x = -(aux_sym_9261 D.L ℝ *ᵥ x) := by
    rw [mulVec_mulVec, show D.aux_sym_6532 y = -(_ * L.aux_sym_2332 D.L y) from rfl, neg_mul, mul_assoc, L.aux_eq_lem_5418 (L.aux_sym_10142 hy).1, mul_one, neg_mulVec]
  have e2 : x ⬝ᵥ D.aux_sym_6532 y *ᵥ x = -((L.aux_sym_2332 D.L y *ᵥ x) ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ x) := by
    rw [L.aux_eq_lem_3627, mulVec_mulVec, ← dotProduct_neg, ← neg_mulVec]; rfl
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (le_mul_of_one_le_left (abs_nonneg _) aux_sym_6135).trans ?_
  have aux_sym_7858 : (aux_sym_9261 D.L ℝ).det * x i = (aux_sym_9261 D.L ℝ).adjugate i ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ x :=
    congrFun (show (aux_sym_9261 D.L ℝ).det • x = (aux_sym_9261 D.L ℝ).adjugate *ᵥ aux_sym_9261 D.L ℝ *ᵥ x by
      rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]) i
  have aux_sym_1492 := q le_rfl (aux_sym_6438 i)
  rw [← abs_mul, aux_sym_7858]
  generalize (aux_sym_9261 D.L ℝ).adjugate i = u at aux_sym_1492
  generalize L.aux_sym_2332 D.L y *ᵥ x = w at e1 e2
  have aux_sym_755 : w ⬝ᵥ D.aux_sym_6532 y *ᵥ u = u ⬝ᵥ D.aux_sym_6532 y *ᵥ w := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show (D.aux_sym_6532 y)ᵀ = D.aux_sym_6532 y from (aux_decl_266 hy).1, dotProduct_comm]
  have p1 := aux_sym_4426 hy (u + w)
  have p2 := aux_sym_4426 hy (u - w)
  simp only [mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, aux_sym_755, e1, dotProduct_neg] at p1 p2
  have := le_mul_of_one_le_left (show (0 : ℝ) ≤ R ^ (10 * R + 15) by positivity) aux_sym_5336
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem aux_sym_373 (r : 4 ≤ R) : (2 ^ R * 2 ^ R) ^ (R + 1) * R ^ (10 * R + 15) ≤ A 1 R := by
  have h : R ^ 2 ≤ 2 ^ R := Nat.le_induction le_rfl (fun n l h => by rw [pow_succ 2]; nlinarith) R r
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)).trans (le_trans ?_ (N.aux_sym_7269 R))
  rw [← pow_add, ← pow_mul, ← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right two_pos (by rw [pow_add]; nlinarith)
theorem aux_sym_105 (G : AuxStruct92 D R) {β : ℂ → aux_sym_3583 D.n ℝ} {z t t' : ℂ} {ρ : ℝ} (p : 0 < ρ) (m : Set.MapsTo β (ball z ρ) D.X)
    (a : AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (ball z ρ)) (h : ‖t - z‖ ≤ ρ / 2) (h' : ‖t' - z‖ ≤ ρ / 2) :
    H.Eqv D (2 ^ R * 2 ^ R) (β t) (β t') :=
  have k : ∀ t, ‖t - z‖ ≤ ρ / 2 → H.Eqv D (2 ^ R) (β z) (β t) := fun t h =>
    have u := mem_ball_iff_norm.2 (h.trans_lt (half_lt_self p))
    aux_sym_3812 (m (mem_ball_self p)) (m u) (pow_le_pow_left₀ (div_nonneg p.le (by linarith)) ((div_le_iff₀ (by linarith)).2 (by linarith)) R)
      (G.aux_sym_5608 β z ρ m a t u)
  aux_lem_5444 (by positivity) (by positivity) (aux_lem_7241 (k t h)) (k t' h')
end aux_sym_4729.AuxNs475.aux_sym_9386
