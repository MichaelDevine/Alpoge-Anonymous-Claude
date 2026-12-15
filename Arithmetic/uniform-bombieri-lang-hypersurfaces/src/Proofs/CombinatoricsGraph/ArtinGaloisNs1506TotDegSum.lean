module
public import Proofs.ArtinGalois.ArtinGaloisNs1506MvpolyPoly500

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564.ArtinGaloisNs1506

open MvPolynomial

private lemma tot_deg_sum_le_of_mvpoly_poly_lem_16 {ι σ : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (n : ℕ)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ n) : (∑ i ∈ s, f i).totalDegree ≤ n :=
  (totalDegree_finsetSum s f).trans (Finset.sup_le h)

private lemma tot_deg_le_of_mvpoly_poly_lem_364 {p : ℕ} [NeZero p] (Q : ℕ → MvPolynomial (Fin 3) ℤ) {N : ℕ}
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ) (a k : ℕ)
    (hQ : ∀ r, (Q r).totalDegree ≤ r + 1) : (mvpolyPolyMvpolyDef_100 Q S b a k).totalDegree ≤ k + 4 := by
  unfold mvpolyPolyMvpolyDef_100
  refine tot_deg_sum_le_of_mvpoly_poly_lem_16 _ _ _ fun m _ => ?_
  refine (totalDegree_mul _ _).trans ?_
  have hA : (∑ i, C (b i) * ∑ x ∈ S i m,
      (6 * X (some (false, 0, x)) ^ 2 - X none : MvPolynomial (mvpolyPolyDef_500 p) ℤ)).totalDegree ≤ 2 := by
    refine tot_deg_sum_le_of_mvpoly_poly_lem_16 _ _ _ fun i _ => ?_
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine tot_deg_sum_le_of_mvpoly_poly_lem_16 _ _ _ fun x _ => ?_
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      rw [← map_ofNat C 6, totalDegree_C, totalDegree_X_pow]
    · rw [totalDegree_X]
      omega
  have hB : (∑ r ∈ Finset.range (k + 1), C ((k.choose r * a ^ (k - r) : ℕ) : ℤ) *
      rename (mvpolyPolyMatrixDef_82 ![1, 0] (m 0)) (Q r) *
        rename (mvpolyPolyMatrixDef_82 ![0, 1] (m 1)) (Q (k - r))).totalDegree ≤ k + 2 := by
    refine tot_deg_sum_le_of_mvpoly_poly_lem_16 _ _ _ fun r hr => ?_
    have hr' : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have h1 := totalDegree_mul
      (C ((k.choose r * a ^ (k - r) : ℕ) : ℤ) * rename (mvpolyPolyMatrixDef_82 ![1, 0] (m 0)) (Q r))
      (rename (mvpolyPolyMatrixDef_82 ![0, 1] (m 1)) (Q (k - r)))
    have h2 := totalDegree_mul (C ((k.choose r * a ^ (k - r) : ℕ) : ℤ) : MvPolynomial (mvpolyPolyDef_500 p) ℤ)
      (rename (mvpolyPolyMatrixDef_82 ![1, 0] (m 0)) (Q r))
    have h3 := totalDegree_rename_le (mvpolyPolyMatrixDef_82 ![1, 0] (m 0)) (Q r)
    have h4 := totalDegree_rename_le (mvpolyPolyMatrixDef_82 ![0, 1] (m 1)) (Q (k - r))
    have h5 := hQ r
    have core_arithmetic_eq_lem_23628 := hQ (k - r)
    rw [totalDegree_C] at h2
    omega
  omega

private lemma exp_le_lem_332 (k T : ℕ) (hk : k < T) :
    (k + 1).factorial * 7 ^ k * T ^ k ≤ 7 ^ T * (T ^ T * T ^ T) := by
  have hT : 0 < T := by omega
  have h1 : (k + 1).factorial ≤ T ^ T :=
    (Nat.factorial_le_pow (k + 1)).trans
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right hT (by omega)))
  have h2 : 7 ^ k ≤ 7 ^ T := Nat.pow_le_pow_right (by norm_num) hk.le
  have h3 : T ^ k ≤ T ^ T := Nat.pow_le_pow_right hT hk.le
  calc (k + 1).factorial * 7 ^ k * T ^ k ≤ T ^ T * 7 ^ T * T ^ T :=
        Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    _ = 7 ^ T * (T ^ T * T ^ T) := by ring

theorem combinatorics_graph_eq_lem_5306 : IsArtinGaloisEqPred346 := by
  intro hL p _ Q N T S b a k hQ hN hb ha hk
  refine ⟨(tot_deg_le_of_mvpoly_poly_lem_364 Q S b a k fun r => (hQ r).1).trans (by omega), ?_⟩
  obtain ⟨hsum, hmul, -, hC, hX⟩ := hL (mvpolyPolyDef_500 p) (mvpolyPolyDef_500 p) id
  have h_eq_hyp_9790 : ∀ (f : Fin 3 → mvpolyPolyDef_500 p) (P : MvPolynomial (Fin 3) ℤ), computable_eq_lem_26 (rename f P) ≤ computable_eq_lem_26 P :=
    fun f P => (hL (Fin 3) (mvpolyPolyDef_500 p) f).2.2.1 P
  have matrix_linear_le_lem_250 : ∀ P R : MvPolynomial (mvpolyPolyDef_500 p) ℤ, computable_eq_lem_26 (P + R) ≤ computable_eq_lem_26 P + computable_eq_lem_26 R := by
    intro P R
    simpa [Fin.sum_univ_two] using hsum (Fin 2) Finset.univ ![P, R]
  have hneg : ∀ P : MvPolynomial (mvpolyPolyDef_500 p) ℤ, computable_eq_lem_26 (-P) ≤ computable_eq_lem_26 P := by
    intro P
    have h := hmul (C (-1)) P
    rw [hC] at h
    simpa [neg_one_mul] using h
  have h_step_hyp_34564 : ∀ x : Fin 2 → ZMod p,
      computable_eq_lem_26 (6 * X (some (false, 0, x)) ^ 2 - X none : MvPolynomial (mvpolyPolyDef_500 p) ℤ) ≤ 7 := by
    intro x
    rw [sub_eq_add_neg]
    refine (matrix_linear_le_lem_250 _ _).trans ?_
    have core_arithmetic_eq_lem_23628 : computable_eq_lem_26 (6 * X (some (false, 0, x)) ^ 2 : MvPolynomial (mvpolyPolyDef_500 p) ℤ) ≤ 6 := by
      refine (hmul _ _).trans ?_
      rw [← map_ofNat C 6, hC, sq]
      have h1 : computable_eq_lem_26 (X (some (false, 0, x)) * X (some (false, 0, x)) :
          MvPolynomial (mvpolyPolyDef_500 p) ℤ) ≤ 1 := by
        simpa [hX] using hmul (X (some (false, 0, x))) (X (some (false, 0, x)))
      exact (Nat.mul_le_mul le_rfl h1).trans_eq (by rfl)
    have h1 := hneg (X none : MvPolynomial (mvpolyPolyDef_500 p) ℤ)
    rw [hX] at h1
    omega
  have h_step_hyp_35856 : ∀ i m, (S i m).card ≤ p ^ 2 := by
    intro i m
    refine (Finset.card_le_univ _).trans ?_
    simp [ZMod.card]
  have h_step_hyp_31696 : ∀ i, (b i).natAbs ≤ 2 ^ T := by
    intro i
    have h : ((b i).natAbs : ℤ) ≤ 2 ^ T := by
      rw [Int.natCast_natAbs]
      exact hb i
    exact_mod_cast h
  have hA : ∀ m : Matrix (Fin 2) (Fin 2) (ZMod p), computable_eq_lem_26 (∑ i, C (b i) * ∑ x ∈ S i m,
      (6 * X (some (false, 0, x)) ^ 2 - X none : MvPolynomial (mvpolyPolyDef_500 p) ℤ)) ≤
        p ^ 4 * 2 ^ T * (7 * p ^ 2) := by
    intro m
    refine (hsum _ _ _).trans ?_
    calc ∑ i, computable_eq_lem_26 (C (b i) * ∑ x ∈ S i m,
          (6 * X (some (false, 0, x)) ^ 2 - X none : MvPolynomial (mvpolyPolyDef_500 p) ℤ))
        ≤ ∑ _i : Fin N, 2 ^ T * (7 * p ^ 2) := by
          refine Finset.sum_le_sum fun i _ => (hmul _ _).trans ?_
          rw [hC]
          refine Nat.mul_le_mul (h_step_hyp_31696 i) ((hsum _ _ _).trans ?_)
          calc ∑ x ∈ S i m, computable_eq_lem_26 (6 * X (some (false, 0, x)) ^ 2 - X none : MvPolynomial (mvpolyPolyDef_500 p) ℤ)
              ≤ ∑ _x ∈ S i m, 7 := Finset.sum_le_sum fun x _ => h_step_hyp_34564 x
            _ = 7 * (S i m).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ 7 * p ^ 2 := Nat.mul_le_mul_left _ (h_step_hyp_35856 i m)
      _ = N * (2 ^ T * (7 * p ^ 2)) := by simp
      _ ≤ p ^ 4 * 2 ^ T * (7 * p ^ 2) := by
          rw [mul_assoc]
          exact Nat.mul_le_mul_right _ hN
  have hB : ∀ m : Matrix (Fin 2) (Fin 2) (ZMod p), computable_eq_lem_26 (∑ r ∈ Finset.range (k + 1),
      C ((k.choose r * a ^ (k - r) : ℕ) : ℤ) * rename (mvpolyPolyMatrixDef_82 ![1, 0] (m 0)) (Q r) *
        rename (mvpolyPolyMatrixDef_82 ![0, 1] (m 1)) (Q (k - r))) ≤ (k + 1).factorial * 7 ^ k * T ^ k := by
    intro m
    refine (hsum _ _ _).trans ?_
    calc _ ≤ ∑ _r ∈ Finset.range (k + 1), k.factorial * 7 ^ k * T ^ k := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr' : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          refine (hmul _ _).trans ((Nat.mul_le_mul (hmul _ _) le_rfl).trans ?_)
          rw [hC, Int.natAbs_natCast]
          refine (Nat.mul_le_mul (Nat.mul_le_mul le_rfl ((h_eq_hyp_9790 _ _).trans (hQ r).2))
            ((h_eq_hyp_9790 _ _).trans (hQ (k - r)).2)).trans ?_
          have heq : k.choose r * a ^ (k - r) * (7 ^ r * r.factorial) * (7 ^ (k - r) * (k - r).factorial)
              = (k.choose r * r.factorial * (k - r).factorial) * 7 ^ (r + (k - r)) * a ^ (k - r) := by
            rw [pow_add]; ring
          rw [heq, Nat.choose_mul_factorial_mul_factorial hr', Nat.add_sub_cancel' hr']
          refine Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left ha _).trans
            (Nat.pow_le_pow_right (by omega) (Nat.sub_le k r)))
      _ = (k + 1).factorial * 7 ^ k * T ^ k := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.factorial_succ]; ring
  have h_step_hyp_41814 : Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod p)) = p ^ 4 := by
    rw [← Fintype.card_congr (Matrix.of : (Fin 2 → Fin 2 → ZMod p) ≃ Matrix (Fin 2) (Fin 2) (ZMod p)),
      Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    ring
  unfold mvpolyPolyMvpolyDef_100
  refine (hsum _ _ _).trans ?_
  calc _ ≤ ∑ _m : Matrix (Fin 2) (Fin 2) (ZMod p),
        p ^ 4 * 2 ^ T * (7 * p ^ 2) * ((k + 1).factorial * 7 ^ k * T ^ k) :=
        Finset.sum_le_sum fun m _ => (hmul _ _).trans (Nat.mul_le_mul (hA m) (hB m))
    _ = 7 * p ^ 10 * 2 ^ T * ((k + 1).factorial * 7 ^ k * T ^ k) := by
        rw [Finset.sum_const, Finset.card_univ, h_step_hyp_41814, smul_eq_mul]; ring
    _ ≤ 7 * p ^ 10 * 2 ^ T * (7 ^ T * (T ^ T * T ^ T)) :=
        Nat.mul_le_mul_left _ (exp_le_lem_332 k T hk)
    _ = 7 * p ^ 10 * (14 * T ^ 2) ^ T := by
        rw [show (14 : ℕ) * T ^ 2 = 2 * 7 * (T * T) by ring, mul_pow, mul_pow, mul_pow]; ring

end Corollaries.CoreArithmeticNs3564.ArtinGaloisNs1506
