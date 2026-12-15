module
public import Proofs.WittSubspace.IntegralPrimeNcardAbs

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open Polynomial

variable {F : Type} [Field F]

theorem combinatorics_graph_exists_of_ncard_nat_deg_lem [CharZero F] {a b : F} {P : F[X]} (hP : P ≠ 0) {T : Set (F × F)}
    (hT : ∀ p ∈ T, p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b) (hcard : ((2 * P.natDegree + 20 : ℕ) : ℕ∞) < T.encard) :
    ∃ p ∈ T, P.eval p.1 ≠ 0 ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ 3 * p.1 ^ 2 + a ≠ 0 ∧ p.1 + 1 ≠ 0 ∧ p.2 + 1 ≠ 0 := by
  classical
  set f : F[X] := X ^ 3 + C a * X + C b with hf
  have hfe : ∀ x, f.eval x = x ^ 3 + a * x + b := fun x => by simp [hf]
  set Q : F[X] := P * X * (C 3 * X ^ 2 + C a) * (X + 1) * f * (f - 1) with hQ
  have h1 : (C (3 : F) * X ^ 2 + C a) ≠ 0 := by
    intro h
    have := congrArg (fun q : F[X] => q.coeff 2) h
    simp at this
  have h2 : (X + 1 : F[X]) ≠ 0 := by
    intro h
    have := congrArg (fun q : F[X] => q.coeff 1) h
    simp [coeff_X, coeff_one] at this
  have h3 : f ≠ 0 := by
    intro h
    have := congrArg (fun q : F[X] => q.coeff 3) h
    simp [hf] at this
  have h4 : f - 1 ≠ 0 := by
    intro h
    have := congrArg (fun q : F[X] => q.coeff 3) h
    simp [hf, coeff_one] at this
  have h_ne_zero_hyp_604 : Q ≠ 0 := by
    simp only [hQ, ne_eq, mul_eq_zero, not_or]
    exact ⟨⟨⟨⟨⟨hP, X_ne_zero⟩, h1⟩, h2⟩, h3⟩, h4⟩
  have artin_galois_eq_lem_6832 : f.natDegree ≤ 3 := by rw [hf]; compute_degree
  have h_nat_deg_le_hyp_18 : (f - 1).natDegree ≤ 3 := (natDegree_sub_le _ _).trans (by simp [artin_galois_eq_lem_6832])
  have h_step_hyp_3190 : Q.natDegree ≤ P.natDegree + 10 := by
    have e1 : (C (3 : F) * X ^ 2 + C a).natDegree ≤ 2 := by compute_degree
    have e2 : (X + 1 : F[X]).natDegree ≤ 1 := by compute_degree
    have := natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_mul_le_of_le
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le (le_refl P.natDegree) natDegree_X_le) e1) e2) artin_galois_eq_lem_6832) h_nat_deg_le_hyp_18
    omega
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ p ∈ T, Q.eval p.1 = 0 := by
    intro p hp
    by_contra hq
    simp only [hQ, eval_mul, eval_X, eval_add, eval_pow, eval_C, eval_one, eval_sub,
      mul_eq_zero, not_or] at hq
    obtain ⟨⟨⟨⟨⟨hPx, hx⟩, h_eq_hyp_4680⟩, hx1⟩, hfx⟩, h_step_hyp_58378⟩ := hq
    rw [hfe] at hfx h_step_hyp_58378
    have hy := hT p hp
    have hy0 : p.2 ≠ 0 := by
      rintro h0; apply hfx; rw [← hy, h0]; ring
    have hy1 : p.2 + 1 ≠ 0 := by
      intro h0
      have : p.2 = -1 := by linear_combination h0
      apply h_step_hyp_58378; rw [← hy, this]; ring
    exact hy1 (coeff_ne_zero_of_val_lem p hp hPx hx hy0 h_eq_hyp_4680 hx1)
  set S : Finset (F × F) := Q.roots.toFinset.biUnion
    (fun r => ((X ^ 2 - C (f.eval r)).roots.toFinset).image (Prod.mk r)) with hS
  have hTS : T ⊆ (S : Set (F × F)) := by
    intro p hp
    simp only [hS, Finset.coe_biUnion, Finset.coe_image, Set.mem_iUnion, Set.mem_image,
      Finset.mem_coe, Multiset.mem_toFinset, exists_prop]
    refine ⟨p.1, (mem_roots h_ne_zero_hyp_604).2 (witt_subspace_prop_of_mvpoly_poly_lem_138 p hp), p.2, ?_, rfl⟩
    rw [mem_roots (X_pow_sub_C_ne_zero (by norm_num) _)]
    simp [hfe, hT p hp]
  have h_card_le_hyp_104 : S.card ≤ 2 * P.natDegree + 20 := by
    calc S.card ≤ ∑ r ∈ Q.roots.toFinset,
          (((X ^ 2 - C (f.eval r)).roots.toFinset).image (Prod.mk r)).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ Q.roots.toFinset, 2 := by
          refine Finset.sum_le_sum fun r _ => ?_
          refine Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans ?_)
          exact (card_roots' _).trans natDegree_X_pow_sub_C.le
      _ = Q.roots.toFinset.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Q.natDegree * 2 := by
          gcongr; exact (Multiset.toFinset_card_le _).trans (card_roots' _)
      _ ≤ 2 * P.natDegree + 20 := by omega
  have := (Set.encard_le_encard hTS).trans_lt' hcard
  rw [Set.encard_coe_eq_coe_finsetCard] at this
  exact absurd (Nat.cast_lt.1 this) (not_lt.2 h_card_le_hyp_104)

theorem poly_nat_deg_le_of_diff_norm_lem_2 (H : MvPolynomial Unit F) (hH : H ≠ 0) :
    ∃ P : F[X], P ≠ 0 ∧ P.natDegree ≤ H.totalDegree ∧ ∀ t, P.eval t = MvPolynomial.eval (fun _ => t) H := by
  classical
  refine ⟨MvPolynomial.uniqueAlgEquiv F Unit H, ?_, ?_, fun t => ?_⟩
  · exact (map_ne_zero_iff _ (AlgEquiv.injective _)).2 hH
  · refine natDegree_le_iff_coeff_eq_zero.2 fun n hn => ?_
    rw [MvPolynomial.coeff_uniqueAlgEquiv]
    by_contra h
    have := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 h)
    rw [Finsupp.sum_single_index rfl] at this
    exact absurd hn (not_lt.2 (by exact_mod_cast this))
  · rw [Polynomial.eval, MvPolynomial.eval, MvPolynomial.eval₂_const_uniqueAlgEquiv]
    rfl

end Corollaries.Integral
