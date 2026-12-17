import Proofs.MvPolynomial.MvpolyPolyIdealLe10
import Proofs.MvPolynomial.MvpolyComplexCard2

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.Z.AuxNs2607
open MvPolynomial aux_sym_4729.K AuxNs924 aux_sym_6671 aux_sym_6671.Z aux_sym_6671.H
open aux_sym_9078.F (aux_sym_4014 mvpolyIdealComplexDef_8)
open scoped Classical

theorem shift {B : Type} [CommRing B] [Nontrivial B] {Q : Polynomial B} (m : Q.Monic) {N : ℕ} (l : Q.natDegree ≤ N) (f : B →+* ℂ) {z : ℂ}
    (h : Q.eval₂ f z = 0) : z ^ N + ∑ i : Fin N, f ((Q * Polynomial.X ^ (N - Q.natDegree)).coeff i) * z ^ i.1 = 0 := by
  have m' := m.mul (Polynomial.monic_X_pow (N - Q.natDegree))
  have d : (Q * Polynomial.X ^ (N - Q.natDegree)).natDegree = N := by
    rw [m.natDegree_mul (Polynomial.monic_X_pow _), Polynomial.natDegree_X_pow, Nat.add_sub_cancel' l]
  have : (Q * Polynomial.X ^ (N - Q.natDegree)).eval₂ f z = 0 := by rw [Polynomial.eval₂_mul, h, zero_mul]
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, m'.coeff_natDegree, d, map_one, one_mul, add_comm, Finset.sum_range] at this
  exact this
attribute [local irreducible] A
theorem aux_sym_5995 (f1 : aux_sym_9078.F.aux_sym_918) (aux_sym_4955 : mvpolyPolyCoeffDef_2) (aux_sym_1820 : idealDef_80) : mvpolyPolyComplexDef_24 := fun s κ _ η I R o n pre τ _ a b g S hτ ha hb ne h => by
  have pr := (f1 κ aux_sym_4014 η).1 (IsAlgClosure.isAlgClosed ℚ (K := algebraicClosure ℚ ℂ))
  have v : aux_sym_7604 (A 12 R) fun y => y ∈ aux_sym_3093 η := aux_lem_16257 (complex_mem_of_mvpoly_ideal_lem (aux_lem_12693 o (aux_le_lem_2368 11 R)) (n.trans (aux_le_lem_2368 11 R)) (aux_sym_1820 s κ η I R o n pre)) (aux_eq_lem_3028 11 R).ge
  have l := aux_le_lem_2368 1 R
  have l' := aux_le_lem_2368 21 R
  choose Q aux_sym_1323 aux_sym_1492 aux_sym_4257 using fun t => (h t).2.elim fun Q => aux_sym_4955 s κ η I (A 1 R) (aux_lem_12693 o l) (n.trans l) (pre.mono l) (a * g t) b (S t) Q
    ((totalDegree_mul _ _).trans ((add_le_add ha (h t).1.1).trans (aux_sym_1134 (by nlinarith [Nat.zero_le (R ^ 2), Nat.zero_le (R ^ 3)])))) (hb.trans l)
  obtain ⟨N, hN⟩ : ∃ N, A 21 R = N := ⟨_, rfl⟩
  have e : A 20 (A 1 R) = N := (aux_eq_lem_9196 20 1 R).trans hN
  have k : A 4 N ≤ A 40 R := by rw [← hN, aux_eq_lem_9196]; exact aux_le_lem_6523 (by omega) R
  replace v := aux_lem_16257 v (aux_le_lem_6523 (show 12 ≤ 21 by omega) R)
  rw [e] at aux_sym_1492 aux_sym_4257
  rw [hN] at l' v
  have h1 : ∀ t (i : Fin N), ((Q t * Polynomial.X ^ (N - (Q t).natDegree)).coeff i).totalDegree ≤ N := fun t i => by
    rw [Polynomial.coeff_mul_X_pow']
    split_ifs
    exacts [aux_sym_4257 t _, totalDegree_zero.trans_le N.zero_le]
  have h2 : ∃ y, y ∈ aux_sym_3093 η ∧ ¬ eval y a * eval y b = 0 := by_contra fun k => ne (by
    rw [← IsPrime.vanishingIdeal_zeroLocus (K := ℂ) (mvpolyIdealComplexDef_8 aux_sym_4014 η), mem_vanishingIdeal_iff]
    intro y m
    rw [aeval_eq_eval, map_mul]
    exact by_contra fun z => k ⟨y, m, z⟩)
  have h3 : ∀ t, mvpolyComplexEvalDef_21 (fun y => y ∈ aux_sym_3093 η) (g t) a b (S t) fun i : Fin N => (Q t * Polynomial.X ^ (N - (Q t).natDegree)).coeff i :=
    fun t y z m u e => by
      have := (aux_sym_1323 t).2 y m u
      rw [map_mul, ← e, mul_div_cancel_right₀ _ u] at this
      exact shift (aux_sym_1323 t).1 (aux_sym_1492 t) (eval fun j : S t => y j) this
  obtain ⟨a', b', p1, p2, ⟨y, aux_sym_2778, y2⟩, H⟩ := aux_sym_216 (aux_lem_12693 o l') (n.trans l') (hτ.trans l') v (fun t => of_mvpoly_lem_194 (h t).1 l') S (ha.trans l')
    (hb.trans l') _ h1 h2 h3
  refine ⟨a', b', of_mvpoly_lem_194 p1 k, of_mvpoly_lem_194 p2 k, fun m => y2 (by have := aux_sym_2778 _ m; rwa [aeval_eq_eval, map_mul] at this), fun t => ?_⟩
  obtain ⟨e, e1, e2⟩ := H t
  have d := Polynomial.degree_sum_fin_lt e
  have w : 1 ≤ A 40 R := (aux_lem_863 (p1.2 0)).trans k
  refine ⟨Polynomial.X ^ N + ∑ i : Fin N, Polynomial.C (e i) * Polynomial.X ^ i.1, ⟨Polynomial.monic_X_pow_add d, fun y m u => ?_⟩,
    (Polynomial.natDegree_add_le_of_degree_le (Polynomial.natDegree_X_pow_le N) (Polynomial.natDegree_le_of_degree_le d.le)).trans
      ((aux_le_lem_2368 4 N).trans k), fun i => ?_⟩
  · have := e2 y _ m u ((div_mul_cancel₀ _ u).trans (map_mul _ _ _))
    rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    exact this
  · rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
    rcases lt_or_ge i N with c | c
    · rw [if_neg c.ne, zero_add, Polynomial.finsetSum_coeff, Finset.sum_eq_single ⟨i, c⟩ (fun j _ x => by
        rw [Polynomial.coeff_C_mul_X_pow, if_neg fun y => x (Fin.ext y.symm)]) (by simp), Polynomial.coeff_C_mul_X_pow, if_pos rfl]
      exact of_mvpoly_lem_194 (e1 _) k
    · rw [Polynomial.coeff_eq_zero_of_degree_lt (d.trans_le (Nat.cast_le.2 c)), add_zero]
      split_ifs
      · exact mvpoly_lem_295 (Int.cast_one (R := ℂ) ▸ aux_lem_17504 (by exact_mod_cast w) w)
      · exact C_0 (σ := S t) (R := ℂ) ▸ mvpoly_lem_295 (aux_sym_738 w)

end aux_sym_4729.Z.AuxNs2607
