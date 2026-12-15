module
public import Proofs.PolynomialRings.PolynomialRingsNs518PolynomialRingsNs1416
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs518

open MvPolynomial

namespace PolynomialRingsNs1416

variable {F : Type} [Field F]

def matrixLinearDef_1300 (D : MvPolynomial (Fin 2) F) (n i : ℕ) : F :=
  D.coeff (Finsupp.single 0 i + Finsupp.single 1 (n - i))

def polynomial_rings_eq_of_mvpoly_poly_lem_1040 (D : MvPolynomial (Fin 2) F) (n m : ℕ) : Polynomial F :=
  ∑ i : Fin m, Polynomial.C (matrixLinearDef_1300 D n i) * Polynomial.X ^ (i : ℕ)

theorem polynomial_rings_le_of_mvpoly_poly_lem_24 {D : MvPolynomial (Fin 2) F} {n : ℕ} (hD : D.IsHomogeneous n)
    {d : Fin 2 →₀ ℕ} (hd : d ∈ D.support) :
    d 0 ≤ n ∧ d = Finsupp.single 0 (d 0) + Finsupp.single 1 (n - d 0) := by
  have h := hD (mem_support_iff.mp hd)
  simp [Finsupp.weight_apply, Finsupp.sum_fintype] at h
  refine ⟨by omega, ?_⟩
  ext j
  fin_cases j
  · simp
  · simp; omega

theorem polynomial_rings_prop_of_mvpoly_poly_lem_8 {D : MvPolynomial (Fin 2) F} {n : ℕ} (hD : D.IsHomogeneous n) (y : Fin 2 → F) :
    eval y D = ∑ i : Fin (n + 1), matrixLinearDef_1300 D n i * (y 0 ^ (i : ℕ) * y 1 ^ (n - i)) := by
  classical
  set g : Fin (n + 1) → Fin 2 →₀ ℕ := fun i => Finsupp.single 0 (i : ℕ) + Finsupp.single 1 (n - i) with hg
  have hinj : Function.Injective g := by
    intro i j hij
    have := congrArg (fun d => d 0) hij
    simpa [g, Fin.val_inj] using this
  have hsub : D.support ⊆ Finset.univ.image g := by
    intro d hd
    obtain ⟨hle, h_step_hyp_45606⟩ := polynomial_rings_le_of_mvpoly_poly_lem_24 hD hd
    exact Finset.mem_image.mpr ⟨⟨d 0, by omega⟩, Finset.mem_univ _, h_step_hyp_45606.symm⟩
  rw [eval_eq', Finset.sum_subset hsub (fun d _ hd => by rw [notMem_support_iff.mp hd, zero_mul]),
    Finset.sum_image (fun i _ j _ h => hinj h)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [g, matrixLinearDef_1300, Fin.prod_univ_two]

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_84 {D : MvPolynomial (Fin 2) F} {n : ℕ} (hD : D.IsHomogeneous n)
    (h : ∀ i : Fin (n + 1), matrixLinearDef_1300 D n i = 0) : D = 0 := by
  ext d
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨hle, h_step_hyp_45606⟩ := polynomial_rings_le_of_mvpoly_poly_lem_24 hD (mem_support_iff.mpr coeff_ne_zero_of_val_lem)
  exact coeff_ne_zero_of_val_lem (by rw [AddMonoidAlgebra.coeff_zero]; rw [h_step_hyp_45606]; exact h ⟨d 0, by omega⟩)

theorem supp_coeff_mem_of_mvpoly_poly_lem_144 (D : MvPolynomial (Fin 2) F) (n m : ℕ) (j : Fin m) :
    (polynomial_rings_eq_of_mvpoly_poly_lem_1040 D n m).coeff j = matrixLinearDef_1300 D n j := by
  classical
  simp [polynomial_rings_eq_of_mvpoly_poly_lem_1040, Polynomial.finsetSum_coeff, Fin.val_inj]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1002 {D : MvPolynomial (Fin 2) F} {n : ℕ} (hD : D.IsHomogeneous n) (y : Fin 2 → F)
    (hy : y 1 ≠ 0) : eval y D = y 1 ^ n * (polynomial_rings_eq_of_mvpoly_poly_lem_1040 D n (n + 1)).eval (y 0 / y 1) := by
  rw [polynomial_rings_prop_of_mvpoly_poly_lem_8 hD, polynomial_rings_eq_of_mvpoly_poly_lem_1040, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have deriv_coeff_nat_deg_le_lem_6 : y 1 ^ n = y 1 ^ (i : ℕ) * y 1 ^ (n - i) := by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp i.2)]
  rw [deriv_coeff_nat_deg_le_lem_6]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, div_pow]
  field_simp

theorem polynomial_rings_eq_of_mvpoly_poly_lem_584 {D : MvPolynomial (Fin 2) F} {n : ℕ} (h : matrixLinearDef_1300 D n n = 0) :
    polynomial_rings_eq_of_mvpoly_poly_lem_1040 D n (n + 1) = polynomial_rings_eq_of_mvpoly_poly_lem_1040 D n n := by
  simp [polynomial_rings_eq_of_mvpoly_poly_lem_1040, Fin.sum_univ_castSucc, h]

theorem polynomial_rings_ne_lem_32 {y z : Fin 2 → F} (hy : y 1 ≠ 0) (hz : z 1 ≠ 0)
    (h : abelianHeightsDef_2 y z ≠ 0) : y 0 / y 1 ≠ z 0 / z 1 := by
  intro heq
  rw [div_eq_div_iff hy hz] at heq
  exact h (by unfold abelianHeightsDef_2; linear_combination heq)

end PolynomialRingsNs1416

open PolynomialRingsNs1416 in
theorem polynomial_rings_eq_lem_6142 : PolynomialRingsNs1416 := by
  intro F _ n D hD x hx hz
  classical
  refine polynomial_rings_eq_zero_of_mvpoly_poly_lem_84 hD ?_
  set s : Finset (Fin (n + 1)) := Finset.univ.filter (fun k => x k 1 ≠ 0) with hs
  have hinj : Set.InjOn (fun k => x k 0 / x k 1) s := by
    intro j hj k hk hjk
    by_contra coeff_ne_zero_of_val_lem
    exact polynomial_rings_ne_lem_32 (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2 (hx j k coeff_ne_zero_of_val_lem) hjk
  have heval : ∀ k ∈ s, (polynomial_rings_eq_of_mvpoly_poly_lem_1040 D n (n + 1)).eval (x k 0 / x k 1) = 0 := by
    intro k hk
    have schemes_curves_mem_lem_272 := (Finset.mem_filter.mp hk).2
    have := hz k
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1002 hD _ schemes_curves_mem_lem_272] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ schemes_curves_mem_lem_272)
  by_cases hinf : ∃ k, x k 1 = 0
  · obtain ⟨k₀, hk₀⟩ := hinf
    have h_step_hyp_4914 : ∀ j, j ≠ k₀ → x k₀ 0 ≠ 0 ∧ x j 1 ≠ 0 := by
      intro j hj
      have h := hx k₀ j (Ne.symm hj)
      simp only [abelianHeightsDef_2, hk₀, zero_mul, sub_zero] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have hlast : matrixLinearDef_1300 D n n = 0 := by
      have h := hz k₀
      rw [polynomial_rings_prop_of_mvpoly_poly_lem_8 hD, Fin.sum_univ_castSucc] at h
      have h_le_hyp_2206 : ∀ i : Fin n, matrixLinearDef_1300 D n (Fin.castSucc i) *
          (x k₀ 0 ^ ((Fin.castSucc i : Fin (n + 1)) : ℕ) * x k₀ 1 ^ (n - (Fin.castSucc i : Fin (n + 1)))) = 0 := by
        intro i
        rw [hk₀, zero_pow (by simp; omega), mul_zero, mul_zero]
      rw [Finset.sum_eq_zero (fun i _ => h_le_hyp_2206 i), zero_add] at h
      simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_one] at h
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn; simpa using h
      · have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
        obtain ⟨j, hj⟩ := exists_ne k₀
        have : x k₀ 0 ≠ 0 := (h_step_hyp_4914 j hj).1
        exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ this)
    have witt_subspace_eq_zero_lem_174 : polynomial_rings_eq_of_mvpoly_poly_lem_1040 D n n = 0 := by
      rw [← polynomial_rings_eq_of_mvpoly_poly_lem_584 hlast]
      refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero s hinj ?_ heval
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_584 hlast]
      refine (Polynomial.degree_sum_fin_lt _).trans_le ?_
      have hcard : (Finset.univ.erase k₀).card ≤ s.card :=
        Finset.card_le_card fun j hj => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (h_step_hyp_4914 j (Finset.ne_of_mem_erase hj)).2⟩
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        Nat.add_sub_cancel] at hcard
      exact_mod_cast hcard
    intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
    · rw [Fin.val_castSucc, ← supp_coeff_mem_of_mvpoly_poly_lem_144 D n n i', witt_subspace_eq_zero_lem_174, Polynomial.coeff_zero]
    · simpa using hlast
  · push Not at hinf
    have h_step_hyp_32470 : s = Finset.univ := Finset.filter_true_of_mem fun k _ => hinf k
    have witt_subspace_eq_zero_lem_174 : polynomial_rings_eq_of_mvpoly_poly_lem_1040 D n (n + 1) = 0 := by
      refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero s hinj ?_ heval
      rw [h_step_hyp_32470, Finset.card_univ, Fintype.card_fin]
      exact Polynomial.degree_sum_fin_lt _
    intro i
    rw [← supp_coeff_mem_of_mvpoly_poly_lem_144 D n (n + 1) i, witt_subspace_eq_zero_lem_174, Polynomial.coeff_zero]

end Arithmetic2.PolynomialRingsNs518
