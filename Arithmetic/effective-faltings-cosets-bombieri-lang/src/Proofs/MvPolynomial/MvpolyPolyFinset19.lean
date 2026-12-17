module
public import Proofs.NumberField.NumberFieldMvpolyMatrix53
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1607

open MvPolynomial

namespace AuxNs4134

variable {F : Type} [Field F]

def auxDef_11331 (D : MvPolynomial (Fin 2) F) (n i : ℕ) : F :=
  D.coeff (Finsupp.single 0 i + Finsupp.single 1 (n - i))

def aux_sym_8476 (D : MvPolynomial (Fin 2) F) (n m : ℕ) : Polynomial F :=
  ∑ i : Fin m, Polynomial.C (auxDef_11331 D n i) * Polynomial.X ^ (i : ℕ)

theorem finsupp_le_of_mvpoly_lem_2 {D : MvPolynomial (Fin 2) F} {n : ℕ} (hD : D.IsHomogeneous n)
    {d : Fin 2 →₀ ℕ} (hd : d ∈ D.support) :
    d 0 ≤ n ∧ d = Finsupp.single 0 (d 0) + Finsupp.single 1 (n - d 0) := by
  have h := hD (mem_support_iff.mp hd)
  simp [Finsupp.weight_apply, Finsupp.sum_fintype] at h
  refine ⟨by omega, ?_⟩
  ext j
  fin_cases j
  · simp
  · simp; omega

theorem eval_sum_eq_lem {D : MvPolynomial (Fin 2) F} {n : ℕ} (hD : D.IsHomogeneous n) (y : Fin 2 → F) :
    eval y D = ∑ i : Fin (n + 1), auxDef_11331 D n i * (y 0 ^ (i : ℕ) * y 1 ^ (n - i)) := by
  classical
  set g : Fin (n + 1) → Fin 2 →₀ ℕ := fun i => Finsupp.single 0 (i : ℕ) + Finsupp.single 1 (n - i) with hg
  have hinj : Function.Injective g := by
    intro i j hij
    have := congrArg (fun d => d 0) hij
    simpa [g, Fin.val_inj] using this
  have hsub : D.support ⊆ Finset.univ.image g := by
    intro d hd
    obtain ⟨hle, h_step_40259⟩ := finsupp_le_of_mvpoly_lem_2 hD hd
    exact Finset.mem_image.mpr ⟨⟨d 0, by omega⟩, Finset.mem_univ _, h_step_40259.symm⟩
  rw [eval_eq', Finset.sum_subset hsub (fun d _ hd => by rw [notMem_support_iff.mp hd, zero_mul]),
    Finset.sum_image (fun i _ j _ h => hinj h)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [g, auxDef_11331, Fin.prod_univ_two]

theorem eq_zero_of_mvpoly_lem_19 {D : MvPolynomial (Fin 2) F} {n : ℕ} (hD : D.IsHomogeneous n)
    (h : ∀ i : Fin (n + 1), auxDef_11331 D n i = 0) : D = 0 := by
  ext d
  by_contra aux_sym_8036
  obtain ⟨hle, h_step_40259⟩ := finsupp_le_of_mvpoly_lem_2 hD (mem_support_iff.mpr aux_sym_8036)
  exact aux_sym_8036 (by rw [AddMonoidAlgebra.coeff_zero]; rw [h_step_40259]; exact h ⟨d 0, by omega⟩)

theorem coeff_eq_lem_168 (D : MvPolynomial (Fin 2) F) (n m : ℕ) (j : Fin m) :
    (aux_sym_8476 D n m).coeff j = auxDef_11331 D n j := by
  classical
  simp [aux_sym_8476, Polynomial.finsetSum_coeff, Fin.val_inj]

theorem eval_eq_of_mvpoly_lem_44 {D : MvPolynomial (Fin 2) F} {n : ℕ} (hD : D.IsHomogeneous n) (y : Fin 2 → F)
    (hy : y 1 ≠ 0) : eval y D = y 1 ^ n * (aux_sym_8476 D n (n + 1)).eval (y 0 / y 1) := by
  rw [eval_sum_eq_lem hD, aux_sym_8476, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have aux_sym_5406 : y 1 ^ n = y 1 ^ (i : ℕ) * y 1 ^ (n - i) := by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp i.2)]
  rw [aux_sym_5406]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, div_pow]
  field_simp

theorem eq_of_mvpoly_lem_131 {D : MvPolynomial (Fin 2) F} {n : ℕ} (h : auxDef_11331 D n n = 0) :
    aux_sym_8476 D n (n + 1) = aux_sym_8476 D n n := by
  simp [aux_sym_8476, Fin.sum_univ_castSucc, h]

theorem aux_ne_lem_167 {y z : Fin 2 → F} (hy : y 1 ≠ 0) (hz : z 1 ≠ 0)
    (h : aux_decl_39 y z ≠ 0) : y 0 / y 1 ≠ z 0 / z 1 := by
  intro heq
  rw [div_eq_div_iff hy hz] at heq
  exact h (by unfold aux_decl_39; linear_combination heq)

end AuxNs4134

open AuxNs4134 in
theorem aux_lem_27445 : AuxNs4134 := by
  intro F _ n D hD x hx hz
  classical
  refine eq_zero_of_mvpoly_lem_19 hD ?_
  set s : Finset (Fin (n + 1)) := Finset.univ.filter (fun k => x k 1 ≠ 0) with hs
  have hinj : Set.InjOn (fun k => x k 0 / x k 1) s := by
    intro j hj k hk hjk
    by_contra aux_sym_8036
    exact aux_ne_lem_167 (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2 (hx j k aux_sym_8036) hjk
  have heval : ∀ k ∈ s, (aux_sym_8476 D n (n + 1)).eval (x k 0 / x k 1) = 0 := by
    intro k hk
    have aux_sym_6640 := (Finset.mem_filter.mp hk).2
    have := hz k
    rw [eval_eq_of_mvpoly_lem_44 hD _ aux_sym_6640] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ aux_sym_6640)
  by_cases hinf : ∃ k, x k 1 = 0
  · obtain ⟨k₀, hk₀⟩ := hinf
    have h_step_4318 : ∀ j, j ≠ k₀ → x k₀ 0 ≠ 0 ∧ x j 1 ≠ 0 := by
      intro j hj
      have h := hx k₀ j (Ne.symm hj)
      simp only [aux_decl_39, hk₀, zero_mul, sub_zero] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have hlast : auxDef_11331 D n n = 0 := by
      have h := hz k₀
      rw [eval_sum_eq_lem hD, Fin.sum_univ_castSucc] at h
      have h_step_8076 : ∀ i : Fin n, auxDef_11331 D n (Fin.castSucc i) *
          (x k₀ 0 ^ ((Fin.castSucc i : Fin (n + 1)) : ℕ) * x k₀ 1 ^ (n - (Fin.castSucc i : Fin (n + 1)))) = 0 := by
        intro i
        rw [hk₀, zero_pow (by simp; omega), mul_zero, mul_zero]
      rw [Finset.sum_eq_zero (fun i _ => h_step_8076 i), zero_add] at h
      simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_one] at h
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn; simpa using h
      · have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
        obtain ⟨j, hj⟩ := exists_ne k₀
        have : x k₀ 0 ≠ 0 := (h_step_4318 j hj).1
        exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ this)
    have aux_sym_6647 : aux_sym_8476 D n n = 0 := by
      rw [← eq_of_mvpoly_lem_131 hlast]
      refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero s hinj ?_ heval
      rw [eq_of_mvpoly_lem_131 hlast]
      refine (Polynomial.degree_sum_fin_lt _).trans_le ?_
      have hcard : (Finset.univ.erase k₀).card ≤ s.card :=
        Finset.card_le_card fun j hj => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (h_step_4318 j (Finset.ne_of_mem_erase hj)).2⟩
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        Nat.add_sub_cancel] at hcard
      exact_mod_cast hcard
    intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
    · rw [Fin.val_castSucc, ← coeff_eq_lem_168 D n n i', aux_sym_6647, Polynomial.coeff_zero]
    · simpa using hlast
  · push Not at hinf
    have h_step_28622 : s = Finset.univ := Finset.filter_true_of_mem fun k _ => hinf k
    have aux_sym_6647 : aux_sym_8476 D n (n + 1) = 0 := by
      refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero s hinj ?_ heval
      rw [h_step_28622, Finset.card_univ, Fintype.card_fin]
      exact Polynomial.degree_sum_fin_lt _
    intro i
    rw [← coeff_eq_lem_168 D n (n + 1) i, aux_sym_6647, Polynomial.coeff_zero]

end aux_sym_5167.AuxNs1607
