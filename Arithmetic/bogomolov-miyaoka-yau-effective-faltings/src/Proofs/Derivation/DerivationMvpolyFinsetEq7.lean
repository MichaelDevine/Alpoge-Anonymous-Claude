import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace56

noncomputable section

namespace aux_sym_5167.AuxNs436.AuxNs2523

open MvPolynomial

variable {σ τ F : Type} [Field F]

section Dir

variable [Fintype σ]

theorem aux_eq_lem_15615 (x u : σ → F) (p q : MvPolynomial σ ℤ) : aux_decl_308 x u (p + q) = aux_decl_308 x u p + aux_decl_308 x u q := by
  simp only [aux_decl_308, map_add, mul_add, Finset.sum_add_distrib]

theorem eq_of_mvpoly_lem_293 (x u : σ → F) (p q : MvPolynomial σ ℤ) : aux_decl_308 x u (p - q) = aux_decl_308 x u p - aux_decl_308 x u q := by
  simp only [aux_decl_308, map_sub, mul_sub, Finset.sum_sub_distrib]

theorem aeval_eq_of_mvpoly_lem_63 (x u : σ → F) (p q : MvPolynomial σ ℤ) :
    aux_decl_308 x u (p * q) = aux_decl_308 x u p * aeval x q + aeval x p * aux_decl_308 x u q := by
  unfold aux_decl_308
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
  ring

theorem aux_eq_zero_lem_226 (x u : σ → F) (c : ℤ) : aux_decl_308 x u (C c) = 0 := by
  simp only [aux_decl_308, pderiv_C, map_zero, mul_zero, Finset.sum_const_zero]

theorem aux_eq_lem_12785 (x u : σ → F) (l : σ) : aux_decl_308 x u (X l) = u l := by
  unfold aux_decl_308
  rw [Finset.sum_eq_single l (fun b _ hb => by rw [pderiv_X_of_ne (Ne.symm hb), map_zero, mul_zero])
    (fun h => absurd (Finset.mem_univ l) h), pderiv_X_self, map_one, mul_one]

theorem aux_eq_lem_12702 (x u : σ → F) (b : σ) (e : ℕ) : aux_decl_308 x u (X b ^ e) * x b = e * u b * x b ^ e := by
  induction e with
  | zero => rw [pow_zero, ← C_1, aux_eq_zero_lem_226]; simp
  | succ e ih =>
    rw [pow_succ, aeval_eq_of_mvpoly_lem_63, map_pow, aeval_X, aux_eq_lem_12785]
    push_cast
    linear_combination x b * ih

theorem aeval_eq_of_mvpoly_lem_246 [Fintype τ] (φ : σ → MvPolynomial τ ℤ) (x u : τ → F) (P : MvPolynomial σ ℤ) :
    aux_decl_308 x u (bind₁ φ P) = aux_decl_308 (fun a => aeval x (φ a)) (fun a => aux_decl_308 x u (φ a)) P := by
  induction P using MvPolynomial.induction_on
  next c => rw [bind₁_C_right, aux_eq_zero_lem_226, aux_eq_zero_lem_226]
  next p q hp hq => rw [map_add, aux_eq_lem_15615, aux_eq_lem_15615, hp, hq]
  next p n hp => rw [map_mul, aeval_eq_of_mvpoly_lem_63, aeval_eq_of_mvpoly_lem_63, hp, bind₁_X_right, aux_eq_lem_12785, aeval_bind₁, aeval_X]

theorem aeval_eq_lem_68 {m : ℕ} {r : MvPolynomial σ ℤ} (hr : r.IsHomogeneous m) (c : F) (z : σ → F) :
    aeval (c • z) r = c ^ m * aeval z r := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [hr.degree_eq_sum_deg_support hd]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

theorem eq_of_mvpoly_lem_134 {m : ℕ} {r : MvPolynomial σ ℤ} (hr : r.IsHomogeneous m) (c : F) (z u : σ → F) :
    aux_decl_308 (c • z) (c • u) r = c ^ m * aux_decl_308 z u r := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨a, ha⟩ : ∃ a, r = C a :=
      ⟨_, totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hr.totalDegree_le)⟩
    rw [ha, aux_eq_zero_lem_226, aux_eq_zero_lem_226, mul_zero]
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    unfold aux_decl_308
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h := hr.pderiv (i := l)
    rw [Nat.add_sub_cancel] at h
    rw [aeval_eq_lem_68 h]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

end Dir

end aux_sym_5167.AuxNs436.AuxNs2523
