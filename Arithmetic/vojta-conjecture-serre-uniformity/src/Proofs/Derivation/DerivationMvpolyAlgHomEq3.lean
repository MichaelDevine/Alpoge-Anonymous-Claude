import Proofs.NumberField.NumberFieldMvpolyPowerSeries2

noncomputable section
namespace aux_sym_5167.AuxNs108.AuxNs1882
open MvPolynomial aux_sym_5167.V
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)

variable {k : Type} [CommRing k]

theorem aeval_eq_of_mvpoly_lem_60 {γ ι : Type} (c : γ → k) (x : ι → k) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aux_sym_636 c x P = aeval (Sum.elim c x) P := by
  rw [aux_sym_636, aeval_def, algebraMap_int_eq]
  rfl

theorem aeval_eq_of_mvpoly_lem_232 {σ τ : Type} (y : τ → k) (Φ : σ → MvPolynomial τ ℤ) (P : MvPolynomial σ ℤ) :
    aeval y (aeval Φ P) = aeval (fun m => aeval y (Φ m)) P := by
  induction P using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h => simp only [map_mul, aeval_X, h]

theorem mvpoly_aeval_lem_20 {σ τ R : Type} [Fintype σ] [DecidableEq σ] [CommRing R] (Φ : σ → MvPolynomial τ R)
    (P : MvPolynomial σ ℤ) (j : τ) : pderiv j (aeval Φ P) = ∑ m, aeval Φ (pderiv m P) * pderiv j (Φ m) := by
  induction P using MvPolynomial.induction_on with
  | C z =>
    rw [aeval_C, show algebraMap ℤ (MvPolynomial τ R) z = C (z : R) by simp, pderiv_C]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p m h =>
    rw [map_mul, aeval_X, Derivation.leibniz, h]
    simp only [Derivation.leibniz, pderiv_X, map_add, smul_eq_mul, map_mul, add_mul, Finset.sum_add_distrib]
    simp [Pi.single_apply, Finset.mul_sum, mul_comm]
    exact Finset.sum_congr rfl fun _ _ => by ring

section AuxNs5668
variable {γ ι : Type} [Fintype ι]

def mvpolySumDef_4 (c : γ → k) (x w : ι → k) (P : MvPolynomial (γ ⊕ ι) ℤ) : k :=
  ∑ l, aux_sym_636 c x (pderiv (.inr l) P) * w l

variable (c : γ → k) (x w : ι → k)

theorem eq_of_mvpoly_lem_70 (P Q : MvPolynomial (γ ⊕ ι) ℤ) :
    mvpolySumDef_4 c x w (P - Q) = mvpolySumDef_4 c x w P - mvpolySumDef_4 c x w Q := by
  simp [mvpolySumDef_4, sub_mul, Finset.sum_sub_distrib]

theorem mvpoly_eq_zero_lem_69 : mvpolySumDef_4 c x w (1 : MvPolynomial (γ ⊕ ι) ℤ) = 0 := by
  simp [mvpolySumDef_4]

theorem mvpoly_eq_zero_lem_46 (g : γ) : mvpolySumDef_4 c x w (X (.inl g) : MvPolynomial (γ ⊕ ι) ℤ) = 0 := by
  classical
  simp [mvpolySumDef_4, pderiv_X]

theorem mvpoly_aeval_eq_lem_115 [DecidableEq ι] (Q : MvPolynomial ι ℤ) :
    mvpolySumDef_4 c x w (rename .inr Q : MvPolynomial (γ ⊕ ι) ℤ) = ∑ l, aeval x (pderiv l Q) * w l := by
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pderiv_rename Sum.inr_injective, aeval_eq_of_mvpoly_lem_60, aeval_rename]
  rfl

theorem mvpoly_aeval_eq_lem_34 {σ : Type} [Fintype σ] [DecidableEq σ] (Φ : σ → MvPolynomial (γ ⊕ ι) ℤ)
    (P : MvPolynomial σ ℤ) :
    mvpolySumDef_4 c x w (aeval Φ P) = ∑ m, aeval (fun n => aux_sym_636 c x (Φ n)) (pderiv m P) * mvpolySumDef_4 c x w (Φ m) := by
  simp only [mvpolySumDef_4, mvpoly_aeval_lem_20, map_sum, map_mul, aeval_eq_of_mvpoly_lem_60, aeval_eq_of_mvpoly_lem_232, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end AuxNs5668

section Substitution
variable {γ ι : Type} (c : γ → k)

theorem aux_sym_2151 (x : ι → k) (P : MvPolynomial (γ ⊕ ι) ℤ) : aeval x (subst c P) = aux_sym_636 c x P := by
  rw [subst, aeval_eq_of_mvpoly_lem_60]
  induction P using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h =>
    simp only [map_mul, aeval_X, h]
    rcases m with g | l <;> simp

theorem mvpoly_lem_10 [DecidableEq ι] (P : MvPolynomial (γ ⊕ ι) ℤ) (l : ι) :
    pderiv l (subst c P) = subst c (pderiv (.inr l) P) := by
  classical
  rw [subst, subst]
  induction P using MvPolynomial.induction_on with
  | C z =>
    rw [aeval_C, show algebraMap ℤ (MvPolynomial ι k) z = C (z : k) by simp, pderiv_C]
    simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h =>
    rcases m with g | l'
    · simp [Derivation.leibniz, h, pderiv_X]
    · simp only [map_mul, aeval_X, Derivation.leibniz, h, pderiv_X, Pi.single_apply, Sum.elim_inr, smul_eq_mul,
        Sum.inr.injEq]
      split_ifs <;> simp

end Substitution

end aux_sym_5167.AuxNs108.AuxNs1882
