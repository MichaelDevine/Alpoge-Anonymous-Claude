module
public import Proofs.MvPolynomial.MvpolyPolyMatrix48
public import Proofs.MvPolynomial.MvpolyAlgHomFinsetLe8
public import Proofs.MvPolynomial.MvpolyAlgHomLogEq

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389.AuxNs5524
open NumberField Height Module MvPolynomial aux_sym_5167.V.aux_sym_7037

private theorem option_i_sup_le_lem {F κ : Type} [Field F] [Finite κ] (v : AbsoluteValue F ℝ)
    (b : κ → F) : 1 ≤ ⨆ o : Option κ, v (o.elim 1 b) := by
  simpa using aux_sym_5167.V.AuxNs1561.i_sup_le_lem_6 v (fun o : Option κ => o.elim 1 b) none

private theorem option_aeval_le_of_mvpoly_lem {F κ : Type} [Field F] [Finite κ] {L S : ℕ} (v : AbsoluteValue F ℝ)
    (Q : Fin (L + 1) → MvPolynomial κ ℤ) (b : κ → F) (c : ℝ)
    (h : ∀ j, ∀ R : ℝ, 1 ≤ R → (∀ i, v (b i) ≤ R) → v (aeval b (Q j)) ≤ c * R ^ S) :
    (⨆ j, v (aeval b (Q j))) ≤
      c * ((⨆ k : Unit, v ((fun _ : Unit => (1 : F)) k)) *
        ∏ _j : Unit, (⨆ o : Option κ, v (o.elim 1 b)) ^ S) := by
  simp only [map_one, ciSup_const, one_mul, Finset.univ_unique, Finset.prod_singleton]
  exact ciSup_le fun j => h j _ (option_i_sup_le_lem v b) fun i =>
    aux_sym_5167.V.AuxNs1561.i_sup_le_lem_6 v (fun o : Option κ => o.elim 1 b) (some i)

theorem finrank_log_le_of_number_field_lem_18 {F κ : Type} [Field F] [NumberField F] [Finite κ] {L S : ℕ}
    (Q : Fin (L + 1) → MvPolynomial κ ℤ) (hQ : ∀ j, aux_sym_388 S (Q j)) (b : κ → F) :
    logHeight (fun j => aeval b (Q j)) ≤
      S * logHeight (fun o : Option κ => o.elim 1 b) + S * finrank ℚ F * Real.log 2 := by
  have := Fintype.ofFinite κ
  have aux_sym_3753 : (fun _ : Unit => (1 : F)) ≠ 0 := fun h => one_ne_zero (congrFun h ())
  have hb : ∀ _j : Unit, (fun o : Option κ => o.elim 1 b) ≠ 0 :=
    fun _ h => one_ne_zero (congrFun h none)
  have key := aux_sym_5167.V.AuxNs1561.sum_le_of_i_sup_lem (fun j => aeval b (Q j))
    (fun _ : Unit => (1 : F)) aux_sym_3753 (fun _ : Unit => fun o : Option κ => o.elim 1 b) hb (fun _ => S)
    (c := 2 ^ S) (one_le_pow₀ one_le_two)
    (fun v _ => option_aeval_le_of_mvpoly_lem v Q b _ fun j _R hR h_step_25814 => by
      simpa [mul_pow] using aeval_le_of_mvpoly_lem_17 v (hQ j) b hR h_step_25814)
    (fun v aux_sym_6589 => (option_aeval_le_of_mvpoly_lem (S := S) v Q b 1 fun j _R hR h_step_25814 => by
      simpa using aeval_le_of_mvpoly_lem_14 v
        (AdmissibleAbsValues.isNonarchimedean v aux_sym_6589) (hQ j) b hR h_step_25814).trans_eq (one_mul _))
  have hcard : (Multiset.card (AdmissibleAbsValues.archAbsVal (K := F)) : ℝ) = finrank ℚ F := by
    exact_mod_cast totalWeight_eq_finrank F
  have h_step_27091 : logHeight (fun _ : Unit => (1 : F)) = 0 := logHeight_one
  rw [hcard, h_step_27091, Real.log_pow] at key
  simp only [Finset.univ_unique, Finset.sum_singleton, zero_add] at key
  linarith

end AuxNs3019.AuxNs4389.AuxNs5524
