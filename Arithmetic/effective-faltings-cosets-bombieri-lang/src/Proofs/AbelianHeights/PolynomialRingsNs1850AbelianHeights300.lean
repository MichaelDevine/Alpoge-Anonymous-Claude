module
public import Proofs.PolynomialRings.EffectiveFormCoreArithmeticNs3170
public import Proofs.PolynomialRings.PolynomialRingsNs1850AbsLe2018
public import Proofs.CombinatoricsGraph.PolynomialRingsNs496CombinatoricsGraphProd

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent.PolynomialRingsNs1850
open NumberField Height Module MvPolynomial Arithmetic2.V.EffectiveForm

private theorem abelian_heights_prop_lem_300 {F κ : Type} [Field F] [Finite κ] (v : AbsoluteValue F ℝ)
    (b : κ → F) : 1 ≤ ⨆ o : Option κ, v (o.elim 1 b) := by
  simpa using Arithmetic2.V.PolynomialRingsNs496.combinatorics_graph_le_lem_750 v (fun o : Option κ => o.elim 1 b) none

private theorem prod_le_of_mvpoly_poly_lem_18 {F κ : Type} [Field F] [Finite κ] {L S : ℕ} (v : AbsoluteValue F ℝ)
    (Q : Fin (L + 1) → MvPolynomial κ ℤ) (b : κ → F) (c : ℝ)
    (h : ∀ j, ∀ R : ℝ, 1 ≤ R → (∀ i, v (b i) ≤ R) → v (aeval b (Q j)) ≤ c * R ^ S) :
    (⨆ j, v (aeval b (Q j))) ≤
      c * ((⨆ k : Unit, v ((fun _ : Unit => (1 : F)) k)) *
        ∏ _j : Unit, (⨆ o : Option κ, v (o.elim 1 b)) ^ S) := by
  simp only [map_one, ciSup_const, one_mul, Finset.univ_unique, Finset.prod_singleton]
  exact ciSup_le fun j => h j _ (abelian_heights_prop_lem_300 v b) fun i =>
    Arithmetic2.V.PolynomialRingsNs496.combinatorics_graph_le_lem_750 v (fun o : Option κ => o.elim 1 b) (some i)

theorem log_height_finrank_le_of_mvpoly_poly_lem_8 {F κ : Type} [Field F] [NumberField F] [Finite κ] {L S : ℕ}
    (Q : Fin (L + 1) → MvPolynomial κ ℤ) (hQ : ∀ j, Bounded2 S (Q j)) (b : κ → F) :
    logHeight (fun j => aeval b (Q j)) ≤
      S * logHeight (fun o : Option κ => o.elim 1 b) + S * finrank ℚ F * Real.log 2 := by
  have := Fintype.ofFinite κ
  have matrix_linear_le_lem_796 : (fun _ : Unit => (1 : F)) ≠ 0 := fun h => one_ne_zero (congrFun h ())
  have hb : ∀ _j : Unit, (fun o : Option κ => o.elim 1 b) ≠ 0 :=
    fun _ h => one_ne_zero (congrFun h none)
  have key := Arithmetic2.V.PolynomialRingsNs496.combinatorics_graph_prop_lem_1594 (fun j => aeval b (Q j))
    (fun _ : Unit => (1 : F)) matrix_linear_le_lem_796 (fun _ : Unit => fun o : Option κ => o.elim 1 b) hb (fun _ => S)
    (c := 2 ^ S) (one_le_pow₀ one_le_two)
    (fun v _ => prod_le_of_mvpoly_poly_lem_18 v Q b _ fun j _R hR h_step_hyp_29220 => by
      simpa [mul_pow] using polynomial_rings_le_of_mvpoly_poly_lem_180 v (hQ j) b hR h_step_hyp_29220)
    (fun v core_arithmetic_eq_lem_15176 => (prod_le_of_mvpoly_poly_lem_18 (S := S) v Q b 1 fun j _R hR h_step_hyp_29220 => by
      simpa using polynomial_rings_le_of_mvpoly_poly_lem_162 v
        (AdmissibleAbsValues.isNonarchimedean v core_arithmetic_eq_lem_15176) (hQ j) b hR h_step_hyp_29220).trans_eq (one_mul _))
  have hcard : (Multiset.card (AdmissibleAbsValues.archAbsVal (K := F)) : ℝ) = finrank ℚ F := by
    exact_mod_cast totalWeight_eq_finrank F
  have h_log_height_hyp_46 : logHeight (fun _ : Unit => (1 : F)) = 0 := logHeight_one
  rw [hcard, h_log_height_hyp_46, Real.log_pow] at key
  simp only [Finset.univ_unique, Finset.sum_singleton, zero_add] at key
  linarith

end Corollaries.GeneratedCotangent.PolynomialRingsNs1850
