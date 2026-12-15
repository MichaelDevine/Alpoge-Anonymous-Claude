module
public import Proofs.AbelianHeights.PolynomialRingsNs1850AbelianHeights300
public import Proofs.CombinatoricsGraph.PolynomialRingsNs496CombinatoricsGraphProd

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent.PolynomialRingsNs1850
open NumberField Height Module MvPolynomial Arithmetic2.V.EffectiveForm

theorem log_height_eq_lem_46 {F κ : Type} [Field F] [NumberField F] [Finite κ] (P : κ → F)
    (i₀ : κ) (hP₀ : P i₀ ≠ 0) :
    logHeight (fun o : Option κ => o.elim 1 fun i => P i / P i₀) = logHeight P := by
  have := Fintype.ofFinite κ
  set Q : Option κ → F := fun o => o.elim (P i₀) P
  have supp_deg_mem_lem : (P i₀)⁻¹ • Q = fun o : Option κ => o.elim 1 fun i => P i / P i₀ := by
    funext o
    cases o with
    | none => simp [Q, hP₀]
    | some i => simp [Q, div_eq_inv_mul]
  rw [← supp_deg_mem_lem, logHeight_smul_eq_logHeight Q (inv_ne_zero hP₀)]
  apply le_antisymm
  · convert logHeight_comp_le (fun o : Option κ => o.elim i₀ id) P using 2
    funext o
    cases o <;> rfl
  · exact logHeight_comp_le some Q

theorem log_height_finrank_le_of_mvpoly_poly_lem_16 {F κ : Type} [Field F] [NumberField F] [Finite κ]
    {L S : ℕ} (A : Fin (L + 1) → MvPolynomial κ ℤ) (hA : ∀ j, Bounded2 S (A j)) (P : κ → F)
    (i₀ : κ) (hP₀ : P i₀ ≠ 0) (y : F) (hlead : aeval (fun i => P i / P i₀) (A (Fin.last L)) ≠ 0)
    (hy : ∑ j, aeval (fun i => P i / P i₀) (A j) * y ^ (j : ℕ) = 0) :
    logHeight₁ y ≤
      finrank ℚ F * Real.log (L + 1) + S * logHeight P + S * finrank ℚ F * Real.log 2 := by
  have := Fintype.ofFinite κ
  have hcard : (Multiset.card (AdmissibleAbsValues.archAbsVal (K := F)) : ℝ) = finrank ℚ F := by
    exact_mod_cast totalWeight_eq_finrank F
  have witt_subspace_prop_of_mvpoly_poly_lem_138 :=
    Arithmetic2.V.PolynomialRingsNs496.log_height_log_le_of_sum_lem (fun j => aeval (fun i => P i / P i₀) (A j)) hlead y hy
  have zmodDef_48 := log_height_finrank_le_of_mvpoly_poly_lem_8 A hA (fun i => P i / P i₀)
  rw [log_height_eq_lem_46 P i₀ hP₀] at zmodDef_48
  rw [hcard] at witt_subspace_prop_of_mvpoly_poly_lem_138
  linarith

end Corollaries.GeneratedCotangent.PolynomialRingsNs1850
