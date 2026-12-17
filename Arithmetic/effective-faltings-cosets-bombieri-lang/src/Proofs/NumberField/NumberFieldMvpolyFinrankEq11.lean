module
public import Proofs.NumberField.NumberFieldMvpolyFinrankLe36
public import Proofs.MvPolynomial.MvpolyAlgHomLogEq

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389.AuxNs5524
open NumberField Height Module MvPolynomial aux_sym_5167.V.aux_sym_7037

theorem option_eq_of_number_field_lem {F κ : Type} [Field F] [NumberField F] [Finite κ] (P : κ → F)
    (i₀ : κ) (hP₀ : P i₀ ≠ 0) :
    logHeight (fun o : Option κ => o.elim 1 fun i => P i / P i₀) = logHeight P := by
  have := Fintype.ofFinite κ
  set Q : Option κ → F := fun o => o.elim (P i₀) P
  have aux_sym_2955 : (P i₀)⁻¹ • Q = fun o : Option κ => o.elim 1 fun i => P i / P i₀ := by
    funext o
    cases o with
    | none => simp [Q, hP₀]
    | some i => simp [Q, div_eq_inv_mul]
  rw [← aux_sym_2955, logHeight_smul_eq_logHeight Q (inv_ne_zero hP₀)]
  apply le_antisymm
  · convert logHeight_comp_le (fun o : Option κ => o.elim i₀ id) P using 2
    funext o
    cases o <;> rfl
  · exact logHeight_comp_le some Q

theorem finrank_log_le_of_number_field_lem_21 {F κ : Type} [Field F] [NumberField F] [Finite κ]
    {L S : ℕ} (A : Fin (L + 1) → MvPolynomial κ ℤ) (hA : ∀ j, aux_sym_388 S (A j)) (P : κ → F)
    (i₀ : κ) (hP₀ : P i₀ ≠ 0) (y : F) (hlead : aeval (fun i => P i / P i₀) (A (Fin.last L)) ≠ 0)
    (hy : ∑ j, aeval (fun i => P i / P i₀) (A j) * y ^ (j : ℕ) = 0) :
    logHeight₁ y ≤
      finrank ℚ F * Real.log (L + 1) + S * logHeight P + S * finrank ℚ F * Real.log 2 := by
  have := Fintype.ofFinite κ
  have hcard : (Multiset.card (AdmissibleAbsValues.archAbsVal (K := F)) : ℝ) = finrank ℚ F := by
    exact_mod_cast totalWeight_eq_finrank F
  have aux_sym_5102 :=
    aux_sym_5167.V.AuxNs1561.log_le_of_sum_lem (fun j => aeval (fun i => P i / P i₀) (A j)) hlead y hy
  have aux_sym_1515 := finrank_log_le_of_number_field_lem_18 A hA (fun i => P i / P i₀)
  rw [option_eq_of_number_field_lem P i₀ hP₀] at aux_sym_1515
  rw [hcard] at aux_sym_5102
  linarith

end AuxNs3019.AuxNs4389.AuxNs5524
