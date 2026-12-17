module
public import Proofs.Derivation.DerivationKaehlerMvpoly9

@[expose] public section

namespace aux_sym_5167.V.AuxNs1561

open MvPolynomial aux_sym_4157

variable (k : ℕ)

noncomputable def mvpolySumDef_15 : Fin (k + 2) → MvPolynomial (Fin k) ℚ :=
  Fin.cons (α := fun _ => MvPolynomial (Fin k) ℚ) 1
    (Fin.snoc (α := fun _ => MvPolynomial (Fin k) ℚ) X (-(1 + ∑ i, X i)))

@[simp] theorem aux_eq_lem_12846 : mvpolySumDef_15 k 0 = 1 := by
  simp [mvpolySumDef_15]

@[simp] theorem aux_eq_lem_8678 (i : Fin k) : mvpolySumDef_15 k i.castSucc.succ = X i := by
  simp [mvpolySumDef_15]

@[simp] theorem sum_eq_lem_947 : mvpolySumDef_15 k (Fin.last (k + 1)) = -(1 + ∑ i, X i) := by
  rw [← Fin.succ_last]
  simp [mvpolySumDef_15]

theorem sum_eq_zero_lem_7 : ∑ i, mvpolySumDef_15 k i = 0 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [Fin.succ_last, aux_eq_lem_12846, aux_eq_lem_8678, sum_eq_lem_947]
  ring

theorem aux_ne_zero_lem_120 (i : Fin (k + 2)) : mvpolySumDef_15 k i ≠ 0 := by
  induction i using Fin.cases with
  | zero => simp
  | succ j =>
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, sum_eq_lem_947]
      intro h
      have := congrArg (eval (0 : Fin k → ℚ)) h
      simp at this
    | cast i => rw [aux_eq_lem_8678]; exact X_ne_zero i

noncomputable def mvpolyAlgHomDef_12 (i : Fin (k + 2)) : mvpolyLocalizationDef_6 k :=
  algebraMap (MvPolynomial (Fin k) ℚ) (mvpolyLocalizationDef_6 k) (mvpolySumDef_15 k i)

theorem aux_ne_zero_lem_79 (i : Fin (k + 2)) : mvpolyAlgHomDef_12 k i ≠ 0 := by
  rw [mvpolyAlgHomDef_12, Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  exact aux_ne_zero_lem_120 k i

theorem sum_eq_zero_lem_21 : ∑ i, mvpolyAlgHomDef_12 k i = 0 := by
  simp only [mvpolyAlgHomDef_12, ← map_sum, sum_eq_zero_lem_7, map_zero]

theorem intermediate_field_mvpoly_mem_lem (p : MvPolynomial (Fin k) ℚ) :
    algebraMap (MvPolynomial (Fin k) ℚ) (mvpolyLocalizationDef_6 k) p ∈
      IntermediateField.adjoin ℚ (Set.range (mvpolyAlgHomDef_12 k)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    exact IntermediateField.algebraMap_mem _ a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    refine mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨i.castSucc.succ, ?_⟩)
    simp [mvpolyAlgHomDef_12]

theorem intermediate_field_eq_lem_18 : IntermediateField.adjoin ℚ (Set.range (mvpolyAlgHomDef_12 k)) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin k) ℚ) z
  exact div_mem (intermediate_field_mvpoly_mem_lem k p) (intermediate_field_mvpoly_mem_lem k q)

noncomputable def mvpolyProdDef_10 : MvPolynomial (Fin (k + 2)) ℤ := ∏ i, X i

theorem aux_lem_12934 : (mvpolyProdDef_10 k).IsHomogeneous (k + 2) := by
  have := IsHomogeneous.prod (Finset.univ : Finset (Fin (k + 2))) (fun i => (X i : MvPolynomial (Fin (k + 2)) ℤ))
    (fun _ => 1) (fun i _ => isHomogeneous_X ℤ i)
  simpa [mvpolyProdDef_10] using this

noncomputable def finsetDef_20 : Pair where
  K := mvpolyLocalizationDef_6 k
  M := k + 1
  x := mvpolyAlgHomDef_12 k
  x_zero := by simp [mvpolyAlgHomDef_12]
  x_ne := aux_ne_zero_lem_79 k
  intermediate_field_fld_3 := intermediate_field_eq_lem_18 k
  n := k
  aux_sym_1508 := aux_decl_570 k
  r := 1
  g := fun _ => mvpolyProdDef_10 k
  deg := fun _ => k + 2
  homogeneous := fun _ => aux_lem_12934 k
  proper := ⟨0, by
    simp only [mvpolyProdDef_10, map_prod, aeval_X]
    exact Finset.prod_ne_zero_iff.2 fun i _ => aux_ne_zero_lem_79 k i⟩

end aux_sym_5167.V.AuxNs1561
