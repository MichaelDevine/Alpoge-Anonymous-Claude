module
public import Proofs.SchemesCurves.PolynomialRingsNs496MvpolyPolyStruct318

@[expose] public section

namespace Arithmetic2.V.PolynomialRingsNs496

open MvPolynomial AbcStatement

variable (k : ℕ)

noncomputable def mvpolyPolyDef_376 : Fin (k + 2) → MvPolynomial (Fin k) ℚ :=
  Fin.cons (α := fun _ => MvPolynomial (Fin k) ℚ) 1
    (Fin.snoc (α := fun _ => MvPolynomial (Fin k) ℚ) X (-(1 + ∑ i, X i)))

@[simp] theorem artin_galois_eq_lem_8132 : mvpolyPolyDef_376 k 0 = 1 := by
  simp [mvpolyPolyDef_376]

@[simp] theorem sum_eq_lem_1366 (i : Fin k) : mvpolyPolyDef_376 k i.castSucc.succ = X i := by
  simp [mvpolyPolyDef_376]

@[simp] theorem sum_eq_zero_lem_280 : mvpolyPolyDef_376 k (Fin.last (k + 1)) = -(1 + ∑ i, X i) := by
  rw [← Fin.succ_last]
  simp [mvpolyPolyDef_376]

theorem sum_ne_zero_lem_8 : ∑ i, mvpolyPolyDef_376 k i = 0 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [Fin.succ_last, artin_galois_eq_lem_8132, sum_eq_lem_1366, sum_eq_zero_lem_280]
  ring

theorem abs_ne_zero_lem_32 (i : Fin (k + 2)) : mvpolyPolyDef_376 k i ≠ 0 := by
  induction i using Fin.cases with
  | zero => simp
  | succ j =>
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, sum_eq_zero_lem_280]
      intro h
      have := congrArg (eval (0 : Fin k → ℚ)) h
      simp at this
    | cast i => rw [sum_eq_lem_1366]; exact X_ne_zero i

noncomputable def mvpolyPolyDef_540 (i : Fin (k + 2)) : MvpolyPolyStruct318 k :=
  algebraMap (MvPolynomial (Fin k) ℚ) (MvpolyPolyStruct318 k) (mvpolyPolyDef_376 k i)

theorem sum_ne_zero_lem_6 (i : Fin (k + 2)) : mvpolyPolyDef_540 k i ≠ 0 := by
  rw [mvpolyPolyDef_540, Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  exact abs_ne_zero_lem_32 k i

theorem mvpoly_poly_sum_eq_zero_lem_4 : ∑ i, mvpolyPolyDef_540 k i = 0 := by
  simp only [mvpolyPolyDef_540, ← map_sum, sum_ne_zero_lem_8, map_zero]

theorem mvpoly_poly_mem_lem_250 (p : MvPolynomial (Fin k) ℚ) :
    algebraMap (MvPolynomial (Fin k) ℚ) (MvpolyPolyStruct318 k) p ∈
      IntermediateField.adjoin ℚ (Set.range (mvpolyPolyDef_540 k)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    exact IntermediateField.algebraMap_mem _ a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    refine mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨i.castSucc.succ, ?_⟩)
    simp [mvpolyPolyDef_540]

theorem artin_galois_eq_lem_3444 : IntermediateField.adjoin ℚ (Set.range (mvpolyPolyDef_540 k)) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin k) ℚ) z
  exact div_mem (mvpoly_poly_mem_lem_250 k p) (mvpoly_poly_mem_lem_250 k q)

noncomputable def mvpolyPolyProdDef_28 : MvPolynomial (Fin (k + 2)) ℤ := ∏ i, X i

theorem artin_galois_eq_lem_4014 : (mvpolyPolyProdDef_28 k).IsHomogeneous (k + 2) := by
  have := IsHomogeneous.prod (Finset.univ : Finset (Fin (k + 2))) (fun i => (X i : MvPolynomial (Fin (k + 2)) ℤ))
    (fun _ => 1) (fun i _ => isHomogeneous_X ℤ i)
  simpa [mvpolyPolyProdDef_28] using this

noncomputable def artinGaloisDef_110 : Pair where
  K := MvpolyPolyStruct318 k
  M := k + 1
  x := mvpolyPolyDef_540 k
  x_zero := by simp [mvpolyPolyDef_540]
  x_ne := sum_ne_zero_lem_6 k
  adjoin_x := artin_galois_eq_lem_3444 k
  n := k
  deriv_sum_eq_of_coeff_lem := schemesCurvesDef_206 k
  r := 1
  g := fun _ => mvpolyPolyProdDef_28 k
  deg := fun _ => k + 2
  homogeneous := fun _ => artin_galois_eq_lem_4014 k
  proper := ⟨0, by
    simp only [mvpolyPolyProdDef_28, map_prod, aeval_X]
    exact Finset.prod_ne_zero_iff.2 fun i _ => sum_ne_zero_lem_6 k i⟩

end Arithmetic2.V.PolynomialRingsNs496
