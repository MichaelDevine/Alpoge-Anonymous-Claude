module
public import Proofs.MvPolynomial.MvpolyIdealExp
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.SpecificDegree

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxNs6869
open MvPolynomial aux_sym_5167.AuxNs6785.AuxNs66

namespace AuxNs1744

def mvpolyDef_4 (m : ℕ) : MvPolynomial (Fin 3) ℚ := X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 - C (m : ℚ)

def auxDef_209 (c : Fin 3) : Fin 3 → Fin 3 := ![![2, 0, 1], ![0, 2, 1], ![0, 1, 2]] c

def dependent (c : Fin 3) (x₀ : Fin 3 → ℤ) : Fin 9 → MvPolynomial (Fin 3) ℚ :=
  let y : Fin 3 → MvPolynomial (Fin 3) ℚ := fun i => X (auxDef_209 c i)
  ![y 0 - C (x₀ 0 : ℚ), y 1 - C (x₀ 1 : ℚ), y 2 - C (x₀ 2 : ℚ), y 0 + 1, y 1 + 1, y 2 + 1,
    y 0 - C (x₀ 0 : ℚ) + 1, y 1 - C (x₀ 1 : ℚ) + 1, y 2 - C (x₀ 2 : ℚ) + 1]

theorem aux_lem_549 (c : Fin 3) (m : ℕ) (x₀ : Fin 3 → ℤ) :
    rename finSumFinEquiv (aeval (Sum.elim (fun j => C (auxDef_7766 m x₀ j)) X) (mvpolyDef_341 c 0)) =
      (rename (Fin.castAdd 9) (mvpolyDef_4 m) : MvPolynomial (Fin (2 + 10)) ℚ) := by
  fin_cases c <;> simp [mvpolyDef_341, auxDef_4054, mvpolyDef_4, auxDef_7766] <;> ring!

theorem mvpoly_aeval_lem_65 (c : Fin 3) (m : ℕ) (x₀ : Fin 3 → ℤ) (j : Fin 9) :
    rename finSumFinEquiv (aeval (Sum.elim (fun j => C (auxDef_7766 m x₀ j)) X) (mvpolyDef_341 c j.succ)) =
      (X (Fin.natAdd 3 j) - rename (Fin.castAdd 9) (dependent c x₀ j) : MvPolynomial (Fin (2 + 10)) ℚ) := by
  fin_cases c <;> fin_cases j <;> simp [mvpolyDef_341, auxDef_4054, dependent, auxDef_209, auxDef_7766] <;> ring!

theorem mvpoly_lem_40 (H : MvPolynomial (Fin 2) ℚ) :
    rename (fun a => finSumFinEquiv (Sum.inl a : Fin 2 ⊕ Fin 10)) H =
      (rename (Fin.castAdd 9) (rename (Fin.castAdd 1) H) : MvPolynomial (Fin (2 + 10)) ℚ) := by
  rw [rename_rename]
  congr 1

theorem ideal_of_mvpoly_lem_2 (c : Fin 3) (m : ℕ) (x₀ : Fin 3 → ℤ) (H : MvPolynomial (Fin 2) ℚ) :
    Ideal.span (auxDef_7928 (mvpolyDef_341 c) (auxDef_7766 m x₀) H) =
      mvpolyIdealDef_6 (Ideal.span {mvpolyDef_4 m} ⊔ Ideal.span {rename (Fin.castAdd 1) H}) (dependent c x₀) := by
  unfold mvpolyIdealDef_6
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro g (rfl | ⟨i, rfl⟩)
    · rw [SetLike.mem_coe, mvpoly_lem_40]
      exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
    · induction i using Fin.cases with
      | zero =>
        rw [SetLike.mem_coe]
        dsimp only
        rw [aux_lem_549]
        exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)))
      | succ j =>
        rw [SetLike.mem_coe]
        dsimp only
        rw [mvpoly_aeval_lem_65]
        exact Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩)
  · refine sup_le (Ideal.map_le_iff_le_comap.mpr (sup_le ?_ ?_)) (Ideal.span_le.mpr ?_)
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, ← aux_lem_549 c m x₀]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨0, rfl⟩)
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, ← mvpoly_lem_40]
      exact Ideal.subset_span (Set.mem_insert _ _)
    · rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe]
      dsimp only
      rw [← mvpoly_aeval_lem_65 c m x₀ j]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j.succ, rfl⟩)

def auxDef_12624 : MvPolynomial (Fin 3) ℚ ≃ₐ[ℚ] Polynomial (MvPolynomial (Fin 2) ℚ) :=
  (renameEquiv ℚ (Equiv.swap 0 2)).trans (finSuccEquiv ℚ 2)

theorem poly_eq_lem_36 (q : ℚ) : auxDef_12624 (C q) = Polynomial.C (C q) := by
  have h := auxDef_12624.commutes q
  rwa [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq] at h

theorem aux_eq_lem_11856 (i : Fin 3) : auxDef_12624 (X i) = finSuccEquiv ℚ 2 (X (Equiv.swap 0 2 i)) := by
  rw [auxDef_12624, AlgEquiv.trans_apply, renameEquiv_apply, rename_X]

theorem poly_lem_142 (m : ℕ) : auxDef_12624 (mvpolyDef_4 m) =
    Polynomial.X ^ 2 + Polynomial.C (X 0 ^ 2 + X 1 ^ 2 - C (m : ℚ)) := by
  have h0 : auxDef_12624 (X 0) = Polynomial.C (X 1) := by
    rw [aux_eq_lem_11856, Equiv.swap_apply_left, show (2 : Fin 3) = Fin.succ 1 from rfl, finSuccEquiv_X_succ]
  have h1 : auxDef_12624 (X 1) = Polynomial.C (X 0) := by
    rw [aux_eq_lem_11856, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), show (1 : Fin 3) = Fin.succ 0 from rfl,
      finSuccEquiv_X_succ]
  have h2 : auxDef_12624 (X 2) = Polynomial.X := by
    rw [aux_eq_lem_11856, Equiv.swap_apply_right, finSuccEquiv_X_zero]
  rw [mvpolyDef_4, map_sub, map_add, map_add, map_pow, map_pow, map_pow, h0, h1, h2, poly_eq_lem_36]
  simp only [map_sub, map_add, map_pow]
  ring

theorem poly_eq_of_mvpoly_lem_14 (H : MvPolynomial (Fin 2) ℚ) :
    auxDef_12624 (rename (Fin.castAdd 1) H) = Polynomial.C (rename (Equiv.swap 0 1) H) := by
  induction H using MvPolynomial.induction_on with
  | C a =>
    rw [rename_C, rename_C, poly_eq_lem_36]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, Polynomial.C_add]
  | mul_X p i hp =>
    rw [map_mul, rename_X, map_mul, hp, map_mul, rename_X, Polynomial.C_mul, aux_eq_lem_11856]
    congr 1
    match i with
    | 0 =>
      rw [show Equiv.swap (0 : Fin 3) 2 (Fin.castAdd 1 0) = Fin.succ 1 by decide, finSuccEquiv_X_succ,
        Equiv.swap_apply_left]
    | 1 =>
      rw [show Equiv.swap (0 : Fin 3) 2 (Fin.castAdd 1 1) = Fin.succ 0 by decide, finSuccEquiv_X_succ,
        Equiv.swap_apply_right]

theorem ideal_of_mvpoly_lem_4 (m : ℕ) (H : MvPolynomial (Fin 2) ℚ) (hH : H ≠ 0) :
    rename (Fin.castAdd 1) H ∉ Ideal.span {mvpolyDef_4 m} := by
  rw [Ideal.mem_span_singleton]
  intro hdvd
  have h := map_dvd auxDef_12624 hdvd
  rw [poly_lem_142, poly_eq_of_mvpoly_lem_14] at h
  have aux_sym_8036 : Polynomial.C (rename (Equiv.swap (0 : Fin 2) 1) H) ≠ 0 := by
    rw [Ne, Polynomial.C_eq_zero, map_eq_zero_iff _ (rename_injective _ (Equiv.swap (0 : Fin 2) 1).injective)]
    exact hH
  have aux_sym_8921 := Polynomial.natDegree_le_of_dvd h aux_sym_8036
  rw [Polynomial.natDegree_X_pow_add_C, Polynomial.natDegree_C] at aux_sym_8921
  omega

theorem aux_lem_28040 (m : ℕ) : Irreducible (mvpolyDef_4 m) := by
  refine (MulEquiv.irreducible_iff auxDef_12624).mp ?_
  rw [poly_lem_142]
  have hmonic := Polynomial.monic_X_pow_add_C (X 0 ^ 2 + X 1 ^ 2 - C (m : ℚ) : MvPolynomial (Fin 2) ℚ) two_ne_zero
  rw [hmonic.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [Polynomial.natDegree_X_pow_add_C])
    (by rw [Polynomial.natDegree_X_pow_add_C]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem fun r hr => ?_
  rw [Polynomial.mem_roots hmonic.ne_zero, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C] at hr
  have h := congrArg (MvPolynomial.eval ![(m : ℚ) + 1, 0]) hr
  simp only [map_add, map_sub, map_pow, eval_X, eval_C, map_zero, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  nlinarith [sq_nonneg (MvPolynomial.eval ![(m : ℚ) + 1, 0] r), (Nat.cast_nonneg m : (0 : ℚ) ≤ m)]

end AuxNs1744

open AuxNs1744 in
theorem aux_lem_1079 (drop : mvpolyIdealDef_2) (aux_sym_3110 : AuxNs6190) (graph : AuxNs2104) : AuxNs1744 := by
  intro c m x₀ H hH
  obtain ⟨hprime, hdim⟩ := aux_sym_3110 3 (mvpolyDef_4 m) (aux_lem_28040 m)
  have h_step_26491 := drop 3 _ _ hprime (by rw [hdim]; norm_num) (ideal_of_mvpoly_lem_4 m H hH)
  rw [ideal_of_mvpoly_lem_2]
  exact (graph 3 9 _ (dependent c x₀)).2.trans_le h_step_26491

end aux_sym_5167.AuxNs6785.AuxNs6869
