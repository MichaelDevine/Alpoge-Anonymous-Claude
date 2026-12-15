module
public import Proofs.PolynomialRings.PolynomialRingsNs2332PolynomialRings548
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.SpecificDegree

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.PolynomialRingsNs2332
open MvPolynomial Arithmetic2.TorusFourierNs28.ConvexMeasureNs20

namespace PolynomialRingsNs550

def mvpolyPolyDef_26 (m : ℕ) : MvPolynomial (Fin 3) ℚ := X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 - C (m : ℚ)

def mvpolyPolyDef_44 (c : Fin 3) : Fin 3 → Fin 3 := ![![2, 0, 1], ![0, 2, 1], ![0, 1, 2]] c

def dependent (c : Fin 3) (x₀ : Fin 3 → ℤ) : Fin 9 → MvPolynomial (Fin 3) ℚ :=
  let y : Fin 3 → MvPolynomial (Fin 3) ℚ := fun i => X (mvpolyPolyDef_44 c i)
  ![y 0 - C (x₀ 0 : ℚ), y 1 - C (x₀ 1 : ℚ), y 2 - C (x₀ 2 : ℚ), y 0 + 1, y 1 + 1, y 2 + 1,
    y 0 - C (x₀ 0 : ℚ) + 1, y 1 - C (x₀ 1 : ℚ) + 1, y 2 - C (x₀ 2 : ℚ) + 1]

theorem mvpoly_poly_eq_lem_26 (c : Fin 3) (m : ℕ) (x₀ : Fin 3 → ℤ) :
    rename finSumFinEquiv (aeval (Sum.elim (fun j => C (polynomialRingsDef_686 m x₀ j)) X) (mvpolyPolyDef_1378 c 0)) =
      (rename (Fin.castAdd 9) (mvpolyPolyDef_26 m) : MvPolynomial (Fin (2 + 10)) ℚ) := by
  fin_cases c <;> simp [mvpolyPolyDef_1378, mvpolyPolyWeightedHomogDef_2, mvpolyPolyDef_26, polynomialRingsDef_686] <;> ring!

theorem mvpoly_poly_eq_lem_2182 (c : Fin 3) (m : ℕ) (x₀ : Fin 3 → ℤ) (j : Fin 9) :
    rename finSumFinEquiv (aeval (Sum.elim (fun j => C (polynomialRingsDef_686 m x₀ j)) X) (mvpolyPolyDef_1378 c j.succ)) =
      (X (Fin.natAdd 3 j) - rename (Fin.castAdd 9) (dependent c x₀ j) : MvPolynomial (Fin (2 + 10)) ℚ) := by
  fin_cases c <;> fin_cases j <;> simp [mvpolyPolyDef_1378, mvpolyPolyWeightedHomogDef_2, dependent, mvpolyPolyDef_44, polynomialRingsDef_686] <;> ring!

theorem mvpoly_poly_eq_lem_322 (H : MvPolynomial (Fin 2) ℚ) :
    rename (fun a => finSumFinEquiv (Sum.inl a : Fin 2 ⊕ Fin 10)) H =
      (rename (Fin.castAdd 9) (rename (Fin.castAdd 1) H) : MvPolynomial (Fin (2 + 10)) ℚ) := by
  rw [rename_rename]
  congr 1

theorem ideal_eq_of_mvpoly_poly_lem_8 (c : Fin 3) (m : ℕ) (x₀ : Fin 3 → ℤ) (H : MvPolynomial (Fin 2) ℚ) :
    Ideal.span (mvpolyPolyIdealDef_128 (mvpolyPolyDef_1378 c) (polynomialRingsDef_686 m x₀) H) =
      mvpolyPolyIdealDef_22 (Ideal.span {mvpolyPolyDef_26 m} ⊔ Ideal.span {rename (Fin.castAdd 1) H}) (dependent c x₀) := by
  unfold mvpolyPolyIdealDef_22
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro g (rfl | ⟨i, rfl⟩)
    · rw [SetLike.mem_coe, mvpoly_poly_eq_lem_322]
      exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
    · induction i using Fin.cases with
      | zero =>
        rw [SetLike.mem_coe]
        dsimp only
        rw [mvpoly_poly_eq_lem_26]
        exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)))
      | succ j =>
        rw [SetLike.mem_coe]
        dsimp only
        rw [mvpoly_poly_eq_lem_2182]
        exact Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩)
  · refine sup_le (Ideal.map_le_iff_le_comap.mpr (sup_le ?_ ?_)) (Ideal.span_le.mpr ?_)
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, ← mvpoly_poly_eq_lem_26 c m x₀]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨0, rfl⟩)
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, ← mvpoly_poly_eq_lem_322]
      exact Ideal.subset_span (Set.mem_insert _ _)
    · rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe]
      dsimp only
      rw [← mvpoly_poly_eq_lem_2182 c m x₀ j]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j.succ, rfl⟩)

def polynomialRingsDef_1120 : MvPolynomial (Fin 3) ℚ ≃ₐ[ℚ] Polynomial (MvPolynomial (Fin 2) ℚ) :=
  (renameEquiv ℚ (Equiv.swap 0 2)).trans (finSuccEquiv ℚ 2)

theorem poly_eq_lem_52 (q : ℚ) : polynomialRingsDef_1120 (C q) = Polynomial.C (C q) := by
  have h := polynomialRingsDef_1120.commutes q
  rwa [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq] at h

theorem poly_eq_lem_242 (i : Fin 3) : polynomialRingsDef_1120 (X i) = finSuccEquiv ℚ 2 (X (Equiv.swap 0 2 i)) := by
  rw [polynomialRingsDef_1120, AlgEquiv.trans_apply, renameEquiv_apply, rename_X]

theorem poly_eq_lem_288 (m : ℕ) : polynomialRingsDef_1120 (mvpolyPolyDef_26 m) =
    Polynomial.X ^ 2 + Polynomial.C (X 0 ^ 2 + X 1 ^ 2 - C (m : ℚ)) := by
  have h0 : polynomialRingsDef_1120 (X 0) = Polynomial.C (X 1) := by
    rw [poly_eq_lem_242, Equiv.swap_apply_left, show (2 : Fin 3) = Fin.succ 1 from rfl, finSuccEquiv_X_succ]
  have h1 : polynomialRingsDef_1120 (X 1) = Polynomial.C (X 0) := by
    rw [poly_eq_lem_242, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), show (1 : Fin 3) = Fin.succ 0 from rfl,
      finSuccEquiv_X_succ]
  have h2 : polynomialRingsDef_1120 (X 2) = Polynomial.X := by
    rw [poly_eq_lem_242, Equiv.swap_apply_right, finSuccEquiv_X_zero]
  rw [mvpolyPolyDef_26, map_sub, map_add, map_add, map_pow, map_pow, map_pow, h0, h1, h2, poly_eq_lem_52]
  simp only [map_sub, map_add, map_pow]
  ring

theorem poly_eq_of_mvpoly_lem_96 (H : MvPolynomial (Fin 2) ℚ) :
    polynomialRingsDef_1120 (rename (Fin.castAdd 1) H) = Polynomial.C (rename (Equiv.swap 0 1) H) := by
  induction H using MvPolynomial.induction_on with
  | C a =>
    rw [rename_C, rename_C, poly_eq_lem_52]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, Polynomial.C_add]
  | mul_X p i hp =>
    rw [map_mul, rename_X, map_mul, hp, map_mul, rename_X, Polynomial.C_mul, poly_eq_lem_242]
    congr 1
    match i with
    | 0 =>
      rw [show Equiv.swap (0 : Fin 3) 2 (Fin.castAdd 1 0) = Fin.succ 1 by decide, finSuccEquiv_X_succ,
        Equiv.swap_apply_left]
    | 1 =>
      rw [show Equiv.swap (0 : Fin 3) 2 (Fin.castAdd 1 1) = Fin.succ 0 by decide, finSuccEquiv_X_succ,
        Equiv.swap_apply_right]

theorem ideal_prop_of_mvpoly_poly_lem_12 (m : ℕ) (H : MvPolynomial (Fin 2) ℚ) (hH : H ≠ 0) :
    rename (Fin.castAdd 1) H ∉ Ideal.span {mvpolyPolyDef_26 m} := by
  rw [Ideal.mem_span_singleton]
  intro hdvd
  have h := map_dvd polynomialRingsDef_1120 hdvd
  rw [poly_eq_lem_288, poly_eq_of_mvpoly_lem_96] at h
  have coeff_ne_zero_of_val_lem : Polynomial.C (rename (Equiv.swap (0 : Fin 2) 1) H) ≠ 0 := by
    rw [Ne, Polynomial.C_eq_zero, map_eq_zero_iff _ (rename_injective _ (Equiv.swap (0 : Fin 2) 1).injective)]
    exact hH
  have IsPolyCoeffNatDegLePred6 := Polynomial.natDegree_le_of_dvd h coeff_ne_zero_of_val_lem
  rw [Polynomial.natDegree_X_pow_add_C, Polynomial.natDegree_C] at IsPolyCoeffNatDegLePred6
  omega

theorem irred_eq_lem_18 (m : ℕ) : Irreducible (mvpolyPolyDef_26 m) := by
  refine (MulEquiv.irreducible_iff polynomialRingsDef_1120).mp ?_
  rw [poly_eq_lem_288]
  have hmonic := Polynomial.monic_X_pow_add_C (X 0 ^ 2 + X 1 ^ 2 - C (m : ℚ) : MvPolynomial (Fin 2) ℚ) two_ne_zero
  rw [hmonic.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [Polynomial.natDegree_X_pow_add_C])
    (by rw [Polynomial.natDegree_X_pow_add_C]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem fun r hr => ?_
  rw [Polynomial.mem_roots hmonic.ne_zero, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C] at hr
  have h := congrArg (MvPolynomial.eval ![(m : ℚ) + 1, 0]) hr
  simp only [map_add, map_sub, map_pow, eval_X, eval_C, map_zero, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  nlinarith [sq_nonneg (MvPolynomial.eval ![(m : ℚ) + 1, 0] r), (Nat.cast_nonneg m : (0 : ℚ) ≤ m)]

end PolynomialRingsNs550

open PolynomialRingsNs550 in
theorem polynomial_rings_eq_lem_212 (drop : IsMvpolyPolyIdealLePred) (ideal_det_eq_lem_2 : PolynomialRingsNs2086) (graph : PolynomialRingsNs670) : PolynomialRingsNs550 := by
  intro c m x₀ H hH
  obtain ⟨hprime, hdim⟩ := ideal_det_eq_lem_2 3 (mvpolyPolyDef_26 m) (irred_eq_lem_18 m)
  have h_eq_hyp_4572 := drop 3 _ _ hprime (by rw [hdim]; norm_num) (ideal_prop_of_mvpoly_poly_lem_12 m H hH)
  rw [ideal_eq_of_mvpoly_poly_lem_8]
  exact (graph 3 9 _ (dependent c x₀)).2.trans_le h_eq_hyp_4572

end Arithmetic2.TorusFourierNs28.PolynomialRingsNs2332
