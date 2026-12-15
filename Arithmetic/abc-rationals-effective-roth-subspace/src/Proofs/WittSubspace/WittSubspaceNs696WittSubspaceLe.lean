import Proofs.WittSubspace.Subspace2InfPlaceFinPart8
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K]

theorem witt_subspace_le_lem_808 {n : ℕ} (f : Fin (n + 1) → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ⨆ i : Fin n, f i.succ ≤ ⨆ j, f j :=
  Real.iSup_le (fun i => le_ciSup (Finite.bddAbove_range f) i.succ) (Real.iSup_nonneg hf)

theorem fin_place_le_of_inf_place_lem (w : InfinitePlace K) {n : ℕ} (x : Fin n → K) : 0 ≤ infiniteNorm w x :=
  Real.iSup_nonneg fun _ => apply_nonneg w _

theorem inf_place_le_of_fin_place_lem_6 (v : FinitePlace K) {n : ℕ} (x : Fin n → K) : 0 ≤ finiteNorm v x :=
  Real.iSup_nonneg fun _ => apply_nonneg v _

theorem witt_subspace_le_of_inf_place_lem_46 (w : InfinitePlace K) {n : ℕ} (x : Fin n → K) :
    infiniteNorm w x ≤ infiniteNorm w (Fin.cons 1 x : Fin (n + 1) → K) := by
  have h := witt_subspace_le_lem_808 (fun j => w ((Fin.cons 1 x : Fin (n + 1) → K) j))
    (fun _ => apply_nonneg w _)
  unfold infiniteNorm
  simpa only [Fin.cons_succ] using h

theorem witt_subspace_le_of_fin_place_lem_92 (v : FinitePlace K) {n : ℕ} (x : Fin n → K) :
    finiteNorm v x ≤ finiteNorm v (Fin.cons 1 x : Fin (n + 1) → K) := by
  have h := witt_subspace_le_lem_808 (fun j => v ((Fin.cons 1 x : Fin (n + 1) → K) j))
    (fun _ => apply_nonneg v _)
  unfold finiteNorm
  simpa only [Fin.cons_succ] using h

omit [NumberField K] in
private theorem witt_subspace_le_of_inf_place_lem_8 (w : InfinitePlace K) {n : ℕ} (x : Fin n → K) :
    1 ≤ infiniteNorm w (Fin.cons 1 x : Fin (n + 1) → K) := by
  have h := le_ciSup (Finite.bddAbove_range (fun j => w ((Fin.cons 1 x : Fin (n + 1) → K) j))) 0
  unfold infiniteNorm
  simpa only [Fin.cons_zero, map_one] using h

private theorem witt_subspace_le_of_fin_place_lem_8 (v : FinitePlace K) {n : ℕ} (x : Fin n → K) :
    1 ≤ finiteNorm v (Fin.cons 1 x : Fin (n + 1) → K) := by
  have h := le_ciSup (Finite.bddAbove_range (fun j => v ((Fin.cons 1 x : Fin (n + 1) → K) j))) 0
  unfold finiteNorm
  simpa only [Fin.cons_zero, map_one] using h

theorem fin_place_eq_lem_2 {n : ℕ} (x : Fin n → K) :
    (fun v : FinitePlace K => finiteNorm v (Fin.cons 1 x : Fin (n + 1) → K)).HasFiniteMulSupport := by
  have hfin : (⋃ i : Fin n, {v : FinitePlace K | x i ≠ 0 ∧ v (x i) ≠ 1}).Finite := by
    refine Set.finite_iUnion fun i => ?_
    by_cases hi : x i = 0
    · simp [hi]
    · exact (FinitePlace.hasFiniteMulSupport hi).subset fun v core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15176.2
  refine hfin.subset fun v core_arithmetic_eq_lem_15176 => ?_
  by_contra hno
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_and, not_not] at hno
  apply core_arithmetic_eq_lem_15176
  refine le_antisymm ?_ (witt_subspace_le_of_fin_place_lem_8 v x)
  unfold finiteNorm
  refine Real.iSup_le (fun j => ?_) zero_le_one
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
  · simp only [Fin.cons_zero, map_one, le_refl]
  · rw [Fin.cons_succ]
    by_cases hi : x i = 0
    · simp [hi]
    · exact (hno i hi).le

theorem fin_place_finite_of_prod_lem {n : ℕ} (x : Fin n → K) :
    ∏ᶠ v : FinitePlace K, finiteNorm v x ≤ ∏ᶠ v : FinitePlace K, finiteNorm v (Fin.cons 1 x : Fin (n + 1) →
        K) := by
  by_cases hf : (fun v : FinitePlace K => finiteNorm v x).HasFiniteMulSupport
  · exact finprod_le_finprod₀ hf (fun v => inf_place_le_of_fin_place_lem_6 v x) (fin_place_eq_lem_2 x)
      fun v => witt_subspace_le_of_fin_place_lem_92 v x
  · rw [finprod_of_not_hasFiniteMulSupport hf]
    exact one_le_finprod fun v => witt_subspace_le_of_fin_place_lem_8 v x

theorem witt_subspace_le_lem_926 {n : ℕ} (x : Fin n → K) : 0 ≤ relativeLogHeight x :=
  mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (fin_place_le_of_inf_place_lem w x) _)
    (finprod_nonneg fun v => inf_place_le_of_fin_place_lem_6 v x)

private theorem inf_place_prod_le_lem {n : ℕ} (x : Fin n → K) : 1 ≤ relativeLogHeight (Fin.cons 1 x : Fin (n + 1) →
    K) :=
  one_le_mul_of_one_le_of_one_le (Finset.one_le_prod₀ fun w _ => one_le_pow₀ (witt_subspace_le_of_inf_place_lem_8 w x))
    (one_le_finprod fun v => witt_subspace_le_of_fin_place_lem_8 v x)

theorem witt_subspace_le_lem_746 {n : ℕ} (x : Fin n → K) : relativeLogHeight x ≤ relativeLogHeight (Fin.cons 1 x : Fin (n + 1) →
    K) :=
  mul_le_mul
    (Finset.prod_le_prod₀ (fun w _ => pow_nonneg (fin_place_le_of_inf_place_lem w x) _)
      fun w _ => pow_le_pow_left₀ (fin_place_le_of_inf_place_lem w x) (witt_subspace_le_of_inf_place_lem_46 w x) _)
    (fin_place_finite_of_prod_lem x) (finprod_nonneg fun v => inf_place_le_of_fin_place_lem_6 v x)
    (Finset.prod_nonneg fun w _ => pow_nonneg (fin_place_le_of_inf_place_lem w _) _)

private theorem witt_subspace_le_lem_472 {n : ℕ} (l : Fin n → K) : 0 ≤ formHeight l :=
  div_nonneg (Real.log_nonneg (inf_place_prod_le_lem l)) (Nat.cast_nonneg _)

theorem log_abs_le_lem_78 {n : ℕ} (l : Fin n → K) : affineHeight l ≤ formHeight l := by
  unfold formHeight affineHeight
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rcases (witt_subspace_le_lem_926 l).eq_or_lt with h | h
  · rw [← h, Real.log_zero]
    exact Real.log_nonneg (inf_place_prod_le_lem l)
  · exact Real.log_le_log h (witt_subspace_le_lem_746 l)

theorem discr_log_eq_lem : FinPlaceDiscrLogStruct := by
  intro K _ _ n R L T
  refine ⟨Real.iSup_nonneg fun r => witt_subspace_le_lem_472 (L r), ?_, ?_,
    fun r => (log_abs_le_lem_78 (L r)).trans (by
      unfold listHeight
      exact le_ciSup (Finite.bddAbove_range fun r => formHeight (L r)) r)⟩
  · refine Real.log_nonneg ?_
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  · refine Real.log_nonneg (Finset.one_le_prod₀ fun v _ => ?_)
    exact Nat.one_le_cast.mpr
      (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot))

end ExplicitBounds.WittSubspaceNs696
