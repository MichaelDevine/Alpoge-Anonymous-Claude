module
public import Proofs.MatrixLinear.Subspace2FinrankExpNorm

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

variable {K : Type} [Field K] [NumberField K]

theorem witt_subspace_le_lem_674 {n : ℕ} (x : Fin n → K) (i₀ : Fin n) (h1 : x i₀ = 1) : 1 ≤ relativeLogHeight x := by
  unfold relativeLogHeight
  have hI : ∀ w : InfinitePlace K, 1 ≤ infiniteNorm w x := fun w => by
    unfold infiniteNorm
    exact le_ciSup_of_le (Finite.bddAbove_range fun i => w (x i)) i₀ (by rw [h1, map_one])
  have hF : ∀ v : FinitePlace K, 1 ≤ finiteNorm v x := fun v => by
    unfold finiteNorm
    exact le_ciSup_of_le (Finite.bddAbove_range fun i => v (x i)) i₀ (by rw [h1, map_one])
  exact one_le_mul_of_one_le_of_one_le
    (Finset.one_le_prod₀ fun w _ => one_le_pow₀ (hI w)) (one_le_finprod hF)

theorem witt_subspace_le_lem_472 {n : ℕ} (α : Fin n → K) : 0 ≤ formHeight α := by
  unfold formHeight affineHeight
  exact div_nonneg (Real.log_nonneg (witt_subspace_le_lem_674 _ 0 (by simp))) (Nat.cast_nonneg _)

theorem discr_abs_le_lem_22 : 0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero (K := K))
  rw [← Int.cast_abs]
  exact_mod_cast h

theorem witt_subspace_le_lem_596 {n : ℕ} (x : Fin n → ℤ) (hx : x ≠ 0) : 1 ≤ absDef_380 x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have h1 : (1 : ℝ) ≤ |(x i : ℝ)| := by
    have h : (1 : ℤ) ≤ |x i| := Int.one_le_abs hi
    rw [← Int.cast_abs]
    exact_mod_cast h
  unfold absDef_380
  exact le_ciSup_of_le (Finite.bddAbove_range fun i => |(x i : ℝ)|) i h1

theorem witt_subspace_eq_lem_3308 : AbsStruct104 :=
  ⟨fun F _ _ _ α => ⟨witt_subspace_le_lem_472 α, by
      unfold discrLogAbsDef_12
      linarith [discr_abs_le_lem_22 (K := F)]⟩,
    fun _ x hx => witt_subspace_le_lem_596 x hx⟩

end Arithmetic2.Roth.Subspace2
