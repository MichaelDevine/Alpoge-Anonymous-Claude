module
public import Proofs.WittSubspace.WittSubspaceNs32PrimeEqPred126

public section

namespace Arithmetic2.CurveReduction.WittSubspaceNs32

variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A]

private theorem matrix_linear_mem_lem_2734 (F : CoreArithmeticNs1146 k A) (n : ℕ) (z : ℤ) :
    (z : A) ∈ F.level n := by
  have hz : (z : A) = (z : k) • (1 : A) := by simp [Algebra.smul_def]
  rw [hz]
  exact F.mono (Nat.zero_le n) (Submodule.smul_mem _ _ F.one_mem)

private theorem sum_prod_mem_of_abs_lem_2 (F : CoreArithmeticNs1146 k A) (m : ℕ) (a : A)
    (ha : a ∈ F.level m) : ∀ j : ℕ, a ^ j ∈ F.level (j * m)
  | 0 => by simpa using F.one_mem
  | j + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact F.mul_mem (sum_prod_mem_of_abs_lem_2 F m a ha j) ha

private theorem sum_prod_mem_lem_46 (F : CoreArithmeticNs1146 k A) {α : Type} (s : Finset α)
    (f : α → A) (e : α → ℕ) (h : ∀ i ∈ s, f i ∈ F.level (e i)) :
    ∏ i ∈ s, f i ∈ F.level (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using F.one_mem
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact F.mul_mem (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem matrix_linear_eq_lem_4558 : SumProdStruct8 := fun _ _ _ _ _ F =>
  ⟨matrix_linear_mem_lem_2734 F, fun m j a ha => sum_prod_mem_of_abs_lem_2 F m a ha j,
    fun _ s f e h => sum_prod_mem_lem_46 F s f e h⟩

end Arithmetic2.CurveReduction.WittSubspaceNs32
