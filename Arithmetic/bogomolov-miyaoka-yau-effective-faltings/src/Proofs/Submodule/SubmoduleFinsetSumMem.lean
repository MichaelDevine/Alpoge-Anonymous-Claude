module
public import Proofs.WittVector.WittNumberFieldPlace9

public section

namespace aux_sym_5167.aux_sym_3096.AuxNs150

variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A]

private theorem aux_mem_lem_2690 (F : AuxNs2057 k A) (n : ℕ) (z : ℤ) :
    (z : A) ∈ F.level n := by
  have hz : (z : A) = (z : k) • (1 : A) := by simp [Algebra.smul_def]
  rw [hz]
  exact F.mono (Nat.zero_le n) (Submodule.smul_mem _ _ F.one_mem)

private theorem aux_mem_lem_2764 (F : AuxNs2057 k A) (m : ℕ) (a : A)
    (ha : a ∈ F.level m) : ∀ j : ℕ, a ^ j ∈ F.level (j * m)
  | 0 => by simpa using F.one_mem
  | j + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact F.mul_mem (aux_mem_lem_2764 F m a ha j) ha

private theorem sum_prod_mem_of_finset_lem_10 (F : AuxNs2057 k A) {α : Type} (s : Finset α)
    (f : α → A) (e : α → ℕ) (h : ∀ i ∈ s, f i ∈ F.level (e i)) :
    ∏ i ∈ s, f i ∈ F.level (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using F.one_mem
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact F.mul_mem (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem aux_lem_10888 : finsetSumProdDef_3 := fun _ _ _ _ _ F =>
  ⟨aux_mem_lem_2690 F, fun m j a ha => aux_mem_lem_2764 F m a ha j,
    fun _ s f e h => sum_prod_mem_of_finset_lem_10 F s f e h⟩

end aux_sym_5167.aux_sym_3096.AuxNs150
