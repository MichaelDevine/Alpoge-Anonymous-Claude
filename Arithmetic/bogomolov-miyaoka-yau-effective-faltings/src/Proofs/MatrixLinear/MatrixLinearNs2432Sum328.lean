import Proofs.ArtinGalois.PairBirational
import Proofs.MatrixLinear.MatrixLinearNs2432MatrixLinearEq

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Pair.MatrixLinearNs2432

open Module
open scoped NNReal

variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ}

def sumDef_328 (j : V ≃+ V') (e : Fin r → V) : Fin (r + r) → V × V' :=
  Fin.append (fun i => (e i, 0)) (fun i => (0, (j ∘ e) i))

theorem sum_eq_lem_2346 (j : V ≃+ V') (e : Fin r → V) (a : Fin (r + r) → Ω) :
    ∑ i, a i • sumDef_328 j e i =
      (∑ i, a (Fin.castAdd r i) • e i, ∑ i, a (Fin.natAdd r i) • (j ∘ e) i) := by
  rw [Fin.sum_univ_add]
  ext <;> simp only [sumDef_328, Fin.append_left, Fin.append_right, Prod.fst_sum, Prod.snd_sum, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, Finset.sum_const_zero, add_zero, zero_add]

theorem sum_eq_lem_1380 (j : V ≃+ V') (e : Fin r → V) (x y : Fin r → Ω) :
    ∑ i, Fin.append x y i • sumDef_328 j e i = (∑ i, x i • e i, ∑ i, y i • (j ∘ e) i) := by
  rw [sum_eq_lem_2346]
  simp only [Fin.append_left, Fin.append_right]

theorem lin_indep_prop_lem_22 {j : V ≃+ V'} {e : Fin r → V} (he : LinearIndependent Ω e)
    (h_le_hyp_13486 : LinearIndependent Ω (j ∘ e)) : LinearIndependent Ω (sumDef_328 j e) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  rw [sum_eq_lem_2346] at ha
  have h1 := Fintype.linearIndependent_iff.mp he _ (congrArg Prod.fst ha)
  have h2 := Fintype.linearIndependent_iff.mp h_le_hyp_13486 _ (congrArg Prod.snd ha)
  intro i
  induction i using Fin.addCases with
  | left i => exact h1 i
  | right i => exact h2 i

theorem submodule_eq_lem_268 (j : V ≃+ V') (e : Fin r → V) :
    Submodule.span Ω (Set.range (sumDef_328 j e)) = both Ω j e := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left i =>
      simp only [sumDef_328, Fin.append_left]
      exact Submodule.mem_prod.mpr ⟨Submodule.subset_span ⟨i, rfl⟩, Submodule.zero_mem _⟩
    | right i =>
      simp only [sumDef_328, Fin.append_right]
      exact Submodule.mem_prod.mpr ⟨Submodule.zero_mem _, Submodule.subset_span ⟨i, rfl⟩⟩
  · rintro ⟨v, w⟩ hvw
    obtain ⟨core_arithmetic_eq_lem_15176, hw⟩ := Submodule.mem_prod.mp hvw
    obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp core_arithmetic_eq_lem_15176
    obtain ⟨y, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hw
    rw [← sum_eq_lem_1380]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem finrank_eq_of_lin_indep_lem_4 {j : V ≃+ V'} {e : Fin r → V} (he : LinearIndependent Ω e)
    (h_le_hyp_13486 : LinearIndependent Ω (j ∘ e)) : finrank Ω (both Ω j e) = r + r := by
  rw [← submodule_eq_lem_268, finrank_span_eq_card (lin_indep_prop_lem_22 he h_le_hyp_13486), Fintype.card_fin]

theorem matrix_linear_eq_lem_5114 {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {ν' : V' → ℝ≥0} {j : V ≃+ V'}
    {e : Fin r → V} (h : MatrixLinearNs1310 b ν e) (h' : MatrixLinearNs1310 b ν' (j ∘ e)) :
    MatrixLinearNs1310 b (fun p : V × V' => ν p.1 ⊔ ν' p.2) (sumDef_328 j e) := by
  intro a
  rw [sum_eq_lem_2346]
  simp only
  rw [h, h']
  apply le_antisymm
  · apply sup_le <;> apply Finset.sup_le <;> intro i _
    · exact Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ (Fin.castAdd r i))
    · exact Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ (Fin.natAdd r i))
  · apply Finset.sup_le
    intro i _
    induction i using Fin.addCases with
    | left i =>
      exact le_sup_of_le_left (Finset.le_sup (f := fun i => b (a (Fin.castAdd r i))) (Finset.mem_univ i))
    | right i =>
      exact le_sup_of_le_right (Finset.le_sup (f := fun i => b (a (Fin.natAdd r i))) (Finset.mem_univ i))

end Arithmetic2.CoreArithmeticNs3662.Pair.MatrixLinearNs2432
