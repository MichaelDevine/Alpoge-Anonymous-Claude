module
public import Proofs.ArtinGalois.MatrixLinearNs1138ArtinGaloisEq

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.MatrixLinearNs1138
open Arithmetic2.CompleteVarieties Arithmetic2.CompleteVarieties.SchemesCurvesPointsNs Arithmetic2.V Module

variable {k : Type} [Field k] {V : SchemesCurvesPointsNs k}

variable (A : V.SchemesCurvesNs8)

private theorem finrank_prod_eq_lem_12 {ι : Type} (t : Finset ι) (m : ι → ℕ) (g : ι → V.K)
    (hg : ∀ j ∈ t, A.AbelianHeightsNs520 (m j) (g j)) : A.AbelianHeightsNs520 (∑ j ∈ t, m j) (∏ j ∈ t, g j) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro x
    simpa using schemes_curves_eq_lem_3922 x (1 : k)
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact artin_galois_prop_lem_1826 A (hg a (Finset.mem_insert_self a t))
      (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))

theorem core_arithmetic_exists_lem_884 (m : Fin V.dim → ℕ) (s s' : Fin V.dim → V.K)
    (h : ∀ i, A.AbelianHeightsNs520 (m i) (s i) ∧ A.AbelianHeightsNs520 (m i) (s' i) ∧ s' i ≠ 0)
    (hind : AlgebraicIndependent k fun i => s i / s' i) {m₀ : ℕ} (hm₀ : 0 < m₀) {f₀ : V.K} (hf₀ : f₀ ≠ 0)
    (hs₀ : A.AbelianHeightsNs520 m₀ f₀) : ∃ m σ, A.IsCoreArithmeticNeZeroPred6 m σ := by
  classical
  have hs' : ∀ j, s' j ≠ 0 := fun j => (h j).2.2
  have h_step_hyp_41162 : f₀ * ∏ j, s' j ≠ 0 := mul_ne_zero hf₀ (Finset.prod_ne_zero_iff.mpr fun j _ => hs' j)
  refine ⟨m₀ + ∑ j, m j, Fin.cases (f₀ * ∏ j, s' j) (fun i => s i / s' i * (f₀ * ∏ j, s' j)),
    ?_, ?_, ?_, ?_⟩
  · exact Nat.add_pos_left hm₀ _
  · simpa using h_step_hyp_41162
  · intro l
    refine Fin.cases ?_ (fun i => ?_) l
    · simpa using artin_galois_prop_lem_1826 A hs₀ (finrank_prod_eq_lem_12 A Finset.univ m s' fun j _ => (h j).2.1)
    · have hi := Finset.mem_univ i
      have heq : s i / s' i * (f₀ * ∏ j, s' j) = f₀ * (s i * ∏ j ∈ Finset.univ.erase i, s' j) := by
        rw [← Finset.mul_prod_erase _ s' hi]
        field_simp [hs' i]
      have IsPolyCoeffNatDegLePred6 : m₀ + (m i + ∑ j ∈ Finset.univ.erase i, m j) = m₀ + ∑ j, m j := by
        rw [Finset.add_sum_erase _ m hi]
      simp only [Fin.cases_succ]
      rw [heq, ← IsPolyCoeffNatDegLePred6]
      exact artin_galois_prop_lem_1826 A hs₀ (artin_galois_prop_lem_1826 A (h i).1
        (finrank_prod_eq_lem_12 A _ m s' fun j _ => (h j).2.1))
  · convert hind using 2 with l
    simp only [Fin.cases_succ, Fin.cases_zero]
    exact mul_div_cancel_right₀ _ h_step_hyp_41162

end Arithmetic2.CompleteVarieties.MatrixLinearNs1138
