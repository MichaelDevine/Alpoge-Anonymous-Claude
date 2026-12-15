module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart77

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative.ConvexMeasureNs2088
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

theorem convex_measure_ne_of_card_lem {Γ Δ Θ ρ : Type} [Fintype Γ] [Fintype Δ] [Fintype ρ] [Nonempty ρ] [DecidableEq ρ]
    {W : towerBound → Γ} {X : towerBound → Δ} {Z : towerBound → Θ} (hW : Loc W) (hX : MatrixLinearNs1134 X) (hi : Indep X W) (IsConvexMeasureExistsPred82 : IsConvexMeasureEqPred184 Z W)
    (G : Γ → Δ → ρ) {τ : ℝ}
    (hG : ∀ (w : Γ) (S : Finset ρ), ((Finset.univ.filter fun x => G w x ∈ S).card : ℝ) / Fintype.card Δ ≤
      (S.card : ℝ) / Fintype.card ρ + τ) :
    ∃ E : towerBound → ρ, MatrixLinearNs1134 E ∧ Indep E Z ∧ card_abs_prod_le_lem (fun o => E o ≠ G (W o) (X o)) ≤ τ := by
  classical
  have h_step_hyp_45868 : Loc Z := by
    obtain ⟨I, hI⟩ := hW
    exact ⟨I, fun x y h => IsConvexMeasureExistsPred82 x y (hI h)⟩
  have hV : Loc fun o => G (W o) (X o) := ConvexMeasureNs72.convex_measure_eq_lem_6678 hW hX.1 G
  refine ConvexMeasureNs72.convex_measure_ne_lem_80 h_step_hyp_45868 hV fun A => ?_
  have key : ∀ w : Γ, card_abs_prod_le_lem (fun o => (Z o, G (W o) (X o)) ∈ A ∧ W o = w) ≤
      (𝔼 c : ρ, card_abs_prod_le_lem fun o => (Z o, c) ∈ A ∧ W o = w) + τ * card_abs_prod_le_lem (fun o => W o = w) := by
    intro w
    by_cases hw : ∃ o, W o = w
    · obtain ⟨h_eq_hyp_7248, h_step_hyp_55278⟩ := hw
      set S : Finset ρ := Finset.univ.filter fun r => (Z h_eq_hyp_7248, r) ∈ A with hS
      have hz : ∀ o, W o = w → Z o = Z h_eq_hyp_7248 := fun o ho => IsConvexMeasureExistsPred82 o h_eq_hyp_7248 (ho.trans h_step_hyp_55278.symm)
      have h1 : card_abs_prod_le_lem (fun o => (Z o, G (W o) (X o)) ∈ A ∧ W o = w) =
          card_abs_prod_le_lem (fun o => G w (X o) ∈ S ∧ W o = w) := by
        apply ConvexMeasureNs72.convex_measure_eq_zero_lem_322
        intro o
        constructor
        · rintro ⟨h, h'⟩
          refine ⟨?_, h'⟩
          simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hz o h', ← h']
          exact h
        · rintro ⟨h, h'⟩
          refine ⟨?_, h'⟩
          simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at h
          rw [hz o h', h']
          exact h
      have h2 : card_abs_prod_le_lem (fun o => G w (X o) ∈ S ∧ W o = w) =
          card_abs_prod_le_lem (fun o => G w (X o) ∈ S) * card_abs_prod_le_lem (fun o => W o = w) :=
        ConvexMeasureNs72.convex_measure_eq_lem_6438 hi (fun x => G w x ∈ S) w
      have h3 : card_abs_prod_le_lem (fun o => G w (X o) ∈ S) =
          ((Finset.univ.filter fun x => G w x ∈ S).card : ℝ) / Fintype.card Δ := by
        rw [ConvexMeasureNs72.convex_measure_eq_lem_3454 hX (fun x => G w x ∈ S), Fintype.expect_eq_sum_div_card]
        congr 1
        convert Finset.sum_boole (R := ℝ) (fun i => G w i ∈ S) Finset.univ using 1
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : G w i ∈ S <;> simp [h]
      have h4 : ∀ c : ρ, card_abs_prod_le_lem (fun o => (Z o, c) ∈ A ∧ W o = w) =
          if c ∈ S then card_abs_prod_le_lem (fun o => W o = w) else 0 := by
        intro c
        by_cases hc : c ∈ S
        · simp only [hc, ↓reduceIte]
          apply ConvexMeasureNs72.convex_measure_eq_zero_lem_322
          intro o
          simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hc
          constructor
          · exact fun h => h.2
          · intro h
            exact ⟨by rw [hz o h]; exact hc, h⟩
        · simp only [hc, ↓reduceIte]
          apply ConvexMeasureNs72.abs_eq_zero_lem_78
          rintro o ⟨h, h'⟩
          apply hc
          simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hz o h']
          exact h
      have h5 : (𝔼 c : ρ, card_abs_prod_le_lem fun o => (Z o, c) ∈ A ∧ W o = w) =
          (S.card : ℝ) / Fintype.card ρ * card_abs_prod_le_lem (fun o => W o = w) := by
        simp_rw [h4]
        rw [Fintype.expect_eq_sum_div_card, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          nsmul_eq_mul]
        ring
      rw [h1, h2, h3, h5]
      have hp := ConvexMeasureNs72.convex_measure_le_lem_3616 (fun o => W o = w)
      calc ((Finset.univ.filter fun x => G w x ∈ S).card : ℝ) / Fintype.card Δ * card_abs_prod_le_lem (fun o => W o = w)
          ≤ ((S.card : ℝ) / Fintype.card ρ + τ) * card_abs_prod_le_lem (fun o => W o = w) :=
            mul_le_mul_of_nonneg_right (hG w S) hp
        _ = (S.card : ℝ) / Fintype.card ρ * card_abs_prod_le_lem (fun o => W o = w) + τ * card_abs_prod_le_lem (fun o => W o = w) := by ring
    · push Not at hw
      have e1 : card_abs_prod_le_lem (fun o => (Z o, G (W o) (X o)) ∈ A ∧ W o = w) = 0 :=
        ConvexMeasureNs72.abs_eq_zero_lem_78 fun o h => hw o h.2
      have e2 : ∀ c : ρ, card_abs_prod_le_lem (fun o => (Z o, c) ∈ A ∧ W o = w) = 0 := fun c =>
        ConvexMeasureNs72.abs_eq_zero_lem_78 fun o h => hw o h.2
      have matrix_linear_eq_lem_9940 : card_abs_prod_le_lem (fun o => W o = w) = 0 := ConvexMeasureNs72.abs_eq_zero_lem_78 hw
      simp [e1, e2, matrix_linear_eq_lem_9940]
  have h_step_hyp_29580 : Loc fun o => (Z o, G (W o) (X o)) ∈ A := ConvexMeasureNs72.convex_measure_eq_lem_6678 h_step_hyp_45868 hV fun a b => (a, b) ∈ A
  have h_step_hyp_4606 : ∀ c : ρ, Loc fun o => (Z o, c) ∈ A := fun c =>
    ConvexMeasureNs72.convex_measure_eq_lem_6678 h_step_hyp_45868 (ConvexMeasureNs72.measurable_abs_eq_lem_2 c) fun a b => (a, b) ∈ A
  rw [ConvexMeasureNs72.sum_mem_lem_1402 h_step_hyp_29580 hW (s := Finset.univ) (fun _ => Finset.mem_univ _)]
  have hC : ∀ c : ρ, card_abs_prod_le_lem (fun o => (Z o, c) ∈ A) = ∑ w, card_abs_prod_le_lem (fun o => (Z o, c) ∈ A ∧ W o = w) := fun c =>
    ConvexMeasureNs72.sum_mem_lem_1402 (h_step_hyp_4606 c) hW (fun _ => Finset.mem_univ _)
  have matrix_linear_le_lem_796 : ∑ w, card_abs_prod_le_lem (fun o => W o = w) = 1 := by
    have h := ConvexMeasureNs72.sum_mem_lem_1402 (A := fun _ => True) (ConvexMeasureNs72.measurable_abs_eq_lem_2 True) hW (s := Finset.univ)
      (fun _ => Finset.mem_univ _)
    rw [ConvexMeasureNs72.convex_measure_le_lem_2948] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro w _
    apply ConvexMeasureNs72.convex_measure_eq_zero_lem_322
    intro o
    simp
  calc ∑ w, card_abs_prod_le_lem (fun o => (Z o, G (W o) (X o)) ∈ A ∧ W o = w)
      ≤ ∑ w, ((𝔼 c : ρ, card_abs_prod_le_lem fun o => (Z o, c) ∈ A ∧ W o = w) + τ * card_abs_prod_le_lem (fun o => W o = w)) :=
        Finset.sum_le_sum fun w _ => key w
    _ = (𝔼 c : ρ, card_abs_prod_le_lem fun o => (Z o, c) ∈ A) + τ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, matrix_linear_le_lem_796, mul_one]
        congr 1
        simp_rw [hC]
        rw [Finset.expect_sum_comm]

end AnalyticZeroFree.Field.Quantitative.ConvexMeasureNs2088
