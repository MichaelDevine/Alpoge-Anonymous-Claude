module
public import Proofs.Measure.MeasureGaloisNumberFieldNonempty6

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace aux_sym_9833.Field.AuxNs305.AuxNs6485
open aux_sym_4249 aux_sym_4249.aux_sym_1256

theorem le_of_finset_card_lem_4 {Γ Δ Θ ρ : Type} [Fintype Γ] [Fintype Δ] [Fintype ρ] [Nonempty ρ] [DecidableEq ρ]
    {W : aux_sym_1797 → Γ} {X : aux_sym_1797 → Δ} {Z : aux_sym_1797 → Θ} (hW : Loc W) (hX : AuxNs2909 X) (hi : Indep X W) (aux_sym_5944 : auxDef_10189 Z W)
    (G : Γ → Δ → ρ) {τ : ℝ}
    (hG : ∀ (w : Γ) (S : Finset ρ), ((Finset.univ.filter fun x => G w x ∈ S).card : ℝ) / Fintype.card Δ ≤
      (S.card : ℝ) / Fintype.card ρ + τ) :
    ∃ E : aux_sym_1797 → ρ, AuxNs2909 E ∧ Indep E Z ∧ aux_sym_297 (fun o => E o ≠ G (W o) (X o)) ≤ τ := by
  classical
  have h_step_40506 : Loc Z := by
    obtain ⟨I, hI⟩ := hW
    exact ⟨I, fun x y h => aux_sym_5944 x y (hI h)⟩
  have hV : Loc fun o => G (W o) (X o) := AuxNs325.aux_sym_9630 hW hX.1 G
  refine AuxNs325.aux_lem_21860 h_step_40506 hV fun A => ?_
  have key : ∀ w : Γ, aux_sym_297 (fun o => (Z o, G (W o) (X o)) ∈ A ∧ W o = w) ≤
      (𝔼 c : ρ, aux_sym_297 fun o => (Z o, c) ∈ A ∧ W o = w) + τ * aux_sym_297 (fun o => W o = w) := by
    intro w
    by_cases hw : ∃ o, W o = w
    · obtain ⟨h_step_41578, h_step_48948⟩ := hw
      set S : Finset ρ := Finset.univ.filter fun r => (Z h_step_41578, r) ∈ A with hS
      have hz : ∀ o, W o = w → Z o = Z h_step_41578 := fun o ho => aux_sym_5944 o h_step_41578 (ho.trans h_step_48948.symm)
      have h1 : aux_sym_297 (fun o => (Z o, G (W o) (X o)) ∈ A ∧ W o = w) =
          aux_sym_297 (fun o => G w (X o) ∈ S ∧ W o = w) := by
        apply AuxNs325.aux_eq_lem_4678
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
      have h2 : aux_sym_297 (fun o => G w (X o) ∈ S ∧ W o = w) =
          aux_sym_297 (fun o => G w (X o) ∈ S) * aux_sym_297 (fun o => W o = w) :=
        AuxNs325.aux_eq_lem_13949 hi (fun x => G w x ∈ S) w
      have h3 : aux_sym_297 (fun o => G w (X o) ∈ S) =
          ((Finset.univ.filter fun x => G w x ∈ S).card : ℝ) / Fintype.card Δ := by
        rw [AuxNs325.aux_eq_lem_7618 hX (fun x => G w x ∈ S), Fintype.expect_eq_sum_div_card]
        congr 1
        convert Finset.sum_boole (R := ℝ) (fun i => G w i ∈ S) Finset.univ using 1
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : G w i ∈ S <;> simp [h]
      have h4 : ∀ c : ρ, aux_sym_297 (fun o => (Z o, c) ∈ A ∧ W o = w) =
          if c ∈ S then aux_sym_297 (fun o => W o = w) else 0 := by
        intro c
        by_cases hc : c ∈ S
        · simp only [hc, ↓reduceIte]
          apply AuxNs325.aux_eq_lem_4678
          intro o
          simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hc
          constructor
          · exact fun h => h.2
          · intro h
            exact ⟨by rw [hz o h]; exact hc, h⟩
        · simp only [hc, ↓reduceIte]
          apply AuxNs325.aux_eq_zero_lem_490
          rintro o ⟨h, h'⟩
          apply hc
          simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hz o h']
          exact h
      have h5 : (𝔼 c : ρ, aux_sym_297 fun o => (Z o, c) ∈ A ∧ W o = w) =
          (S.card : ℝ) / Fintype.card ρ * aux_sym_297 (fun o => W o = w) := by
        simp_rw [h4]
        rw [Fintype.expect_eq_sum_div_card, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          nsmul_eq_mul]
        ring
      rw [h1, h2, h3, h5]
      have hp := AuxNs325.aux_sym_9130 (fun o => W o = w)
      calc ((Finset.univ.filter fun x => G w x ∈ S).card : ℝ) / Fintype.card Δ * aux_sym_297 (fun o => W o = w)
          ≤ ((S.card : ℝ) / Fintype.card ρ + τ) * aux_sym_297 (fun o => W o = w) :=
            mul_le_mul_of_nonneg_right (hG w S) hp
        _ = (S.card : ℝ) / Fintype.card ρ * aux_sym_297 (fun o => W o = w) + τ * aux_sym_297 (fun o => W o = w) := by ring
    · push Not at hw
      have e1 : aux_sym_297 (fun o => (Z o, G (W o) (X o)) ∈ A ∧ W o = w) = 0 :=
        AuxNs325.aux_eq_zero_lem_490 fun o h => hw o h.2
      have e2 : ∀ c : ρ, aux_sym_297 (fun o => (Z o, c) ∈ A ∧ W o = w) = 0 := fun c =>
        AuxNs325.aux_eq_zero_lem_490 fun o h => hw o h.2
      have aux_sym_7858 : aux_sym_297 (fun o => W o = w) = 0 := AuxNs325.aux_eq_zero_lem_490 hw
      simp [e1, e2, aux_sym_7858]
  have h_step_26137 : Loc fun o => (Z o, G (W o) (X o)) ∈ A := AuxNs325.aux_sym_9630 h_step_40506 hV fun a b => (a, b) ∈ A
  have h_step_4041 : ∀ c : ρ, Loc fun o => (Z o, c) ∈ A := fun c =>
    AuxNs325.aux_sym_9630 h_step_40506 (AuxNs325.aux_lem_10750 c) fun a b => (a, b) ∈ A
  rw [AuxNs325.sum_eq_of_finset_lem_107 h_step_26137 hW (s := Finset.univ) (fun _ => Finset.mem_univ _)]
  have hC : ∀ c : ρ, aux_sym_297 (fun o => (Z o, c) ∈ A) = ∑ w, aux_sym_297 (fun o => (Z o, c) ∈ A ∧ W o = w) := fun c =>
    AuxNs325.sum_eq_of_finset_lem_107 (h_step_4041 c) hW (fun _ => Finset.mem_univ _)
  have aux_sym_3753 : ∑ w, aux_sym_297 (fun o => W o = w) = 1 := by
    have h := AuxNs325.sum_eq_of_finset_lem_107 (A := fun _ => True) (AuxNs325.aux_lem_10750 True) hW (s := Finset.univ)
      (fun _ => Finset.mem_univ _)
    rw [AuxNs325.aux_eq_lem_11241] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro w _
    apply AuxNs325.aux_eq_lem_4678
    intro o
    simp
  calc ∑ w, aux_sym_297 (fun o => (Z o, G (W o) (X o)) ∈ A ∧ W o = w)
      ≤ ∑ w, ((𝔼 c : ρ, aux_sym_297 fun o => (Z o, c) ∈ A ∧ W o = w) + τ * aux_sym_297 (fun o => W o = w)) :=
        Finset.sum_le_sum fun w _ => key w
    _ = (𝔼 c : ρ, aux_sym_297 fun o => (Z o, c) ∈ A) + τ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, aux_sym_3753, mul_one]
        congr 1
        simp_rw [hC]
        rw [Finset.expect_sum_comm]

end aux_sym_9833.Field.AuxNs305.AuxNs6485
