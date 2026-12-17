module
public import Proofs.Finset.LogFinsetSumLe7

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261.LogFinsetNs7
open Finset Real
open scoped Classical

private lemma aux_le_lem_1654 {Ω : Type} (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.aux_sym_10912 E ≤ μ.aux_sym_10912 F := by
  unfold aux_sym_4778.aux_sym_10912
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)

private lemma aux_le_lem_10016 {Ω : Type} (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) (E : Ω → Prop) : 0 ≤ μ.aux_sym_10912 E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

theorem log_sum_le_lem_67 (aux_sym_8186 : logDef_2) {Ω δ γ : Type} (μ : aux_sym_4778 Ω) (Z V : Ω → ℤ) (c : Ω → δ) (W : Ω → γ)
    (hμ : μ.sumDef_69) (aux_sym_6395 : μ.auxDef_4843 W (fun ω => (c ω, Z ω + V ω))) (ρ : ℝ) (t q : δ → ℝ)
    (aux_sym_9449 : ∀ l, 0 < t l) (aux_sym_799 : ∀ l, t l < 1) (aux_sym_2439 : ∀ l, 0 < q l) (aux_sym_1386 : ∀ l, q l < 1) :
    μ.auxDef_13926 (fun ω => ρ < (Z ω : ℝ)) W ≤ ∑ l ∈ μ.supp.image c,
      ((μ.aux_sym_10912 fun ω => c ω = l ∧ ρ < (Z ω : ℝ) ∧ ¬ ρ < ((Z ω + V ω : ℤ) : ℝ)) * -Real.log (t l) +
        (μ.aux_sym_10912 fun ω => c ω = l) * -Real.log (1 - t l) +
        (μ.aux_sym_10912 fun ω => c ω = l ∧ ρ < (Z ω : ℝ)) * -Real.log (q l) +
        (μ.aux_sym_10912 fun ω => c ω = l ∧ ¬ ρ < (Z ω : ℝ) ∧ ρ < ((Z ω + V ω : ℤ) : ℝ)) * -Real.log (1 - q l)) := by
  let x : Ω → Prop := fun ω => ρ < (Z ω : ℝ)
  let Y : Ω → Prop × δ := fun ω => (ρ < ((Z ω + V ω : ℤ) : ℝ), c ω)
  let Q : Prop × δ → ℝ := fun y => if y.1 then q y.2 else t y.2
  have hQ : ∀ y, 0 < Q y ∧ Q y < 1 := by
    intro y; by_cases h : y.1 <;> simp [Q, h, aux_sym_9449, aux_sym_799, aux_sym_2439, aux_sym_1386]
  have hdet' : μ.auxDef_4843 W Y := by
    intro ω hω ω' h_step_22505 h
    have := aux_sym_6395 ω hω ω' h_step_22505 h
    simp only [Prod.mk.injEq] at this
    simp only [Y, this.1, this.2]
  have aux_sym_6716 : μ.auxDef_13926 x W ≤ μ.auxDef_13926 x Y := (aux_sym_8186 μ x Y W hμ).2.2.2.1 hdet'
  have aux_sym_7381 := LogFinsetNs9.log_sum_le_lem_38 μ hμ x Y Q hQ
  have hnl : ∀ y, 0 ≤ -Real.log (Q y) ∧ 0 ≤ -Real.log (1 - Q y) := by
    intro y
    have h1 := hQ y
    exact ⟨by linarith [Real.log_nonpos h1.1.le h1.2.le],
      by linarith [Real.log_nonpos (by linarith : 0 ≤ 1 - Q y) (by linarith : 1 - Q y ≤ 1)]⟩
  have step3 : ∑ y ∈ μ.supp.image Y, ((μ.aux_sym_10912 fun ω => x ω ∧ Y ω = y) * -Real.log (Q y) +
      (μ.aux_sym_10912 fun ω => ¬ x ω ∧ Y ω = y) * -Real.log (1 - Q y)) ≤
      ∑ y ∈ (Finset.univ : Finset Prop) ×ˢ μ.supp.image c, ((μ.aux_sym_10912 fun ω => x ω ∧ Y ω = y) * -Real.log (Q y) +
      (μ.aux_sym_10912 fun ω => ¬ x ω ∧ Y ω = y) * -Real.log (1 - Q y)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => ?_
    · intro y hy
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem c hω⟩
    · exact add_nonneg (mul_nonneg (aux_le_lem_10016 μ hμ _) (hnl y).1) (mul_nonneg (aux_le_lem_10016 μ hμ _) (hnl y).2)
  rw [Finset.sum_product_right] at step3
  calc μ.auxDef_13926 x W ≤ _ := aux_sym_6716.trans aux_sym_7381
    _ ≤ _ := by convert step3 using 3
    _ ≤ _ := by
      refine Finset.sum_le_sum fun l _ => ?_
      rw [Fintype.sum_Prop]
      have h_step_49029 : Q (True, l) = q l := by simp [Q]
      have hQF : Q (False, l) = t l := by simp [Q]
      rw [h_step_49029, hQF]
      have n1 := hnl (True, l)
      have aux_sym_6544 := hnl (False, l)
      rw [h_step_49029] at n1
      rw [hQF] at aux_sym_6544
      have e1 : (μ.aux_sym_10912 fun ω => x ω ∧ Y ω = (True, l)) ≤ μ.aux_sym_10912 fun ω => c ω = l ∧ ρ < (Z ω : ℝ) :=
        aux_le_lem_1654 μ hμ fun ω h => by
          simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_true] at h
          exact ⟨h.2.2, h.1⟩
      have e2 : (μ.aux_sym_10912 fun ω => ¬ x ω ∧ Y ω = (True, l)) ≤
          μ.aux_sym_10912 fun ω => c ω = l ∧ ¬ ρ < (Z ω : ℝ) ∧ ρ < ((Z ω + V ω : ℤ) : ℝ) :=
        aux_le_lem_1654 μ hμ fun ω h => by
          simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_true] at h
          exact ⟨h.2.2, h.1, h.2.1⟩
      have aux_sym_7858 : (μ.aux_sym_10912 fun ω => x ω ∧ Y ω = (False, l)) ≤
          μ.aux_sym_10912 fun ω => c ω = l ∧ ρ < (Z ω : ℝ) ∧ ¬ ρ < ((Z ω + V ω : ℤ) : ℝ) :=
        aux_le_lem_1654 μ hμ fun ω h => by
          simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_false] at h
          exact ⟨h.2.2, h.1, h.2.1⟩
      have aux_sym_755 : (μ.aux_sym_10912 fun ω => ¬ x ω ∧ Y ω = (False, l)) ≤ μ.aux_sym_10912 fun ω => c ω = l :=
        aux_le_lem_1654 μ hμ fun ω h => by
          simp only [Y, Prod.mk.injEq] at h
          exact h.2.2
      have f1 := mul_le_mul_of_nonneg_right e1 n1.1
      have f2 := mul_le_mul_of_nonneg_right e2 n1.2
      have aux_sym_2616 := mul_le_mul_of_nonneg_right aux_sym_7858 aux_sym_6544.1
      have aux_sym_9157 := mul_le_mul_of_nonneg_right aux_sym_755 aux_sym_6544.2
      linarith

end AuxNs3019.AuxNs6261.LogFinsetNs7
