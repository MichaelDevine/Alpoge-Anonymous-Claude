module
public import Proofs.Finset.LogFinsetSumLe7

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261.LogFinsetNs13
open Finset Real LogFinsetNs3
open scoped Classical

private lemma aux_le_lem_1654 {Ω : Type} (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.aux_sym_10912 E ≤ μ.aux_sym_10912 F := by
  unfold aux_sym_4778.aux_sym_10912
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)

private lemma aux_le_lem_10016 {Ω : Type} (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) (E : Ω → Prop) : 0 ≤ μ.aux_sym_10912 E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

theorem sum_le_lem_344 (aux_sym_8186 : logDef_2) (ε : ℝ) (hε : 0 < ε) (aux_sym_3785 : ε ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ ∀ {Ω δ γ : Type} (μ : aux_sym_4778 Ω) (Z V : Ω → ℤ) (c : Ω → δ) (W : Ω → γ), μ.sumDef_69 →
    (∀ (A : δ → ℤ → Prop) (B : ℤ → Prop), μ.aux_sym_10912 (fun ω => A (c ω) (Z ω) ∧ B (V ω)) =
      μ.aux_sym_10912 (fun ω => A (c ω) (Z ω)) * μ.aux_sym_10912 (fun ω => B (V ω))) →
    μ.auxDef_4843 W (fun ω => (c ω, Z ω + V ω)) →
    μ.aux_sym_10912 (fun ω => V ω < 0) ≤ θ → μ.aux_sym_10912 (fun ω => 0 < V ω) ≤ θ → ∀ η : ℝ, 0 < η →
    μ.auxDef_13926 (fun ω => (1 / 2 : ℝ) < (Z ω : ℝ)) W ≤
      3 * ε / 256 * (∑ l ∈ μ.supp.image c, μ.aux_sym_10912 (fun ω => c ω = l) *
        logDef_113 (μ.aux_sym_10912 (fun ω => c ω = l ∧ 0 < Z ω) / μ.aux_sym_10912 (fun ω => c ω = l)) +
        μ.aux_sym_10912 (fun ω => 0 < V ω)) + η := by
  obtain ⟨θ, hθ, h_step_2038, hW⟩ := ExpLogNs8.aux_lem_14364 ε hε aux_sym_3785
  refine ⟨θ, hθ, h_step_2038, ?_⟩
  intro Ω δ γ μ Z V c W hμ hind aux_sym_6395 hneg hpos η hη
  set w := μ.aux_sym_10912 (fun ω => 0 < V ω) with h_step_1823
  have hw0 : 0 ≤ w := aux_le_lem_10016 μ hμ _
  have hM : ∀ l, 0 ≤ μ.aux_sym_10912 (fun ω => c ω = l ∧ 0 < Z ω) / μ.aux_sym_10912 (fun ω => c ω = l) ∧
      μ.aux_sym_10912 (fun ω => c ω = l ∧ 0 < Z ω) / μ.aux_sym_10912 (fun ω => c ω = l) ≤ 1 := by
    intro l
    refine ⟨div_nonneg (aux_le_lem_10016 μ hμ _) (aux_le_lem_10016 μ hμ _), div_le_one_of_le₀ ?_ (aux_le_lem_10016 μ hμ _)⟩
    exact aux_le_lem_1654 μ hμ fun ω h => h.1
  have hex : ∀ l, ∃ t q : ℝ, 0 < t ∧ t < 1 ∧ 0 < q ∧ q < 1 ∧
      2 * θ * (μ.aux_sym_10912 (fun ω => c ω = l ∧ 0 < Z ω) / μ.aux_sym_10912 (fun ω => c ω = l)) * -Real.log t + -Real.log (1 - t) +
        (μ.aux_sym_10912 (fun ω => c ω = l ∧ 0 < Z ω) / μ.aux_sym_10912 (fun ω => c ω = l)) * -Real.log q +
        (2 * θ * (μ.aux_sym_10912 (fun ω => c ω = l ∧ 0 < Z ω) / μ.aux_sym_10912 (fun ω => c ω = l)) + w) * -Real.log (1 - q) ≤
      3 * ε / 256 * (logDef_113 (μ.aux_sym_10912 (fun ω => c ω = l ∧ 0 < Z ω) / μ.aux_sym_10912 (fun ω => c ω = l)) + w) + η :=
    fun l => hW _ w η (hM l).1 (hM l).2 hw0 hpos hη
  choose t q aux_sym_9449 aux_sym_799 aux_sym_2439 aux_sym_1386 hbound using hex
  let x : Ω → Prop := fun ω => (1 / 2 : ℝ) < (Z ω : ℝ)
  let Y : Ω → Prop × δ := fun ω => ((1 / 2 : ℝ) < ((Z ω + V ω : ℤ) : ℝ), c ω)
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
  have h_step_6520 : ∀ z : ℤ, (1 / 2 : ℝ) < (z : ℝ) ↔ 0 < z := by
    intro z
    constructor
    · intro h
      have : (0 : ℝ) < z := by linarith
      exact_mod_cast this
    · intro h
      have : (1 : ℝ) ≤ z := by exact_mod_cast h
      linarith
  have h_step_27702 : ∑ l ∈ μ.supp.image c, μ.aux_sym_10912 (fun ω => c ω = l) = 1 := by
    have := ConvexLogNs.sum_eq_lem_695 μ (fun _ => True) c
    simp only [true_and] at this
    rw [this]
    unfold aux_sym_4778.aux_sym_10912
    simpa using hμ.2
  have aux_sym_5201 : ∀ l ∈ μ.supp.image c, ∑ g : Prop, ((μ.aux_sym_10912 fun ω => x ω ∧ Y ω = (g, l)) * -Real.log (Q (g, l)) +
      (μ.aux_sym_10912 fun ω => ¬ x ω ∧ Y ω = (g, l)) * -Real.log (1 - Q (g, l))) ≤
      μ.aux_sym_10912 (fun ω => c ω = l) * (3 * ε / 256 * (logDef_113
        (μ.aux_sym_10912 (fun ω => c ω = l ∧ 0 < Z ω) / μ.aux_sym_10912 (fun ω => c ω = l)) + w) + η) := by
    intro l _
    rw [Fintype.sum_Prop]
    set m := μ.aux_sym_10912 (fun ω => c ω = l) with hm
    set A := μ.aux_sym_10912 (fun ω => c ω = l ∧ 0 < Z ω) with h_step_49589
    set P := A / m with h_step_27095
    have hm0 : 0 ≤ m := aux_le_lem_10016 μ hμ _
    have h_step_5902 : A ≤ m := aux_le_lem_1654 μ hμ fun ω h => h.1
    have hA : A = m * P := by
      rcases hm0.eq_or_lt with h0 | h0
      · rw [← h0]; simp only [zero_mul]; exact le_antisymm (h0 ▸ h_step_5902) (aux_le_lem_10016 μ hμ _)
      · rw [h_step_27095]; field_simp
    have h_step_49029 : Q (True, l) = q l := by simp [Q]
    have hQF : Q (False, l) = t l := by simp [Q]
    rw [h_step_49029, hQF]
    have e1 : (μ.aux_sym_10912 fun ω => x ω ∧ Y ω = (True, l)) ≤ A := aux_le_lem_1654 μ hμ fun ω h => by
      simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_true] at h
      exact ⟨h.2.2, (h_step_6520 _).mp h.1⟩
    have e2 : (μ.aux_sym_10912 fun ω => ¬ x ω ∧ Y ω = (True, l)) ≤ m * w := by
      have := hind (fun l' _ => l' = l) (fun v => 0 < v)
      rw [h_step_1823, ← this]
      refine aux_le_lem_1654 μ hμ fun ω h => ?_
      simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_true] at h
      refine ⟨h.2.2, ?_⟩
      have h1 := (h_step_6520 _).mp h.2.1
      have h2 : ¬ 0 < Z ω := fun h' => h.1 ((h_step_6520 _).mpr h')
      omega
    have aux_sym_7858 : (μ.aux_sym_10912 fun ω => x ω ∧ Y ω = (False, l)) ≤ A * θ := by
      have := hind (fun l' z => l' = l ∧ 0 < z) (fun v => v < 0)
      calc _ ≤ μ.aux_sym_10912 (fun ω => (c ω = l ∧ 0 < Z ω) ∧ V ω < 0) := aux_le_lem_1654 μ hμ fun ω h => by
              simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_false] at h
              have h1 := (h_step_6520 _).mp h.1
              have h2 : ¬ 0 < Z ω + V ω := fun h' => h.2.1 ((h_step_6520 _).mpr h')
              exact ⟨⟨h.2.2, h1⟩, by omega⟩
        _ = A * μ.aux_sym_10912 (fun ω => V ω < 0) := this
        _ ≤ A * θ := mul_le_mul_of_nonneg_left hneg (aux_le_lem_10016 μ hμ _)
    have aux_sym_755 : (μ.aux_sym_10912 fun ω => ¬ x ω ∧ Y ω = (False, l)) ≤ m := aux_le_lem_1654 μ hμ fun ω h => by
      simp only [Y, Prod.mk.injEq] at h
      exact h.2.2
    have n1 := hnl (True, l)
    have aux_sym_6544 := hnl (False, l)
    rw [h_step_49029] at n1
    rw [hQF] at aux_sym_6544
    have f1 := mul_le_mul_of_nonneg_right e1 n1.1
    have f2 := mul_le_mul_of_nonneg_right e2 n1.2
    have aux_sym_2616 := mul_le_mul_of_nonneg_right aux_sym_7858 aux_sym_6544.1
    have aux_sym_9157 := mul_le_mul_of_nonneg_right aux_sym_755 aux_sym_6544.2
    have hb := mul_le_mul_of_nonneg_left (hbound l) hm0
    rw [← h_step_49589, ← hm, ← h_step_27095] at hb
    have hP0 : 0 ≤ P := div_nonneg (aux_le_lem_10016 μ hμ _) hm0
    have g1 : 0 ≤ m * (θ * P * -Real.log (t l)) := by have := aux_sym_6544.1; positivity
    have g2 : 0 ≤ m * (2 * θ * P * -Real.log (1 - q l)) := by have := n1.2; positivity
    rw [hA] at f1 aux_sym_2616
    nlinarith
  calc μ.auxDef_13926 x W ≤ _ := aux_sym_6716.trans aux_sym_7381
    _ ≤ _ := by convert step3 using 3
    _ ≤ ∑ l ∈ μ.supp.image c, μ.aux_sym_10912 (fun ω => c ω = l) * (3 * ε / 256 * (logDef_113
        (μ.aux_sym_10912 (fun ω => c ω = l ∧ 0 < Z ω) / μ.aux_sym_10912 (fun ω => c ω = l)) + w) + η) := Finset.sum_le_sum aux_sym_5201
    _ = _ := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h_step_27702, one_mul, Finset.mul_sum]
      congr 2
      exact Finset.sum_congr rfl fun l _ => by ring

end AuxNs3019.AuxNs6261.LogFinsetNs13
