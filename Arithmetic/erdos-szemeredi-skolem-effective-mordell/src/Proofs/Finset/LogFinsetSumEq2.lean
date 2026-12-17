module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace88

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261.aux_sym_4778.LogFinsetNs15
open Finset Real
open scoped Classical
variable {Ω α β γ : Type}

theorem sum_eq_lem_918 [DecidableEq γ] (μ : aux_sym_4778 Ω) (U : Ω → γ) (F : γ → ℝ) :
    ∑ ω ∈ μ.supp, μ.w ω * F (U ω) = ∑ u ∈ μ.supp.image U, μ.aux_sym_10912 (fun ω => U ω = u) * F u := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := U) (t := μ.supp.image U) (fun ω h => mem_image_of_mem U h)]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [aux_sym_10912, Finset.sum_mul]
  refine Finset.sum_congr ?_ fun ω h => ?_
  · ext; simp
  · simp only [Finset.mem_filter] at h; rw [h.2]

theorem sum_eq_lem_954 [DecidableEq γ] (μ : aux_sym_4778 Ω) (U : Ω → γ) :
    ∑ u ∈ μ.supp.image U, μ.aux_sym_10912 (fun ω => U ω = u) = ∑ ω ∈ μ.supp, μ.w ω := by
  simpa using (sum_eq_lem_918 μ U (fun _ => (1 : ℝ))).symm

theorem aux_le_lem_10016 (μ : aux_sym_4778 Ω) (hw : ∀ ω, 0 ≤ μ.w ω) (E : Ω → Prop) : 0 ≤ μ.aux_sym_10912 E :=
  Finset.sum_nonneg fun ω _ => hw ω

theorem aux_le_lem_229 (μ : aux_sym_4778 Ω) (hw : ∀ ω, 0 ≤ μ.w ω) {E : Ω → Prop} {ω : Ω} (h : ω ∈ μ.supp) (hE : E ω) :
    μ.w ω ≤ μ.aux_sym_10912 E :=
  Finset.single_le_sum (f := μ.w) (fun ω _ => hw ω) (mem_filter.2 ⟨h, hE⟩)

theorem log_sum_eq_lem_40 (μ : aux_sym_4778 Ω) (X : Ω → α) :
    μ.aux_sym_6188 X = ∑ ω ∈ μ.supp, μ.w ω * -Real.log (μ.aux_sym_10912 fun ω' => X ω' = X ω) := by
  rw [sum_eq_lem_918 μ X (fun x => -Real.log (μ.aux_sym_10912 fun ω' => X ω' = x)), aux_sym_6188]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [negMulLog]; ring

theorem log_sum_eq_lem (μ : aux_sym_4778 Ω) (hw : ∀ ω, 0 ≤ μ.w ω) (X : Ω → α) (Y : Ω → β) :
    μ.auxDef_13926 X Y = ∑ ω ∈ μ.supp, μ.w ω *
      -Real.log (μ.aux_sym_10912 (fun ω' => X ω' = X ω ∧ Y ω' = Y ω) / μ.aux_sym_10912 (fun ω' => Y ω' = Y ω)) := by
  rw [auxDef_13926, log_sum_eq_lem_40, log_sum_eq_lem_40, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω h => ?_
  rcases (hw ω).eq_or_lt with h0 | h0
  · simp [← h0]
  have h1 := aux_le_lem_229 μ hw h (E := fun ω' => X ω' = X ω ∧ Y ω' = Y ω) ⟨rfl, rfl⟩
  have h2 := aux_le_lem_229 μ hw h (E := fun ω' => Y ω' = Y ω) rfl
  rw [Real.log_div (by linarith) (by linarith)]
  simp only [Prod.mk.injEq]
  ring

theorem log_sum_le_lem_73 (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) (X : Ω → α) (Y : Ω → β) (Q : α → β → ℝ)
    (h_step_17208 : ∀ a b, 0 ≤ Q a b) (h_step_8187 : ∀ b, ∑ a ∈ μ.supp.image X, Q a b ≤ 1)
    (hpos : ∀ ω ∈ μ.supp, 0 < μ.w ω → 0 < Q (X ω) (Y ω)) :
    μ.auxDef_13926 X Y ≤ ∑ ω ∈ μ.supp, μ.w ω * -Real.log (Q (X ω) (Y ω)) := by
  set aux_sym_3199 : α → β → ℝ := fun a b => μ.aux_sym_10912 (fun ω' => X ω' = a ∧ Y ω' = b) with hP2
  set aux_sym_918 : β → ℝ := fun b => μ.aux_sym_10912 (fun ω' => Y ω' = b) with hP1
  have key : ∀ ω ∈ μ.supp, μ.w ω * -Real.log (aux_sym_3199 (X ω) (Y ω) / aux_sym_918 (Y ω)) -
      μ.w ω * -Real.log (Q (X ω) (Y ω)) ≤
      μ.w ω * (Q (X ω) (Y ω) * aux_sym_918 (Y ω) / aux_sym_3199 (X ω) (Y ω)) - μ.w ω := by
    intro ω h
    rcases (hμ.1 ω).eq_or_lt with h0 | h0
    · simp [← h0]
    have h1 : 0 < aux_sym_3199 (X ω) (Y ω) := lt_of_lt_of_le h0 (aux_le_lem_229 μ hμ.1 h (E := fun ω' => X ω' = X ω ∧ Y ω' = Y ω) ⟨rfl, rfl⟩)
    have h2 : 0 < aux_sym_918 (Y ω) := lt_of_lt_of_le h0 (aux_le_lem_229 μ hμ.1 h (E := fun ω' => Y ω' = Y ω) rfl)
    have hq := hpos ω h h0
    have hl := Real.log_le_sub_one_of_pos
      (show 0 < Q (X ω) (Y ω) * aux_sym_918 (Y ω) / aux_sym_3199 (X ω) (Y ω) by positivity)
    rw [Real.log_div (by positivity) h1.ne', Real.log_mul hq.ne' h2.ne'] at hl
    rw [Real.log_div h1.ne' h2.ne']
    nlinarith
  rw [log_sum_eq_lem μ hμ.1]
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hμ.2] at hsum
  have hb : ∑ ω ∈ μ.supp, μ.w ω * (Q (X ω) (Y ω) * aux_sym_918 (Y ω) / aux_sym_3199 (X ω) (Y ω)) ≤ 1 := by
    rw [sum_eq_lem_918 μ (fun ω => (X ω, Y ω)) (fun p => Q p.1 p.2 * aux_sym_918 p.2 / aux_sym_3199 p.1 p.2)]
    refine le_trans (Finset.sum_le_sum fun p _ => (?_ : _ ≤ Q p.1 p.2 * aux_sym_918 p.2)) ?_
    · have he : μ.aux_sym_10912 (fun ω => (X ω, Y ω) = p) = aux_sym_3199 p.1 p.2 := by
        simp only [hP2, Prod.ext_iff]
      rw [he]
      rcases eq_or_ne (aux_sym_3199 p.1 p.2) 0 with h0 | h0
      · simp only [h0, zero_mul]
        exact mul_nonneg (h_step_17208 _ _) (aux_le_lem_10016 μ hμ.1 _)
      · rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self h0, mul_one]
    calc _ ≤ ∑ p ∈ (μ.supp.image X) ×ˢ (μ.supp.image Y), Q p.1 p.2 * aux_sym_918 p.2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ =>
            mul_nonneg (h_step_17208 _ _) (aux_le_lem_10016 μ hμ.1 _)
          intro p hp
          obtain ⟨ω, hω, rfl⟩ := mem_image.1 hp
          exact mem_product.2 ⟨mem_image_of_mem X hω, mem_image_of_mem Y hω⟩
      _ = ∑ b ∈ μ.supp.image Y, (∑ a ∈ μ.supp.image X, Q a b) * aux_sym_918 b := by
          rw [Finset.sum_product_right]
          simp only [Finset.sum_mul]
      _ ≤ ∑ b ∈ μ.supp.image Y, aux_sym_918 b := by
          refine Finset.sum_le_sum fun b _ => ?_
          have := h_step_8187 b
          have := aux_le_lem_10016 μ hμ.1 (fun ω' => Y ω' = b)
          nlinarith
      _ = 1 := by rw [sum_eq_lem_954, hμ.2]
  linarith
