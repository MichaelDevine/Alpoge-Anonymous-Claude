module
public import Proofs.AbelianHeights.SumProductLogEqZero

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.CoreArithmeticNs1810.CoreArithmeticNs3892
open Finset Real
open scoped Classical
variable {Ω α β γ : Type}

theorem sum_mem_lem_2126 [DecidableEq γ] (μ : CoreArithmeticNs1810 Ω) (U : Ω → γ) (F : γ → ℝ) :
    ∑ ω ∈ μ.supp, μ.w ω * F (U ω) = ∑ u ∈ μ.supp.image U, μ.normDef_24 (fun ω => U ω = u) * F u := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := U) (t := μ.supp.image U) (fun ω h => mem_image_of_mem U h)]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [normDef_24, Finset.sum_mul]
  refine Finset.sum_congr ?_ fun ω h => ?_
  · ext; simp
  · simp only [Finset.mem_filter] at h; rw [h.2]

theorem sum_mem_lem_2196 [DecidableEq γ] (μ : CoreArithmeticNs1810 Ω) (U : Ω → γ) :
    ∑ u ∈ μ.supp.image U, μ.normDef_24 (fun ω => U ω = u) = ∑ ω ∈ μ.supp, μ.w ω := by
  simpa using (sum_mem_lem_2126 μ U (fun _ => (1 : ℝ))).symm

theorem combinatorics_graph_le_lem_2950 (μ : CoreArithmeticNs1810 Ω) (hw : ∀ ω, 0 ≤ μ.w ω) (E : Ω → Prop) : 0 ≤ μ.normDef_24 E :=
  Finset.sum_nonneg fun ω _ => hw ω

theorem core_arithmetic_le_lem_198 (μ : CoreArithmeticNs1810 Ω) (hw : ∀ ω, 0 ≤ μ.w ω) {E : Ω → Prop} {ω : Ω} (h : ω ∈ μ.supp) (hE : E ω) :
    μ.w ω ≤ μ.normDef_24 E :=
  Finset.single_le_sum (f := μ.w) (fun ω _ => hw ω) (mem_filter.2 ⟨h, hE⟩)

theorem log_sum_mem_lem_42 (μ : CoreArithmeticNs1810 Ω) (X : Ω → α) :
    μ.artinGaloisDef_934 X = ∑ ω ∈ μ.supp, μ.w ω * -Real.log (μ.normDef_24 fun ω' => X ω' = X ω) := by
  rw [sum_mem_lem_2126 μ X (fun x => -Real.log (μ.normDef_24 fun ω' => X ω' = x)), artinGaloisDef_934]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [negMulLog]; ring

theorem log_sum_mem_lem (μ : CoreArithmeticNs1810 Ω) (hw : ∀ ω, 0 ≤ μ.w ω) (X : Ω → α) (Y : Ω → β) :
    μ.abelianHeightsDef_846 X Y = ∑ ω ∈ μ.supp, μ.w ω *
      -Real.log (μ.normDef_24 (fun ω' => X ω' = X ω ∧ Y ω' = Y ω) / μ.normDef_24 (fun ω' => Y ω' = Y ω)) := by
  rw [abelianHeightsDef_846, log_sum_mem_lem_42, log_sum_mem_lem_42, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω h => ?_
  rcases (hw ω).eq_or_lt with h0 | h0
  · simp [← h0]
  have h1 := core_arithmetic_le_lem_198 μ hw h (E := fun ω' => X ω' = X ω ∧ Y ω' = Y ω) ⟨rfl, rfl⟩
  have h2 := core_arithmetic_le_lem_198 μ hw h (E := fun ω' => Y ω' = Y ω) rfl
  rw [Real.log_div (by linarith) (by linarith)]
  simp only [Prod.mk.injEq]
  ring

theorem log_sum_le_lem_192 (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) (X : Ω → α) (Y : Ω → β) (Q : α → β → ℝ)
    (h_ne_zero_hyp_604 : ∀ a b, 0 ≤ Q a b) (h_step_hyp_9322 : ∀ b, ∑ a ∈ μ.supp.image X, Q a b ≤ 1)
    (hpos : ∀ ω ∈ μ.supp, 0 < μ.w ω → 0 < Q (X ω) (Y ω)) :
    μ.abelianHeightsDef_846 X Y ≤ ∑ ω ∈ μ.supp, μ.w ω * -Real.log (Q (X ω) (Y ω)) := by
  set BinaryPolynomial : α → β → ℝ := fun a b => μ.normDef_24 (fun ω' => X ω' = a ∧ Y ω' = b) with hP2
  set PolynomialRingsNs244 : β → ℝ := fun b => μ.normDef_24 (fun ω' => Y ω' = b) with hP1
  have key : ∀ ω ∈ μ.supp, μ.w ω * -Real.log (BinaryPolynomial (X ω) (Y ω) / PolynomialRingsNs244 (Y ω)) -
      μ.w ω * -Real.log (Q (X ω) (Y ω)) ≤
      μ.w ω * (Q (X ω) (Y ω) * PolynomialRingsNs244 (Y ω) / BinaryPolynomial (X ω) (Y ω)) - μ.w ω := by
    intro ω h
    rcases (hμ.1 ω).eq_or_lt with h0 | h0
    · simp [← h0]
    have h1 : 0 < BinaryPolynomial (X ω) (Y ω) := lt_of_lt_of_le h0 (core_arithmetic_le_lem_198 μ hμ.1 h (E := fun ω' => X ω' = X ω ∧ Y ω' = Y ω) ⟨rfl, rfl⟩)
    have h2 : 0 < PolynomialRingsNs244 (Y ω) := lt_of_lt_of_le h0 (core_arithmetic_le_lem_198 μ hμ.1 h (E := fun ω' => Y ω' = Y ω) rfl)
    have hq := hpos ω h h0
    have hl := Real.log_le_sub_one_of_pos
      (show 0 < Q (X ω) (Y ω) * PolynomialRingsNs244 (Y ω) / BinaryPolynomial (X ω) (Y ω) by positivity)
    rw [Real.log_div (by positivity) h1.ne', Real.log_mul hq.ne' h2.ne'] at hl
    rw [Real.log_div h1.ne' h2.ne']
    nlinarith
  rw [log_sum_mem_lem μ hμ.1]
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hμ.2] at hsum
  have hb : ∑ ω ∈ μ.supp, μ.w ω * (Q (X ω) (Y ω) * PolynomialRingsNs244 (Y ω) / BinaryPolynomial (X ω) (Y ω)) ≤ 1 := by
    rw [sum_mem_lem_2126 μ (fun ω => (X ω, Y ω)) (fun p => Q p.1 p.2 * PolynomialRingsNs244 p.2 / BinaryPolynomial p.1 p.2)]
    refine le_trans (Finset.sum_le_sum fun p _ => (?_ : _ ≤ Q p.1 p.2 * PolynomialRingsNs244 p.2)) ?_
    · have he : μ.normDef_24 (fun ω => (X ω, Y ω) = p) = BinaryPolynomial p.1 p.2 := by
        simp only [hP2, Prod.ext_iff]
      rw [he]
      rcases eq_or_ne (BinaryPolynomial p.1 p.2) 0 with h0 | h0
      · simp only [h0, zero_mul]
        exact mul_nonneg (h_ne_zero_hyp_604 _ _) (combinatorics_graph_le_lem_2950 μ hμ.1 _)
      · rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self h0, mul_one]
    calc _ ≤ ∑ p ∈ (μ.supp.image X) ×ˢ (μ.supp.image Y), Q p.1 p.2 * PolynomialRingsNs244 p.2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ =>
            mul_nonneg (h_ne_zero_hyp_604 _ _) (combinatorics_graph_le_lem_2950 μ hμ.1 _)
          intro p hp
          obtain ⟨ω, hω, rfl⟩ := mem_image.1 hp
          exact mem_product.2 ⟨mem_image_of_mem X hω, mem_image_of_mem Y hω⟩
      _ = ∑ b ∈ μ.supp.image Y, (∑ a ∈ μ.supp.image X, Q a b) * PolynomialRingsNs244 b := by
          rw [Finset.sum_product_right]
          simp only [Finset.sum_mul]
      _ ≤ ∑ b ∈ μ.supp.image Y, PolynomialRingsNs244 b := by
          refine Finset.sum_le_sum fun b _ => ?_
          have := h_step_hyp_9322 b
          have := combinatorics_graph_le_lem_2950 μ hμ.1 (fun ω' => Y ω' = b)
          nlinarith
      _ = 1 := by rw [sum_mem_lem_2196, hμ.2]
  linarith
