import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank26
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem aux_lem_4427 : auxDef_11395 := by
  intro ⟨hC, hA⟩ h_step_29643 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy E l hL N hP
  have hd := hL.deg N hP.1
  have hg : 2 * (aux_sym_2928 Ω F : ℤ) ≤ (E N).aux_sym_377 := by have := hP.2; rw [hd] at this; exact_mod_cast this
  refine ⟨by rw [aux_sym_74, hd]; exact_mod_cast hC.fld_1690 Ω F _ (by omega), fun ν U hI => ?_⟩
  have key : ∀ (b : aux_sym_3292 L t), ∀ a ∈ U, a ∈ aux_sym_2217 Ω (E N) ∧
      ∀ P : aux_sym_9762 Ω F, b.1 (P.val (a * P.aux_sym_350 ^ E N P)) ≤ l N P b * ν b a := fun b a ha => by
    by_cases h0 : a = 0
    · refine ⟨h0 ▸ zero_mem _, fun P => ?_⟩
      rw [h0, zero_mul, ← map_zero (algebraMap Ω F), P.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926]
      simp
    obtain ⟨c, c0, hc⟩ := aux_ne_zero_lem_556 (hI.1.1 b) ha h0
    obtain ⟨h1, h2⟩ := hL.val N hP.1 b (c⁻¹ • a) fun V hV => hI.2 b V hV _ (U.smul_mem _ ha) (by
      rw [aux_eq_lem_10001 (hI.1.1 b) _ ha, ← hc, map_inv₀, inv_mul_cancel₀ (by simpa using c0)])
    refine ⟨by simpa [c0] using (aux_sym_2217 Ω (E N)).smul_mem c h1, fun P => ?_⟩
    have e : a * P.aux_sym_350 ^ E N P = algebraMap Ω F c * (c⁻¹ • a * P.aux_sym_350 ^ E N P) := by
      rw [← mul_assoc, ← Algebra.smul_def, smul_inv_smul₀ c0]
    rw [e, P.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (P.aux_sym_1816 hC.fld_124 c) (aux_lem_6926 hC h1 P),
      P.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926, map_mul, hc, mul_comm]
    exact mul_le_mul' (h2 P) le_rfl
  obtain ⟨b₀, -⟩ := h_step_29643 L Ω t ht ⊤ fun _ => ValuationSubring.mem_top _
  exact ⟨fun a ha => (key b₀ a ha).1, fun b a ha => (key b a ha).2⟩

theorem aux_lem_22280 : auxDef_10217 := by
  intro ⟨hC, hA⟩ h_step_29643 h_step_52979 h_step_23787 h_step_9985 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy Y ι _ _ _ _ Λ p N ν U hG hI
  obtain ⟨E, l, hL⟩ := h_step_23787 L Ω K t x ht hx B hB F y hy
  have hD := h_step_9985 L Ω K t x ht hx B hB F y hy E l hL
  obtain ⟨b₀, -⟩ := h_step_29643 L Ω t ht ⊤ fun _ => ValuationSubring.mem_top _
  obtain ⟨ν', U', e1, e2, h⟩ := h_step_52979 L Ω t ht Y F ι ν U p hI.1 fun φ hφ h0 => by
    by_contra hn
    obtain ⟨c, c0, hc⟩ := aux_ne_zero_lem_556 (hI.1.1 b₀) hφ hn
    have := hI.2 b₀ ⊤ (fun _ _ => ValuationSubring.mem_top _) _ (U.smul_mem c⁻¹ hφ) (by
      rw [aux_eq_lem_10001 (hI.1.1 b₀) _ hφ, ← hc, map_inv₀, inv_mul_cancel₀ (by simpa using c0)])
    have := (hG ⊤ aux_lem_4204 _ this).1 fun i => by rw [map_smul, h0, smul_zero]
    exact hn (by simpa [c0] using this)
  have aux_sym_7472 : ∀ i, AuxNs29 (aux_sym_215 F (N i)) (ν' i) (U' i) := fun i => ⟨(h i).1, fun b V hV a ha hn => by
    obtain ⟨φ, m1, aux_sym_1112, rfl, aux_sym_9946⟩ := (h i).2.2 b a ha
    exact (hG V hV.over φ (hI.2 b V hV φ m1 (aux_sym_9946 ▸ hn))).2 i aux_sym_1112⟩
  refine ⟨ν', U', e1, e2, fun i => ⟨aux_sym_7472 i, (h i).2.1⟩, fun hP => ?_⟩
  have le : ∀ i, (finrank Ω (U' i) : ℝ) ≤ aux_sym_74 t y B (N i) := fun i => by
    have := hC.fld_1753 Ω F (E (N i))
    rw [← (hD _ (hP i)).1]
    exact_mod_cast Submodule.finrank_mono ((hD _ (hP i)).2 _ _ (aux_sym_7472 i)).1
  rw [e1]
  push_cast
  exact ⟨Finset.sum_le_sum fun i _ => le i, fun e i =>
    (Finset.sum_eq_sum_iff_of_le fun i _ => le i).mp e i (Finset.mem_univ i)⟩

end aux_sym_5167.AuxNs6225.AuxNs4727
