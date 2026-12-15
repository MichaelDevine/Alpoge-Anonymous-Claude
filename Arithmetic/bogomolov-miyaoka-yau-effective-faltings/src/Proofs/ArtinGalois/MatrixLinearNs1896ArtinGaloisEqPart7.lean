import Proofs.ArtinGalois.MatrixLinearNs1896ArtinGaloisPred58
import Proofs.ArtinGalois.MatrixLinearNs1896DegreeConvexMeasureEq

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem artin_galois_eq_lem_1318 : IsMatrixLinearEqPred1602 := by
  intro ⟨hC, hA⟩ h_step_hyp_33654 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy E l hL N hP
  have hd := hL.deg N hP.1
  have hg : 2 * (genus Ω F : ℤ) ≤ (E N).deg_ne_lem := by have := hP.2; rw [hd] at this; exact_mod_cast this
  refine ⟨by rw [core_arithmetic_le_lem_14, hd]; exact_mod_cast hC.val_fld_3828 Ω F _ (by omega), fun ν U hI => ?_⟩
  have key : ∀ (b : ArtinGaloisDefsNs6 L t), ∀ a ∈ U, a ∈ matrixDef_200 Ω (E N) ∧
      ∀ P : Place Ω F, b.1 (P.val (a * P.polynomial_rings_exists_lem_18 ^ E N P)) ≤ l N P b * ν b a := fun b a ha => by
    by_cases h0 : a = 0
    · refine ⟨h0 ▸ zero_mem _, fun P => ?_⟩
      rw [h0, zero_mul, ← map_zero (algebraMap Ω F), P.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816]
      simp
    obtain ⟨c, c0, hc⟩ := artin_galois_ne_zero_lem_410 (hI.1.1 b) ha h0
    obtain ⟨h1, h2⟩ := hL.val N hP.1 b (c⁻¹ • a) fun V hV => hI.2 b V hV _ (U.smul_mem _ ha) (by
      rw [matrix_linear_eq_zero_lem_1018 (hI.1.1 b) _ ha, ← hc, map_inv₀, inv_mul_cancel₀ (by simpa using c0)])
    refine ⟨by simpa [c0] using (matrixDef_200 Ω (E N)).smul_mem c h1, fun P => ?_⟩
    have e : a * P.polynomial_rings_exists_lem_18 ^ E N P = algebraMap Ω F c * (c⁻¹ • a * P.polynomial_rings_exists_lem_18 ^ E N P) := by
      rw [← mul_assoc, ← Algebra.smul_def, smul_inv_smul₀ c0]
    rw [e, P.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (P.artin_galois_eq_lem_1500 hC.val_fld_270 c) (artin_galois_eq_lem_2166 hC h1 P),
      P.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816, map_mul, hc, mul_comm]
    exact mul_le_mul' (h2 P) le_rfl
  obtain ⟨b₀, -⟩ := h_step_hyp_33654 L Ω t ht ⊤ fun _ => ValuationSubring.mem_top _
  exact ⟨fun a ha => (key b₀ a ha).1, fun b a ha => (key b a ha).2⟩

theorem artin_galois_eq_lem_6968 : IsArtinGaloisEqPred1594 := by
  intro ⟨hC, hA⟩ h_step_hyp_33654 h_step_hyp_59868 h_step_hyp_26900 h_step_hyp_11368 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy Y ι _ _ _ _ Λ p N ν U hG hI
  obtain ⟨E, l, hL⟩ := h_step_hyp_26900 L Ω K t x ht hx B hB F y hy
  have hD := h_step_hyp_11368 L Ω K t x ht hx B hB F y hy E l hL
  obtain ⟨b₀, -⟩ := h_step_hyp_33654 L Ω t ht ⊤ fun _ => ValuationSubring.mem_top _
  obtain ⟨ν', U', e1, e2, h⟩ := h_step_hyp_59868 L Ω t ht Y F ι ν U p hI.1 fun φ hφ h0 => by
    by_contra hn
    obtain ⟨c, c0, hc⟩ := artin_galois_ne_zero_lem_410 (hI.1.1 b₀) hφ hn
    have := hI.2 b₀ ⊤ (fun _ _ => ValuationSubring.mem_top _) _ (U.smul_mem c⁻¹ hφ) (by
      rw [matrix_linear_eq_zero_lem_1018 (hI.1.1 b₀) _ hφ, ← hc, map_inv₀, inv_mul_cancel₀ (by simpa using c0)])
    have := (hG ⊤ artin_galois_eq_lem_1272 _ this).1 fun i => by rw [map_smul, h0, smul_zero]
    exact hn (by simpa [c0] using this)
  have core_arithmetic_prop_lem_2620 : ∀ i, ArtinGaloisDegreeNs (poly_eq_lem_2 F (N i)) (ν' i) (U' i) := fun i => ⟨(h i).1, fun b V hV a ha hn => by
    obtain ⟨φ, m1, log_sum_prod_exists_lem, rfl, abelian_heights_eq_lem_2914⟩ := (h i).2.2 b a ha
    exact (hG V hV.over φ (hI.2 b V hV φ m1 (abelian_heights_eq_lem_2914 ▸ hn))).2 i log_sum_prod_exists_lem⟩
  refine ⟨ν', U', e1, e2, fun i => ⟨core_arithmetic_prop_lem_2620 i, (h i).2.1⟩, fun hP => ?_⟩
  have le : ∀ i, (finrank Ω (U' i) : ℝ) ≤ core_arithmetic_le_lem_14 t y B (N i) := fun i => by
    have := hC.val_fld_3990 Ω F (E (N i))
    rw [← (hD _ (hP i)).1]
    exact_mod_cast Submodule.finrank_mono ((hD _ (hP i)).2 _ _ (core_arithmetic_prop_lem_2620 i)).1
  rw [e1]
  push_cast
  exact ⟨Finset.sum_le_sum fun i _ => le i, fun e i =>
    (Finset.sum_eq_sum_iff_of_le fun i _ => le i).mp e i (Finset.mem_univ i)⟩

end Arithmetic2.Parshin.MatrixLinearNs1896
