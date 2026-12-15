import Proofs.MatrixLinear.PolynomialRingsNs106PolynomialRingsNs74
import Proofs.MatrixLinear.PolynomialRingsNs106LinearMatrixLinearMem

namespace Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106

open Module TensorProduct
open scoped NNReal Classical

theorem matrix_linear_eq_lem_5354 : IsMatrixLinearEqPred578 := by
  intro hm hS hE hV hR hP L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB β hβ h1 hd a a' i ha ha' s hs c y hc hgm hy
  have hl := (hm.chains L Ω F t ht hg X b S M hM hB β hβ).1
  obtain ⟨res, red⟩ := hR L Ω F t ht hg X b S M hM
  obtain ⟨l1, artin_galois_eq_lem_6522, artin_galois_ne_zero_lem_546, polynomial_rings_eq_lem_2676, h_step_hyp_42672⟩ := red a β.1
  obtain ⟨sqrtNormIntegralDef, -, -, polynomial_rings_exists_lem_476, core_arithmetic_prop_lem_2006⟩ := red a' β.1
  obtain ⟨-, artin_galois_eq_lem_8278, -⟩ := red (a + a' + i) β.1
  have hbc : b.1 c ≠ 0 := by simpa using hc
  have zmodDef_48 : M.val_le_lem_110 X (a + a' + i) β.1 (artinGaloisDef_1108 X.D i s) = b.1 c := by rw [hgm, artin_galois_eq_lem_8278, hy, mul_one]
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hbc (by simpa [ComplexAnalyticNs64.val_le_lem_110] using zmodDef_48.symm)
  obtain ⟨r, r', f, f', γ, c₀, hf, hf', on, val_fld_6358, hc₀, hsum, hγ, ⟨l₀, h_step_hyp_17674, h₀⟩, h_eq_hyp_6070⟩ :=
    hS Ω F F b.1 _ _ _ _ _ _ (polynomial_rings_eq_lem_2676 (by omega)).1 l1 (polynomial_rings_exists_lem_476 (by omega)).1 sqrtNormIntegralDef (polynomial_rings_eq_lem_2676 (by omega)).2 (polynomial_rings_exists_lem_476 (by omega)).2
      s hs.1 hs0
  have hμ : b.1 c₀ ≠ 0 := by simpa using hc₀
  rw [← Fintype.sum_prod_type' (f := fun l l' => (γ l l' • f l) ⊗ₜ[Ω] f' l')] at hsum
  have h_mem_hyp_1406 : ∑ p : Fin r × Fin r', (γ p.1 p.2 • f p.1) ⊗ₜ[Ω] f' p.2 ∈ matrix_det_eq_lem_252 X.D i :=
    (Submodule.smul_mem_iff _ hc₀).1 (hsum ▸ hs.2)
  have core_arithmetic_le_lem_4728 : ∀ p : Fin r × Fin r', M.val_le_lem_110 X a β.1 (γ p.1 p.2 • f p.1) ≤ 1 := fun p => (matrix_linear_eq_lem_1930 on _ _).le.trans (hγ _ _)
  have core_arithmetic_le_lem_2850 : ∀ p : Fin r × Fin r', M.val_le_lem_110 X a' β.1 (f' p.2) ≤ 1 := fun p => (sum_le_lem_1328 val_fld_6358 _).le
  obtain ⟨v1, v2⟩ := hV L Ω F t ht hg X b S M hM a a' i β.1
  have up : b.1 c ≤ b.1 c₀ := by
    rw [← zmodDef_48, hsum, map_smul, artin_galois_eq_lem_8278]
    exact mul_le_of_le_one_right' (v1 _ (sum_mem fun p _ => matrix_linear_mem_lem_266 (core_arithmetic_le_lem_4728 p) (core_arithmetic_le_lem_2850 p)) h_mem_hyp_1406)
  obtain ⟨E, val_fld_2826, val_fld_1674⟩ := hP L Ω F t ht hg X b S M hM hB β hβ h1 hd a (b.1 c₀) (by omega) hμ
  obtain ⟨E', h_step_hyp_9682, h_step_hyp_42688⟩ := hP L Ω F t ht hg X b S M hM hB β hβ h1 hd a' (b.1 c₀) (by omega) hμ
  choose g hg' using fun p : Fin r × Fin r' => res _ (hγ p.1 p.2)
  have hrf : ∀ p : Fin r × Fin r', M.norm_le_lem_972 X a (γ p.1 p.2 • f p.1) β.1 = g p • M.norm_le_lem_972 X a (f p.1) β.1 := fun p => by
    simpa using (h_step_hyp_42672 1 fun _ => f p.1).2 (fun _ => γ p.1 p.2) (fun _ => g p) (fun _ => (sum_le_lem_1328 on _).le)
      fun _ => hg' p
  have key := hE L (S.K β.1) (S.X β.1) h1 E E' i _ ⟨sum_mem fun p _ => ?_, v2 _ _ _ core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 h_mem_hyp_1406⟩ fun h0 => ?_
  · have linear_recurrence_eq_lem_486 : (4 * i : ℝ) ≤ E.deg_ne_lem + E'.deg_ne_lem := by exact_mod_cast key
    have linear_recurrence_eq_lem_500 := log_eq_zero_lem_40 hbc up
    have linear_recurrence_eq_lem_320 := mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_486 hl.le
    nlinarith
  · by_cases h : b.1 (γ p.1 p.2) = 1
    · rw [hrf]
      exact matrix_linear_mem_of_submodule_lem_96 (Submodule.smul_mem _ _ (val_fld_1674 _ (hf _) (sum_le_lem_1328 on _) (h_eq_hyp_6070 _ _ h).1))
        (h_step_hyp_42688 _ (hf' _) (sum_le_lem_1328 val_fld_6358 _) (h_eq_hyp_6070 _ _ h).2)
    · have : M.norm_le_lem_972 X a (γ p.1 p.2 • f p.1) β.1 = 0 := by
        by_contra h'
        exact h ((matrix_linear_eq_lem_1930 on _ _).symm.trans ((artin_galois_ne_zero_lem_546 _ (core_arithmetic_le_lem_4728 p)).1 h'))
      rw [this, zero_tmul]
      exact Submodule.zero_mem _
  · have ind := ((h_step_hyp_42672 r f).1 on).tmul_of_isDomain ((core_arithmetic_prop_lem_2006 r' f').1 val_fld_6358)
    simp only [hrf, ← smul_tmul'] at h0
    have := Fintype.linearIndependent_iff.1 ind g h0 (l₀, h_step_hyp_17674)
    exact (artin_galois_ne_zero_lem_546 _ (core_arithmetic_le_lem_4728 (l₀, h_step_hyp_17674))).2 ((matrix_linear_eq_lem_1930 on _ _).trans h₀) (by rw [hrf, this, zero_smul])

end Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106
