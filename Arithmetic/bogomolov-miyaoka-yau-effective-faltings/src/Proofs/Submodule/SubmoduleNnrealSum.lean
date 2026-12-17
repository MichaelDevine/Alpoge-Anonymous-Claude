import Proofs.Valuation.ValuationDerivationPoly2
import Proofs.Valuation.ValuationDerivationSubmoduleMem

namespace aux_sym_5167.AuxNs6291.AuxNs417

open Module TensorProduct
open scoped NNReal Classical

theorem aux_lem_12758 : auxDef_4605 := by
  intro hm hS hE hV hR hP L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB β hβ h1 hd a a' i ha ha' s hs c y hc hgm hy
  have hl := (hm.chains L Ω F t ht hg X b S M hM hB β hβ).1
  obtain ⟨res, red⟩ := hR L Ω F t ht hg X b S M hM
  obtain ⟨l1, aux_sym_6939, aux_sym_6887, aux_sym_4115, h_step_37671⟩ := red a β.1
  obtain ⟨aux_sym_1247, -, -, aux_sym_6189, aux_sym_5731⟩ := red a' β.1
  obtain ⟨-, aux_sym_8712, -⟩ := red (a + a' + i) β.1
  have hbc : b.1 c ≠ 0 := by simpa using hc
  have aux_sym_1515 : M.aux_sym_4658 X (a + a' + i) β.1 (aux_sym_7426 X.D i s) = b.1 c := by rw [hgm, aux_sym_8712, hy, mul_one]
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hbc (by simpa [AuxStruct121.aux_sym_4658] using aux_sym_1515.symm)
  obtain ⟨r, r', f, f', γ, c₀, hf, hf', on, aux_sym_10396, hc₀, hsum, hγ, ⟨l₀, h_step_15583, h₀⟩, h_step_34892⟩ :=
    hS Ω F F b.1 _ _ _ _ _ _ (aux_sym_4115 (by omega)).1 l1 (aux_sym_6189 (by omega)).1 aux_sym_1247 (aux_sym_4115 (by omega)).2 (aux_sym_6189 (by omega)).2
      s hs.1 hs0
  have hμ : b.1 c₀ ≠ 0 := by simpa using hc₀
  rw [← Fintype.sum_prod_type' (f := fun l l' => (γ l l' • f l) ⊗ₜ[Ω] f' l')] at hsum
  have h_step_17180 : ∑ p : Fin r × Fin r', (γ p.1 p.2 • f p.1) ⊗ₜ[Ω] f' p.2 ∈ aux_sym_7754 X.D i :=
    (Submodule.smul_mem_iff _ hc₀).1 (hsum ▸ hs.2)
  have aux_sym_7635 : ∀ p : Fin r × Fin r', M.aux_sym_4658 X a β.1 (γ p.1 p.2 • f p.1) ≤ 1 := fun p => (aux_lem_4613 on _ _).le.trans (hγ _ _)
  have aux_sym_4725 : ∀ p : Fin r × Fin r', M.aux_sym_4658 X a' β.1 (f' p.2) ≤ 1 := fun p => (aux_eq_lem_14122 aux_sym_10396 _).le
  obtain ⟨v1, v2⟩ := hV L Ω F t ht hg X b S M hM a a' i β.1
  have up : b.1 c ≤ b.1 c₀ := by
    rw [← aux_sym_1515, hsum, map_smul, aux_sym_8712]
    exact mul_le_of_le_one_right' (v1 _ (sum_mem fun p _ => aux_mem_lem_279 (aux_sym_7635 p) (aux_sym_4725 p)) h_step_17180)
  obtain ⟨E, aux_sym_4735, aux_sym_2947⟩ := hP L Ω F t ht hg X b S M hM hB β hβ h1 hd a (b.1 c₀) (by omega) hμ
  obtain ⟨E', h_step_8508, h_step_37692⟩ := hP L Ω F t ht hg X b S M hM hB β hβ h1 hd a' (b.1 c₀) (by omega) hμ
  choose g hg' using fun p : Fin r × Fin r' => res _ (hγ p.1 p.2)
  have hrf : ∀ p : Fin r × Fin r', M.aux_sym_8801 X a (γ p.1 p.2 • f p.1) β.1 = g p • M.aux_sym_8801 X a (f p.1) β.1 := fun p => by
    simpa using (h_step_37671 1 fun _ => f p.1).2 (fun _ => γ p.1 p.2) (fun _ => g p) (fun _ => (aux_eq_lem_14122 on _).le)
      fun _ => hg' p
  have key := hE L (S.K β.1) (S.X β.1) h1 E E' i _ ⟨sum_mem fun p _ => ?_, v2 _ _ _ aux_sym_7635 aux_sym_4725 h_step_17180⟩ fun h0 => ?_
  · have aux_sym_5336 : (4 * i : ℝ) ≤ E.aux_sym_377 + E'.aux_sym_377 := by exact_mod_cast key
    have aux_sym_5555 := le_of_nnreal_lem_177 hbc up
    have aux_sym_3657 := mul_le_mul_of_nonneg_right aux_sym_5336 hl.le
    nlinarith
  · by_cases h : b.1 (γ p.1 p.2) = 1
    · rw [hrf]
      exact mem_of_submodule_lem_48 (Submodule.smul_mem _ _ (aux_sym_2947 _ (hf _) (aux_eq_lem_14122 on _) (h_step_34892 _ _ h).1))
        (h_step_37692 _ (hf' _) (aux_eq_lem_14122 aux_sym_10396 _) (h_step_34892 _ _ h).2)
    · have : M.aux_sym_8801 X a (γ p.1 p.2 • f p.1) β.1 = 0 := by
        by_contra h'
        exact h ((aux_lem_4613 on _ _).symm.trans ((aux_sym_6887 _ (aux_sym_7635 p)).1 h'))
      rw [this, zero_tmul]
      exact Submodule.zero_mem _
  · have ind := ((h_step_37671 r f).1 on).tmul_of_isDomain ((aux_sym_5731 r' f').1 aux_sym_10396)
    simp only [hrf, ← smul_tmul'] at h0
    have := Fintype.linearIndependent_iff.1 ind g h0 (l₀, h_step_15583)
    exact (aux_sym_6887 _ (aux_sym_7635 (l₀, h_step_15583))).2 ((aux_lem_4613 on _ _).trans h₀) (by rw [hrf, this, zero_smul])

end aux_sym_5167.AuxNs6291.AuxNs417
