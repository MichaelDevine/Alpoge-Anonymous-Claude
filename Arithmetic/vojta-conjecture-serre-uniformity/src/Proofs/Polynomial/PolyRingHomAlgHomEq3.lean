module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly3

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs6472
open Polynomial

theorem poly_eq_of_ring_hom_complex_lem (s : ℕ) (χ : auxDef_9537 s →+* ℂ) (c : ℂ) :
    ∀ (n : ℕ) (q : Polynomial (auxDef_9537 s)), q.natDegree = n → q.Monic → (q.map χ).IsRoot c →
      ∃ y, q.IsRoot y ∧ χ y = c := by
  intro n
  induction n with
  | zero =>
    intro q aux_sym_8921 hq hc
    rw [Polynomial.eq_one_of_monic_natDegree_zero hq aux_sym_8921, Polynomial.map_one] at hc
    simp at hc
  | succ n ih =>
    intro q aux_sym_8921 hq hc
    set ι := algebraMap (auxDef_9537 s) (auxDef_5737 s)
    have h_step_13311 : (q.map ι).natDegree = n + 1 := by rw [hq.natDegree_map, aux_sym_8921]
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (q.map ι)
      (Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)).ne'
    have h_step_19002 : IsIntegral (auxDef_9537 s) z := ⟨q, hq, by rwa [Polynomial.IsRoot, Polynomial.eval_map] at hz⟩
    have h_step_27280 : IsIntegral (mvpolyDef_89 s) z := isIntegral_trans z h_step_19002
    let y₁ : auxDef_9537 s := ⟨z, h_step_27280⟩
    have hy₁ : q.IsRoot y₁ := by
      apply Subtype.val_injective
      change ι (q.eval y₁) = ι 0
      rw [map_zero, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map]
      exact hz
    set q₁ := q /ₘ (X - C y₁)
    have hfac : (X - C y₁) * q₁ = q := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hy₁
    have hq₁ : q₁.Monic := Polynomial.Monic.of_mul_monic_left (Polynomial.monic_X_sub_C y₁) (by rw [hfac]; exact hq)
    have h_step_24199 : q₁.natDegree = n := by
      rw [Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C y₁), aux_sym_8921, Polynomial.natDegree_X_sub_C]
      omega
    have aux_sym_5060 : (q.map χ).eval c = (c - χ y₁) * (q₁.map χ).eval c := by
      rw [← hfac, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [Polynomial.IsRoot, aux_sym_5060] at hc
    rcases mul_eq_zero.mp hc with h | h
    · exact ⟨y₁, hy₁, (sub_eq_zero.mp h).symm⟩
    · obtain ⟨y, hy, hyc⟩ := ih q₁ h_step_24199 hq₁ h
      refine ⟨y, ?_, hyc⟩
      rw [Polynomial.IsRoot, ← hfac, Polynomial.eval_mul]
      rw [Polynomial.IsRoot] at hy
      rw [hy, mul_zero]

theorem aux_sym_4325 : AuxNs4139 := fun s q χ c hq hc =>
  poly_eq_of_ring_hom_complex_lem s χ c q.natDegree q rfl hq hc

end aux_sym_5167.aux_sym_10678.AuxNs6472
