import Proofs.Valuation.ValuationDerivationPoly2
import Proofs.Valuation.ValuationDerivationSubmoduleMem

namespace aux_sym_5167.AuxNs6291.AuxNs417

open Module TensorProduct
open scoped NNReal Classical

theorem aux_lem_4555 : auxDef_6780 := by
  intro cl hm hT hL hE hK L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB β hβ a a' i N ha ha' s hs c y hy hc hgm aux_sym_8036 h_step_26621
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact aux_sym_8036 (by simpa [AuxStruct121.aux_sym_8801] using hM.toAuxStruct159.aux_eq_zero_lem_566 β.1)
  have main : ∀ η > (0 : ℝ), (i - N : ℝ) * M.aux_decl_49 β / 2 ≤ aux_sym_6360 (b.1 c) + (i + N) * η / 2 := by
    intro η hη
    obtain ⟨m, x, y', c₀, A, h⟩ := hT L Ω F t ht hg X b S M hM hB β hβ η hη
    have hc₀ : algebraMap Ω F c₀ ≠ 0 := by simpa using h.size.1
    have hξ : m (x / algebraMap Ω F c₀) = 1 := by simpa using (h.aux_sym_3533 0).2
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hξ
    have h_step_14152 : X.D x ≠ 0 := by
      obtain ⟨D, hD⟩ := cl.aux_sym_4124 Ω F x fun e he => by
        have := (h.aux_sym_3533 (e / c₀)).2
        rw [he, map_div₀, sub_self, map_zero] at this
        exact absurd (this ▸ le_max_left _ _) (by simp)
      intro h0
      rw [cl.fld_949 Ω F X.D D X.x X.hD] at hD
      simp [h0] at hD
    set u := x / X.D x with hu
    have hu0 : u ≠ 0 := div_ne_zero hx0 h_step_14152
    have aux_sym_3679 := hE Ω F b.1 m (x / algebraMap Ω F c₀) c₀ A (fun e => (h.aux_sym_3533 e).1) hξ h.size.2.1.le h.le
      (fun f hf => by
        obtain ⟨e, he, f', hf', f'', hf'', rfl⟩ := h.split f hf
        refine ⟨e, he, f', hf', f'', hf'', ?_⟩
        have e' : y' = algebraMap Ω F c₀ ^ 2 / x := by rw [eq_div_iff hx0, mul_comm, h.mul, map_pow]
        rw [e', Algebra.smul_def, Algebra.smul_def]
        field_simp) i
    obtain ⟨aux_sym_6589, hlead⟩ := hL Ω F X.D u (u ^ a) (u ^ a') i s hs.2
    have small := hK Ω F b.1 m (x / algebraMap Ω F c₀) (b.1 c₀) (u • X.D) i h.size.2.1.le
      (by
        rw [Derivation.smul_apply, div_eq_inv_mul x (algebraMap Ω F c₀), ← map_inv₀, ← Algebra.smul_def,
          Derivation.map_smul, smul_comm, smul_eq_mul, hu, div_mul_cancel₀ _ h_step_14152])
      (fun f => by
        have := h.aux_sym_1508 f
        rwa [Derivation.smul_apply, smul_eq_mul, hu, div_mul_eq_mul_div])
      (hm.gaussSum L Ω F t ht X b m _ h.aux_sym_3533) _
      (aux_mem_lem_128 (fun f hf => aux_sym_3679 (mul_comm f _ ▸ (h.form a ha f hf.1 hf.2).1))
        (fun f hf => aux_sym_3679 (mul_comm f _ ▸ (h.form a' ha' f hf.1 hf.2).1)) hs.1) aux_sym_6589
    have e : u ^ a * u ^ a' * u ^ i * aux_sym_7426 X.D i s = algebraMap Ω F c * (y * u ^ (a + a' + i)) := by
      rw [hgm, Algebra.smul_def, zpow_add₀ hu0, zpow_add₀ hu0, zpow_natCast]
      ring
    have h1 : b.1 c ≠ 0 := by simpa using hc
    have h2 : m (y * u ^ (a + a' + i)) ≠ 0 := by simpa using ⟨hy0, zpow_ne_zero _ (by simpa using hu0)⟩
    rw [hlead, e, map_mul, (h.aux_sym_3533 c).1] at small
    have h3 := le_of_nnreal_lem_177 (mul_ne_zero h1 h2) small
    rw [aux_lem_10854 h1 h2, aux_lem_27474] at h3
    have h4 := (h.form (a + a' + i) (by omega) y hy.1 hy.2).2 aux_sym_8036
    have h5 : 0 ≤ aux_sym_6360 (b.1 c₀) := aux_le_lem_9167 h.size.2.1.le
    have aux_sym_10106 := h.size.2.2.1
    have h7 := h.size.2.2.2
    have h_step_21241 : (β.2.aux_sym_61 (M.aux_sym_8801 X (a + a' + i) y β.1 * S.gen β ^ (a + a' + i)) : ℝ) ≤ N := by exact_mod_cast h_step_26621
    have h_step_256 := mul_le_mul_of_nonneg_right h_step_21241 (by linarith : 0 ≤ (M.aux_decl_49 β + η) / 2)
    have h_step_42554 := mul_le_mul_of_nonneg_left aux_sym_10106 (by positivity : (0 : ℝ) ≤ i)
    nlinarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hp : (0 : ℝ) < i + N + 1 := by positivity
  refine (main (ε / (i + N + 1)) (by positivity)).trans (add_le_add le_rfl ?_)
  rw [div_le_iff₀ two_pos, mul_div_assoc', div_le_iff₀ hp]
  have : (0 : ℝ) ≤ i + N := by positivity
  nlinarith

end aux_sym_5167.AuxNs6291.AuxNs417
