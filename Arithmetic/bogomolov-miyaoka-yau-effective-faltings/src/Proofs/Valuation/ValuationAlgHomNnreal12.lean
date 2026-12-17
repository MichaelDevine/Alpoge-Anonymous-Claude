import Proofs.Derivation.DerivationMatrixDet29
import Proofs.Valuation.ValuationRingHomAlgHomEq

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs3879

open Module Finset
open scoped NNReal Classical

theorem aux_lem_19512 : auxDef_4084 := by
  intro hA L Ω _ _ _ t hb N N' b
  have aux_sym_3102 := hA.mean L Ω t hb
  refine ⟨?_, fun e u ζ γ h k n c hc hn => ?_⟩
  · obtain ⟨hu, ⟨w, hw, hwu⟩, -⟩ := aux_sym_3102.aux_sym_4795 N b
    obtain ⟨e, u, ζ, γ, h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241, -⟩ := aux_sym_3102.aux_sym_939 N N' b w hw hwu
    have : e * aux_sym_6360 (b.1 u) = b.aux_sym_303 N := by rw [← hwu, ← h2, map_pow, aux_lem_27474]
    exact ⟨e, u, ζ, γ, h1, h3, ⟨pos_of_mul_pos_right (this ▸ hu) (Nat.cast_nonneg e), this⟩, h4, h5, aux_sym_10106, h7, h_step_21241⟩
  have hL : ∀ (g : Ω ≃ₐ[N.1] Ω) (x : L), g (algebraMap L Ω x) = algebraMap L Ω x := fun g x =>
    g.commutes ⟨_, N.1.algebraMap_mem (algebraMap L _ x)⟩
  have hk : ∀ k : ℕ, (∀ a, b.1 ((γ ^ k) a) = b.1 a) ∧ (γ ^ k) u = algebraMap L Ω (ζ ^ k) * u := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      refine ⟨fun a => by rw [pow_succ', AlgEquiv.mul_apply, ← h.aux_sym_8187, ih.1], ?_⟩
      rw [pow_succ', AlgEquiv.mul_apply, ih.2, map_mul, hL, h.aux_sym_10938, pow_succ, map_mul, mul_assoc]
  have hu : u ≠ 0 := by
    rintro rfl
    simpa [aux_sym_6360] using h.size.1
  have h_step_51652 := pow_ne_zero n hu
  have h0 := (Valuation.ne_zero_iff b.1).2 hc
  have h_step_51736 := (Valuation.ne_zero_iff b.1).2 h_step_51652
  rw [← aux_lem_27474, ← map_pow] at hn
  have h1 : b.1 (c / u ^ n) = 1 := by
    rw [map_div₀, le_antisymm ((iff_of_nnreal_lem_7 h_step_51736 h0).1 hn.ge) ((iff_of_nnreal_lem_7 h0 h_step_51736).1 hn.le), div_self h_step_51736]
  obtain ⟨a, rfl⟩ : ∃ a, c = a * u ^ n := ⟨c / u ^ n, by field_simp⟩
  rw [mul_div_cancel_right₀ _ h_step_51652] at h1
  have ha : a ≠ 0 := left_ne_zero_of_mul hc
  obtain ⟨x, hx⟩ := aux_sym_3102.residue b a h1.le
  have e1 : (γ ^ k) (a * u ^ n) / (a * u ^ n) - algebraMap L Ω (ζ ^ (k * n)) =
      algebraMap L Ω (ζ ^ (k * n)) * (((γ ^ k) (a - algebraMap L Ω x) - (a - algebraMap L Ω x)) / a) := by
    rw [map_mul, map_pow, (hk k).2, map_sub, hL, pow_mul, map_pow _ _ n, mul_pow]
    field_simp
    ring
  rw [e1, map_mul, map_div₀, h1, div_one]
  exact mul_lt_one_of_nonneg_of_lt_one_right (b.alg_hom_le_lem _) zero_le
    (b.1.map_sub_lt (((hk k).1 _).trans_lt hx) hx)

end aux_sym_5167.AuxNs6291.AuxNs3879
