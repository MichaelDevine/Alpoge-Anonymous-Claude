import Proofs.MatrixLinear.CoreArithmeticNs2264FinrankLinIndep
import Proofs.CoreArithmetic.CoreArithmeticNs3662ValuesLogIff4

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264

open Module Finset
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_15106 : IsMatrixLinearEqPred514 := by
  intro hA L Ω _ _ _ t hb N N' b
  have matrixLinearDef_444 := hA.mean L Ω t hb
  refine ⟨?_, fun e u ζ γ h k n c hc hn => ?_⟩
  · obtain ⟨hu, ⟨w, hw, hwu⟩, -⟩ := matrixLinearDef_444.deriv_norm_eventually_lem N b
    obtain ⟨e, u, ζ, γ, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98, -⟩ := matrixLinearDef_444.core_arithmetic_prop_of_prime_lem_8 N N' b w hw hwu
    have : e * matrixLinearDef_900 (b.1 u) = b.tensor_liouville_prop_lem_2 N := by rw [← hwu, ← h2, map_pow, card_eq_lem_550]
    exact ⟨e, u, ζ, γ, h1, h3, ⟨pos_of_mul_pos_right (this ▸ hu) (Nat.cast_nonneg e), this⟩, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98⟩
  have hL : ∀ (g : Ω ≃ₐ[N.1] Ω) (x : L), g (algebraMap L Ω x) = algebraMap L Ω x := fun g x =>
    g.commutes ⟨_, N.1.algebraMap_mem (algebraMap L _ x)⟩
  have hk : ∀ k : ℕ, (∀ a, b.1 ((γ ^ k) a) = b.1 a) ∧ (γ ^ k) u = algebraMap L Ω (ζ ^ k) * u := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      refine ⟨fun a => by rw [pow_succ', AlgEquiv.mul_apply, ← h.core_arithmetic_exists_lem_1016, ih.1], ?_⟩
      rw [pow_succ', AlgEquiv.mul_apply, ih.2, map_mul, hL, h.artin_galois_eq_lem_10512, pow_succ, map_mul, mul_assoc]
  have hu : u ≠ 0 := by
    rintro rfl
    simpa [matrixLinearDef_900] using h.size.1
  have h_nat_deg_hyp_74 := pow_ne_zero n hu
  have h0 := (Valuation.ne_zero_iff b.1).2 hc
  have h_deriv_hyp_28 := (Valuation.ne_zero_iff b.1).2 h_nat_deg_hyp_74
  rw [← card_eq_lem_550, ← map_pow] at hn
  have h1 : b.1 (c / u ^ n) = 1 := by
    rw [map_div₀, le_antisymm ((log_iff_lem_6 h_deriv_hyp_28 h0).1 hn.ge) ((log_iff_lem_6 h0 h_deriv_hyp_28).1 hn.le), div_self h_deriv_hyp_28]
  obtain ⟨a, rfl⟩ : ∃ a, c = a * u ^ n := ⟨c / u ^ n, by field_simp⟩
  rw [mul_div_cancel_right₀ _ h_nat_deg_hyp_74] at h1
  have ha : a ≠ 0 := left_ne_zero_of_mul hc
  obtain ⟨x, hx⟩ := matrixLinearDef_444.residue b a h1.le
  have e1 : (γ ^ k) (a * u ^ n) / (a * u ^ n) - algebraMap L Ω (ζ ^ (k * n)) =
      algebraMap L Ω (ζ ^ (k * n)) * (((γ ^ k) (a - algebraMap L Ω x) - (a - algebraMap L Ω x)) / a) := by
    rw [map_mul, map_pow, (hk k).2, map_sub, hL, pow_mul, map_pow _ _ n, mul_pow]
    field_simp
    ring
  rw [e1, map_mul, map_div₀, h1, div_one]
  exact mul_lt_one_of_nonneg_of_lt_one_right (b.artin_galois_exists_lem_4 _) zero_le
    (b.1.map_sub_lt (((hk k).1 _).trans_lt hx) hx)

end Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264
