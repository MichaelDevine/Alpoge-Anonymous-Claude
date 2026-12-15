import Proofs.PolynomialRings.TowerBoundsFinrankSeparableExists

noncomputable section
namespace Arithmetic2.TowerBounds
open NumberField Module Arithmetic2.V.EffectiveForm Arithmetic2.V.SharpForm Arithmetic2.CompleteVarieties

namespace CoreArithmeticNs2302

theorem discr_log_abs_le_lem_36 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))

theorem combinatorics_graph_le_lem_848 {X Y d : ℕ} {L : ℝ} (hd : 1 ≤ d) (hL : 0 ≤ L) (h : X ≤ Y) :
    (X : ℝ) * (d * (1 + Real.log d) ^ X + L) ≤ (Y : ℝ) * (d * (1 + Real.log d) ^ Y + L) := by
  have hc : 1 ≤ 1 + Real.log d := le_add_of_nonneg_right (Real.log_natCast_nonneg d)
  have h1 : (d : ℝ) * (1 + Real.log d) ^ X + L ≤ d * (1 + Real.log d) ^ Y + L := by
    have := pow_le_pow_right₀ hc h
    gcongr
  have h0 : (0 : ℝ) ≤ d * (1 + Real.log d) ^ X + L := by positivity
  have h2 : (X : ℝ) ≤ Y := by exact_mod_cast h
  exact mul_le_mul h2 h1 h0 (Nat.cast_nonneg Y)

theorem core_arithmetic_prop_lem_2752 {X Y : ℕ → ℕ → ℕ} (hXY : ∀ g j, X g j ≤ Y g j)
    (h : CoreArithmeticNs2792 (fun g j _ => X g j) fun g j d L => X g j * (d * (1 + Real.log d) ^ X g j + L)) :
    CoreArithmeticNs2792 (fun g j _ => Y g j) fun g j d L => Y g j * (d * (1 + Real.log d) ^ Y g j + L) := by
  intro g j k _ _ V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F _ _ _ P hP
  refine (h g j k V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F P hP).imp ?_ fun hb c T D hh hc hD =>
    (hb c T D hh hc hD).trans (add_le_add le_rfl ?_)
  · rintro ⟨H, hH, ⟨hd, hc⟩, hz⟩
    exact ⟨H, hH, ⟨hd.trans (hXY g j), hc.trans (Nat.pow_le_pow_right two_pos (hXY g j))⟩, hz⟩
  · exact combinatorics_graph_le_lem_848 Module.finrank_pos (discr_log_abs_le_lem_36 F) (hXY g j)

end CoreArithmeticNs2302

theorem core_arithmetic_eq_lem_20270 : CoreArithmeticNs2302 := fun hle h =>
  CoreArithmeticNs2302.core_arithmetic_prop_lem_2752 (X := polynomialRingsDef_964) (Y := threeFold) hle h

end Arithmetic2.TowerBounds
