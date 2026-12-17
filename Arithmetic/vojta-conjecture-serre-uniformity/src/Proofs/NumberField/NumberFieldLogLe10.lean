import Proofs.MvPolynomial.MvpolyOptionAeval2

noncomputable section
namespace aux_sym_5167.AuxNs1827
open NumberField Module aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1303 aux_sym_5167.AuxNs416

namespace AuxNs3928

theorem log_le_lem_509 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))

theorem aux_le_lem_2929 {X Y d : ℕ} {L : ℝ} (hd : 1 ≤ d) (hL : 0 ≤ L) (h : X ≤ Y) :
    (X : ℝ) * (d * (1 + Real.log d) ^ X + L) ≤ (Y : ℝ) * (d * (1 + Real.log d) ^ Y + L) := by
  have hc : 1 ≤ 1 + Real.log d := le_add_of_nonneg_right (Real.log_natCast_nonneg d)
  have h1 : (d : ℝ) * (1 + Real.log d) ^ X + L ≤ d * (1 + Real.log d) ^ Y + L := by
    have := pow_le_pow_right₀ hc h
    gcongr
  have h0 : (0 : ℝ) ≤ d * (1 + Real.log d) ^ X + L := by positivity
  have h2 : (X : ℝ) ≤ Y := by exact_mod_cast h
  exact mul_le_mul h2 h1 h0 (Nat.cast_nonneg Y)

theorem aux_lem_23499 {X Y : ℕ → ℕ → ℕ} (hXY : ∀ g j, X g j ≤ Y g j)
    (h : AuxNs4761 (fun g j _ => X g j) fun g j d L => X g j * (d * (1 + Real.log d) ^ X g j + L)) :
    AuxNs4761 (fun g j _ => Y g j) fun g j d L => Y g j * (d * (1 + Real.log d) ^ Y g j + L) := by
  intro g j k _ _ V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F _ _ _ P hP
  refine (h g j k V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F P hP).imp ?_ fun hb c T D hh hc hD =>
    (hb c T D hh hc hD).trans (add_le_add le_rfl ?_)
  · rintro ⟨H, hH, ⟨hd, hc⟩, hz⟩
    exact ⟨H, hH, ⟨hd.trans (hXY g j), hc.trans (Nat.pow_le_pow_right two_pos (hXY g j))⟩, hz⟩
  · exact aux_le_lem_2929 Module.finrank_pos (log_le_lem_509 F) (hXY g j)

end AuxNs3928

theorem aux_lem_26283 : AuxNs3928 := fun hle h =>
  AuxNs3928.aux_lem_23499 (X := auxDef_10831) (Y := auxDef_7953) hle h

end aux_sym_5167.AuxNs1827
