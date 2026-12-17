import Proofs.NumberField.NumberFieldMod33
import Proofs.Weierstrass.WeierstrassPolyRingHomEq2
import Proofs.Weierstrass.WeierstrassNumberFieldMatrix18

namespace aux_sym_5167.AuxNs404.AuxNs248

open AuxNs3019 AuxNs3019.AuxNs273 aux_sym_5167.AuxNs404.AuxNs267 Module NumberField

theorem aux_le_lem_6898 {a b c : ℕ} (ha : a + 1 ≤ c) (hb : b + 10 ≤ a) (h4 : 4 ≤ a) :
    1000 * 2 ^ 2 ^ a + (2 ^ 2 ^ b) ^ 600 + 20 ≤ 2 ^ 2 ^ c := by
  have h1 : (2 ^ 2 ^ b) ^ 600 ≤ 2 ^ 2 ^ a := by
    rw [← pow_mul]
    refine Nat.pow_le_pow_right two_pos (le_trans ?_ (Nat.pow_le_pow_right two_pos hb))
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (by norm_num)
  have h2 : 2 ^ 2 ^ 4 ≤ 2 ^ 2 ^ a := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h4)
  have h3 : 2 ^ 2 ^ a * 2 ^ 2 ^ a ≤ 2 ^ 2 ^ c := by
    rw [← pow_add, ← mul_two, ← pow_succ]
    exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos ha)
  have h5 := Nat.mul_le_mul_right (2 ^ 2 ^ a) h2
  omega

theorem aux_le_lem_6917 {d : ℕ} (hd : 1 ≤ d) :
    auxDef_8252 auxDef_4063 d + 20 ≤ 2 ^ 2 ^ 2 ^ (360 * d ^ 2 + 13) := by
  have h1 : 6 * (60 * d ^ 2) = 360 * d ^ 2 := by ring
  have h2 : 2 ^ (d + 2) ≤ 2 ^ (360 * d ^ 2) := Nat.pow_le_pow_right two_pos (by nlinarith)
  have h3 : 0 < 2 ^ d := Nat.two_pow_pos d
  unfold auxDef_8252 auxDef_4063 auxDef_13205
  rw [h1]
  rw [pow_add] at h2
  refine aux_le_lem_6898 ?_ (by omega) (by omega)
  rw [pow_add]
  omega

theorem aux_lem_12542 (h : weierstrassNumberFieldFinrankDef_38 (auxDef_8252 auxDef_4063)) : StrongUniformityInternal := by
  intro F _ _ W p hΔ h_step_35176 hp hB
  have hlt := (aux_le_lem_6917 finrank_pos).trans_lt hB
  by_cases hD : (p : ℤ) ∣ discr F
  · obtain ⟨e, he, hg⟩ := h F W p hΔ h_step_35176 hp (lt_of_le_of_lt (Nat.le_add_right _ _) hlt)
    exact ⟨e, he, fun g aux_sym_6395 => hg ⟨g, aux_sym_6395.resolve_right (not_not.2 hD)⟩⟩
  · obtain ⟨e, he, hg⟩ := aux_lem_16914 h F W p hΔ h_step_35176 hp hlt hD
    exact ⟨e, he, fun g _ => hg g⟩

theorem of_weierstrass_number_field_lem
    (h : ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N m : ℕ),
      finrank ℚ K ≤ m → weierstrassRingHomComplexDef_3 W → aux_sym_8266.weierstrassAlgHomDef_3 W N → (N : ℝ) ≤ 6 * (10 ^ 1800) ^ 2 *
        (2 * 180 * (aux_sym_8266.aux_sym_2312 (auxDef_11829 (6 * m)) 1 (finrank ℚ K) : ℝ) ^ (aux_sym_8266.aux_sym_5336 + 2)) ^ (2 * 180 : ℝ)) :
    weierstrassNumberFieldFinrankDef_71 auxDef_4063 := by
  intro F _ _ W T m hΔ h_step_35176 hm hT
  have : W.IsElliptic := ⟨hΔ.isUnit⟩
  have h1 := h F W (addOrderOf T) m hm h_step_35176 ⟨T, rfl, hT⟩
  rw [show (2 * 180 : ℝ) = (360 : ℕ) by norm_num, Real.rpow_natCast] at h1
  refine le_trans ?_ (aux_le_lem_243 hm)
  generalize aux_sym_8266.aux_sym_5336 + 2 = k at h1 ⊢
  exact_mod_cast h1

end aux_sym_5167.AuxNs404.AuxNs248
