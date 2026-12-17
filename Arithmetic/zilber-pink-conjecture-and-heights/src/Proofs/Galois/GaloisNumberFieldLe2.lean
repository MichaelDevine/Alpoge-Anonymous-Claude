module
public import Proofs.Measure.MeasureGaloisNumberField309
public import Proofs.General.AuxLeLemmas199

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_9833

theorem le_of_galois_number_field_lem (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c₁ k : ℕ) (hc₁ : 1 ≤ c₁)
    (hk : 1 ≤ k) :
    ∃ c : ℕ, ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503), w.AuxNs3444 c sc g → ∃ sc' : AuxStruct286,
      sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc'.T = sc.T ^ k ∧
      sc'.τ ≤ sc.τ ∧ g.β⁻¹ ≤ sc'.τ ∧ sc'.τ ≤ (sc'.T ^ c₁)⁻¹ ∧
      sc'.e = (sc'.T ^ c₁)⁻¹ ∧ sc'.T ^ c₁ * sc.e ≤ sc'.e ∧
      sc'.T ^ c₁ * sc.G ≤ sc'.G ∧ (g.β * sc'.T) ^ c₁ ≤ sc'.G ∧ w.AuxNs3444 c₁ sc' g := by
  refine ⟨45 * k * c₁ + 5 * k, fun w sc g h_step_18731 => ?_⟩
  obtain ⟨hR, -, h_step_28634, aux_sym_10160⟩ := h_step_18731
  obtain ⟨⟨he, hτ⟩, hK, aux_sym_4200, h_step_49283, h_step_38957, h_step_34540, hlo, h_step_12496, hY⟩ := hR
  have aux_sym_6142 : k ≠ 0 := by omega
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  have hmono : ∀ {a b : ℕ}, a ≤ b → sc.T ^ a ≤ sc.T ^ b := fun h => pow_le_pow_right₀ aux_sym_9572 h
  have h_step_10953 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) h_step_49283
  have h_step_45916 : (0 : ℝ) < g.β := g.fld_2271
  have h_step_17974 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have h_step_26193 : ∀ {a b : ℕ}, a ≤ b → (g.β * sc.T) ^ a ≤ (g.β * sc.T) ^ b :=
    fun h => pow_le_pow_right₀ h_step_17974 h
  have h_step_48542 : k * c₁ ≤ 45 * k * c₁ + 5 * k := by nlinarith
  have h_step_13241 : (sc.T ^ k) ^ c₁ ≤ sc.T ^ (45 * k * c₁ + 5 * k) := by
    rw [← pow_mul]; exact hmono h_step_48542
  have h1 : (sc.T ^ k) ^ c₁ ≤ g.β := h_step_13241.trans h_step_49283
  have h2 : (sc.T ^ k) ^ (4 * c₁ + 4) ≤ g.β := by
    rw [← pow_mul]; exact le_trans (hmono (by nlinarith)) h_step_49283
  have h4 : (g.β * sc.T ^ k) ^ c₁ ≤ (g.β * sc.T) ^ (45 * k * c₁ + 5 * k) := by
    calc (g.β * sc.T ^ k) ^ c₁ ≤ ((g.β * sc.T) ^ k) ^ c₁ := by
          gcongr; rw [mul_pow]; gcongr; exact le_self_pow₀ h_step_10953 aux_sym_6142
      _ = (g.β * sc.T) ^ (k * c₁) := by rw [← pow_mul]
      _ ≤ _ := h_step_26193 h_step_48542
  have h5 : ((g.β * sc.T ^ k) ^ c₁ * (sc.T ^ k) ^ c₁) ^ 20 ≤
      (g.β * sc.T) ^ (45 * k * c₁ + 5 * k) := by
    calc ((g.β * sc.T ^ k) ^ c₁ * (sc.T ^ k) ^ c₁) ^ 20 = (g.β * sc.T ^ (2 * k)) ^ (20 * c₁) := by
          rw [← mul_pow, pow_mul]; ring
      _ ≤ ((g.β * sc.T) ^ (2 * k)) ^ (20 * c₁) := by
          gcongr; rw [mul_pow]; gcongr; exact le_self_pow₀ h_step_10953 (by omega)
      _ = (g.β * sc.T) ^ (2 * k * (20 * c₁)) := by rw [← pow_mul]
      _ ≤ _ := h_step_26193 (by nlinarith)
  have h_step_35489 : sc.T ≤ sc.T ^ k := le_self_pow₀ aux_sym_9572 aux_sym_6142
  have hX1 : (1 : ℝ) ≤ (sc.T ^ k) ^ c₁ := one_le_pow₀ (one_le_pow₀ aux_sym_9572)
  have h_step_54353 : (0 : ℝ) < (sc.T ^ k) ^ c₁ := lt_of_lt_of_le one_pos hX1
  have h_step_1663 : sc.T ^ k ≤ (sc.T ^ k) ^ c₁ := le_self_pow₀ (one_le_pow₀ aux_sym_9572) (by omega)
  have he0 : 0 < sc.e := sc.aux_sym_1729
  have h_step_41509 : 0 ≤ sc.G := le_trans (by linarith [sc.aux_sym_5686]) sc.aux_sym_10381
  have h_step_3134 : (0 : ℝ) < sc.T ^ (45 * k * c₁ + 5 * k) := pow_pos aux_sym_4786 _
  have hinv : sc.T ^ (45 * k * c₁ + 5 * k) ≤ sc.e⁻¹ := by
    rw [le_inv_comm₀ h_step_3134 he0]; exact he
  have h3 : ((sc.T ^ k) ^ c₁) ^ 2 ≤ sc.T ^ (45 * k * c₁ + 5 * k) := by
    rw [← pow_mul, ← pow_mul]; exact hmono (by nlinarith)
  have hYX : ((sc.T ^ k) ^ c₁) ^ 2 * sc.e ≤ 1 := by
    calc ((sc.T ^ k) ^ c₁) ^ 2 * sc.e ≤ sc.T ^ (45 * k * c₁ + 5 * k) * sc.e := by gcongr
      _ ≤ sc.e⁻¹ * sc.e := by gcongr
      _ = 1 := inv_mul_cancel₀ he0.ne'
  have h_step_33422 : sc.T ^ k ≤ max ((sc.T ^ k) ^ c₁ * sc.G) ((g.β * sc.T ^ k) ^ c₁) := by
    refine le_trans ?_ (le_max_right _ _)
    calc sc.T ^ k ≤ g.β * sc.T ^ k := le_mul_of_one_le_left (by positivity) h_step_10953
      _ ≤ (g.β * sc.T ^ k) ^ c₁ := le_self_pow₀ (by nlinarith [one_le_pow₀ (n := k) aux_sym_9572]) (by omega)
  have h_step_13443 : g.β⁻¹ ≤ (((sc.T ^ k) ^ c₁)⁻¹ / sc.T ^ k) ^ 4 := by
    have : (((sc.T ^ k) ^ c₁)⁻¹ / sc.T ^ k) ^ 4 = ((sc.T ^ k) ^ (4 * c₁ + 4))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, ← inv_pow, ← pow_mul]; ring_nf
    rw [this]; exact inv_anti₀ (by positivity) h2
  have hΛ : (max ((sc.T ^ k) ^ c₁ * sc.G) ((g.β * sc.T ^ k) ^ c₁) / ((sc.T ^ k) ^ c₁)⁻¹) ^ 20 ≤
      sc.ω.Λ := by
    rw [div_inv_eq_mul]
    rcases le_total ((sc.T ^ k) ^ c₁ * sc.G) ((g.β * sc.T ^ k) ^ c₁) with hm | hm
    · rw [max_eq_right hm]; exact h5.trans h_step_34540
    · rw [max_eq_left hm]
      refine le_trans ?_ sc.fld_1990
      gcongr
      rw [le_div_iff₀ he0]
      calc (sc.T ^ k) ^ c₁ * sc.G * (sc.T ^ k) ^ c₁ * sc.e = sc.G * (((sc.T ^ k) ^ c₁) ^ 2 * sc.e) := by
            ring
        _ ≤ sc.G * 1 := by gcongr
        _ = sc.G := mul_one _
  let sc' : AuxStruct286 :=
    { ω := sc.ω, n := sc.n, T := sc.T ^ k, e := ((sc.T ^ k) ^ c₁)⁻¹, τ := g.β⁻¹,
      G := max ((sc.T ^ k) ^ c₁ * sc.G) ((g.β * sc.T ^ k) ^ c₁), lo := sc.lo, Y := sc.Y,
      aux_sym_7862 := sc.aux_sym_7862, aux_sym_1418 := sc.aux_sym_1418, log_fld_46 := sc.log_fld_46.trans h_step_35489,
      aux_sym_5686 := sc.aux_sym_5686.trans h_step_35489, aux_sym_10381 := h_step_33422, aux_sym_1729 := inv_pos.mpr h_step_54353,
      aux_sym_2272 := by rw [one_div]; exact inv_anti₀ (by positivity) h_step_1663, aux_sym_3445 := inv_pos.mpr h_step_45916,
      fld_2523 := h_step_13443, fld_1990 := hΛ }
  have hζ : (sc.T ^ (45 * k * c₁ + 5 * k))⁻¹ ≤ ((sc.T ^ k) ^ c₁)⁻¹ := inv_anti₀ h_step_54353 h_step_13241
  have hW : aux_sym_4585 c₁ sc' g sc'.T :=
    ⟨hK.trans h_step_35489, aux_sym_4200.trans h_step_35489, h1, h4.trans h_step_38957, h4.trans h_step_34540, hlo, fun P hP => by
      obtain ⟨ha, hb⟩ := h_step_12496 P hP
      refine ⟨ha, hb.trans ?_⟩
      gcongr, hY⟩
  refine ⟨sc', rfl, rfl, rfl, rfl, rfl, hτ, le_rfl, inv_anti₀ (by positivity) h1, rfl, ?_, le_max_left _ _,
    le_max_right _ _, ⟨⟨le_rfl, le_rfl⟩, hW⟩, hW, AuxNs1686.AuxNs1736.mono w hζ h_step_28634, aux_sym_10160.trans h_step_35489⟩
  show (sc.T ^ k) ^ c₁ * sc.e ≤ ((sc.T ^ k) ^ c₁)⁻¹
  have h_step_46345 : (sc.T ^ k) ^ c₁ ≠ 0 := h_step_54353.ne'
  calc (sc.T ^ k) ^ c₁ * sc.e = ((sc.T ^ k) ^ c₁) ^ 2 * sc.e * ((sc.T ^ k) ^ c₁)⁻¹ := by
        first | (field_simp; ring) | field_simp
    _ ≤ 1 * ((sc.T ^ k) ^ c₁)⁻¹ := by gcongr
    _ = ((sc.T ^ k) ^ c₁)⁻¹ := one_mul _

end aux_sym_9833.Field.AuxNs305
