module
public import Proofs.Measure.MeasureZmodDistDefs4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

namespace aux_sym_9833
open aux_sym_4249

theorem aux_le_lem_4063 (c₁ : ℕ) (hc₁ : 1 ≤ c₁) :
    ∃ c : ℕ, ∀ (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → ∃ sc' : AuxStruct286,
      sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc'.T = sc.T ^ 20 ∧
      sc'.τ ≤ sc.τ ∧ g.β⁻¹ ≤ sc'.τ ∧ sc'.τ ≤ (sc'.T ^ c₁)⁻¹ ∧
      sc'.e = (sc'.T ^ c₁)⁻¹ ∧ sc'.T ^ c₁ * sc.e ≤ sc'.e ∧
      sc'.T ^ c₁ * sc.G ≤ sc'.G ∧ (g.β * sc'.T) ^ c₁ ≤ sc'.G ∧ AuxNs1240 c₁ sc' g := by
  refine ⟨900 * c₁ + 100, fun sc g hR => ?_⟩
  obtain ⟨⟨he, hτ⟩, hK, aux_sym_4200, h_step_49283, h_step_38957, h_step_34540, hlo, h_step_12496, hY⟩ := hR
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  have hmono : ∀ {a b : ℕ}, a ≤ b → sc.T ^ a ≤ sc.T ^ b := fun h => pow_le_pow_right₀ aux_sym_9572 h
  have h_step_10953 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) h_step_49283
  have h_step_45916 : (0 : ℝ) < g.β := g.fld_2271
  have h_step_17974 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have h_step_26193 : ∀ {a b : ℕ}, a ≤ b → (g.β * sc.T) ^ a ≤ (g.β * sc.T) ^ b :=
    fun h => pow_le_pow_right₀ h_step_17974 h
  have h1 : (sc.T ^ 20) ^ c₁ ≤ g.β := by
    rw [← pow_mul]; exact le_trans (hmono (by omega)) h_step_49283
  have h2 : (sc.T ^ 20) ^ (4 * c₁ + 4) ≤ g.β := by
    rw [← pow_mul]; exact le_trans (hmono (by omega)) h_step_49283
  have h3 : ((sc.T ^ 20) ^ c₁) ^ 2 ≤ sc.T ^ (900 * c₁ + 100) := by
    rw [← pow_mul, ← pow_mul]; exact hmono (by nlinarith)
  have h_step_54981 : (sc.T ^ 20) ^ c₁ ≤ sc.T ^ (900 * c₁ + 100) := by
    rw [← pow_mul]; exact hmono (by omega)
  have h_step_41847 : g.β * sc.T ^ 40 ≤ (g.β * sc.T) ^ 40 := by
    rw [mul_pow]; gcongr; exact le_self_pow₀ h_step_10953 (by norm_num)
  have h_step_27086 : g.β * sc.T ^ 20 ≤ (g.β * sc.T) ^ 20 := by
    rw [mul_pow]; gcongr; exact le_self_pow₀ h_step_10953 (by norm_num)
  have h4 : (g.β * sc.T ^ 20) ^ c₁ ≤ (g.β * sc.T) ^ (900 * c₁ + 100) := by
    calc (g.β * sc.T ^ 20) ^ c₁ ≤ ((g.β * sc.T) ^ 20) ^ c₁ := by gcongr
      _ = (g.β * sc.T) ^ (20 * c₁) := by rw [← pow_mul]
      _ ≤ _ := h_step_26193 (by omega)
  have h5 : ((g.β * sc.T ^ 20) ^ c₁ * (sc.T ^ 20) ^ c₁) ^ 20 ≤ (g.β * sc.T) ^ (900 * c₁ + 100) := by
    calc ((g.β * sc.T ^ 20) ^ c₁ * (sc.T ^ 20) ^ c₁) ^ 20 = (g.β * sc.T ^ 40) ^ (20 * c₁) := by
          rw [← mul_pow, pow_mul, ← pow_mul]; ring
      _ ≤ ((g.β * sc.T) ^ 40) ^ (20 * c₁) := by gcongr
      _ = (g.β * sc.T) ^ (40 * (20 * c₁)) := by rw [← pow_mul]
      _ ≤ _ := h_step_26193 (by omega)
  have h_step_44386 : sc.T ≤ sc.T ^ 20 := le_self_pow₀ aux_sym_9572 (by norm_num)
  have hX1 : (1 : ℝ) ≤ (sc.T ^ 20) ^ c₁ := one_le_pow₀ (one_le_pow₀ aux_sym_9572)
  have h_step_54353 : (0 : ℝ) < (sc.T ^ 20) ^ c₁ := lt_of_lt_of_le one_pos hX1
  have h_step_1663 : sc.T ^ 20 ≤ (sc.T ^ 20) ^ c₁ := le_self_pow₀ (one_le_pow₀ aux_sym_9572) (by omega)
  have h_step_41509 : 0 ≤ sc.G := le_trans (by linarith [sc.aux_sym_5686]) sc.aux_sym_10381
  have he0 : 0 < sc.e := sc.aux_sym_1729
  have h_step_3134 : (0 : ℝ) < sc.T ^ (900 * c₁ + 100) := pow_pos aux_sym_4786 _
  have hinv : sc.T ^ (900 * c₁ + 100) ≤ sc.e⁻¹ := by
    rw [le_inv_comm₀ h_step_3134 he0]; exact he
  have hYX : ((sc.T ^ 20) ^ c₁) ^ 2 * sc.e ≤ 1 := by
    calc ((sc.T ^ 20) ^ c₁) ^ 2 * sc.e ≤ sc.T ^ (900 * c₁ + 100) * sc.e := by gcongr
      _ ≤ sc.e⁻¹ * sc.e := by gcongr
      _ = 1 := inv_mul_cancel₀ he0.ne'
  have h_step_33422 : sc.T ^ 20 ≤ max ((sc.T ^ 20) ^ c₁ * sc.G) ((g.β * sc.T ^ 20) ^ c₁) := by
    refine le_trans ?_ (le_max_right _ _)
    calc sc.T ^ 20 ≤ g.β * sc.T ^ 20 := le_mul_of_one_le_left (by positivity) h_step_10953
      _ ≤ (g.β * sc.T ^ 20) ^ c₁ := le_self_pow₀ (by nlinarith [one_le_pow₀ (n := 20) aux_sym_9572]) (by omega)
  have h_step_13443 : g.β⁻¹ ≤ (((sc.T ^ 20) ^ c₁)⁻¹ / sc.T ^ 20) ^ 4 := by
    have : (((sc.T ^ 20) ^ c₁)⁻¹ / sc.T ^ 20) ^ 4 = ((sc.T ^ 20) ^ (4 * c₁ + 4))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, ← inv_pow, ← pow_mul]; ring_nf
    rw [this]; exact inv_anti₀ (by positivity) h2
  have hΛ : (max ((sc.T ^ 20) ^ c₁ * sc.G) ((g.β * sc.T ^ 20) ^ c₁) / ((sc.T ^ 20) ^ c₁)⁻¹) ^ 20 ≤
      sc.ω.Λ := by
    rw [div_inv_eq_mul]
    rcases le_total ((sc.T ^ 20) ^ c₁ * sc.G) ((g.β * sc.T ^ 20) ^ c₁) with hm | hm
    · rw [max_eq_right hm]; exact h5.trans h_step_34540
    · rw [max_eq_left hm]
      refine le_trans ?_ sc.fld_1990
      gcongr
      rw [le_div_iff₀ he0]
      calc (sc.T ^ 20) ^ c₁ * sc.G * (sc.T ^ 20) ^ c₁ * sc.e = sc.G * (((sc.T ^ 20) ^ c₁) ^ 2 * sc.e) := by ring
        _ ≤ sc.G * 1 := by gcongr
        _ = sc.G := mul_one _
  let sc' : AuxStruct286 :=
    { ω := sc.ω, n := sc.n, T := sc.T ^ 20, e := ((sc.T ^ 20) ^ c₁)⁻¹, τ := g.β⁻¹,
      G := max ((sc.T ^ 20) ^ c₁ * sc.G) ((g.β * sc.T ^ 20) ^ c₁), lo := sc.lo, Y := sc.Y,
      aux_sym_7862 := sc.aux_sym_7862, aux_sym_1418 := sc.aux_sym_1418, log_fld_46 := sc.log_fld_46.trans h_step_44386,
      aux_sym_5686 := sc.aux_sym_5686.trans h_step_44386, aux_sym_10381 := h_step_33422, aux_sym_1729 := inv_pos.mpr h_step_54353,
      aux_sym_2272 := by rw [one_div]; exact inv_anti₀ (by positivity) h_step_1663, aux_sym_3445 := inv_pos.mpr h_step_45916,
      fld_2523 := h_step_13443, fld_1990 := hΛ }
  refine ⟨sc', rfl, rfl, rfl, rfl, rfl, hτ, le_rfl, inv_anti₀ (by positivity) h1, rfl, ?_, le_max_left _ _,
    le_max_right _ _, ⟨⟨le_rfl, le_rfl⟩, ?_, ?_, h1, h4.trans h_step_38957, h4.trans h_step_34540, hlo, ?_, hY⟩⟩
  · show (sc.T ^ 20) ^ c₁ * sc.e ≤ ((sc.T ^ 20) ^ c₁)⁻¹
    have h_step_46345 : (sc.T ^ 20) ^ c₁ ≠ 0 := h_step_54353.ne'
    calc (sc.T ^ 20) ^ c₁ * sc.e = ((sc.T ^ 20) ^ c₁) ^ 2 * sc.e * ((sc.T ^ 20) ^ c₁)⁻¹ := by
          first | (field_simp; ring) | field_simp
      _ ≤ 1 * ((sc.T ^ 20) ^ c₁)⁻¹ := by gcongr
      _ = ((sc.T ^ 20) ^ c₁)⁻¹ := one_mul _
  · exact hK.trans h_step_44386
  · exact aux_sym_4200.trans h_step_44386
  · intro P hP
    obtain ⟨ha, hb⟩ := h_step_12496 P hP
    refine ⟨ha, hb.trans ?_⟩
    gcongr

end aux_sym_9833
