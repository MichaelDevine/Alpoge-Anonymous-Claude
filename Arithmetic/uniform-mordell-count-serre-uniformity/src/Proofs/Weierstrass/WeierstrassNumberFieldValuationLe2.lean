module

public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField9

@[expose] public section

namespace AuxNs3019.AuxNs4284

open aux_sym_4157 IsDedekindDomain NumberField WeierstrassCurve

private theorem aux_le_lem_9178 (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℤ) :
    v.valuation ℚ (n : ℚ) ≤ 1 := by
  simpa using v.valuation_le_one (K := ℚ) (n : 𝓞 ℚ)

private theorem of_weierstrass_lem_11 (v : HeightOneSpectrum (𝓞 ℚ)) (W : WeierstrassCurve ℤ) :
    AuxNs5239 v (W.baseChange ℚ) := by
  simp only [AuxNs5239, DivAtInternal, Nat.cast_zero, neg_zero, WithZero.exp_zero]
  exact ⟨aux_le_lem_9178 v _, aux_le_lem_9178 v _,
    aux_le_lem_9178 v _, aux_le_lem_9178 v _, aux_le_lem_9178 v _⟩

private theorem aux_eq_lem_7271 (v : HeightOneSpectrum (𝓞 ℚ)) {a b : ℤ}
    (h : IsCoprime a b) : v.valuation ℚ (a : ℚ) = 1 ∨ v.valuation ℚ (b : ℚ) = 1 := by
  obtain ⟨x, y, hxy⟩ := h
  have hq : (x : ℚ) * a + y * b = 1 := by exact_mod_cast hxy
  by_contra aux_sym_8036
  rw [not_or] at aux_sym_8036
  have ha := lt_of_le_of_ne (aux_le_lem_9178 v a) aux_sym_8036.1
  have hb := lt_of_le_of_ne (aux_le_lem_9178 v b) aux_sym_8036.2
  have hlt : v.valuation ℚ ((x : ℚ) * a + y * b) < 1 := by
    refine Valuation.map_add_lt _ ?_ ?_ <;> rw [map_mul]
    · exact (mul_le_of_le_one_left' (aux_le_lem_9178 v x)).trans_lt ha
    · exact (mul_le_of_le_one_left' (aux_le_lem_9178 v y)).trans_lt hb
  rw [hq, map_one] at hlt
  exact lt_irrefl _ hlt

theorem aux_lem_33419 : auxDef_3636 := by
  intro hunit W hΔ hcop
  have h_step_49070 : (W.baseChange ℚ).Δ ≠ 0 := by simpa [baseChange, map_Δ] using hΔ
  have aux_sym_4200 (v : HeightOneSpectrum (𝓞 ℚ)) : aux_sym_164 v (W.baseChange ℚ) ≠ 2 := by
    have := hunit ℚ v _ h_step_49070 (of_weierstrass_lem_11 v W) (by
      simpa [baseChange, map_Δ, map_c₄] using aux_eq_lem_7271 v hcop)
    omega
  simp [weierstrassFinrankIdealDef, aux_sym_4200]

end AuxNs3019.AuxNs4284
