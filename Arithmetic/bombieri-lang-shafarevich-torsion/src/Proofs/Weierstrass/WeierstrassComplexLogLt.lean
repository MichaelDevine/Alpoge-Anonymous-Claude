module
public import Proofs.Weierstrass.MeasureIntegrableIntegral

public section

namespace AuxNs3019

open Real WeierstrassCurve

private lemma lt_of_weierstrass_lem_13 (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    0 < max (|W.c₄| ^ 3) (W.c₆ ^ 2) := by
  by_contra h
  rw [not_lt] at h
  have h4 : W.c₄ = 0 := by
    have h3 : |W.c₄| ^ 3 ≤ 0 := (le_max_left _ _).trans h
    have : |W.c₄| ≤ 0 := by
      by_contra h'
      rw [not_le] at h'
      linarith [pow_pos h' 3]
    exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
  have aux_sym_10106 : W.c₆ = 0 := by
    have : W.c₆ ^ 2 ≤ 0 := (le_max_right _ _).trans h
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm this (sq_nonneg _))
  apply hΔ
  have := W.c_relation
  rw [h4, aux_sym_10106] at this
  linarith

private lemma lt_of_weierstrass_lem_8 (W : WeierstrassCurve ℤ) : 0 < (aux_sym_5228 W : ℝ) := by
  unfold aux_sym_5228 prodDef_40
  exact_mod_cast Finset.prod_pos fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).pos
    split_ifs <;> positivity

private lemma complex_of_weierstrass_lem_2 (W : WeierstrassCurve ℤ) :
    auxDef_564 (W.map (Int.castRingHom ℂ)) = ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) := by
  simp only [auxDef_564, map_c₄, map_c₆, eq_intCast, Complex.norm_intCast]
  push_cast
  rw [sq_abs]

private lemma of_weierstrass_lem_56 (W : WeierstrassCurve ℤ) :
    max (|(W.map (Int.castRingHom ℝ)).c₄| ^ 3) ((W.map (Int.castRingHom ℝ)).c₆ ^ 2) =
      ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) := by
  simp only [map_c₄, map_c₆, eq_intCast]
  push_cast
  rfl

private lemma weierstrass_ne_zero_lem_2 (hG : weierstrassDef_55) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimalInternal W →
      ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) ≤ C * (aux_sym_5228 W : ℝ) ^ (6 + δ) ∧
      (|W.Δ| : ℝ) ≤ C * (aux_sym_5228 W : ℝ) ^ (6 + δ) := by
  obtain ⟨C, hC⟩ := hG δ hδ
  refine ⟨max C 1, by positivity, fun W hΔ hW => ?_⟩
  have h := hC W hΔ hW
  have hN := (Real.rpow_pos_of_pos (lt_of_weierstrass_lem_8 W) (6 + δ)).le
  have hle : C * (aux_sym_5228 W : ℝ) ^ (6 + δ) ≤ max C 1 * (aux_sym_5228 W : ℝ) ^ (6 + δ) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hN
  push_cast at h ⊢
  exact ⟨(le_max_left _ _).trans (h.trans hle),
    ((le_max_right _ _).trans h).trans hle⟩

private lemma aux_le_lem_7229 {S C N δ : ℝ} (hS : 0 < S) (hC : 0 < C) (hN : 0 < N)
    (h : S ≤ C * N ^ (6 + 12 * δ)) :
    C ^ (-(1 / 12 : ℝ)) * N ^ (-(1 / 2 + δ)) ≤ S ^ (-(1 / 12 : ℝ)) := by
  have e : C ^ (-(1 / 12 : ℝ)) * N ^ (-(1 / 2 + δ)) =
      (C * N ^ (6 + 12 * δ)) ^ (-(1 / 12 : ℝ)) := by
    rw [Real.mul_rpow hC.le (Real.rpow_nonneg hN.le _), ← Real.rpow_mul hN.le]
    congr 2
    ring
  rw [e]
  exact Real.rpow_le_rpow_of_nonpos hS h (by norm_num)

private lemma aux_lem_25026 (hA : weierstrassComplexDef) (hG : weierstrassDef_55) : weierstrassLogDef_7 := by
  intro δ hδ
  obtain ⟨C, hC, hS⟩ := weierstrass_ne_zero_lem_2 hG (by positivity : 0 < 12 * δ)
  refine ⟨log C / 12, fun W hΔ hW => ?_⟩
  have h_step_49122 : (0 : ℝ) < ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) :=
    Int.cast_pos.mpr (lt_of_weierstrass_lem_13 W hΔ)
  have h_step_29128 : (W.map (Int.castRingHom ℂ)).Δ ≠ 0 := by
    rw [map_Δ, eq_intCast]
    exact_mod_cast hΔ
  have h_step_1965 := hA _ h_step_29128
  rw [complex_of_weierstrass_lem_2] at h_step_1965
  have hN := lt_of_weierstrass_lem_8 W
  have aux_sym_8976 : 0 < ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) ^ (-(1 / 6 : ℝ)) :=
    Real.rpow_pos_of_pos h_step_49122 _
  have aux_sym_5417 : log (((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) ^ (-(1 / 6 : ℝ))) ≤
      log (curveArea_2 (W.map (Int.castRingHom ℂ))) := Real.log_le_log aux_sym_8976 h_step_1965
  rw [Real.log_rpow h_step_49122] at aux_sym_5417
  have h_step_39578 := Real.log_le_log h_step_49122 (hS W hΔ hW).1
  rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hN _).ne', Real.log_rpow hN] at h_step_39578
  unfold faltingsHeightIntInternal
  nlinarith

private lemma aux_lem_4639 (hR : weierstrassDef_37) (hP : weierstrassComplexNormDef_2) (hG : weierstrassDef_55) :
    weierstrassComplexNormDef_8 := by
  intro δ hδ
  obtain ⟨C, hC, hS⟩ := weierstrass_ne_zero_lem_2 hG (by positivity : 0 < 12 * δ)
  refine ⟨(1 / 3) * C ^ (-(1 / 12 : ℝ)), by positivity, fun W hΔ hW => ?_⟩
  have h_step_49122 : (0 : ℝ) < ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) :=
    Int.cast_pos.mpr (lt_of_weierstrass_lem_13 W hΔ)
  have key := aux_le_lem_7229 h_step_49122 hC (lt_of_weierstrass_lem_8 W) (hS W hΔ hW).1
  have hpos : 0 ≤ C ^ (-(1 / 12 : ℝ)) * (aux_sym_5228 W : ℝ) ^ (-(1 / 2 + δ)) := by positivity
  constructor
  · have h_step_47674 : (W.map (Int.castRingHom ℝ)).Δ ≠ 0 := by
      rw [map_Δ, eq_intCast]
      exact_mod_cast hΔ
    have h := hR _ h_step_47674
    rw [of_weierstrass_lem_56] at h
    nlinarith
  · intro L hL ω hω h_step_2164
    have h := hP _ L hL ω hω h_step_2164
    rw [complex_of_weierstrass_lem_2] at h
    nlinarith

private lemma aux_lem_30322 (hD : AuxNs6130) (hG : weierstrassDef_55) : weierstrassProdDef_2 := by
  intro δ hδ
  obtain ⟨C, hC, hS⟩ := weierstrass_ne_zero_lem_2 hG (by norm_num : (0 : ℝ) < 1)
  obtain ⟨D, hD'⟩ := hD (δ / 7) (by positivity)
  refine ⟨max D 0 * C ^ (δ / 7), fun W hΔ hW => ?_⟩
  have hn : W.Δ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hΔ
  rw [← Nat.card_divisors hn]
  have hN := lt_of_weierstrass_lem_8 W
  have h1 := hD' W.Δ.natAbs
  have hcast : ((W.Δ.natAbs : ℕ) : ℝ) = |(W.Δ : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have h7 : |(W.Δ : ℝ)| ≤ C * (aux_sym_5228 W : ℝ) ^ (7 : ℕ) := by
    have := (hS W hΔ hW).2
    norm_num at this
    exact this
  have aux_sym_5406 : ((W.Δ.natAbs : ℕ) : ℝ) ^ (δ / 7) ≤ C ^ (δ / 7) * (aux_sym_5228 W : ℝ) ^ δ := by
    rw [hcast]
    calc |(W.Δ : ℝ)| ^ (δ / 7) ≤ (C * (aux_sym_5228 W : ℝ) ^ (7 : ℕ)) ^ (δ / 7) :=
          Real.rpow_le_rpow (abs_nonneg _) h7 (by positivity)
      _ = C ^ (δ / 7) * (aux_sym_5228 W : ℝ) ^ δ := by
          rw [Real.mul_rpow hC.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hN.le]
          congr 2
          push_cast
          ring
  have hnn : 0 ≤ ((W.Δ.natAbs : ℕ) : ℝ) ^ (δ / 7) := by positivity
  calc ((W.Δ.natAbs.divisors.card : ℕ) : ℝ) ≤ D * ((W.Δ.natAbs : ℕ) : ℝ) ^ (δ / 7) := h1
    _ ≤ max D 0 * ((W.Δ.natAbs : ℕ) : ℝ) ^ (δ / 7) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hnn
    _ ≤ max D 0 * (C ^ (δ / 7) * (aux_sym_5228 W : ℝ) ^ δ) :=
        mul_le_mul_of_nonneg_left aux_sym_5406 (le_max_right _ _)
    _ = max D 0 * C ^ (δ / 7) * (aux_sym_5228 W : ℝ) ^ δ := by ring

theorem aux_lem_3215 : auxDef_7977 := fun hA hR hP hD hG =>
  ⟨aux_lem_25026 hA hG, aux_lem_4639 hR hP hG, aux_lem_30322 hD hG⟩

end AuxNs3019
