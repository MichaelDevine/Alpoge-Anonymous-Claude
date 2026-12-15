module

public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart72

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField PowerSeries WeierstrassCurve
open scoped Classical


private theorem witt_subspace_le_lem_626 {x y : WithZero (Multiplicative ℤ)} {r : ℕ} (hr : r ≠ 0)
    (h : x ^ r ≤ y ^ r) : x ≤ y := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact zero_le
  rcases eq_or_ne y 0 with rfl | hy
  · rw [zero_pow hr] at h
    exact absurd (le_zero_iff.mp h) (pow_ne_zero _ hx)
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_pow, ← WithZero.coe_pow, WithZero.coe_le_coe] at h
  exact WithZero.coe_le_coe.mpr ((pow_le_pow_iff_left hr).mp h)

private theorem artin_galois_eq_lem_7778 {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1)
    (hb : b ≤ 1) (h : a * b = 1) : a = 1 ∧ b = 1 := by
  refine ⟨le_antisymm ha ?_, le_antisymm hb ?_⟩
  · calc (1 : WithZero (Multiplicative ℤ)) = a * b := h.symm
      _ ≤ a * 1 := by gcongr
      _ = a := mul_one a
  · calc (1 : WithZero (Multiplicative ℤ)) = a * b := h.symm
      _ ≤ 1 * b := by gcongr
      _ = b := one_mul b

private theorem core_arithmetic_ne_zero_lem_412 (K : Type) [Field K] [CharZero K] (n : ℕ) :
    (((6 * (3 * n + 1).factorial : ℕ) : K)) ^ (100 * n) ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.mpr (by positivity))

private theorem abelian_heights_eq_lem_594 (h_step_hyp_30316 : IsPolyCoeffNatDegIffPred) {L L' : Type} [Field L] [Field L']
    [CharZero L] [CharZero L'] [Algebra L L'] (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) (u : L)
    (hu : u ≠ 0) (φ' : L'⟦X⟧) (h' : IsMvpolyPolyCoeffEqZeroPred2 (j₀ : L') (algebraMap L L' u) φ') :
    ∃ φ : L⟦X⟧, IsMvpolyPolyCoeffEqZeroPred2 (j₀ : L) u φ ∧ PowerSeries.map (algebraMap L L') φ = φ' := by
  obtain ⟨P, -, hP⟩ := h_step_hyp_30316 j₀ hj
  set φ : L⟦X⟧ := PowerSeries.mk fun n =>
    Polynomial.aeval u (P n) / (((6 * (3 * n + 1).factorial : ℕ) : L)) ^ (100 * n) with hφ
  refine ⟨φ, (hP L u φ hu).mpr fun n => ?_, ?_⟩
  · rw [hφ, coeff_mk, mul_div_cancel₀ _ (core_arithmetic_ne_zero_lem_412 L n)]
  · ext n
    have hn := (hP L' (algebraMap L L' u) φ'
      ((map_ne_zero (algebraMap L L')).mpr hu)).mp h' n
    rw [coeff_map, hφ, coeff_mk, map_div₀, map_pow, map_natCast,
      ← Polynomial.aeval_algebraMap_apply, ← hn, mul_div_cancel_left₀ _ (core_arithmetic_ne_zero_lem_412 L' n)]


private theorem abelian_heights_ne_zero_lem_70 {L L' : Type} [Field L] [Field L'] [CharZero L] [Algebra L L']
    (p : ℕ) (hp : p ≠ 0) (j₀ : ℤ) {ξ : L} (hξ : IsPrimitiveRoot ξ 12) {u' : L'}
    (h : IsAbelianHeightsExistsPred16 p j₀ u') :
    ∃ u : L, IsAbelianHeightsExistsPred16 p j₀ u ∧ algebraMap L L' u = u' ∧ u ≠ 0 := by
  have hpL : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have core_arithmetic_eq_lem_23628 : ξ ^ 6 = -1 :=
    (hξ.pow_of_dvd (by norm_num : 6 ≠ 0) (by norm_num : 6 ∣ 12)).eq_neg_one_of_two_right
  have hω : (ξ ^ 4) ^ 2 + ξ ^ 4 + 1 = 0 := by
    have h3 := hξ.pow_of_dvd (by norm_num : 4 ≠ 0) (by norm_num : 4 ∣ 12)
    have hs := h3.geom_sum_eq_zero (by norm_num : 1 < 12 / 4)
    norm_num [Finset.sum_range_succ] at hs
    linear_combination hs
  obtain ⟨a, b, θ', h1 | h2⟩ := h
  · obtain ⟨rfl, hθ, hab, hu⟩ := h1
    have witt_subspace_prop_of_mvpoly_poly_lem_138 : (θ' - algebraMap L L' (ξ ^ 3)) * (θ' + algebraMap L L' (ξ ^ 3)) = 0 := by
      have : algebraMap L L' (ξ ^ 3) ^ 2 = -1 := by
        rw [← map_pow, ← pow_mul, core_arithmetic_eq_lem_23628, map_neg, map_one]
      linear_combination hθ - this
    obtain ⟨θ, h_mem_hyp_1158, h_step_hyp_8216⟩ : ∃ θ : L, θ ^ 2 + 1 = 0 ∧ algebraMap L L' θ = θ' := by
      rcases mul_eq_zero.mp witt_subspace_prop_of_mvpoly_poly_lem_138 with h | h
      · exact ⟨ξ ^ 3, by rw [← pow_mul, core_arithmetic_eq_lem_23628]; ring, (sub_eq_zero.mp h).symm⟩
      · refine ⟨-ξ ^ 3, by rw [neg_sq, ← pow_mul, core_arithmetic_eq_lem_23628]; ring, ?_⟩
        rw [map_neg]; linear_combination -h
    have h_eq_hyp_5272 : (a : L) ^ 2 + (b : L) ^ 2 = p := by exact_mod_cast congrArg (Int.cast (R := L)) hab
    have coeff_ne_zero_of_val_lem : (a : L) + b * θ ≠ 0 := by
      intro h0
      apply hpL
      rw [← h_eq_hyp_5272]
      linear_combination ((a : L) - b * θ) * h0 + (b : L) ^ 2 * h_mem_hyp_1158
    refine ⟨((a : L) + b * θ) ^ 4 / (p : L) ^ 2, ⟨a, b, θ, Or.inl ⟨rfl, h_mem_hyp_1158, hab, ?_⟩⟩, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ (pow_ne_zero _ hpL)]
    · have h_step_hyp_58898 : (p : L') ≠ 0 := by
        rw [← map_natCast (algebraMap L L')]; exact (map_ne_zero _).mpr hpL
      rw [map_div₀, map_pow, map_pow, map_natCast, map_add, map_mul, map_intCast, map_intCast,
        h_step_hyp_8216, ← hu, mul_div_cancel_right₀ _ (pow_ne_zero _ h_step_hyp_58898)]
    · exact div_ne_zero (pow_ne_zero _ coeff_ne_zero_of_val_lem) (pow_ne_zero _ hpL)
  · obtain ⟨rfl, hθ, hab, hu⟩ := h2
    have witt_subspace_prop_of_mvpoly_poly_lem_138 : (θ' - algebraMap L L' (ξ ^ 4)) * (θ' - algebraMap L L' ((ξ ^ 4) ^ 2)) = 0 := by
      have e1 : algebraMap L L' (ξ ^ 4) + algebraMap L L' ((ξ ^ 4) ^ 2) = -1 := by
        rw [← map_add, show ξ ^ 4 + (ξ ^ 4) ^ 2 = -1 by linear_combination hω, map_neg, map_one]
      have e2 : algebraMap L L' (ξ ^ 4) * algebraMap L L' ((ξ ^ 4) ^ 2) = 1 := by
        rw [← map_mul, show ξ ^ 4 * (ξ ^ 4) ^ 2 = 1 by
          rw [← pow_succ', ← pow_mul]; exact hξ.pow_eq_one, map_one]
      linear_combination hθ - θ' * e1 + e2
    obtain ⟨θ, h_mem_hyp_1158, h_step_hyp_8216⟩ : ∃ θ : L, θ ^ 2 + θ + 1 = 0 ∧ algebraMap L L' θ = θ' := by
      rcases mul_eq_zero.mp witt_subspace_prop_of_mvpoly_poly_lem_138 with h | h
      · exact ⟨ξ ^ 4, hω, (sub_eq_zero.mp h).symm⟩
      · refine ⟨(ξ ^ 4) ^ 2, ?_, (sub_eq_zero.mp h).symm⟩
        linear_combination ((ξ ^ 4) ^ 2 - ξ ^ 4 + 1) * hω
    have h_eq_hyp_5272 : (a : L) ^ 2 - a * b + (b : L) ^ 2 = p := by
      exact_mod_cast congrArg (Int.cast (R := L)) hab
    have coeff_ne_zero_of_val_lem : (a : L) + b * θ ≠ 0 := by
      intro h0
      apply hpL
      rw [← h_eq_hyp_5272]
      linear_combination ((a : L) - b - b * θ) * h0 + (b : L) ^ 2 * h_mem_hyp_1158
    refine ⟨((a : L) + b * θ) ^ 6 / (p : L) ^ 3, ⟨a, b, θ, Or.inr ⟨rfl, h_mem_hyp_1158, hab, ?_⟩⟩, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ (pow_ne_zero _ hpL)]
    · have h_step_hyp_58898 : (p : L') ≠ 0 := by
        rw [← map_natCast (algebraMap L L')]; exact (map_ne_zero _).mpr hpL
      rw [map_div₀, map_pow, map_pow, map_natCast, map_add, map_mul, map_intCast, map_intCast,
        h_step_hyp_8216, ← hu, mul_div_cancel_right₀ _ (pow_ne_zero _ h_step_hyp_58898)]
    · exact div_ne_zero (pow_ne_zero _ coeff_ne_zero_of_val_lem) (pow_ne_zero _ hpL)


private theorem abelian_heights_prop_lem_344 {K K' : Type} [Field K] [Field K'] [Algebra K K']
    (W : WeierstrassCurve K) (P : (W.baseChange K).toAffine.Point) :
    (Affine.Point.map (W' := W) (Algebra.ofId K K') P).xRep 0 = algebraMap K K' (P.xRep 0) := by
  cases P with
  | zero => exact (map_one (algebraMap K K')).symm
  | some x y h => simp [Affine.Point.map_some]

private theorem abelian_heights_prop_lem_390 {K K' : Type} [Field K] [Field K'] [Algebra K K']
    (W : WeierstrassCurve K) (p : ℕ) (T : (W.baseChange K).toAffine.Point) :
    abelianHeightsDef_226 (W.baseChange K') p (Affine.Point.map (W' := W) (Algebra.ofId K K') T) =
      algebraMap K K' (abelianHeightsDef_226 (W.baseChange K) p T) := by
  have hx : ∀ k : ℕ, (k • Affine.Point.map (W' := W) (Algebra.ofId K K') T).xRep 0 =
      algebraMap K K' ((k • T).xRep 0) := fun k => by
    rw [← map_nsmul, abelian_heights_prop_lem_344]
  simp only [abelianHeightsDef_226, abelianHeightsDef_502, twoCubic, hx]
  simp [WeierstrassCurve.baseChange, map_sum, map_prod, map_ofNat]

private theorem abelian_heights_eq_lem_2240 {K K' : Type} [Field K] [Field K'] [Algebra K K']
    (W : WeierstrassCurve K) : jInv (W.baseChange K') = algebraMap K K' (jInv W) := by
  simp [jInv, WeierstrassCurve.baseChange]

private theorem abelian_heights_eq_lem_638 {K : Type} [Field K] (W : WeierstrassCurve K)
    (C : VariableChange K) : jInv (C • W) = jInv W := by
  simp only [jInv, variableChange_c₄, variableChange_Δ]
  rcases eq_or_ne W.Δ 0 with h | h
  · simp [h]
  · field_simp


private theorem val_le_lem_128 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (n : ℕ) : w.valuation L (n : L) ≤ 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) n]
  exact w.valuation_le_one _

private theorem val_eq_lem_218 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (core_arithmetic_eq_lem_23628 : w.valuation L 6 = 1) :
    w.valuation L 2 = 1 ∧ w.valuation L 3 = 1 ∧ w.valuation L 1728 = 1 := by
  have h2 := val_le_lem_128 w 2
  have h3 := val_le_lem_128 w 3
  push_cast at h2 h3
  obtain ⟨e2, matrix_linear_eq_lem_9940⟩ := artin_galois_eq_lem_7778 h2 h3 (by
    rw [← map_mul, show (2 : L) * 3 = 6 by norm_num, core_arithmetic_eq_lem_23628])
  refine ⟨e2, matrix_linear_eq_lem_9940, ?_⟩
  rw [show (1728 : L) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, e2, matrix_linear_eq_lem_9940]
  simp

private theorem val_eq_of_prime_spectrum_lem_34 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) (h : w.valuation L (6 * p : L) = 1) :
    w.valuation L 6 = 1 ∧ w.valuation L (p : L) = 1 := by
  have core_arithmetic_eq_lem_23628 := val_le_lem_128 w 6
  push_cast at core_arithmetic_eq_lem_23628
  exact artin_galois_eq_lem_7778 core_arithmetic_eq_lem_23628 (val_le_lem_128 w p) (by rw [← map_mul, h])


private theorem abelian_heights_ne_zero_lem_200 (h_step_hyp_10878 : AbelianHeightsStruct228) {L : Type} [Field L] (j₀ : ℤ)
    (θ : L) (hθ : j₀ = 1728 ∧ θ ^ 2 + 1 = 0 ∨ j₀ = 0 ∧ θ ^ 2 + θ + 1 = 0) :
    ∃ e : (abelianHeightsDef_358 j₀ (0 : L)).toAffine.Point ≃+ (abelianHeightsDef_358 j₀ (0 : L)).toAffine.Point,
      ∀ P, P ≠ 0 → (e P).xRep 0 = abelianHeightsDef_506 j₀ θ (P.xRep 0) := by
  rcases hθ with ⟨rfl, hθ⟩ | ⟨rfl, hθ⟩
  · have h_ne_zero_hyp_2022 : θ ≠ 0 := by rintro rfl; norm_num at hθ
    let C : VariableChange L    := ⟨Units.mk0 θ h_ne_zero_hyp_2022, 0, 0, 0⟩
    have hC : C • abelianHeightsDef_358       1728 (0 : L) = abelianHeightsDef_358 1728 (0 : L) := by
      have h4 : θ ^ 4 = 1 :=    by linear_combination (θ ^ 2 - 1) * hθ
      ext <;> simp [C, abelianHeightsDef_358, variableChange_a₁, variableChange_a₂, variableChange_a₃,
        variableChange_a₄, variableChange_a₆]
      field_simp
      linear_combination -27    * h4
    have key := h_step_hyp_10878 L (abelianHeightsDef_358 1728 (0 : L)) C
    rw [hC] at key
    obtain ⟨e, he⟩ := key
    refine ⟨e, fun P hP => ?_⟩
    rw [he P hP]
    simp only [C, abelianHeightsDef_506,      ↓reduceIte, Units.val_mk0, add_zero]
    linear_combination P.xRep   0 * hθ
  · have h_step_hyp_19684 : θ ^ 3 = 1 := by linear_combination (θ - 1) * hθ
    have h_ne_zero_hyp_2022 : θ ^ 2 ≠ 0 := by
      intro h; rw [show θ ^ 3 =     θ ^ 2 * θ by ring, h, zero_mul] at h_step_hyp_19684; exact zero_ne_one h_step_hyp_19684
    let C : VariableChange L :=     ⟨Units.mk0 (θ ^ 2) h_ne_zero_hyp_2022, 0, 0, 0⟩
    have hC : C • abelianHeightsDef_358 0 (0      : L) = abelianHeightsDef_358 0 (0 : L) := by
      have h12 : (θ ^ 2) ^ 6 = 1    := by
        rw [← pow_mul, show 2 *     6 = 3 * 4 by norm_num, pow_mul, h_step_hyp_19684, one_pow]
      ext <;> simp [C, abelianHeightsDef_358,     variableChange_a₁, variableChange_a₂, variableChange_a₃,
        variableChange_a₄, variableChange_a₆]
      have h_eq_hyp_6714 : θ ^ 12 = 1 :=  by rw [show 12 = 3 * 4 by norm_num, pow_mul, h_step_hyp_19684, one_pow]
      have hinv : θ⁻¹ ^ 12 = 1 :=   by rw [inv_pow, h_eq_hyp_6714, inv_one]
      linear_combination 54 * hinv
    have key := h_step_hyp_10878 L (abelianHeightsDef_358  0 (0 : L)) C
    rw [hC] at key
    obtain ⟨e, he⟩ := key
    refine ⟨e, fun P hP => ?_⟩
    rw [he P hP]
    simp only [C, abelianHeightsDef_506, Units.val_mk0, add_zero]
    norm_num
    left
    linear_combination θ * h_step_hyp_19684

private def PrimeSpectrumPrimeCardStruct2 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (j₀ a b : ℤ) (l : ℕ)
    (θ t₀ : L) (p : ℕ) (s : Finset (abelianHeightsDef_358 j₀ (0 : L)).toAffine.Point)
    (T : (abelianHeightsDef_358 j₀ t₀).toAffine.Point), p.Prime → 5 ≤ p → IsAbelianHeightsEqZeroPred p j₀ a b l θ →
    w.valuation L (6 * p : L) = 1 → w.valuation L t₀ < 1 → s.card = p ^ 2 →
    (∀ Q ∈ s, p • Q = 0) → addOrderOf T = p →
    w.valuation L ((l • T).xRep 0 - abelianHeightsDef_506 j₀ θ (T.xRep 0)) < 1 →
      ∃ (u : L) (φ : L⟦X⟧), IsAbelianHeightsExistsPred16 p j₀ u ∧ IsMvpolyPolyCoeffEqZeroPred2 (j₀ : L) u φ ∧
        w.valuation L (jInv (abelianHeightsDef_358 j₀ t₀) - j₀) < 1 ∧ ∀ μ : ℕ,
          w.valuation L (coeff μ φ) ≤ 1 ∧ w.valuation L (abelianHeightsDef_226 (abelianHeightsDef_358 j₀ t₀) p T - j₀ -
            (trunc μ φ).eval (jInv (abelianHeightsDef_358 j₀ t₀) - j₀)) ≤
              w.valuation L (jInv (abelianHeightsDef_358 j₀ t₀) - j₀) ^ μ



private theorem abelian_heights_eq_lem_632 {L : Type} [Field L] [CharZero L] (j₀ : ℤ) (t : L)
    (hj : j₀ = 0 ∨ j₀ = 1728) (h1 : j₀ = 1728 → 1 - t ^ 2 ≠ 0) (h0 : j₀ = 0 → t ^ 3 - 1 ≠ 0) :
    jInv (abelianHeightsDef_358 j₀ t) - j₀ =
      if j₀ = 1728 then 1728 * t ^ 2 / (1 - t ^ 2) else 1728 * t ^ 3 / (t ^ 3 - 1) := by
  rcases hj with rfl | rfl
  · have h := h0 rfl
    simp only [jInv, abelianHeightsDef_358, WeierstrassCurve.c₄, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
    rw [div_eq_div_iff (by
      intro h'; apply h; linear_combination h' / 1259712) h]
    ring
  · have h := h1 rfl
    simp only [jInv, abelianHeightsDef_358, WeierstrassCurve.c₄, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
    rw [div_sub' (by
      intro h'; apply h; linear_combination h' / 1259712), div_eq_div_iff (by
      intro h'; apply h; linear_combination h' / 1259712) h]
    ring


private theorem val_eq_of_prime_spectrum_lem_80 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (j₀ : ℤ) (t₀ : L) (hj : j₀ = 0 ∨ j₀ = 1728)
    (core_arithmetic_eq_lem_23628 : w.valuation L 6 = 1) (ht : w.valuation L t₀ < 1) :
    w.valuation L (jInv (abelianHeightsDef_358 j₀ t₀) - j₀) =
      w.valuation L t₀ ^ (if j₀ = 1728 then 2 else 3) := by
  obtain ⟨-, -, h1728⟩ := val_eq_lem_218 w core_arithmetic_eq_lem_23628
  have hsq : w.valuation L (t₀ ^ 2) < 1 := by
    rw [map_pow]; exact pow_lt_one₀ zero_le ht (by norm_num)
  have hcu : w.valuation L (t₀ ^ 3) < 1 := by
    rw [map_pow]; exact pow_lt_one₀ zero_le ht (by norm_num)
  have e1 : w.valuation L (1 - t₀ ^ 2) = 1 := Valuation.map_one_sub_of_lt _ hsq
  have e0 : w.valuation L (t₀ ^ 3 - 1) = 1 := by
    rw [← neg_sub, Valuation.map_neg]; exact Valuation.map_one_sub_of_lt _ hcu
  have n1 : 1 - t₀ ^ 2 ≠ 0 := fun h => by rw [h, map_zero] at e1; exact zero_ne_one e1
  have n0 : t₀ ^ 3 - 1 ≠ 0 := fun h => by rw [h, map_zero] at e0; exact zero_ne_one e0
  rw [abelian_heights_eq_lem_632 j₀ t₀ hj (fun _ => n1) (fun _ => n0)]
  split_ifs
  · rw [map_div₀, map_mul, h1728, e1, map_pow]; simp
  · rw [map_div₀, map_mul, h1728, e0, map_pow]; simp

private def PrimeSpectrumPrimeCardStruct6 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (j₀ a b : ℤ) (l : ℕ)
    (θ t₀ : L) (p : ℕ) (s : Finset (abelianHeightsDef_358 j₀ (0 : L)).toAffine.Point)
    (T : (abelianHeightsDef_358 j₀ t₀).toAffine.Point), p.Prime → 5 ≤ p → IsAbelianHeightsEqZeroPred p j₀ a b l θ →
    w.valuation L (6 * p : L) = 1 → w.valuation L t₀ < 1 → s.card = p ^ 2 →
    (∀ Q ∈ s, p • Q = 0) → addOrderOf T = p →
    w.valuation L ((l • T).xRep 0 - abelianHeightsDef_506 j₀ θ (T.xRep 0)) < 1 →
      ∃ P₀ : (abelianHeightsDef_358 j₀ (0 : L)).toAffine.Point, addOrderOf P₀ = p ∧
        (l • P₀).xRep 0 = abelianHeightsDef_506 j₀ θ (P₀.xRep 0) ∧
        (∀ k : ℕ, 0 < k → k < p → w.valuation L ((k • P₀).xRep 0) ≤ 1 ∧
          w.valuation L ((k • T).xRep 0 - (k • P₀).xRep 0) < 1) ∧
        ∀ k : ℕ, 0 < k → k < p →
          w.valuation L (((abelianHeightsDef_358 j₀ (0 : L)).preΨ p).derivative.eval ((k • P₀).xRep 0)) = 1

private def PrimeSpectrumPrimeValStruct16 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (j₀ a b : ℤ) (l : ℕ)
    (θ t₀ : L) (p : ℕ) (T : (abelianHeightsDef_358 j₀ t₀).toAffine.Point)
    (P₀ : (abelianHeightsDef_358 j₀ (0 : L)).toAffine.Point), p.Prime → 5 ≤ p → IsAbelianHeightsEqZeroPred p j₀ a b l θ →
    w.valuation L (6 * p : L) = 1 → w.valuation L t₀ < 1 → addOrderOf T = p →
    addOrderOf P₀ = p → (l • P₀).xRep 0 = abelianHeightsDef_506 j₀ θ (P₀.xRep 0) →
    (∀ k : ℕ, 0 < k → k < p → w.valuation L ((k • P₀).xRep 0) ≤ 1 ∧
      w.valuation L ((k • T).xRep 0 - (k • P₀).xRep 0) < 1) →
    (∀ k : ℕ, 0 < k → k < p →
      w.valuation L (((abelianHeightsDef_358 j₀ (0 : L)).preΨ p).derivative.eval ((k • P₀).xRep 0)) = 1) →
      ∃ (u : L) (φ : L⟦X⟧), IsAbelianHeightsExistsPred16 p j₀ u ∧ IsMvpolyPolyCoeffEqZeroPred2 (j₀ : L) u φ ∧
        w.valuation L (jInv (abelianHeightsDef_358 j₀ t₀) - j₀) < 1 ∧ ∀ μ : ℕ,
          w.valuation L (coeff μ φ) ≤ 1 ∧ w.valuation L (abelianHeightsDef_226 (abelianHeightsDef_358 j₀ t₀) p T - j₀ -
            (trunc μ φ).eval (jInv (abelianHeightsDef_358 j₀ t₀) - j₀)) ≤
              w.valuation L (jInv (abelianHeightsDef_358 j₀ t₀) - j₀) ^ μ


private theorem abelian_heights_prop_lem_72 (h_step_hyp_10878 : AbelianHeightsStruct228) (h_step_hyp_9082 : PrimeSpectrumPrimeCardStruct4)
    (h_step_hyp_24732 : PrimeSpectrumPrimeCardStruct) : PrimeSpectrumPrimeCardStruct6 := by
  intro L _ _ w j₀ a b l θ t₀ p s T hp prop_fld_1748 hprime h_step_hyp_16442 ht₀ hs h_step_hyp_36312 hT polynomial_rings_eq_lem_148
  have hθ : j₀ = 1728 ∧ θ ^ 2 + 1 = 0 ∨ j₀ = 0 ∧ θ ^ 2 + θ + 1 = 0 := by
    rcases hprime.1 with h | h
    exacts [Or.inl ⟨h.1, h.2.1⟩, Or.inr ⟨h.1, h.2.1⟩]
  have prop_fld_236 : j₀ = 0 ∨ j₀ = 1728 := by rcases hθ with h | h; exacts [Or.inr h.1, Or.inl h.1]
  obtain ⟨P₀, hP₀, h_eq_hyp_3334⟩ := h_step_hyp_24732 L w j₀ t₀ p s T prop_fld_236 hp prop_fld_1748 h_step_hyp_16442 ht₀ hs h_step_hyp_36312 hT
  obtain ⟨e, he⟩ := abelian_heights_ne_zero_lem_200 h_step_hyp_10878 j₀ θ hθ
  have matrix_linear_eq_lem_8968 : ¬ (p : ℤ) ∣ (l : ℤ) := by
    intro hdvd
    have hp1 : (p : ℤ) ∣ 1 := by
      rcases hprime.1 with h | h
      · have := h.2.2.2
        rwa [(Int.dvd_add_right (dvd_pow hdvd two_ne_zero))] at this
      · have := h.2.2.2
        rwa [(Int.dvd_add_right (dvd_add (dvd_pow hdvd two_ne_zero) hdvd))] at this
    have := Int.eq_one_of_dvd_one (by positivity) hp1
    exact hp.one_lt.ne' (by exact_mod_cast this)
  set m := l % p with hm
  have hm0 : m ≠ 0 := by
    intro h
    exact matrix_linear_eq_lem_8968 (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero h))
  have hmp : m < p := Nat.mod_lt _ hp.pos
  have h_norm_hyp_30 : l • T = m • T := by rw [hm, ← hT, mod_addOrderOf_nsmul]
  have h_le_hyp_7330 : l • P₀ = m • P₀ := by rw [hm, ← hP₀, mod_addOrderOf_nsmul]
  have h_ne_zero_hyp_1166 : m • P₀ ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf hm0 (hP₀ ▸ hmp)
  have h_step_hyp_49228 : ∀ k : ℕ, p • (k • P₀) = 0 := fun k => by
    rw [← mul_nsmul, mul_comm, mul_nsmul, ← hP₀, addOrderOf_nsmul_eq_zero, nsmul_zero]
  have h_ne_zero_hyp_1396 : P₀ ≠ 0 := by
    intro h
    rw [h, addOrderOf_zero] at hP₀
    exact hp.ne_one hP₀.symm
  have h_ne_zero_hyp_604 : e P₀ ≠ 0 := (map_ne_zero_iff e e.injective).mpr h_ne_zero_hyp_1396
  have hpQ : p • e P₀ = 0 := by rw [← map_nsmul, ← hP₀, addOrderOf_nsmul_eq_zero, map_zero]
  obtain ⟨-, -, hsep⟩ :=
    h_step_hyp_9082 L w j₀ p s prop_fld_236 hp prop_fld_1748 h_step_hyp_16442 hs h_step_hyp_36312 (m • P₀) (e P₀) (h_step_hyp_49228 m) hpQ h_ne_zero_hyp_1166
  have h_step_hyp_26158 : ∀ x y : L,
      abelianHeightsDef_506 j₀ θ x - abelianHeightsDef_506 j₀ θ y = abelianHeightsDef_506 j₀ θ (x - y) := by
    intro x y; unfold abelianHeightsDef_506; split_ifs <;> ring
  have h_step_hyp_18520 : ∀ z : L, w.valuation L (abelianHeightsDef_506 j₀ θ z) ≤ w.valuation L z := by
    intro z
    unfold abelianHeightsDef_506
    split_ifs with h
    · rw [Valuation.map_neg]
    · have h_step_hyp_19684 : θ ^ 3 = 1 := by
        rcases hθ with h' | h'
        · exact absurd h'.1 h
        · linear_combination (θ - 1) * h'.2
      have h_step_hyp_25660 : w.valuation L θ ≤ 1 := by
        refine witt_subspace_le_lem_626 (r := 3) (by norm_num) ?_
        rw [← map_pow, h_step_hyp_19684, map_one, one_pow]
      rw [map_mul]
      calc w.valuation L θ * w.valuation L z ≤ 1 * w.valuation L z := by gcongr
        _ = w.valuation L z := one_mul _
  have hc : w.valuation L ((m • P₀).xRep 0 - (e P₀).xRep 0) < 1 := by
    have e1 := h_eq_hyp_3334 m (Nat.pos_of_ne_zero hm0) hmp
    have matrix_linear_eq_lem_9940 : w.valuation L (abelianHeightsDef_506 j₀ θ (T.xRep 0) - abelianHeightsDef_506 j₀ θ (P₀.xRep 0)) < 1 := by
      rw [h_step_hyp_26158]
      exact lt_of_le_of_lt (h_step_hyp_18520 _) (by simpa using h_eq_hyp_3334 1 one_pos hp.one_lt)
    have hsum : (m • P₀).xRep 0 - (e P₀).xRep 0 =
        -((m • T).xRep 0 - (m • P₀).xRep 0) + ((l • T).xRep 0 - abelianHeightsDef_506 j₀ θ (T.xRep 0)) +
          (abelianHeightsDef_506 j₀ θ (T.xRep 0) - abelianHeightsDef_506 j₀ θ (P₀.xRep 0)) := by
      rw [he P₀ h_ne_zero_hyp_1396, h_norm_hyp_30]; ring
    rw [hsum]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ polynomial_rings_eq_lem_148) matrix_linear_eq_lem_9940
    rwa [Valuation.map_neg]
  have h_step_hyp_59266 : e P₀ = m • P₀ ∨ e P₀ = -(m • P₀) := by
    by_contra h
    push Not at h
    have := hsep h_ne_zero_hyp_604 h.1 h.2
    rw [this] at hc
    exact lt_irrefl _ hc
  have primeZmodDef_58 : ∀ k : ℕ, 0 < k → k < p → k • P₀ ≠ 0 := fun k hk hkp =>
    nsmul_ne_zero_of_lt_addOrderOf hk.ne' (hP₀ ▸ hkp)
  refine ⟨P₀, hP₀, ?_, fun k hk hkp => ⟨?_, h_eq_hyp_3334 k hk hkp⟩, fun k hk hkp => ?_⟩
  · rw [h_le_hyp_7330, ← he P₀ h_ne_zero_hyp_1396]
    rcases h_step_hyp_59266 with h | h
    · rw [h]
    · rw [h, Affine.Point.xRep_neg]
  · exact (h_step_hyp_9082 L w j₀ p s prop_fld_236 hp prop_fld_1748 h_step_hyp_16442 hs h_step_hyp_36312 (k • P₀) (k • P₀) (h_step_hyp_49228 k) (h_step_hyp_49228 k)
      (primeZmodDef_58 k hk hkp)).1
  · exact (h_step_hyp_9082 L w j₀ p s prop_fld_236 hp prop_fld_1748 h_step_hyp_16442 hs h_step_hyp_36312 (k • P₀) (k • P₀) (h_step_hyp_49228 k) (h_step_hyp_49228 k)
      (primeZmodDef_58 k hk hkp)).2.1

private theorem abelian_heights_prop_lem_674 (hDiv : AbelianHeightsStruct80) (h_le_hyp_9538 : PrimeStruct48)
    (h_step_hyp_13640 : PrimeStruct130) (hInt : PrimeSpectrumPrimeCoeffStruct) : PrimeSpectrumPrimeValStruct16 := by
  intro L _ _ w j₀ a b l θ t₀ p T P₀ hp prop_fld_1748 hprime h_step_hyp_16442 ht₀ hT hP₀ h_step_hyp_53306 hk diff_deriv_eq_lem_12
  obtain ⟨u, φ, hu, hφ, hcong⟩ := abelian_heights_eq_zero_lem_22 hDiv h_le_hyp_9538 h_step_hyp_13640 hInt L w j₀ a b l θ
    t₀ p T P₀ hp prop_fld_1748 hprime h_step_hyp_16442 ht₀ hT hP₀ h_step_hyp_53306 hk diff_deriv_eq_lem_12
  have hj : j₀ = 0 ∨ j₀ = 1728 := by
    rcases hprime.1 with h | h
    exacts [Or.inr h.1, Or.inl h.1]
  refine ⟨u, φ, hu, hφ, ?_, hcong⟩
  rw [val_eq_of_prime_spectrum_lem_80 w j₀ t₀ hj (val_eq_of_prime_spectrum_lem_34 w p h_step_hyp_16442).1 ht₀]
  exact pow_lt_one₀ zero_le ht₀ (by split_ifs <;> norm_num)

private theorem abelian_heights_prop_lem_708 (h_step_hyp_10878 : AbelianHeightsStruct228) (hDiv : AbelianHeightsStruct80)
    (h_step_hyp_9082 : PrimeSpectrumPrimeCardStruct4) (h_step_hyp_24732 : PrimeSpectrumPrimeCardStruct) (h_le_hyp_9538 : PrimeStruct48)
    (h_step_hyp_13640 : PrimeStruct130) (hInt : PrimeSpectrumPrimeCoeffStruct) : PrimeSpectrumPrimeCardStruct2 := by
  intro L _ _ w j₀ a b l θ t₀ p s T hp prop_fld_1748 hprime h_step_hyp_16442 ht₀ hs h_step_hyp_36312 hT polynomial_rings_eq_lem_148
  obtain ⟨P₀, hP₀, h_step_hyp_53306, hk, diff_deriv_eq_lem_12⟩ :=
    abelian_heights_prop_lem_72 h_step_hyp_10878 h_step_hyp_9082 h_step_hyp_24732 L w j₀ a b l θ t₀ p s T hp prop_fld_1748 hprime h_step_hyp_16442 ht₀ hs h_step_hyp_36312 hT polynomial_rings_eq_lem_148
  exact abelian_heights_prop_lem_674 hDiv h_le_hyp_9538 h_step_hyp_13640 hInt L w j₀ a b l θ t₀ p T P₀ hp prop_fld_1748 hprime h_step_hyp_16442 ht₀
    hT hP₀ h_step_hyp_53306 hk diff_deriv_eq_lem_12

private theorem abelian_heights_prop_lem_474 (h_step_hyp_10878 : AbelianHeightsStruct228)
    (h_step_hyp_30316 : IsPolyCoeffNatDegIffPred) (hNF : PrimeSpectrumPrimeValStruct26) (h_le_hyp_10838 : PrimeStruct156)
    (h_exists_hyp_14 : PrimeSpectrumPrimeValStruct) (matrix_linear_le_lem_2438 : PrimeSpectrumPrimeCardStruct2) : PrimeSpectrumPrimeValStruct4 := by
  intro F L _ _ _ _ W p T w ξ hΔ hp prop_fld_1748 hT hξ h_step_hyp_40584
  obtain ⟨j₀, a, b, l, θ, hprime, h_eq_hyp_3334, zmodZmodDef_176⟩ := h_exists_hyp_14 F L W p T w ξ hΔ hp prop_fld_1748 hT hξ h_step_hyp_40584
  have prop_fld_236 : j₀ = 0 ∨ j₀ = 1728 := by
    rcases hprime.1 with h | h
    exacts [Or.inr h.1, Or.inl h.1]
  obtain ⟨h_step_hyp_16442, h_mem_hyp_3048, -⟩ := h_step_hyp_40584
  obtain ⟨core_arithmetic_eq_lem_23628, -⟩ := val_eq_of_prime_spectrum_lem_34 w p h_step_hyp_16442
  obtain ⟨-, -, h1728⟩ := val_eq_lem_218 w core_arithmetic_eq_lem_23628
  have h_witt_ne_zero_hyp : (W.baseChange L).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).mpr hΔ
  have h_lt_hyp_4 : jInv (W.baseChange L) = algebraMap F L (W.c₄ ^ 3 / W.Δ) := abelian_heights_eq_lem_2240 W
  have hc₄ : j₀ = 1728 → (W.baseChange L).c₄ ≠ 0 := by
    rintro rfl h0
    have : jInv (W.baseChange L) = 0 := by simp [jInv, h0]
    rw [this] at h_eq_hyp_3334
    norm_num [h1728] at h_eq_hyp_3334
  have h_ne_zero_hyp_1800 : j₀ = 0 → (W.baseChange L).c₆ ≠ 0 := by
    rintro rfl h0
    have : jInv (W.baseChange L) = 1728 := by
      rw [jInv, div_eq_iff h_witt_ne_zero_hyp]
      linear_combination ((W.baseChange L).c_relation).symm + (W.baseChange L).c₆ * h0
    rw [this] at h_eq_hyp_3334
    norm_num [h1728] at h_eq_hyp_3334
  obtain ⟨L', _, _, _, w', r, t₀, C, s, hr, zmodDef_48, ht₀, hC, hs, h_step_hyp_36312⟩ :=
    hNF L (W.baseChange L) w j₀ p h_witt_ne_zero_hyp hp prop_fld_236 hc₄ h_ne_zero_hyp_1800 core_arithmetic_eq_lem_23628 (h_lt_hyp_4 ▸ h_mem_hyp_3048) h_eq_hyp_3334
  obtain ⟨ε, hε⟩ := h_step_hyp_10878 L' ((W.baseChange L).baseChange L') C
  let WittSubspaceNs282 : ((W.baseChange L).baseChange L').toAffine.Point :=
    Affine.Point.map (W' := W.baseChange L) (Algebra.ofId L L') T
  have h_step_hyp_50274 : WittSubspaceNs282.xRep 0 = algebraMap L L' (T.xRep 0) := abelian_heights_prop_lem_344 (W.baseChange L) T
  have h_step_hyp_19568 : addOrderOf WittSubspaceNs282 = p := by
    rw [← hT]
    exact addOrderOf_injective _ (Affine.Point.map_injective _) T
  let T' := ε.symm WittSubspaceNs282
  have h_eq_hyp_9052 : (ε T').xRep 0 = algebraMap L L' (T.xRep 0) := by
    simp only [T', AddEquiv.apply_symm_apply, h_step_hyp_50274]
  have h_scheme_eq_hyp_8 : addOrderOf T' = p := by
    rw [← h_step_hyp_19568]
    exact addOrderOf_injective ε.symm.toAddMonoidHom ε.symm.injective WittSubspaceNs282
  have polynomial_rings_eq_lem_148 := zmodZmodDef_176 L' w' r t₀ C ε T' hr zmodDef_48 ht₀ hC hε h_eq_hyp_9052
  have h_step_hyp_46416 : w'.valuation L' (6 * p : L') = 1 := by
    have := zmodDef_48 (6 * p : L)
    rw [h_step_hyp_16442, one_pow, map_mul, map_natCast, map_ofNat] at this
    exact this
  have h_step_hyp_61838 : IsAbelianHeightsEqZeroPred p j₀ a b l (algebraMap L L' θ) := by
    obtain ⟨h1 | h2, hd⟩ := hprime
    · obtain ⟨e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := h1
      refine ⟨Or.inl ⟨e1, ?_, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩, hd⟩
      rw [← map_pow, ← map_one (algebraMap L L'), ← map_add, e2, map_zero]
    · obtain ⟨e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := h2
      refine ⟨Or.inr ⟨e1, ?_, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩, hd⟩
      rw [← map_pow, ← map_one (algebraMap L L'), ← map_add, ← map_add, e2, map_zero]
  have key := matrix_linear_le_lem_2438 L' w' j₀ a b l (algebraMap L L' θ) t₀ p s
  rw [← hC] at key
  obtain ⟨u', φ', hu', hφ', -, h_step_hyp_15488⟩ := key T' hp prop_fld_1748 h_step_hyp_61838 h_step_hyp_46416 ht₀ hs h_step_hyp_36312 h_scheme_eq_hyp_8 polynomial_rings_eq_lem_148
  have h_ne_zero_hyp_1880 : ((W.baseChange L).baseChange L').Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).mpr h_witt_ne_zero_hyp
  have matrix_eq_zero_lem_168 : jInv (C • (W.baseChange L).baseChange L') =
      algebraMap L L' (jInv (W.baseChange L)) := by
    rw [abelian_heights_eq_lem_638, abelian_heights_eq_lem_2240]
  have hQ : abelianHeightsDef_226 (C • (W.baseChange L).baseChange L') p T' =
      algebraMap L L' (abelianHeightsDef_226 (W.baseChange L) p T) := by
    rw [h_le_hyp_10838 L' ((W.baseChange L).baseChange L') C ε p T' h_ne_zero_hyp_1880 hε hp h_scheme_eq_hyp_8]
    simp only [T', AddEquiv.apply_symm_apply]
    exact abelian_heights_prop_lem_390 (W.baseChange L) p T
  obtain ⟨u, hu, mvpoly_poly_coeff_eq_lem_106, hu0⟩ := abelian_heights_ne_zero_lem_70 p hp.ne_zero j₀ hξ hu'
  rw [← mvpoly_poly_coeff_eq_lem_106] at hφ'
  obtain ⟨φ, hφ, h_step_hyp_694⟩ := abelian_heights_eq_lem_594 h_step_hyp_30316 j₀ prop_fld_236 u hu0 φ' hφ'
  refine ⟨j₀, u, φ, hu, hφ, h_eq_hyp_3334, fun μ => ⟨?_, ?_⟩⟩
  · obtain ⟨c1, -⟩ := h_step_hyp_15488 μ
    rw [← h_step_hyp_694, coeff_map, zmodDef_48] at c1
    exact witt_subspace_le_lem_626 hr.ne' (by rwa [one_pow])
  · obtain ⟨-, c2⟩ := h_step_hyp_15488 μ
    have val_fld_1218 : ((j₀ : ℤ) : L') = algebraMap L L' (j₀ : L) := (map_intCast _ _).symm
    rw [hQ, matrix_eq_zero_lem_168, ← h_step_hyp_694, trunc_map, val_fld_1218, ← map_sub, Polynomial.eval_map,
      ← map_sub (algebraMap L L') (jInv (W.baseChange L)) (j₀ : L), Polynomial.eval₂_at_apply,
      ← map_sub, zmodDef_48, zmodDef_48, ← pow_mul, mul_comm, pow_mul] at c2
    exact witt_subspace_le_lem_626 hr.ne' c2

theorem abelian_heights_eq_lem_2154 : IsAbelianHeightsEqPred328 :=
  fun h_step_hyp_10878 h_step_hyp_30316 hNF h_le_hyp_10838 h_exists_hyp_14 hDiv h_step_hyp_9082 h_step_hyp_24732 h_le_hyp_9538 h_step_hyp_13640 hInt =>
    abelian_heights_prop_lem_474 h_step_hyp_10878 h_step_hyp_30316 hNF h_le_hyp_10838 h_exists_hyp_14
      (abelian_heights_prop_lem_708 h_step_hyp_10878 hDiv h_step_hyp_9082 h_step_hyp_24732 h_le_hyp_9538 h_step_hyp_13640 hInt)

end Corollaries
