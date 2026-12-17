module

public import Proofs.Weierstrass.WeierstrassNumberFieldValuationEq12

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField PowerSeries WeierstrassCurve
open scoped Classical


private theorem aux_le_lem_5067 {x y : WithZero (Multiplicative ℤ)} {r : ℕ} (hr : r ≠ 0)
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

private theorem aux_eq_lem_12369 {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1)
    (hb : b ≤ 1) (h : a * b = 1) : a = 1 ∧ b = 1 := by
  refine ⟨le_antisymm ha ?_, le_antisymm hb ?_⟩
  · calc (1 : WithZero (Multiplicative ℤ)) = a * b := h.symm
      _ ≤ a * 1 := by gcongr
      _ = a := mul_one a
  · calc (1 : WithZero (Multiplicative ℤ)) = a * b := h.symm
      _ ≤ 1 * b := by gcongr
      _ = b := one_mul b

private theorem aux_ne_zero_lem_608 (K : Type) [Field K] [CharZero K] (n : ℕ) :
    (((6 * (3 * n + 1).factorial : ℕ) : K)) ^ (100 * n) ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.mpr (by positivity))

private theorem power_series_alg_hom_eq_lem (h_step_26759 : polyPowerSeriesCoeffDef_4) {L L' : Type} [Field L] [Field L']
    [CharZero L] [CharZero L'] [Algebra L L'] (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) (u : L)
    (hu : u ≠ 0) (φ' : L'⟦X⟧) (h' : auxDef_9398 (j₀ : L') (algebraMap L L' u) φ') :
    ∃ φ : L⟦X⟧, auxDef_9398 (j₀ : L) u φ ∧ PowerSeries.map (algebraMap L L') φ = φ' := by
  obtain ⟨P, -, hP⟩ := h_step_26759 j₀ hj
  set φ : L⟦X⟧ := PowerSeries.mk fun n =>
    Polynomial.aeval u (P n) / (((6 * (3 * n + 1).factorial : ℕ) : L)) ^ (100 * n) with hφ
  refine ⟨φ, (hP L u φ hu).mpr fun n => ?_, ?_⟩
  · rw [hφ, coeff_mk, mul_div_cancel₀ _ (aux_ne_zero_lem_608 L n)]
  · ext n
    have hn := (hP L' (algebraMap L L' u) φ'
      ((map_ne_zero (algebraMap L L')).mpr hu)).mp h' n
    rw [coeff_map, hφ, coeff_mk, map_div₀, map_pow, map_natCast,
      ← Polynomial.aeval_algebraMap_apply, ← hn, mul_div_cancel_left₀ _ (aux_ne_zero_lem_608 L' n)]


private theorem alg_hom_ne_zero_lem_11 {L L' : Type} [Field L] [Field L'] [CharZero L] [Algebra L L']
    (p : ℕ) (hp : p ≠ 0) (j₀ : ℤ) {ξ : L} (hξ : IsPrimitiveRoot ξ 12) {u' : L'}
    (h : auxDef_1142 p j₀ u') :
    ∃ u : L, auxDef_1142 p j₀ u ∧ algebraMap L L' u = u' ∧ u ≠ 0 := by
  have hpL : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have aux_sym_10106 : ξ ^ 6 = -1 :=
    (hξ.pow_of_dvd (by norm_num : 6 ≠ 0) (by norm_num : 6 ∣ 12)).eq_neg_one_of_two_right
  have hω : (ξ ^ 4) ^ 2 + ξ ^ 4 + 1 = 0 := by
    have h3 := hξ.pow_of_dvd (by norm_num : 4 ≠ 0) (by norm_num : 4 ∣ 12)
    have hs := h3.geom_sum_eq_zero (by norm_num : 1 < 12 / 4)
    norm_num [Finset.sum_range_succ] at hs
    linear_combination hs
  obtain ⟨a, b, θ', h1 | h2⟩ := h
  · obtain ⟨rfl, hθ, hab, hu⟩ := h1
    have aux_sym_5102 : (θ' - algebraMap L L' (ξ ^ 3)) * (θ' + algebraMap L L' (ξ ^ 3)) = 0 := by
      have : algebraMap L L' (ξ ^ 3) ^ 2 = -1 := by
        rw [← map_pow, ← pow_mul, aux_sym_10106, map_neg, map_one]
      linear_combination hθ - this
    obtain ⟨θ, h_step_14401, h_step_7215⟩ : ∃ θ : L, θ ^ 2 + 1 = 0 ∧ algebraMap L L' θ = θ' := by
      rcases mul_eq_zero.mp aux_sym_5102 with h | h
      · exact ⟨ξ ^ 3, by rw [← pow_mul, aux_sym_10106]; ring, (sub_eq_zero.mp h).symm⟩
      · refine ⟨-ξ ^ 3, by rw [neg_sq, ← pow_mul, aux_sym_10106]; ring, ?_⟩
        rw [map_neg]; linear_combination -h
    have h_step_30451 : (a : L) ^ 2 + (b : L) ^ 2 = p := by exact_mod_cast congrArg (Int.cast (R := L)) hab
    have aux_sym_8036 : (a : L) + b * θ ≠ 0 := by
      intro h0
      apply hpL
      rw [← h_step_30451]
      linear_combination ((a : L) - b * θ) * h0 + (b : L) ^ 2 * h_step_14401
    refine ⟨((a : L) + b * θ) ^ 4 / (p : L) ^ 2, ⟨a, b, θ, Or.inl ⟨rfl, h_step_14401, hab, ?_⟩⟩, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ (pow_ne_zero _ hpL)]
    · have h_step_52132 : (p : L') ≠ 0 := by
        rw [← map_natCast (algebraMap L L')]; exact (map_ne_zero _).mpr hpL
      rw [map_div₀, map_pow, map_pow, map_natCast, map_add, map_mul, map_intCast, map_intCast,
        h_step_7215, ← hu, mul_div_cancel_right₀ _ (pow_ne_zero _ h_step_52132)]
    · exact div_ne_zero (pow_ne_zero _ aux_sym_8036) (pow_ne_zero _ hpL)
  · obtain ⟨rfl, hθ, hab, hu⟩ := h2
    have aux_sym_5102 : (θ' - algebraMap L L' (ξ ^ 4)) * (θ' - algebraMap L L' ((ξ ^ 4) ^ 2)) = 0 := by
      have e1 : algebraMap L L' (ξ ^ 4) + algebraMap L L' ((ξ ^ 4) ^ 2) = -1 := by
        rw [← map_add, show ξ ^ 4 + (ξ ^ 4) ^ 2 = -1 by linear_combination hω, map_neg, map_one]
      have e2 : algebraMap L L' (ξ ^ 4) * algebraMap L L' ((ξ ^ 4) ^ 2) = 1 := by
        rw [← map_mul, show ξ ^ 4 * (ξ ^ 4) ^ 2 = 1 by
          rw [← pow_succ', ← pow_mul]; exact hξ.pow_eq_one, map_one]
      linear_combination hθ - θ' * e1 + e2
    obtain ⟨θ, h_step_14401, h_step_7215⟩ : ∃ θ : L, θ ^ 2 + θ + 1 = 0 ∧ algebraMap L L' θ = θ' := by
      rcases mul_eq_zero.mp aux_sym_5102 with h | h
      · exact ⟨ξ ^ 4, hω, (sub_eq_zero.mp h).symm⟩
      · refine ⟨(ξ ^ 4) ^ 2, ?_, (sub_eq_zero.mp h).symm⟩
        linear_combination ((ξ ^ 4) ^ 2 - ξ ^ 4 + 1) * hω
    have h_step_30451 : (a : L) ^ 2 - a * b + (b : L) ^ 2 = p := by
      exact_mod_cast congrArg (Int.cast (R := L)) hab
    have aux_sym_8036 : (a : L) + b * θ ≠ 0 := by
      intro h0
      apply hpL
      rw [← h_step_30451]
      linear_combination ((a : L) - b - b * θ) * h0 + (b : L) ^ 2 * h_step_14401
    refine ⟨((a : L) + b * θ) ^ 6 / (p : L) ^ 3, ⟨a, b, θ, Or.inr ⟨rfl, h_step_14401, hab, ?_⟩⟩, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ (pow_ne_zero _ hpL)]
    · have h_step_52132 : (p : L') ≠ 0 := by
        rw [← map_natCast (algebraMap L L')]; exact (map_ne_zero _).mpr hpL
      rw [map_div₀, map_pow, map_pow, map_natCast, map_add, map_mul, map_intCast, map_intCast,
        h_step_7215, ← hu, mul_div_cancel_right₀ _ (pow_ne_zero _ h_step_52132)]
    · exact div_ne_zero (pow_ne_zero _ aux_sym_8036) (pow_ne_zero _ hpL)


private theorem of_weierstrass_lem_34 {K K' : Type} [Field K] [Field K'] [Algebra K K']
    (W : WeierstrassCurve K) (P : (W.baseChange K).toAffine.Point) :
    (Affine.Point.map (W' := W) (Algebra.ofId K K') P).xRep 0 = algebraMap K K' (P.xRep 0) := by
  cases P with
  | zero => exact (map_one (algebraMap K K')).symm
  | some x y h => simp [Affine.Point.map_some]

private theorem alg_hom_of_weierstrass_lem_4 {K K' : Type} [Field K] [Field K'] [Algebra K K']
    (W : WeierstrassCurve K) (p : ℕ) (T : (W.baseChange K).toAffine.Point) :
    weierstrassFinsetSumDef_2 (W.baseChange K') p (Affine.Point.map (W' := W) (Algebra.ofId K K') T) =
      algebraMap K K' (weierstrassFinsetSumDef_2 (W.baseChange K) p T) := by
  have hx : ∀ k : ℕ, (k • Affine.Point.map (W' := W) (Algebra.ofId K K') T).xRep 0 =
      algebraMap K K' ((k • T).xRep 0) := fun k => by
    rw [← map_nsmul, of_weierstrass_lem_34]
  simp only [weierstrassFinsetSumDef_2, weierstrassFinsetProdDef, aux_sym_6085, hx]
  simp [WeierstrassCurve.baseChange, map_sum, map_prod, map_ofNat]

private theorem aux_eq_lem_11570 {K K' : Type} [Field K] [Field K'] [Algebra K K']
    (W : WeierstrassCurve K) : aux_sym_4971 (W.baseChange K') = algebraMap K K' (aux_sym_4971 W) := by
  simp [aux_sym_4971, WeierstrassCurve.baseChange]

private theorem eq_of_weierstrass_lem_20 {K : Type} [Field K] (W : WeierstrassCurve K)
    (C : VariableChange K) : aux_sym_4971 (C • W) = aux_sym_4971 W := by
  simp only [aux_sym_4971, variableChange_c₄, variableChange_Δ]
  rcases eq_or_ne W.Δ 0 with h | h
  · simp [h]
  · field_simp


private theorem aux_sym_5099 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (n : ℕ) : w.valuation L (n : L) ≤ 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) n]
  exact w.valuation_le_one _

private theorem aux_eq_lem_7152 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (aux_sym_10106 : w.valuation L 6 = 1) :
    w.valuation L 2 = 1 ∧ w.valuation L 3 = 1 ∧ w.valuation L 1728 = 1 := by
  have h2 := aux_sym_5099 w 2
  have h3 := aux_sym_5099 w 3
  push_cast at h2 h3
  obtain ⟨e2, aux_sym_7858⟩ := aux_eq_lem_12369 h2 h3 (by
    rw [← map_mul, show (2 : L) * 3 = 6 by norm_num, aux_sym_10106])
  refine ⟨e2, aux_sym_7858, ?_⟩
  rw [show (1728 : L) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, e2, aux_sym_7858]
  simp

private theorem eq_of_number_field_lem_31 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) (h : w.valuation L (6 * p : L) = 1) :
    w.valuation L 6 = 1 ∧ w.valuation L (p : L) = 1 := by
  have aux_sym_10106 := aux_sym_5099 w 6
  push_cast at aux_sym_10106
  exact aux_eq_lem_12369 aux_sym_10106 (aux_sym_5099 w p) (by rw [← map_mul, h])


private theorem aux_ne_zero_lem_580 (h_step_9551 : weierstrassDef_73) {L : Type} [Field L] (j₀ : ℤ)
    (θ : L) (hθ : j₀ = 1728 ∧ θ ^ 2 + 1 = 0 ∨ j₀ = 0 ∧ θ ^ 2 + θ + 1 = 0) :
    ∃ e : (aux_sym_4300 j₀ (0 : L)).toAffine.Point ≃+ (aux_sym_4300 j₀ (0 : L)).toAffine.Point,
      ∀ P, P ≠ 0 → (e P).xRep 0 = aux_sym_6330 j₀ θ (P.xRep 0) := by
  rcases hθ with ⟨rfl, hθ⟩ | ⟨rfl, hθ⟩
  · have h_step_54337 : θ ≠ 0 := by rintro rfl; norm_num at hθ
    let C : VariableChange L    := ⟨Units.mk0 θ h_step_54337, 0, 0, 0⟩
    have hC : C • aux_sym_4300       1728 (0 : L) = aux_sym_4300 1728 (0 : L) := by
      have h4 : θ ^ 4 = 1 :=    by linear_combination (θ ^ 2 - 1) * hθ
      ext <;> simp [C, aux_sym_4300, variableChange_a₁, variableChange_a₂, variableChange_a₃,
        variableChange_a₄, variableChange_a₆]
      field_simp
      linear_combination -27    * h4
    have key := h_step_9551 L (aux_sym_4300 1728 (0 : L)) C
    rw [hC] at key
    obtain ⟨e, he⟩ := key
    refine ⟨e, fun P hP => ?_⟩
    rw [he P hP]
    simp only [C, aux_sym_6330,      ↓reduceIte, Units.val_mk0, add_zero]
    linear_combination P.xRep   0 * hθ
  · have h_step_17435 : θ ^ 3 = 1 := by linear_combination (θ - 1) * hθ
    have h_step_54337 : θ ^ 2 ≠ 0 := by
      intro h; rw [show θ ^ 3 =     θ ^ 2 * θ by ring, h, zero_mul] at h_step_17435; exact zero_ne_one h_step_17435
    let C : VariableChange L :=     ⟨Units.mk0 (θ ^ 2) h_step_54337, 0, 0, 0⟩
    have hC : C • aux_sym_4300 0 (0      : L) = aux_sym_4300 0 (0 : L) := by
      have h12 : (θ ^ 2) ^ 6 = 1    := by
        rw [← pow_mul, show 2 *     6 = 3 * 4 by norm_num, pow_mul, h_step_17435, one_pow]
      ext <;> simp [C, aux_sym_4300,     variableChange_a₁, variableChange_a₂, variableChange_a₃,
        variableChange_a₄, variableChange_a₆]
      have h_step_38535 : θ ^ 12 = 1 :=  by rw [show 12 = 3 * 4 by norm_num, pow_mul, h_step_17435, one_pow]
      have hinv : θ⁻¹ ^ 12 = 1 :=   by rw [inv_pow, h_step_38535, inv_one]
      linear_combination 54 * hinv
    have key := h_step_9551 L (aux_sym_4300  0 (0 : L)) C
    rw [hC] at key
    obtain ⟨e, he⟩ := key
    refine ⟨e, fun P hP => ?_⟩
    rw [he P hP]
    simp only [C, aux_sym_6330, Units.val_mk0, add_zero]
    norm_num
    left
    linear_combination θ * h_step_17435

private def numberFieldPowerSeriesPrimeDef_3 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (j₀ a b : ℤ) (l : ℕ)
    (θ t₀ : L) (p : ℕ) (s : Finset (aux_sym_4300 j₀ (0 : L)).toAffine.Point)
    (T : (aux_sym_4300 j₀ t₀).toAffine.Point), p.Prime → 5 ≤ p → auxDef_806 p j₀ a b l θ →
    w.valuation L (6 * p : L) = 1 → w.valuation L t₀ < 1 → s.card = p ^ 2 →
    (∀ Q ∈ s, p • Q = 0) → addOrderOf T = p →
    w.valuation L ((l • T).xRep 0 - aux_sym_6330 j₀ θ (T.xRep 0)) < 1 →
      ∃ (u : L) (φ : L⟦X⟧), auxDef_1142 p j₀ u ∧ auxDef_9398 (j₀ : L) u φ ∧
        w.valuation L (aux_sym_4971 (aux_sym_4300 j₀ t₀) - j₀) < 1 ∧ ∀ μ : ℕ,
          w.valuation L (coeff μ φ) ≤ 1 ∧ w.valuation L (weierstrassFinsetSumDef_2 (aux_sym_4300 j₀ t₀) p T - j₀ -
            (trunc μ φ).eval (aux_sym_4971 (aux_sym_4300 j₀ t₀) - j₀)) ≤
              w.valuation L (aux_sym_4971 (aux_sym_4300 j₀ t₀) - j₀) ^ μ



private theorem aux_eq_lem_3429 {L : Type} [Field L] [CharZero L] (j₀ : ℤ) (t : L)
    (hj : j₀ = 0 ∨ j₀ = 1728) (h1 : j₀ = 1728 → 1 - t ^ 2 ≠ 0) (h0 : j₀ = 0 → t ^ 3 - 1 ≠ 0) :
    aux_sym_4971 (aux_sym_4300 j₀ t) - j₀ =
      if j₀ = 1728 then 1728 * t ^ 2 / (1 - t ^ 2) else 1728 * t ^ 3 / (t ^ 3 - 1) := by
  rcases hj with rfl | rfl
  · have h := h0 rfl
    simp only [aux_sym_4971, aux_sym_4300, WeierstrassCurve.c₄, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
    rw [div_eq_div_iff (by
      intro h'; apply h; linear_combination h' / 1259712) h]
    ring
  · have h := h1 rfl
    simp only [aux_sym_4971, aux_sym_4300, WeierstrassCurve.c₄, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
    rw [div_sub' (by
      intro h'; apply h; linear_combination h' / 1259712), div_eq_div_iff (by
      intro h'; apply h; linear_combination h' / 1259712) h]
    ring


private theorem eq_of_number_field_lem_71 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (j₀ : ℤ) (t₀ : L) (hj : j₀ = 0 ∨ j₀ = 1728)
    (aux_sym_10106 : w.valuation L 6 = 1) (ht : w.valuation L t₀ < 1) :
    w.valuation L (aux_sym_4971 (aux_sym_4300 j₀ t₀) - j₀) =
      w.valuation L t₀ ^ (if j₀ = 1728 then 2 else 3) := by
  obtain ⟨-, -, h1728⟩ := aux_eq_lem_7152 w aux_sym_10106
  have hsq : w.valuation L (t₀ ^ 2) < 1 := by
    rw [map_pow]; exact pow_lt_one₀ zero_le ht (by norm_num)
  have hcu : w.valuation L (t₀ ^ 3) < 1 := by
    rw [map_pow]; exact pow_lt_one₀ zero_le ht (by norm_num)
  have e1 : w.valuation L (1 - t₀ ^ 2) = 1 := Valuation.map_one_sub_of_lt _ hsq
  have e0 : w.valuation L (t₀ ^ 3 - 1) = 1 := by
    rw [← neg_sub, Valuation.map_neg]; exact Valuation.map_one_sub_of_lt _ hcu
  have n1 : 1 - t₀ ^ 2 ≠ 0 := fun h => by rw [h, map_zero] at e1; exact zero_ne_one e1
  have n0 : t₀ ^ 3 - 1 ≠ 0 := fun h => by rw [h, map_zero] at e0; exact zero_ne_one e0
  rw [aux_eq_lem_3429 j₀ t₀ hj (fun _ => n1) (fun _ => n0)]
  split_ifs
  · rw [map_div₀, map_mul, h1728, e1, map_pow]; simp
  · rw [map_div₀, map_mul, h1728, e0, map_pow]; simp

private def numberFieldPrimeFinsetDef_3 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (j₀ a b : ℤ) (l : ℕ)
    (θ t₀ : L) (p : ℕ) (s : Finset (aux_sym_4300 j₀ (0 : L)).toAffine.Point)
    (T : (aux_sym_4300 j₀ t₀).toAffine.Point), p.Prime → 5 ≤ p → auxDef_806 p j₀ a b l θ →
    w.valuation L (6 * p : L) = 1 → w.valuation L t₀ < 1 → s.card = p ^ 2 →
    (∀ Q ∈ s, p • Q = 0) → addOrderOf T = p →
    w.valuation L ((l • T).xRep 0 - aux_sym_6330 j₀ θ (T.xRep 0)) < 1 →
      ∃ P₀ : (aux_sym_4300 j₀ (0 : L)).toAffine.Point, addOrderOf P₀ = p ∧
        (l • P₀).xRep 0 = aux_sym_6330 j₀ θ (P₀.xRep 0) ∧
        (∀ k : ℕ, 0 < k → k < p → w.valuation L ((k • P₀).xRep 0) ≤ 1 ∧
          w.valuation L ((k • T).xRep 0 - (k • P₀).xRep 0) < 1) ∧
        ∀ k : ℕ, 0 < k → k < p →
          w.valuation L (((aux_sym_4300 j₀ (0 : L)).preΨ p).derivative.eval ((k • P₀).xRep 0)) = 1

private def numberFieldPowerSeriesPrimeDef : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (j₀ a b : ℤ) (l : ℕ)
    (θ t₀ : L) (p : ℕ) (T : (aux_sym_4300 j₀ t₀).toAffine.Point)
    (P₀ : (aux_sym_4300 j₀ (0 : L)).toAffine.Point), p.Prime → 5 ≤ p → auxDef_806 p j₀ a b l θ →
    w.valuation L (6 * p : L) = 1 → w.valuation L t₀ < 1 → addOrderOf T = p →
    addOrderOf P₀ = p → (l • P₀).xRep 0 = aux_sym_6330 j₀ θ (P₀.xRep 0) →
    (∀ k : ℕ, 0 < k → k < p → w.valuation L ((k • P₀).xRep 0) ≤ 1 ∧
      w.valuation L ((k • T).xRep 0 - (k • P₀).xRep 0) < 1) →
    (∀ k : ℕ, 0 < k → k < p →
      w.valuation L (((aux_sym_4300 j₀ (0 : L)).preΨ p).derivative.eval ((k • P₀).xRep 0)) = 1) →
      ∃ (u : L) (φ : L⟦X⟧), auxDef_1142 p j₀ u ∧ auxDef_9398 (j₀ : L) u φ ∧
        w.valuation L (aux_sym_4971 (aux_sym_4300 j₀ t₀) - j₀) < 1 ∧ ∀ μ : ℕ,
          w.valuation L (coeff μ φ) ≤ 1 ∧ w.valuation L (weierstrassFinsetSumDef_2 (aux_sym_4300 j₀ t₀) p T - j₀ -
            (trunc μ φ).eval (aux_sym_4971 (aux_sym_4300 j₀ t₀) - j₀)) ≤
              w.valuation L (aux_sym_4971 (aux_sym_4300 j₀ t₀) - j₀) ^ μ


private theorem aux_lem_2918 (h_step_9551 : weierstrassDef_73) (h_step_7988 : numberFieldPrimeFinsetDef_2)
    (h_step_21885 : numberFieldPrimeFinsetDef) : numberFieldPrimeFinsetDef_3 := by
  intro L _ _ w j₀ a b l θ t₀ p s T hp aux_sym_8215 hprime h_step_14477 ht₀ hs h_step_32031 hT aux_sym_446
  have hθ : j₀ = 1728 ∧ θ ^ 2 + 1 = 0 ∨ j₀ = 0 ∧ θ ^ 2 + θ + 1 = 0 := by
    rcases hprime.1 with h | h
    exacts [Or.inl ⟨h.1, h.2.1⟩, Or.inr ⟨h.1, h.2.1⟩]
  have aux_sym_1391 : j₀ = 0 ∨ j₀ = 1728 := by rcases hθ with h | h; exacts [Or.inr h.1, Or.inl h.1]
  obtain ⟨P₀, hP₀, h_step_18966⟩ := h_step_21885 L w j₀ t₀ p s T aux_sym_1391 hp aux_sym_8215 h_step_14477 ht₀ hs h_step_32031 hT
  obtain ⟨e, he⟩ := aux_ne_zero_lem_580 h_step_9551 j₀ θ hθ
  have aux_sym_7039 : ¬ (p : ℤ) ∣ (l : ℤ) := by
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
    exact aux_sym_7039 (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero h))
  have hmp : m < p := Nat.mod_lt _ hp.pos
  have h_step_10141 : l • T = m • T := by rw [hm, ← hT, mod_addOrderOf_nsmul]
  have h_step_26212 : l • P₀ = m • P₀ := by rw [hm, ← hP₀, mod_addOrderOf_nsmul]
  have h_step_32126 : m • P₀ ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf hm0 (hP₀ ▸ hmp)
  have h_step_43553 : ∀ k : ℕ, p • (k • P₀) = 0 := fun k => by
    rw [← mul_nsmul, mul_comm, mul_nsmul, ← hP₀, addOrderOf_nsmul_eq_zero, nsmul_zero]
  have h_step_38789 : P₀ ≠ 0 := by
    intro h
    rw [h, addOrderOf_zero] at hP₀
    exact hp.ne_one hP₀.symm
  have h_step_17208 : e P₀ ≠ 0 := (map_ne_zero_iff e e.injective).mpr h_step_38789
  have hpQ : p • e P₀ = 0 := by rw [← map_nsmul, ← hP₀, addOrderOf_nsmul_eq_zero, map_zero]
  obtain ⟨-, -, hsep⟩ :=
    h_step_7988 L w j₀ p s aux_sym_1391 hp aux_sym_8215 h_step_14477 hs h_step_32031 (m • P₀) (e P₀) (h_step_43553 m) hpQ h_step_32126
  have h_step_23125 : ∀ x y : L,
      aux_sym_6330 j₀ θ x - aux_sym_6330 j₀ θ y = aux_sym_6330 j₀ θ (x - y) := by
    intro x y; unfold aux_sym_6330; split_ifs <;> ring
  have h_step_16374 : ∀ z : L, w.valuation L (aux_sym_6330 j₀ θ z) ≤ w.valuation L z := by
    intro z
    unfold aux_sym_6330
    split_ifs with h
    · rw [Valuation.map_neg]
    · have h_step_17435 : θ ^ 3 = 1 := by
        rcases hθ with h' | h'
        · exact absurd h'.1 h
        · linear_combination (θ - 1) * h'.2
      have h_step_22674 : w.valuation L θ ≤ 1 := by
        refine aux_le_lem_5067 (r := 3) (by norm_num) ?_
        rw [← map_pow, h_step_17435, map_one, one_pow]
      rw [map_mul]
      calc w.valuation L θ * w.valuation L z ≤ 1 * w.valuation L z := by gcongr
        _ = w.valuation L z := one_mul _
  have hc : w.valuation L ((m • P₀).xRep 0 - (e P₀).xRep 0) < 1 := by
    have e1 := h_step_18966 m (Nat.pos_of_ne_zero hm0) hmp
    have aux_sym_7858 : w.valuation L (aux_sym_6330 j₀ θ (T.xRep 0) - aux_sym_6330 j₀ θ (P₀.xRep 0)) < 1 := by
      rw [h_step_23125]
      exact lt_of_le_of_lt (h_step_16374 _) (by simpa using h_step_18966 1 one_pos hp.one_lt)
    have hsum : (m • P₀).xRep 0 - (e P₀).xRep 0 =
        -((m • T).xRep 0 - (m • P₀).xRep 0) + ((l • T).xRep 0 - aux_sym_6330 j₀ θ (T.xRep 0)) +
          (aux_sym_6330 j₀ θ (T.xRep 0) - aux_sym_6330 j₀ θ (P₀.xRep 0)) := by
      rw [he P₀ h_step_38789, h_step_10141]; ring
    rw [hsum]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ aux_sym_446) aux_sym_7858
    rwa [Valuation.map_neg]
  have h_step_52439 : e P₀ = m • P₀ ∨ e P₀ = -(m • P₀) := by
    by_contra h
    push Not at h
    have := hsep h_step_17208 h.1 h.2
    rw [this] at hc
    exact lt_irrefl _ hc
  have aux_sym_10693 : ∀ k : ℕ, 0 < k → k < p → k • P₀ ≠ 0 := fun k hk hkp =>
    nsmul_ne_zero_of_lt_addOrderOf hk.ne' (hP₀ ▸ hkp)
  refine ⟨P₀, hP₀, ?_, fun k hk hkp => ⟨?_, h_step_18966 k hk hkp⟩, fun k hk hkp => ?_⟩
  · rw [h_step_26212, ← he P₀ h_step_38789]
    rcases h_step_52439 with h | h
    · rw [h]
    · rw [h, Affine.Point.xRep_neg]
  · exact (h_step_7988 L w j₀ p s aux_sym_1391 hp aux_sym_8215 h_step_14477 hs h_step_32031 (k • P₀) (k • P₀) (h_step_43553 k) (h_step_43553 k)
      (aux_sym_10693 k hk hkp)).1
  · exact (h_step_7988 L w j₀ p s aux_sym_1391 hp aux_sym_8215 h_step_14477 hs h_step_32031 (k • P₀) (k • P₀) (h_step_43553 k) (h_step_43553 k)
      (aux_sym_10693 k hk hkp)).2.1

private theorem aux_lem_30338 (hDiv : weierstrassEvalDef_2) (h_step_33908 : numberFieldPowerSeriesLaurentDef)
    (h_step_12042 : polyPowerSeriesLaurentDef_3) (hInt : numberFieldPowerSeriesPrimeDef_2) : numberFieldPowerSeriesPrimeDef := by
  intro L _ _ w j₀ a b l θ t₀ p T P₀ hp aux_sym_8215 hprime h_step_14477 ht₀ hT hP₀ h_step_47203 hk aux_sym_2511
  obtain ⟨u, φ, hu, hφ, hcong⟩ := aux_lem_3262 hDiv h_step_33908 h_step_12042 hInt L w j₀ a b l θ
    t₀ p T P₀ hp aux_sym_8215 hprime h_step_14477 ht₀ hT hP₀ h_step_47203 hk aux_sym_2511
  have hj : j₀ = 0 ∨ j₀ = 1728 := by
    rcases hprime.1 with h | h
    exacts [Or.inr h.1, Or.inl h.1]
  refine ⟨u, φ, hu, hφ, ?_, hcong⟩
  rw [eq_of_number_field_lem_71 w j₀ t₀ hj (eq_of_number_field_lem_31 w p h_step_14477).1 ht₀]
  exact pow_lt_one₀ zero_le ht₀ (by split_ifs <;> norm_num)

private theorem aux_lem_31935 (h_step_9551 : weierstrassDef_73) (hDiv : weierstrassEvalDef_2)
    (h_step_7988 : numberFieldPrimeFinsetDef_2) (h_step_21885 : numberFieldPrimeFinsetDef) (h_step_33908 : numberFieldPowerSeriesLaurentDef)
    (h_step_12042 : polyPowerSeriesLaurentDef_3) (hInt : numberFieldPowerSeriesPrimeDef_2) : numberFieldPowerSeriesPrimeDef_3 := by
  intro L _ _ w j₀ a b l θ t₀ p s T hp aux_sym_8215 hprime h_step_14477 ht₀ hs h_step_32031 hT aux_sym_446
  obtain ⟨P₀, hP₀, h_step_47203, hk, aux_sym_2511⟩ :=
    aux_lem_2918 h_step_9551 h_step_7988 h_step_21885 L w j₀ a b l θ t₀ p s T hp aux_sym_8215 hprime h_step_14477 ht₀ hs h_step_32031 hT aux_sym_446
  exact aux_lem_30338 hDiv h_step_33908 h_step_12042 hInt L w j₀ a b l θ t₀ p T P₀ hp aux_sym_8215 hprime h_step_14477 ht₀
    hT hP₀ h_step_47203 hk aux_sym_2511

private theorem aux_lem_21449 (h_step_9551 : weierstrassDef_73)
    (h_step_26759 : polyPowerSeriesCoeffDef_4) (hNF : weierstrassNumberFieldAlgHomDef_7) (h_step_38694 : weierstrassPrimeDef_57)
    (h_step_2472 : weierstrassNumberFieldAlgHomDef) (aux_sym_10797 : numberFieldPowerSeriesPrimeDef_3) : weierstrassNumberFieldPowerSeriesDef := by
  intro F L _ _ _ _ W p T w ξ hΔ hp aux_sym_8215 hT hξ h_step_35866
  obtain ⟨j₀, a, b, l, θ, hprime, h_step_18966, aux_sym_6767⟩ := h_step_2472 F L W p T w ξ hΔ hp aux_sym_8215 hT hξ h_step_35866
  have aux_sym_1391 : j₀ = 0 ∨ j₀ = 1728 := by
    rcases hprime.1 with h | h
    exacts [Or.inr h.1, Or.inl h.1]
  obtain ⟨h_step_14477, h_step_39215, -⟩ := h_step_35866
  obtain ⟨aux_sym_10106, -⟩ := eq_of_number_field_lem_31 w p h_step_14477
  obtain ⟨-, -, h1728⟩ := aux_eq_lem_7152 w aux_sym_10106
  have h_step_39509 : (W.baseChange L).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).mpr hΔ
  have h_step_316 : aux_sym_4971 (W.baseChange L) = algebraMap F L (W.c₄ ^ 3 / W.Δ) := aux_eq_lem_11570 W
  have hc₄ : j₀ = 1728 → (W.baseChange L).c₄ ≠ 0 := by
    rintro rfl h0
    have : aux_sym_4971 (W.baseChange L) = 0 := by simp [aux_sym_4971, h0]
    rw [this] at h_step_18966
    norm_num [h1728] at h_step_18966
  have h_step_48336 : j₀ = 0 → (W.baseChange L).c₆ ≠ 0 := by
    rintro rfl h0
    have : aux_sym_4971 (W.baseChange L) = 1728 := by
      rw [aux_sym_4971, div_eq_iff h_step_39509]
      linear_combination ((W.baseChange L).c_relation).symm + (W.baseChange L).c₆ * h0
    rw [this] at h_step_18966
    norm_num [h1728] at h_step_18966
  obtain ⟨L', _, _, _, w', r, t₀, C, s, hr, aux_sym_1515, ht₀, hC, hs, h_step_32031⟩ :=
    hNF L (W.baseChange L) w j₀ p h_step_39509 hp aux_sym_1391 hc₄ h_step_48336 aux_sym_10106 (h_step_316 ▸ h_step_39215) h_step_18966
  obtain ⟨ε, hε⟩ := h_step_9551 L' ((W.baseChange L).baseChange L') C
  let aux_sym_2464 : ((W.baseChange L).baseChange L').toAffine.Point :=
    Affine.Point.map (W' := W.baseChange L) (Algebra.ofId L L') T
  have h_step_44500 : aux_sym_2464.xRep 0 = algebraMap L L' (T.xRep 0) := of_weierstrass_lem_34 (W.baseChange L) T
  have h_step_17325 : addOrderOf aux_sym_2464 = p := by
    rw [← hT]
    exact addOrderOf_injective _ (Affine.Point.map_injective _) T
  let T' := ε.symm aux_sym_2464
  have h_step_51764 : (ε T').xRep 0 = algebraMap L L' (T.xRep 0) := by
    simp only [T', AddEquiv.apply_symm_apply, h_step_44500]
  have h_step_36704 : addOrderOf T' = p := by
    rw [← h_step_17325]
    exact addOrderOf_injective ε.symm.toAddMonoidHom ε.symm.injective aux_sym_2464
  have aux_sym_446 := aux_sym_6767 L' w' r t₀ C ε T' hr aux_sym_1515 ht₀ hC hε h_step_51764
  have h_step_40992 : w'.valuation L' (6 * p : L') = 1 := by
    have := aux_sym_1515 (6 * p : L)
    rw [h_step_14477, one_pow, map_mul, map_natCast, map_ofNat] at this
    exact this
  have h_step_54727 : auxDef_806 p j₀ a b l (algebraMap L L' θ) := by
    obtain ⟨h1 | h2, hd⟩ := hprime
    · obtain ⟨e1, e2, aux_sym_7858, aux_sym_755⟩ := h1
      refine ⟨Or.inl ⟨e1, ?_, aux_sym_7858, aux_sym_755⟩, hd⟩
      rw [← map_pow, ← map_one (algebraMap L L'), ← map_add, e2, map_zero]
    · obtain ⟨e1, e2, aux_sym_7858, aux_sym_755⟩ := h2
      refine ⟨Or.inr ⟨e1, ?_, aux_sym_7858, aux_sym_755⟩, hd⟩
      rw [← map_pow, ← map_one (algebraMap L L'), ← map_add, ← map_add, e2, map_zero]
  have key := aux_sym_10797 L' w' j₀ a b l (algebraMap L L' θ) t₀ p s
  rw [← hC] at key
  obtain ⟨u', φ', hu', hφ', -, h_step_13671⟩ := key T' hp aux_sym_8215 h_step_54727 h_step_40992 ht₀ hs h_step_32031 h_step_36704 aux_sym_446
  have h_step_50062 : ((W.baseChange L).baseChange L').Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).mpr h_step_39509
  have aux_sym_5952 : aux_sym_4971 (C • (W.baseChange L).baseChange L') =
      algebraMap L L' (aux_sym_4971 (W.baseChange L)) := by
    rw [eq_of_weierstrass_lem_20, aux_eq_lem_11570]
  have hQ : weierstrassFinsetSumDef_2 (C • (W.baseChange L).baseChange L') p T' =
      algebraMap L L' (weierstrassFinsetSumDef_2 (W.baseChange L) p T) := by
    rw [h_step_38694 L' ((W.baseChange L).baseChange L') C ε p T' h_step_50062 hε hp h_step_36704]
    simp only [T', AddEquiv.apply_symm_apply]
    exact alg_hom_of_weierstrass_lem_4 (W.baseChange L) p T
  obtain ⟨u, hu, aux_sym_5060, hu0⟩ := alg_hom_ne_zero_lem_11 p hp.ne_zero j₀ hξ hu'
  rw [← aux_sym_5060] at hφ'
  obtain ⟨φ, hφ, h_step_564⟩ := power_series_alg_hom_eq_lem h_step_26759 j₀ aux_sym_1391 u hu0 φ' hφ'
  refine ⟨j₀, u, φ, hu, hφ, h_step_18966, fun μ => ⟨?_, ?_⟩⟩
  · obtain ⟨c1, -⟩ := h_step_13671 μ
    rw [← h_step_564, coeff_map, aux_sym_1515] at c1
    exact aux_le_lem_5067 hr.ne' (by rwa [one_pow])
  · obtain ⟨-, c2⟩ := h_step_13671 μ
    have aux_sym_2290 : ((j₀ : ℤ) : L') = algebraMap L L' (j₀ : L) := (map_intCast _ _).symm
    rw [hQ, aux_sym_5952, ← h_step_564, trunc_map, aux_sym_2290, ← map_sub, Polynomial.eval_map,
      ← map_sub (algebraMap L L') (aux_sym_4971 (W.baseChange L)) (j₀ : L), Polynomial.eval₂_at_apply,
      ← map_sub, aux_sym_1515, aux_sym_1515, ← pow_mul, mul_comm, pow_mul] at c2
    exact aux_le_lem_5067 hr.ne' c2

theorem aux_lem_22344 : auxDef_4053 :=
  fun h_step_9551 h_step_26759 hNF h_step_38694 h_step_2472 hDiv h_step_7988 h_step_21885 h_step_33908 h_step_12042 hInt =>
    aux_lem_21449 h_step_9551 h_step_26759 hNF h_step_38694 h_step_2472
      (aux_lem_31935 h_step_9551 hDiv h_step_7988 h_step_21885 h_step_33908 h_step_12042 hInt)

end AuxNs3019
