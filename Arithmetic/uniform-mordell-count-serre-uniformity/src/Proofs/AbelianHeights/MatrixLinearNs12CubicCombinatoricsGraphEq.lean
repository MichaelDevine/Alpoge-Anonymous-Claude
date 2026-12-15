module
public import Proofs.AbelianHeights.MatrixLinearNs12PrimeSpectrumPrime

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Corollaries IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

namespace AbelianHeightsCubicNs2

section WittSubspaceNs1140

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

theorem combinatorics_graph_eq_zero_of_prime_spectrum_lem : valPrimeSpectrumDef_6 w (1 : L) = 0 := by
  simp [valPrimeSpectrumDef_6]

theorem abelian_heights_eq_lem_828 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    valPrimeSpectrumDef_6 w (x * y) = valPrimeSpectrumDef_6 w x + valPrimeSpectrumDef_6 w y := by
  unfold valPrimeSpectrumDef_6
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

theorem val_iff_lem_470 {x : L} (hx : x ≠ 0) (n : ℕ) : valPrimeSpectrumDef_6 w (x ^ n) = n * valPrimeSpectrumDef_6 w x := by
  induction n with
  | zero => simp [combinatorics_graph_eq_zero_of_prime_spectrum_lem]
  | succ n ih =>
    rw [pow_succ, abelian_heights_eq_lem_828 w (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem val_iff_lem_382 {x : L} (hx : x ≠ 0) : valPrimeSpectrumDef_6 w x⁻¹ = -valPrimeSpectrumDef_6 w x := by
  have h := abelian_heights_eq_lem_828 w hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, combinatorics_graph_eq_zero_of_prime_spectrum_lem] at h
  omega

theorem val_iff_lem_224 (x : L) : valPrimeSpectrumDef_6 w (-x) = valPrimeSpectrumDef_6 w x := by
  unfold valPrimeSpectrumDef_6
  rw [Valuation.map_neg]

theorem sum_prod_mem_lem_44 {ι : Type} (s : Finset ι) (f : ι → L) (hf : ∀ i ∈ s, f i ≠ 0) :
    valPrimeSpectrumDef_6 w (∏ i ∈ s, f i) = ∑ i ∈ s, valPrimeSpectrumDef_6 w (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [combinatorics_graph_eq_zero_of_prime_spectrum_lem]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      abelian_heights_eq_lem_828 w (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem abelian_heights_le_lem_142 (n : ℕ) : 0 ≤ valPrimeSpectrumDef_6 w (n : L) := by
  have h := w.valuation_le_one (K := L) (n : 𝓞 L)
  push_cast at h
  unfold valPrimeSpectrumDef_6
  by_cases hn : (n : L) = 0
  · simp [hn]
  · have := (WithZero.log_le_log ((Valuation.ne_zero_iff _).2 hn) one_ne_zero).2 h
    rw [WithZero.log_one] at this
    omega

theorem abelian_heights_le_lem_414 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (valPrimeSpectrumDef_6 w x) (valPrimeSpectrumDef_6 w y) ≤ valPrimeSpectrumDef_6 w (x + y) := by
  have core_arithmetic_eq_lem_15176 := Valuation.map_add (w.valuation L) x y
  have h0 : ∀ z : L, z ≠ 0 → w.valuation L z ≠ 0 := fun z hz => (Valuation.ne_zero_iff _).2 hz
  unfold valPrimeSpectrumDef_6
  rcases le_total (w.valuation L x) (w.valuation L y) with h | h
  · rw [max_eq_right h] at core_arithmetic_eq_lem_15176
    have := (WithZero.log_le_log (h0 _ hxy) (h0 _ hy)).2 core_arithmetic_eq_lem_15176
    exact le_trans (min_le_right _ _) (by omega)
  · rw [max_eq_left h] at core_arithmetic_eq_lem_15176
    have := (WithZero.log_le_log (h0 _ hxy) (h0 _ hx)).2 core_arithmetic_eq_lem_15176
    exact le_trans (min_le_left _ _) (by omega)

theorem abelian_heights_ne_zero_lem_104 {x y : L} (hx : x ≠ 0) (hy : y = 0 ∨ valPrimeSpectrumDef_6 w x < valPrimeSpectrumDef_6 w y) :
    x + y ≠ 0 ∧ valPrimeSpectrumDef_6 w (x + y) = valPrimeSpectrumDef_6 w x := by
  by_cases hy0 : y = 0
  · subst hy0
    simpa using hx
  have hlt := hy.resolve_left hy0
  have h0 : ∀ z : L, z ≠ 0 → w.valuation L z ≠ 0 := fun z hz => (Valuation.ne_zero_iff _).2 hz
  unfold valPrimeSpectrumDef_6 at hlt
  have core_arithmetic_eq_lem_15176 : w.valuation L y < w.valuation L x :=
    (WithZero.log_lt_log (h0 _ hy0) (h0 _ hx)).1 (by omega)
  have heq := Valuation.map_add_eq_of_lt_left (w.valuation L) core_arithmetic_eq_lem_15176
  refine ⟨fun h => h0 _ hx ?_, ?_⟩
  · rw [← heq, h, map_zero]
  · unfold valPrimeSpectrumDef_6
    rw [heq]

def AbelianHeightsCubicNs (m : ℤ) (x : L) : Prop := x = 0 ∨ m < 3 * valPrimeSpectrumDef_6 w x

variable {w}

theorem AbelianHeightsCubicNs.mono {m n : ℤ} {x : L} (h : AbelianHeightsCubicNs w m x) (hnm : n ≤ m) : AbelianHeightsCubicNs w n x :=
  h.imp_right fun h => by omega

theorem AbelianHeightsCubicNs.add {m : ℤ} {x y : L} (hx : AbelianHeightsCubicNs w m x) (hy : AbelianHeightsCubicNs w m y) :
    AbelianHeightsCubicNs w m (x + y) := by
  by_cases hxy : x + y = 0
  · exact Or.inl hxy
  by_cases hx0 : x = 0
  · subst hx0
    simpa using hy
  by_cases hy0 : y = 0
  · subst hy0
    simpa using hx
  have h1 := hx.resolve_left hx0
  have h2 := hy.resolve_left hy0
  have h := abelian_heights_le_lem_414 w hx0 hy0 hxy
  right
  rcases min_choice (valPrimeSpectrumDef_6 w x) (valPrimeSpectrumDef_6 w y) with hm | hm <;> rw [hm] at h <;> omega

theorem AbelianHeightsCubicNs.mvpoly_poly_eq_lem_14 {m : ℤ} {x : L} (hx : AbelianHeightsCubicNs w m x) : AbelianHeightsCubicNs w m (-x) := by
  unfold AbelianHeightsCubicNs at hx ⊢
  rwa [neg_eq_zero, val_iff_lem_224]

theorem AbelianHeightsCubicNs.core_arithmetic_prop_lem_12 {m : ℤ} {x y : L} (hx : AbelianHeightsCubicNs w m x) (hy : AbelianHeightsCubicNs w m y) :
    AbelianHeightsCubicNs w m (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.mvpoly_poly_eq_lem_14

theorem AbelianHeightsCubicNs.mul {m n : ℤ} {x y : L} (hx : AbelianHeightsCubicNs w m x) (hy : AbelianHeightsCubicNs w n y) :
    AbelianHeightsCubicNs w (m + n) (x * y) := by
  by_cases hx0 : x = 0
  · simp [AbelianHeightsCubicNs, hx0]
  by_cases hy0 : y = 0
  · simp [AbelianHeightsCubicNs, hy0]
  have h1 := hx.resolve_left hx0
  have h2 := hy.resolve_left hy0
  right
  rw [abelian_heights_eq_lem_828 w hx0 hy0]
  omega

theorem AbelianHeightsCubicNs.schemes_curves_eq_lem_16 {m : ℤ} {c x : L} (hc : c ≠ 0 ∧ valPrimeSpectrumDef_6 w c = 0)
    (hx : AbelianHeightsCubicNs w m x) : AbelianHeightsCubicNs w m (c * x) := by
  by_cases hx0 : x = 0
  · simp [AbelianHeightsCubicNs, hx0]
  right
  rw [abelian_heights_eq_lem_828 w hc.1 hx0, hc.2]
  have := hx.resolve_left hx0
  omega

theorem abelian_heights_ne_zero_lem_8 (h2 : valPrimeSpectrumDef_6 w (2 : L) = 0) (h3 : valPrimeSpectrumDef_6 w (3 : L) = 0) {c : L} (i j : ℕ)
    (hc : c = 2 ^ i * 3 ^ j) : c ≠ 0 ∧ valPrimeSpectrumDef_6 w c = 0 := by
  subst hc
  refine ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ three_ne_zero), ?_⟩
  rw [abelian_heights_eq_lem_828 w (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ three_ne_zero),
    val_iff_lem_470 w two_ne_zero, val_iff_lem_470 w three_ne_zero, h2, h3]
  simp

theorem val_ne_zero_lem_50 {c : L} (hc : c ≠ 0 ∧ valPrimeSpectrumDef_6 w c = 0) : c⁻¹ ≠ 0 ∧ valPrimeSpectrumDef_6 w c⁻¹ = 0 :=
  ⟨inv_ne_zero hc.1, by rw [val_iff_lem_382 w hc.1, hc.2, neg_zero]⟩

end WittSubspaceNs1140

section Curves

theorem abelian_heights_eq_lem_904 {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) (x : K) :
    twoCubic W x = 4 * (x + W.b₂ / 12) ^ 3 - W.c₄ / 12 * (x + W.b₂ / 12) - W.c₆ / 216 := by
  rw [twoCubic, WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  ring

theorem abelian_heights_eq_lem_1384 {K : Type} [Field K] {W : WeierstrassCurve K} {P Q : W.toAffine.Point}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) : P = Q ∨ P = -Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · exact absurd rfl hP
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact absurd rfl hQ
  apply Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at h ⊢
  rw [h]

theorem abelian_heights_eq_lem_374 {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K)
    {P Q : W.toAffine.Point}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hx : P.xRep 0 ≠ Q.xRep 0) :
    2 * (P.xRep 0 - Q.xRep 0) ^ 2 *
        ((P + Q).xRep 0 + (P - Q).xRep 0 + 2 * P.xRep 0 + 2 * Q.xRep 0 + W.b₂ / 2) =
      twoCubic W (P.xRep 0) + twoCubic W (Q.xRep 0) := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · exact absurd rfl hP
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact absurd rfl hQ
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hx ⊢
  rw [sub_eq_add_neg (Affine.Point.some x₁ y₁ h₁), Affine.Point.neg_some,
    Affine.Point.add_of_X_ne hx, Affine.Point.add_of_X_ne hx]
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero, Affine.addX, Affine.slope_of_X_ne hx,
    Affine.negY, twoCubic, b₂, b₄, b₆]
  have e₁ := (Affine.equation_iff _ _).1 h₁.1
  have e₂ := (Affine.equation_iff _ _).1 h₂.1
  have hD : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
  have hl : (y₁ - y₂) / (x₁ - x₂) * (x₁ - x₂) = y₁ - y₂ := div_mul_cancel₀ _ hD
  have hl' : (y₁ - (-y₂ - W.a₁ * x₂ - W.a₃)) / (x₁ - x₂) * (x₁ - x₂) =
      y₁ - (-y₂ - W.a₁ * x₂ - W.a₃) := div_mul_cancel₀ _ hD
  linear_combination 4 * e₁ + 4 * e₂ +
    (2 * ((y₁ - y₂) / (x₁ - x₂) * (x₁ - x₂) + (y₁ - y₂)) + 2 * W.a₁ * (x₁ - x₂)) * hl +
    (2 * ((y₁ - (-y₂ - W.a₁ * x₂ - W.a₃)) / (x₁ - x₂) * (x₁ - x₂) +
      (y₁ - (-y₂ - W.a₁ * x₂ - W.a₃))) + 2 * W.a₁ * (x₁ - x₂)) * hl'

variable {L : Type} [Field L] [NumberField L]

theorem abelian_heights_eq_lem_1690 {W : WeierstrassCurve L} {T : SchemesCurvesStruct92 W}
    (hT : ∀ σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L, schemesCurvesDef_452 W σ T = T) :
    ∃ x : L, T.xRep 0 = algebraMap L (AlgebraicClosure L) x := by
  rcases T with _ | ⟨X, Y, h⟩
  · exact ⟨1, by rw [map_one]; rfl⟩
  have hfix : ∀ σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L, σ X = X := by
    intro σ
    have h' := hT σ
    simp only [schemesCurvesDef_452, Affine.Point.map_some, Affine.Point.some.injEq,
      AlgEquiv.coe_toAlgHom] at h'
    exact h'.1
  obtain ⟨x, hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed X).2 hfix
  exact ⟨x, by simp [hx]⟩

theorem abelian_heights_eq_lem_1586 (W : WeierstrassCurve L) (x : L) :
    twoCubic (W.baseChange (AlgebraicClosure L)) (algebraMap L _ x) =
      algebraMap L _ (twoCubic W x) := by
  simp [twoCubic, WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
    WeierstrassCurve.map_b₆, map_ofNat]

end Curves

section Cubic

variable {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}

theorem abelian_heights_eq_zero_of_val_lem_2 {p : ℕ} (hp0 : (p : L) ≠ 0) (hw : w.valuation L (6 * p : L) = 1) :
    valPrimeSpectrumDef_6 w (2 : L) = 0 ∧ valPrimeSpectrumDef_6 w (3 : L) = 0 ∧ valPrimeSpectrumDef_6 w (p : L) = 0 := by
  have h_step_hyp_16442 : valPrimeSpectrumDef_6 w (6 * p : L) = 0 := by
    unfold valPrimeSpectrumDef_6
    rw [hw]
    simp
  have polynomial_rings_not_lem_24 := abelian_heights_le_lem_142 (L := L) w 2
  have convexMeasureDef_106 := abelian_heights_le_lem_142 (L := L) w 3
  have polynomial_rings_exists_of_coeff_lem_6 := abelian_heights_le_lem_142 (L := L) w p
  simp only [Nat.cast_ofNat] at polynomial_rings_not_lem_24 convexMeasureDef_106
  rw [show (6 * p : L) = 2 * 3 * p by ring,
    abelian_heights_eq_lem_828 w (mul_ne_zero two_ne_zero three_ne_zero) hp0, abelian_heights_eq_lem_828 w two_ne_zero three_ne_zero]
    at h_step_hyp_16442
  omega

theorem abelian_heights_prop_lem_216 (h2 : valPrimeSpectrumDef_6 w (2 : L) = 0) (h3 : valPrimeSpectrumDef_6 w (3 : L) = 0) {c₄ ξ : L} {b : ℤ}
    (h4 : AbelianHeightsCubicNs w (2 * b) c₄) (hξ : AbelianHeightsCubicNs w b ξ) :
    AbelianHeightsCubicNs w (3 * b) (4 * ξ ^ 3 - c₄ / 12 * ξ) := by
  have u4 := abelian_heights_ne_zero_lem_8 h2 h3 (c := 4) 2 0 (by norm_num)
  have h_step_hyp_52986 := val_ne_zero_lem_50 (abelian_heights_ne_zero_lem_8 h2 h3 (c := 12) 2 1 (by norm_num))
  rw [show 4 * ξ ^ 3 - c₄ / 12 * ξ = 4 * (ξ * ξ * ξ) - 12⁻¹ * (c₄ * ξ) by ring]
  exact (AbelianHeightsCubicNs.schemes_curves_eq_lem_16 u4 (((hξ.mul hξ).mul hξ).mono (by omega))).core_arithmetic_prop_lem_12
    (AbelianHeightsCubicNs.schemes_curves_eq_lem_16 h_step_hyp_52986 ((h4.mul hξ).mono (by omega)))

theorem abelian_heights_ne_zero_lem_130 (h2 : valPrimeSpectrumDef_6 w (2 : L) = 0) (h3 : valPrimeSpectrumDef_6 w (3 : L) = 0) {c₄ c₆ ξ : L} {b : ℤ}
    (hb : ¬ (3 : ℤ) ∣ b) (core_arithmetic_eq_lem_23628 : c₆ ≠ 0) (h_step_hyp_34224 : valPrimeSpectrumDef_6 w c₆ = b) (h4 : AbelianHeightsCubicNs w (2 * b) c₄) :
    4 * ξ ^ 3 - c₄ / 12 * ξ - c₆ / 216 ≠ 0 ∧ valPrimeSpectrumDef_6 w (4 * ξ ^ 3 - c₄ / 12 * ξ - c₆ / 216) ≤ b ∧
      (valPrimeSpectrumDef_6 w (4 * ξ ^ 3 - c₄ / 12 * ξ - c₆ / 216) = b → AbelianHeightsCubicNs w b ξ) := by
  have h_eq_hyp_2284 := val_ne_zero_lem_50 (abelian_heights_ne_zero_lem_8 h2 h3 (c := 216) 3 3 (by norm_num))
  have hc : -216⁻¹ * c₆ ≠ 0 ∧ valPrimeSpectrumDef_6 w (-216⁻¹ * c₆) = b :=
    ⟨mul_ne_zero (neg_ne_zero.2 h_eq_hyp_2284.1) core_arithmetic_eq_lem_23628, by
      rw [abelian_heights_eq_lem_828 w (neg_ne_zero.2 h_eq_hyp_2284.1) core_arithmetic_eq_lem_23628, val_iff_lem_224, h_eq_hyp_2284.2, h_step_hyp_34224, zero_add]⟩
  by_cases hξ : AbelianHeightsCubicNs w b ξ
  · have ht := abelian_heights_prop_lem_216 h2 h3 h4 hξ
    rw [show 4 * ξ ^ 3 - c₄ / 12 * ξ - c₆ / 216 = -216⁻¹ * c₆ + (4 * ξ ^ 3 - c₄ / 12 * ξ) by ring]
    obtain ⟨coeff_ne_zero_of_val_lem, heq⟩ := abelian_heights_ne_zero_lem_104 w hc.1 (ht.imp_right fun h => by rw [hc.2]; omega)
    exact ⟨coeff_ne_zero_of_val_lem, by rw [heq, hc.2], fun _ => hξ⟩
  · have h_ne_zero_hyp_416 : ξ ≠ 0 := fun h => hξ (Or.inl h)
    have ht : ¬ b < 3 * valPrimeSpectrumDef_6 w ξ := fun h => hξ (Or.inr h)
    have ht' : 3 * valPrimeSpectrumDef_6 w ξ < b := by
      rcases lt_or_eq_of_le (not_lt.1 ht) with h | h
      · exact h
      · exact absurd ⟨valPrimeSpectrumDef_6 w ξ, h.symm⟩ hb
    have h_step_hyp_30254 : AbelianHeightsCubicNs w (3 * valPrimeSpectrumDef_6 w ξ - 1) ξ := Or.inr (by omega)
    have u4 := abelian_heights_ne_zero_lem_8 h2 h3 (c := 4) 2 0 (by norm_num)
    have h_step_hyp_52986 := val_ne_zero_lem_50 (abelian_heights_ne_zero_lem_8 h2 h3 (c := 12) 2 1 (by norm_num))
    have hx : 4 * ξ ^ 3 ≠ 0 ∧ valPrimeSpectrumDef_6 w (4 * ξ ^ 3) = 3 * valPrimeSpectrumDef_6 w ξ :=
      ⟨mul_ne_zero u4.1 (pow_ne_zero _ h_ne_zero_hyp_416), by
        rw [abelian_heights_eq_lem_828 w u4.1 (pow_ne_zero _ h_ne_zero_hyp_416), u4.2, val_iff_lem_470 w h_ne_zero_hyp_416]
        push_cast
        ring⟩
    have hc' : AbelianHeightsCubicNs w (9 * valPrimeSpectrumDef_6 w ξ) (-216⁻¹ * c₆) := Or.inr (by rw [hc.2]; omega)
    have hr : AbelianHeightsCubicNs w (9 * valPrimeSpectrumDef_6 w ξ) (12⁻¹ * -(c₄ * ξ) + -216⁻¹ * c₆) :=
      ((AbelianHeightsCubicNs.schemes_curves_eq_lem_16 h_step_hyp_52986 (h4.mul h_step_hyp_30254).mvpoly_poly_eq_lem_14).mono (by omega)).add hc'
    rw [show 4 * ξ ^ 3 - c₄ / 12 * ξ - c₆ / 216 = 4 * ξ ^ 3 + (12⁻¹ * -(c₄ * ξ) + -216⁻¹ * c₆) by
      ring]
    obtain ⟨coeff_ne_zero_of_val_lem, heq⟩ := abelian_heights_ne_zero_lem_104 w hx.1 (hr.imp_right fun h => by rw [hx.2]; omega)
    exact ⟨coeff_ne_zero_of_val_lem, by rw [heq, hx.2]; omega, fun h => by rw [heq, hx.2] at h; omega⟩

theorem abelian_heights_ne_zero_lem_276 (h2 : valPrimeSpectrumDef_6 w (2 : L) = 0) (h3 : valPrimeSpectrumDef_6 w (3 : L) = 0) {W : WeierstrassCurve L}
    (hΔ : W.Δ ≠ 0) (hj : 0 ≤ valPrimeSpectrumDef_6 w (jInv W)) (h_step_hyp_42088 : ¬ (3 : ℤ) ∣ valPrimeSpectrumDef_6 w W.Δ) :
    W.c₆ ≠ 0 ∧ valPrimeSpectrumDef_6 w W.Δ = 2 * valPrimeSpectrumDef_6 w W.c₆ ∧ AbelianHeightsCubicNs w (2 * valPrimeSpectrumDef_6 w W.c₆) W.c₄ := by
  have h_eq_hyp_1426 : W.c₄ = 0 ∨ (W.c₄ ≠ 0 ∧ valPrimeSpectrumDef_6 w W.Δ < 3 * valPrimeSpectrumDef_6 w W.c₄) := by
    by_cases h : W.c₄ = 0
    · exact Or.inl h
    right
    refine ⟨h, ?_⟩
    have hj' := hj
    unfold jInv at hj'
    rw [div_eq_mul_inv, abelian_heights_eq_lem_828 w (pow_ne_zero _ h) (inv_ne_zero hΔ), val_iff_lem_470 w h,
      val_iff_lem_382 w hΔ] at hj'
    push_cast at hj'
    rcases lt_or_eq_of_le (show valPrimeSpectrumDef_6 w W.Δ ≤ 3 * valPrimeSpectrumDef_6 w W.c₄ by omega) with h' | h'
    · exact h'
    · exact absurd ⟨_, h'⟩ h_step_hyp_42088
  have h_eq_hyp_3508 := abelian_heights_ne_zero_lem_8 h2 h3 (c := 1728) 6 3 (by norm_num)
  have hx : -1728 * W.Δ ≠ 0 ∧ valPrimeSpectrumDef_6 w (-1728 * W.Δ) = valPrimeSpectrumDef_6 w W.Δ :=
    ⟨mul_ne_zero (neg_ne_zero.2 h_eq_hyp_3508.1) hΔ, by
      rw [abelian_heights_eq_lem_828 w (neg_ne_zero.2 h_eq_hyp_3508.1) hΔ, val_iff_lem_224, h_eq_hyp_3508.2, zero_add]⟩
  have hrel : W.c₆ ^ 2 = -1728 * W.Δ + W.c₄ ^ 3 := by linear_combination W.c_relation
  have hy : W.c₄ ^ 3 = 0 ∨ valPrimeSpectrumDef_6 w (-1728 * W.Δ) < valPrimeSpectrumDef_6 w (W.c₄ ^ 3) := by
    rcases h_eq_hyp_1426 with h | ⟨h0, h⟩
    · left
      rw [h]
      ring
    · right
      rw [hx.2, val_iff_lem_470 w h0]
      push_cast
      exact h
  obtain ⟨coeff_ne_zero_of_val_lem, heq⟩ := abelian_heights_ne_zero_lem_104 w hx.1 hy
  rw [← hrel] at coeff_ne_zero_of_val_lem heq
  have core_arithmetic_eq_lem_23628 : W.c₆ ≠ 0 := fun h => coeff_ne_zero_of_val_lem (by rw [h]; ring)
  rw [val_iff_lem_470 w core_arithmetic_eq_lem_23628, hx.2] at heq
  push_cast at heq
  refine ⟨core_arithmetic_eq_lem_23628, by omega, ?_⟩
  rcases h_eq_hyp_1426 with h | ⟨_, h⟩
  · exact Or.inl h
  · exact Or.inr (by omega)

theorem card_sum_prod_ne_zero_lem {s : Finset ℕ} (f : ℕ → L) (hf : ∀ k ∈ s, f k ≠ 0) {Δ : L} (hΔ : Δ ≠ 0) {b : ℤ}
    (hd : valPrimeSpectrumDef_6 w Δ = 2 * b) :
    (∏ k ∈ s, f k) ^ 2 / Δ ^ s.card ≠ 0 ∧
      valPrimeSpectrumDef_6 w ((∏ k ∈ s, f k) ^ 2 / Δ ^ s.card) = ∑ k ∈ s, 2 * (valPrimeSpectrumDef_6 w (f k) - b) := by
  have hP : ∏ k ∈ s, f k ≠ 0 := Finset.prod_ne_zero_iff.2 hf
  refine ⟨div_ne_zero (pow_ne_zero _ hP) (pow_ne_zero _ hΔ), ?_⟩
  rw [div_eq_mul_inv, abelian_heights_eq_lem_828 w (pow_ne_zero _ hP) (inv_ne_zero (pow_ne_zero _ hΔ)),
    val_iff_lem_382 w (pow_ne_zero _ hΔ), val_iff_lem_470 w hP, val_iff_lem_470 w hΔ, sum_prod_mem_lem_44 w s f hf, hd]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  push_cast
  ring

end Cubic

end AbelianHeightsCubicNs2

open AbelianHeightsCubicNs2 in
theorem prime_eq_lem_244 : AbelianHeightsCubicNs2 := by
  intro hT _ L _ _ W p hΔ hp prop_fld_1748 hfix w hw hj
  by_contra h_step_hyp_42088
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : L) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  obtain ⟨h2, h3, h_eq_hyp_6708⟩ := abelian_heights_eq_zero_of_val_lem_2 hp0 hw
  obtain ⟨core_arithmetic_eq_lem_23628, hd, h4⟩ := abelian_heights_ne_zero_lem_276 h2 h3 hΔ hj h_step_hyp_42088
  set b := valPrimeSpectrumDef_6 w W.c₆ with h_step_hyp_34224
  have hb : ¬ (3 : ℤ) ∣ b := by omega
  have h_step_hyp_7434 : ∀ x : L, twoCubic W x ≠ 0 ∧ valPrimeSpectrumDef_6 w (twoCubic W x) ≤ b ∧
      (valPrimeSpectrumDef_6 w (twoCubic W x) = b → AbelianHeightsCubicNs w b (x + W.b₂ / 12)) := fun x => by
    rw [abelian_heights_eq_lem_904]
    exact abelian_heights_ne_zero_lem_130 h2 h3 hb core_arithmetic_eq_lem_23628 h_step_hyp_34224.symm h4
  obtain ⟨e, he, mvpoly_poly_tot_deg_le_lem_206⟩ := hT L W p hΔ (by omega)
  have hte : ∀ v, p • e v = 0 := fun v => by
    rw [← map_nsmul]
    convert e.map_zero
    ext i
    simp
  have h_step_hyp_50694 : ∀ {T : SchemesCurvesStruct92 W}, p • T = 0 → ∀ k : ℕ, p • (k • T) = 0 := fun hT k => by
    rw [smul_comm, hT, smul_zero]
  have hdesc : ∀ T : SchemesCurvesStruct92 W, p • T = 0 →
      ∃ x : L, T.xRep 0 = algebraMap L (AlgebraicClosure L) x :=
    fun T hT => abelian_heights_eq_lem_1690 fun σ => hfix T σ hT
  choose! abelianHeightsDef_238 hxL using hdesc
  obtain ⟨r, hr⟩ : ∃ r : SchemesCurvesStruct92 W → L, ∀ T, r T =
      (∏ k ∈ Finset.Ico 1 p, twoCubic W (abelianHeightsDef_238 (k • T))) ^ 2 / W.Δ ^ (Finset.Ico 1 p).card :=
    ⟨_, fun _ => rfl⟩
  have h_eq_hyp_4880 : ∀ T : SchemesCurvesStruct92 W, p • T = 0 →
      abelianHeightsDef_502 (W.baseChange (AlgebraicClosure L)) p T = algebraMap L _ (r T) := by
    intro T hT
    have h_step_hyp_55418 : (W.baseChange (AlgebraicClosure L)).Δ = algebraMap L _ W.Δ := by
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    have h_prod_mem_hyp_36 :
        ∏ k ∈ Finset.Ico 1 p, twoCubic (W.baseChange (AlgebraicClosure L)) ((k • T).xRep 0) =
        algebraMap L _ (∏ k ∈ Finset.Ico 1 p, twoCubic W (abelianHeightsDef_238 (k • T))) := by
      rw [map_prod]
      exact Finset.prod_congr rfl fun k _ => by rw [hxL _ (h_step_hyp_50694 hT k), abelian_heights_eq_lem_1586]
    rw [abelianHeightsDef_502, h_prod_mem_hyp_36, h_step_hyp_55418, hr, Nat.card_Ico, map_div₀, map_pow, map_pow]
  have log_height_finrank_le_lem_62 : ∀ T : SchemesCurvesStruct92 W, r T ≠ 0 ∧
      valPrimeSpectrumDef_6 w (r T) = ∑ k ∈ Finset.Ico 1 p, 2 * (valPrimeSpectrumDef_6 w (twoCubic W (abelianHeightsDef_238 (k • T))) - b) := by
    intro T
    rw [hr]
    exact card_sum_prod_ne_zero_lem (fun k => twoCubic W (abelianHeightsDef_238 (k • T))) (fun k _ => (h_step_hyp_7434 _).1) hΔ hd
  have hL :
      (p : L) ^ (12 * (p - 1)) * ∏ v ∈ Finset.univ.erase (0 : Fin 2 → ZMod p), r (e v) = 1 := by
    apply (algebraMap L (AlgebraicClosure L)).injective
    rw [map_one, ← mvpoly_poly_tot_deg_le_lem_206, map_mul, map_pow, map_natCast, map_prod]
    congr 1
    exact Finset.prod_congr rfl fun v _ => (h_eq_hyp_4880 _ (hte v)).symm
  have hsum := congrArg (valPrimeSpectrumDef_6 w) hL
  rw [abelian_heights_eq_lem_828 w (pow_ne_zero _ hp0) (Finset.prod_ne_zero_iff.2 fun v _ => (log_height_finrank_le_lem_62 _).1),
    val_iff_lem_470 w hp0, h_eq_hyp_6708, sum_prod_mem_lem_44 w _ _ (fun v _ => (log_height_finrank_le_lem_62 _).1), combinatorics_graph_eq_zero_of_prime_spectrum_lem,
    Finset.sum_congr rfl fun v _ => (log_height_finrank_le_lem_62 (e v)).2] at hsum
  simp only [mul_zero, zero_add] at hsum
  have hnp : ∀ T : SchemesCurvesStruct92 W, ∀ k ∈ Finset.Ico 1 p,
      2 * (valPrimeSpectrumDef_6 w (twoCubic W (abelianHeightsDef_238 (k • T))) - b) ≤ 0 := fun T k _ => by
    have := (h_step_hyp_7434 (abelianHeightsDef_238 (k • T))).2.1
    omega
  have witt_subspace_eq_zero_lem_174 := (Finset.sum_eq_zero_iff_of_nonpos fun v _ => Finset.sum_nonpos (hnp (e v))).1 hsum
  have h_eq_hyp_6070 : ∀ T : SchemesCurvesStruct92 W, p • T = 0 → T ≠ 0 → AbelianHeightsCubicNs w b (abelianHeightsDef_238 T + W.b₂ / 12) := by
    intro T hT val_fld_2864
    obtain ⟨v, rfl⟩ := he.2 T hT
    have core_arithmetic_eq_lem_15176 : v ∈ Finset.univ.erase 0 :=
      Finset.mem_erase.2 ⟨fun h => val_fld_2864 (by rw [h, map_zero]), Finset.mem_univ _⟩
    have h1 := (Finset.sum_eq_zero_iff_of_nonpos (hnp (e v))).1 (witt_subspace_eq_zero_lem_174 v core_arithmetic_eq_lem_15176) 1
      (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
    rw [one_smul] at h1
    exact (h_step_hyp_7434 _).2.2 (by omega)
  have hv₀ : (fun _ => 1 : Fin 2 → ZMod p) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  obtain ⟨P, hPe⟩ : ∃ P, P = e (fun _ => 1) := ⟨_, rfl⟩
  have hP0 : P ≠ 0 := fun h => hv₀ (he.1 (hPe ▸ h.trans e.map_zero.symm))
  have h_step_hyp_29500 : p • P = 0 := hPe ▸ hte _
  have h_step_hyp_30152 : addOrderOf P = p := addOrderOf_eq_prime h_step_hyp_29500 hP0
  have hk : ∀ k : ℕ, k • P = 0 → p ∣ k := fun k hk => h_step_hyp_30152 ▸ addOrderOf_dvd_of_nsmul_eq_zero hk
  have h_ne_zero_hyp_630 : 2 • P ≠ 0 := fun h => by
    have := Nat.le_of_dvd (by norm_num) (hk 2 h)
    omega
  have h_eq_hyp_4476 : 3 • P ≠ 0 := fun h => by
    have := Nat.le_of_dvd (by norm_num) (hk 3 h)
    omega
  have hX : P.xRep 0 ≠ (2 • P).xRep 0 := by
    intro h
    rcases abelian_heights_eq_lem_1384 hP0 h_ne_zero_hyp_630 h with h' | h'
    · exact hP0 (left_eq_add.1 (h'.trans (two_nsmul P)))
    · apply h_eq_hyp_4476
      rw [show 3 • P = P + 2 • P by abel]
      nth_rewrite 1 [h']
      exact neg_add_cancel _
  have coreArithmeticDef_2274 := abelian_heights_eq_lem_374 (W.baseChange (AlgebraicClosure L)) hP0 h_ne_zero_hyp_630 hX
  have hb₂ : (W.baseChange (AlgebraicClosure L)).b₂ = algebraMap L _ W.b₂ := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂]
  rw [show P + 2 • P = 3 • P by abel, show P - 2 • P = -P by abel, Affine.Point.xRep_neg,
    hxL P h_step_hyp_29500, hxL _ (h_step_hyp_50694 h_step_hyp_29500 2), hxL _ (h_step_hyp_50694 h_step_hyp_29500 3), abelian_heights_eq_lem_1586, abelian_heights_eq_lem_1586,
    hb₂] at coreArithmeticDef_2274
  have h_eq_hyp_9036 : 2 * (abelianHeightsDef_238 P - abelianHeightsDef_238 (2 • P)) ^ 2 *
      (abelianHeightsDef_238 (3 • P) + abelianHeightsDef_238 P + 2 * abelianHeightsDef_238 P + 2 * abelianHeightsDef_238 (2 • P) + W.b₂ / 2) =
        twoCubic W (abelianHeightsDef_238 P) + twoCubic W (abelianHeightsDef_238 (2 • P)) := by
    apply (algebraMap L (AlgebraicClosure L)).injective
    simpa [map_ofNat] using coreArithmeticDef_2274
  have mvpoly_poly_eq_lem_1986 := h_eq_hyp_6070 P h_step_hyp_29500 hP0
  have polynomial_rings_eq_lem_4406 := h_eq_hyp_6070 _ (h_step_hyp_50694 h_step_hyp_29500 2) h_ne_zero_hyp_630
  have polynomial_rings_eq_lem_3516 := h_eq_hyp_6070 _ (h_step_hyp_50694 h_step_hyp_29500 3) h_eq_hyp_4476
  have core_arithmetic_eq_lem_20322 := abelian_heights_ne_zero_lem_8 h2 h3 (c := 2) 1 0 (by norm_num)
  have wittMvpolyPolyDef_84 := abelian_heights_ne_zero_lem_8 h2 h3 (c := 3) 0 1 (by norm_num)
  have h_eq_hyp_6074 := val_ne_zero_lem_50 (abelian_heights_ne_zero_lem_8 h2 h3 (c := 108) 2 3 (by norm_num))
  have hleft := AbelianHeightsCubicNs.schemes_curves_eq_lem_16 core_arithmetic_eq_lem_20322 ((((mvpoly_poly_eq_lem_1986.core_arithmetic_prop_lem_12 polynomial_rings_eq_lem_4406).mul (mvpoly_poly_eq_lem_1986.core_arithmetic_prop_lem_12 polynomial_rings_eq_lem_4406)).mul
    ((polynomial_rings_eq_lem_3516.add (AbelianHeightsCubicNs.schemes_curves_eq_lem_16 wittMvpolyPolyDef_84 mvpoly_poly_eq_lem_1986)).add (AbelianHeightsCubicNs.schemes_curves_eq_lem_16 core_arithmetic_eq_lem_20322 polynomial_rings_eq_lem_4406))).mono
      (show 3 * b ≤ b + b + b by omega))
  have hc : -108⁻¹ * W.c₆ ≠ 0 ∧ valPrimeSpectrumDef_6 w (-108⁻¹ * W.c₆) = b :=
    ⟨mul_ne_zero (neg_ne_zero.2 h_eq_hyp_6074.1) core_arithmetic_eq_lem_23628, by
      rw [abelian_heights_eq_lem_828 w (neg_ne_zero.2 h_eq_hyp_6074.1) core_arithmetic_eq_lem_23628, val_iff_lem_224, h_eq_hyp_6074.2, zero_add]⟩
  have h_eq_hyp_2312 := (abelian_heights_prop_lem_216 h2 h3 h4 mvpoly_poly_eq_lem_1986).add (abelian_heights_prop_lem_216 h2 h3 h4 polynomial_rings_eq_lem_4406)
  obtain ⟨coeff_ne_zero_of_val_lem, heq⟩ := abelian_heights_ne_zero_lem_104 w hc.1 (h_eq_hyp_2312.imp_right fun h => by rw [hc.2]; omega)
  rw [show 2 * ((abelianHeightsDef_238 P + W.b₂ / 12 - (abelianHeightsDef_238 (2 • P) + W.b₂ / 12)) *
      (abelianHeightsDef_238 P + W.b₂ / 12 - (abelianHeightsDef_238 (2 • P) + W.b₂ / 12)) *
      (abelianHeightsDef_238 (3 • P) + W.b₂ / 12 + 3 * (abelianHeightsDef_238 P + W.b₂ / 12) + 2 * (abelianHeightsDef_238 (2 • P) + W.b₂ / 12))) =
      -108⁻¹ * W.c₆ + ((4 * (abelianHeightsDef_238 P + W.b₂ / 12) ^ 3 - W.c₄ / 12 * (abelianHeightsDef_238 P + W.b₂ / 12)) +
        (4 * (abelianHeightsDef_238 (2 • P) + W.b₂ / 12) ^ 3 - W.c₄ / 12 * (abelianHeightsDef_238 (2 • P) + W.b₂ / 12))) by
    rw [abelian_heights_eq_lem_904, abelian_heights_eq_lem_904] at h_eq_hyp_9036
    linear_combination h_eq_hyp_9036] at hleft
  rcases hleft with h | h
  · exact coeff_ne_zero_of_val_lem h
  · rw [heq, hc.2] at h
    omega

end Arithmetic2.Variants.MatrixLinearNs12
