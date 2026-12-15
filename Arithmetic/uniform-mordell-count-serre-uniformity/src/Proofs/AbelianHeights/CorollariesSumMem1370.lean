module
public import Proofs.CoreArithmetic.CorollariesPolyEq336

@[expose] public section

namespace Corollaries

open WeierstrassCurve
open scoped Classical PowerSeries Polynomial

private lemma sum_mem_lem_1370 {L : Type} [Field L] [CharZero L] (h_step_hyp_17436 : AbelianHeightsStruct218)
    (A B : L) (p : ℕ) (hp : 1 ≤ p) (xs : ℕ → L) :
    sumDef_472 A B p xs = RatFunc.C (p : L) * RatFunc.X -
        RatFunc.C (∑ k ∈ Finset.Ico 1 p, xs k) +
      abelianHeightsDef_136 A B (∑ k ∈ Finset.Ico 1 p, (-2 / (RatFunc.X - RatFunc.C (xs k)))) := by
  unfold sumDef_472
  rw [Finset.sum_congr rfl (fun k _ => h_step_hyp_17436 L A B (xs k)), Finset.sum_add_distrib,
    Finset.sum_sub_distrib, sum_mem_lem_144, map_sum, map_natCast]
  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [Nat.cast_sub hp]
  push_cast
  ring

private lemma abelian_heights_prop_lem_680 {L : Type} [Field L] [CharZero L]
    (h_step_hyp_43880 : AbelianHeightsStruct116) (h_step_hyp_18490 : PolyDerivStruct6) (h_step_hyp_17436 : AbelianHeightsStruct218)
    (h_step_hyp_58730 : PolyDerivStruct4) (A B α β α' β' : L) (p : ℕ) (hp : 1 ≤ p) (xs : ℕ → L)
    (h_deriv_hyp_18 : IsAbelianHeightsEqPred914 A B p xs)
    (h_exists_hyp_392 : ∃ h : RatFunc L, (RatFunc.C α' * sumDef_472 A B p xs + RatFunc.C β') /
        (2 * (sumDef_472 A B p xs ^ 3 + RatFunc.C (sumDef_382 A p xs) * sumDef_472 A B p xs +
          RatFunc.C (sumDef_136 A B p xs))) =
      (RatFunc.C α * RatFunc.X + RatFunc.C β) / (2 * abelianHeightsDef_666 A B) + abelianHeightsDef_136 A B h)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (h_step_hyp_55418 : 4 * sumDef_382 A p xs ^ 3 + 27 * sumDef_136 A B p xs ^ 2 ≠ 0)
    (coeff_ne_zero_of_val_lem : 2 * A * β - 3 * B * α ≠ 0) :
    (p : L) * (2 * sumDef_382 A p xs * β' - 3 * sumDef_136 A B p xs * α') * (4 * A ^ 3 + 27 * B ^ 2) =
      (2 * A * β - 3 * B * α) * (4 * sumDef_382 A p xs ^ 3 + 27 * sumDef_136 A B p xs ^ 2) := by
  obtain ⟨h, hh⟩ := h_exists_hyp_392
  have h_eq_hyp_5598 := h_deriv_hyp_18
  unfold IsAbelianHeightsEqPred914 at h_eq_hyp_5598
  set I := sumDef_472 A B p xs with h_step_hyp_26416
  set A' := sumDef_382 A p xs with hA'
  set B' := sumDef_136 A B p xs with hB'
  set G := I ^ 3 + RatFunc.C A' * I + RatFunc.C B' with h_step_hyp_17858
  have core_arithmetic_eq_zero_lem_46 := poly_ne_zero_lem_44 A B
  obtain ⟨a, b, U, hU, hb⟩ := h_step_hyp_18490 L A B α β hΔ
  obtain ⟨a', b', U', hU', hb'⟩ := h_step_hyp_18490 L A' B' α' β' h_step_hyp_55418
  have hf : (RatFunc.C α * RatFunc.X + RatFunc.C β) / (2 * abelianHeightsDef_666 A B) =
      RatFunc.C a + RatFunc.C b * RatFunc.X +
        abelianHeightsDef_136 A B (Polynomial.aeval RatFunc.X U /
          (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B) * polyDerivDef_4 RatFunc.X) := by
    have hI := h_step_hyp_58730 L A B A B RatFunc.X U (by rw [core_arithmetic_eq_zero_lem_864]; simp [abelianHeightsDef_666])
      (by rw [core_arithmetic_eq_zero_lem_864]; exact one_ne_zero)
    rw [hI]
    have e := congrArg (Polynomial.aeval (RatFunc.X : RatFunc L)) hU
    simp only [map_add, map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X, map_pow,
      map_ofNat, RatFunc.algebraMap_eq_C] at e
    have hf1 : RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B ≠ (0 : RatFunc L) := core_arithmetic_eq_zero_lem_46
    have hc : Polynomial.aeval RatFunc.X U * (3 * RatFunc.X ^ 2 + RatFunc.C A) /
        (2 * (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B)) *
        (2 * (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B)) =
        Polynomial.aeval RatFunc.X U * (3 * RatFunc.X ^ 2 + RatFunc.C A) :=
      div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hf1)
    unfold abelianHeightsDef_666
    rw [div_eq_iff (mul_ne_zero two_ne_zero hf1)]
    linear_combination e + hc
  rcases eq_or_ne G 0 with hG | hG
  ·
    exfalso
    rw [hG, mul_zero, div_zero, hf] at hh
    have key : RatFunc.C a + RatFunc.C b * RatFunc.X = abelianHeightsDef_136 A B
        (-(Polynomial.aeval RatFunc.X U /
          (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B) * polyDerivDef_4 RatFunc.X) -
          h) := by
      rw [core_arithmetic_eq_lem_10552, show -(Polynomial.aeval RatFunc.X U /
          (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B) * polyDerivDef_4 RatFunc.X) =
          RatFunc.C (-1) * (Polynomial.aeval RatFunc.X U /
          (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B) * polyDerivDef_4 RatFunc.X) by
            simp, core_arithmetic_eq_lem_18246]
      simp only [map_neg, map_one]
      linear_combination -hh
    obtain ⟨_, polynomial_rings_eq_lem_496⟩ := h_step_hyp_43880 L A B a b _ hΔ key
    apply coeff_ne_zero_of_val_lem
    rw [polynomial_rings_eq_lem_496] at hb
    linear_combination -hb / 3
  · have matrix_eq_zero_lem_168 : polyDerivDef_4 I ≠ 0 := by
      intro h0
      apply hG
      rw [← h_eq_hyp_5598, h0]
      ring
    have hg : (RatFunc.C α' * I + RatFunc.C β') / (2 * G) = RatFunc.C a' + RatFunc.C b' * I +
        abelianHeightsDef_136 A B (Polynomial.aeval I U' / G * polyDerivDef_4 I) := by
      rw [h_step_hyp_58730 L A B A' B' I U' h_eq_hyp_5598 matrix_eq_zero_lem_168]
      have e := congrArg (Polynomial.aeval I) hU'
      simp only [map_add, map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X, map_pow,
        map_ofNat, RatFunc.algebraMap_eq_C] at e
      rw [← h_step_hyp_17858] at e
      have hc : Polynomial.aeval I U' * (3 * I ^ 2 + RatFunc.C A') / (2 * G) * (2 * G) =
          Polynomial.aeval I U' * (3 * I ^ 2 + RatFunc.C A') :=
        div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hG)
      rw [div_eq_iff (mul_ne_zero two_ne_zero hG)]
      linear_combination e + hc
    rw [hg, hf] at hh
    have hI := sum_mem_lem_1370 h_step_hyp_17436 A B p hp xs
    rw [← h_step_hyp_26416] at hI
    set S := ∑ k ∈ Finset.Ico 1 p, xs k
    set H := ∑ k ∈ Finset.Ico 1 p, (-2 / (RatFunc.X - RatFunc.C (xs k)))
    set CoreArithmeticNs1616 := Polynomial.aeval RatFunc.X U /
      (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B) * polyDerivDef_4 RatFunc.X
    set CoreArithmeticNs3740 := Polynomial.aeval I U' / G * polyDerivDef_4 I
    have key : RatFunc.C (a' - b' * S - a) + RatFunc.C (b' * p - b) * RatFunc.X =
        abelianHeightsDef_136 A B (CoreArithmeticNs1616 + h - RatFunc.C b' * H - CoreArithmeticNs3740) := by
      rw [core_arithmetic_eq_lem_10552, core_arithmetic_eq_lem_10552, core_arithmetic_eq_lem_2260, core_arithmetic_eq_lem_18246]
      simp only [map_sub, map_mul]
      linear_combination hh - RatFunc.C b' * hI
    obtain ⟨_, h_ne_zero_hyp_1932⟩ := h_step_hyp_43880 L A B _ _ _ hΔ key
    linear_combination (-((p : L) * (4 * A ^ 3 + 27 * B ^ 2)) / 3) * hb' +
      ((4 * A' ^ 3 + 27 * B' ^ 2) / 3) * hb +
      (2 * (4 * A ^ 3 + 27 * B ^ 2) * (4 * A' ^ 3 + 27 * B' ^ 2) / 3) * h_ne_zero_hyp_1932

private lemma abelian_heights_eq_lem_3208 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (A : R) (p : ℕ)
    (x : ℕ → R) : φ (sumDef_382 A p x) = sumDef_382 (φ A) p (fun k => φ (x k)) := by
  simp [sumDef_382, map_sub, map_sum, map_add, map_mul, map_pow, map_ofNat]

private lemma abelian_heights_eq_lem_706 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (A B : R) (p : ℕ)
    (x : ℕ → R) : φ (sumDef_136 A B p x) = sumDef_136 (φ A) (φ B) p (fun k => φ (x k)) := by
  simp [sumDef_136, map_sub, map_sum, map_add, map_mul, map_pow, map_ofNat]

private lemma abelian_heights_eq_lem_1256 {R : Type} [CommRing R] (A : R) (p : ℕ) {x y : ℕ → R}
    (h : ∀ k ∈ Finset.Ico 1 p, x k = y k) : sumDef_382 A p x = sumDef_382 A p y := by
  unfold sumDef_382
  rw [Finset.sum_congr rfl (fun k hk => by rw [h k hk])]

private lemma abelian_heights_eq_lem_2734 {R : Type} [CommRing R] (A B : R) (p : ℕ) {x y : ℕ → R}
    (h : ∀ k ∈ Finset.Ico 1 p, x k = y k) : sumDef_136 A B p x = sumDef_136 A B p y := by
  unfold sumDef_136
  rw [Finset.sum_congr rfl (fun k hk => by rw [h k hk])]

private lemma abelian_heights_eq_lem_3036 {L : Type} [Field L] (A B : L) (p : ℕ) {x y : ℕ → L}
    (h : ∀ k ∈ Finset.Ico 1 p, x k = y k) : sumDef_472 A B p x = sumDef_472 A B p y := by
  unfold sumDef_472
  rw [Finset.sum_congr rfl (fun k hk => by rw [h k hk])]

private lemma abelian_heights_iff_lem_118 {L : Type} [Field L] (A B : L) (p : ℕ) {x y : ℕ → L}
    (h : ∀ k ∈ Finset.Ico 1 p, x k = y k) :
    IsAbelianHeightsEqPred914 A B p x ↔ IsAbelianHeightsEqPred914 A B p y := by
  unfold IsAbelianHeightsEqPred914
  rw [abelian_heights_eq_lem_3036 A B p h, abelian_heights_eq_lem_1256 A p h, abelian_heights_eq_lem_2734 A B p h]

private lemma abelian_heights_eq_lem_1048 {F : Type} [CommRing F] (W : WeierstrassCurve F) (h1 : W.a₁ = 0)
    (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) : W.c₄ = -48 * W.a₄ := by
  simp only [c₄, b₂, b₄, h1, h2, h3]
  ring

private lemma abelian_heights_eq_lem_1286 {F : Type} [CommRing F] (W : WeierstrassCurve F) (h1 : W.a₁ = 0)
    (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) : W.c₆ = -864 * W.a₆ := by
  simp only [c₆, b₂, b₄, b₆, h1, h2, h3]
  ring

private lemma abelian_heights_eq_lem_1460 {F : Type} [CommRing F] (W : WeierstrassCurve F) (h1 : W.a₁ = 0)
    (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) : W.Δ = -16 * (4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2) := by
  simp only [Δ, b₂, b₄, b₆, b₈, h1, h2, h3]
  ring

private lemma abelian_heights_eq_lem_3228 {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F)
    (p : ℕ) (T : W.toAffine.Point) (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) :
    (wittSubspaceDef_1010 W p T).a₄ = sumDef_382 W.a₄ p (fun k => (k • T).xRep 0) := by
  have e : ∀ k : ℕ, 6 * (k • T).xRep 0 ^ 2 + W.b₂ * (k • T).xRep 0 + W.b₄ =
      2 * (3 * (k • T).xRep 0 ^ 2 + W.a₄) := fun k => by
    simp only [b₂, b₄, h1, h2, h3]
    ring
  simp only [wittSubspaceDef_1010, wittSubspaceDef_686, sumDef_382, e, ← Finset.mul_sum]
  ring

private lemma abelian_heights_eq_lem_1928 {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F)
    (p : ℕ) (T : W.toAffine.Point) (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) :
    (wittSubspaceDef_1010 W p T).a₆ = sumDef_136 W.a₄ W.a₆ p (fun k => (k • T).xRep 0) := by
  have e : ∀ k : ℕ, 10 * (k • T).xRep 0 ^ 3 + 2 * W.b₂ * (k • T).xRep 0 ^ 2 +
      3 * W.b₄ * (k • T).xRep 0 + W.b₆ =
      2 * (5 * (k • T).xRep 0 ^ 3 + 3 * W.a₄ * (k • T).xRep 0 + 2 * W.a₆) := fun k => by
    simp only [b₂, b₄, b₆, h1, h2, h3]
    ring
  have hb : W.b₂ = 0 := by simp only [b₂, h1, h2]; ring
  have hs : ∑ k ∈ Finset.Ico 1 p, (10 * (k • T).xRep 0 ^ 3 + 2 * W.b₂ * (k • T).xRep 0 ^ 2 +
      3 * W.b₄ * (k • T).xRep 0 + W.b₆) =
      2 * ∑ k ∈ Finset.Ico 1 p,
        (5 * (k • T).xRep 0 ^ 3 + 3 * W.a₄ * (k • T).xRep 0 + 2 * W.a₆) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => e k)
  simp only [wittSubspaceDef_1010, wittSubspaceDef_488, sumDef_136]
  rw [hs, hb]
  ring

private lemma deriv_prop_lem_24 {K : Type} [CommRing K] (f : K⟦X⟧) :
    PowerSeries.constantCoeff (PowerSeries.derivative (R := K) f) = PowerSeries.coeff 1 f := by
  have h := PowerSeries.coeff_derivative f 0
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  rw [h]
  simp

private lemma abelian_heights_prop_of_prime_lem_30 {K : Type} [Field K] [CharZero K]
    (h_step_hyp_42186 : PrimeProdStruct6) (h_finrank_le_hyp_134 : PrimeStruct34) (h_step_hyp_62236 : DerivStruct4)
    (h_step_hyp_43880 : AbelianHeightsStruct116) (h_step_hyp_18490 : PolyDerivStruct6) (h_step_hyp_17436 : AbelianHeightsStruct218)
    (h_step_hyp_58730 : PolyDerivStruct4) (W : WeierstrassCurve (LaurentSeries K)) (A B : K⟦X⟧) (p : ℕ)
    (T : W.toAffine.Point) (x : ℕ → K⟦X⟧) (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0)
    (hA : W.a₄ = HahnSeries.ofPowerSeries ℤ K A) (hB : W.a₆ = HahnSeries.ofPowerSeries ℤ K B)
    (hp : p.Prime) (prop_fld_1748 : 5 ≤ p) (hT : addOrderOf T = p)
    (hx : ∀ k ∈ Finset.Ico 1 p, (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K (x k))
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (coeff_ne_zero_of_val_lem : 2 * A * PowerSeries.derivative (R := K) B -
      3 * B * PowerSeries.derivative (R := K) A ≠ 0) :
    (p : K⟦X⟧) * (2 * sumDef_382 A p x * PowerSeries.derivative (R := K) (sumDef_136 A B p x) -
        3 * sumDef_136 A B p x * PowerSeries.derivative (R := K) (sumDef_382 A p x)) *
        (4 * A ^ 3 + 27 * B ^ 2) =
      (2 * A * PowerSeries.derivative (R := K) B - 3 * B * PowerSeries.derivative (R := K) A) *
        (4 * sumDef_382 A p x ^ 3 + 27 * sumDef_136 A B p x ^ 2) := by
  have : CharZero (LaurentSeries K) :=
    charZero_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective
  have hinj : Function.Injective (HahnSeries.ofPowerSeries ℤ K) :=
    HahnSeries.ofPowerSeries_injective
  have h_norm_lt_hyp_22 : (-16 : K⟦X⟧) ≠ 0 := by
    intro h
    have h' := congrArg (PowerSeries.constantCoeff (R := K)) h
    rw [map_neg, map_ofNat, map_zero] at h'
    norm_num at h'
  have h_step_hyp_11710 : ∀ f : K⟦X⟧, f ≠ 0 → HahnSeries.ofPowerSeries ℤ K f ≠ 0 := fun f hf h0 =>
    hf (hinj (by rw [h0, map_zero]))
  have h_step_hyp_37200 : W.Δ ≠ 0 := by
    rw [abelian_heights_eq_lem_1460 W h1 h2 h3, hA, hB]
    have := h_step_hyp_11710 _ (mul_ne_zero h_norm_lt_hyp_22 hΔ)
    simpa [map_mul, map_add, map_pow, map_neg, map_ofNat] using this
  have hN := h_finrank_le_hyp_134 _ W p T h1 h2 h3 h_step_hyp_37200 hp prop_fld_1748 hT
  rw [hA, hB, abelian_heights_iff_lem_118 _ _ p hx] at hN
  have h_exists_hyp_392 := h_step_hyp_62236 K A B p x hN
  rw [abelian_heights_eq_lem_3208, abelian_heights_eq_lem_706] at h_exists_hyp_392
  have h_witt_ne_zero_hyp : 4 * HahnSeries.ofPowerSeries ℤ K A ^ 3 +
      27 * HahnSeries.ofPowerSeries ℤ K B ^ 2 ≠ 0 := by
    have := h_step_hyp_11710 _ hΔ
    simpa [map_mul, map_add, map_pow, map_ofNat] using this
  have h_step_hyp_55418 : 4 * sumDef_382 (HahnSeries.ofPowerSeries ℤ K A) p
        (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) ^ 3 +
      27 * sumDef_136 (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) p
        (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) ^ 2 ≠ 0 := by
    have hq := h_step_hyp_42186 _ W p T h_step_hyp_37200 hp prop_fld_1748 hT
    have h_ne_zero_hyp_1828 : (wittSubspaceDef_1010 W p T).Δ ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hq
      exact pow_ne_zero p h_step_hyp_37200 hq.symm
    have polynomial_rings_eq_lem_774 : (wittSubspaceDef_1010 W p T).a₁ = 0 := h1
    have norm_le_lem_540 : (wittSubspaceDef_1010 W p T).a₂ = 0 := h2
    have hq3 : (wittSubspaceDef_1010 W p T).a₃ = 0 := h3
    rw [abelian_heights_eq_lem_1460 _ polynomial_rings_eq_lem_774 norm_le_lem_540 hq3, abelian_heights_eq_lem_3228 W p T h1 h2 h3,
      abelian_heights_eq_lem_1928 W p T h1 h2 h3, hA, hB, abelian_heights_eq_lem_1256 _ p hx,
      abelian_heights_eq_lem_2734 _ _ p hx] at h_ne_zero_hyp_1828
    intro h0
    apply h_ne_zero_hyp_1828
    rw [h0, mul_zero]
  have h_step_hyp_28196 : 2 * HahnSeries.ofPowerSeries ℤ K A *
      HahnSeries.ofPowerSeries ℤ K (PowerSeries.derivative (R := K) B) -
      3 * HahnSeries.ofPowerSeries ℤ K B *
        HahnSeries.ofPowerSeries ℤ K (PowerSeries.derivative (R := K) A) ≠ 0 := by
    have := h_step_hyp_11710 _ coeff_ne_zero_of_val_lem
    simpa [map_mul, map_sub, map_ofNat] using this
  have key := abelian_heights_prop_lem_680 h_step_hyp_43880 h_step_hyp_18490 h_step_hyp_17436 h_step_hyp_58730 (HahnSeries.ofPowerSeries ℤ K A)
    (HahnSeries.ofPowerSeries ℤ K B) _ _ _ _ p (by omega)
    (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) hN h_exists_hyp_392 h_witt_ne_zero_hyp h_step_hyp_55418 h_step_hyp_28196
  rw [← abelian_heights_eq_lem_3208, ← abelian_heights_eq_lem_706] at key
  apply hinj
  simp only [map_mul, map_sub, map_add, map_pow, map_natCast, map_ofNat]
  linear_combination key

theorem abelian_heights_eq_lem_1012 : IsAbelianHeightsEqPred938 := by
  intro h_step_hyp_46768 h_step_hyp_31236 h_step_hyp_42186 h_finrank_le_hyp_134 h_step_hyp_62236 h_step_hyp_43880 h_step_hyp_18490 h_step_hyp_17436 h_step_hyp_58730 K _ _ p j₀ a b l θ T x₁ h_step_hyp_49506 hp prop_fld_1748 h_step_hyp_44144 hT hx₁ h_step_hyp_15924
    h_step_hyp_53306 core_arithmetic_eq_lem_7230
  have : CharZero (LaurentSeries K) :=
    charZero_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective
  have hinj : Function.Injective (HahnSeries.ofPowerSeries ℤ K) :=
    HahnSeries.ofPowerSeries_injective
  choose! x hx using core_arithmetic_eq_lem_7230
  have hx' : ∀ k ∈ Finset.Ico 1 p, (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K (x k) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    exact hx k (by omega) hk.2
  obtain ⟨T₀, hT₀, h_step_hyp_26672⟩ := h_step_hyp_46768 K j₀ p T x₁ hp prop_fld_1748 hT hx₁
  have hc : ∀ k ∈ Finset.Ico 1 p, PowerSeries.constantCoeff (x k) = (k • T₀).xRep 0 := by
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    obtain ⟨y, hy, hy0⟩ := h_step_hyp_26672 k (by omega) hk'.2
    rw [hinj ((hx' k hk).symm.trans hy), hy0]
  have hp1 : 1 < p := hp.one_lt
  have h_lt_hyp_274 : 0 < l % p := by
    rcases Nat.eq_zero_or_pos (l % p) with h0 | h0
    · exfalso
      have hdl : (p : ℤ) ∣ (l : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero h0)
      have h1 : (p : ℤ) ∣ 1 := by
        rcases h_step_hyp_44144.1 with ⟨_, _, _, hd⟩ | ⟨_, _, _, hd⟩
        · exact (Int.dvd_add_right (dvd_pow hdl two_ne_zero)).mp hd
        · exact (Int.dvd_add_right (dvd_add (dvd_pow hdl two_ne_zero) hdl)).mp hd
      have := Int.eq_one_of_dvd_one (by positivity) h1
      omega
    · exact h0
  have hlt : l % p < p := Nat.mod_lt l hp.pos
  have hxl : h_step_hyp_49506 = x (l % p) := by
    apply hinj
    rw [← h_step_hyp_15924, ← hx' (l % p) (Finset.mem_Ico.mpr ⟨h_lt_hyp_274, hlt⟩)]
    rw [← hT, mod_addOrderOf_nsmul]
  have hx1 : x₁ = x 1 := by
    apply hinj
    rw [← hx₁, ← hx' 1 (Finset.mem_Ico.mpr ⟨le_rfl, hp1⟩), one_nsmul]
  have hl : (l • T₀).xRep 0 = abelianHeightsDef_506 j₀ θ (T₀.xRep 0) := by
    have e1 := hc (l % p) (Finset.mem_Ico.mpr ⟨h_lt_hyp_274, hlt⟩)
    have e2 := hc 1 (Finset.mem_Ico.mpr ⟨le_rfl, hp1⟩)
    rw [← hxl] at e1
    rw [← hx1, one_nsmul] at e2
    rw [← hT₀, mod_addOrderOf_nsmul] at e1
    rw [← e1, ← e2]
    exact h_step_hyp_53306
  obtain ⟨θ', h_mem_hyp_3830⟩ := h_step_hyp_31236 K p j₀ a b l θ T₀ hp prop_fld_1748 h_step_hyp_44144 hT₀ hl
  rcases h_step_hyp_44144.1 with ⟨hj, hθ, hab, _⟩ | ⟨hj, hθ, hab, _⟩
  · subst hj
    have h_eq_zero_hyp_50 : θ' ^ 2 + 1 = 0 ∧ (wittSubspaceDef_1010 (abelianHeightsDef_358 1728 (0 : K)) p T₀).c₄ =
        ((a : K) + b * θ') ^ 4 * 1296 ∧ (wittSubspaceDef_1010 (abelianHeightsDef_358 1728 (0 : K)) p T₀).c₆ = 0 := by
      rcases h_mem_hyp_3830 with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · norm_num at h
    obtain ⟨h_step_hyp_27092, h_eq_hyp_1426, h_step_hyp_53056⟩ := h_eq_zero_hyp_50
    have h1 : (abelianHeightsDef_486 K 1728).a₁ = 0 := by simp [abelianHeightsDef_486, abelianHeightsDef_358]
    have h2 : (abelianHeightsDef_486 K 1728).a₂ = 0 := by simp [abelianHeightsDef_486, abelianHeightsDef_358]
    have h3 : (abelianHeightsDef_486 K 1728).a₃ = 0 := by simp [abelianHeightsDef_486, abelianHeightsDef_358]
    have hA : (abelianHeightsDef_486 K 1728).a₄ =
        HahnSeries.ofPowerSeries ℤ K (PowerSeries.C (-27 : K)) := by
      rw [HahnSeries.ofPowerSeries_C, map_neg, map_ofNat]
      simp [abelianHeightsDef_486, abelianHeightsDef_358]
    have hB : (abelianHeightsDef_486 K 1728).a₆ =
        HahnSeries.ofPowerSeries ℤ K (PowerSeries.C (-54 : K) * PowerSeries.X) := by
      rw [map_mul, HahnSeries.ofPowerSeries_X, HahnSeries.ofPowerSeries_C, map_neg, map_ofNat]
      simp [abelianHeightsDef_486, abelianHeightsDef_358]
    have h_sum_le_hyp_20 : PowerSeries.derivative (R := K) (PowerSeries.C (-27 : K)) = 0 :=
      PowerSeries.derivative_C
    have h_step_hyp_38314 : PowerSeries.derivative (R := K) (PowerSeries.C (-54 : K) * PowerSeries.X) =
        PowerSeries.C (-54 : K) := by
      rw [Derivation.leibniz, PowerSeries.derivative_C]
      simp [PowerSeries.derivative_X]
    have h_tot_deg_le_hyp_72 : 4 * PowerSeries.C (-27 : K) ^ 3 + 27 * (PowerSeries.C (-54 : K) * PowerSeries.X) ^ 2
        ≠ 0 := by
      intro h
      have h' := congrArg (PowerSeries.constantCoeff (R := K)) h
      simp only [map_add, map_mul, map_pow, map_ofNat, map_zero,
        PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X] at h'
      norm_num at h'
    have h_step_hyp_59326 : 2 * PowerSeries.C (-27 : K) *
        PowerSeries.derivative (R := K) (PowerSeries.C (-54 : K) * PowerSeries.X) -
        3 * (PowerSeries.C (-54 : K) * PowerSeries.X) *
          PowerSeries.derivative (R := K) (PowerSeries.C (-27 : K)) ≠ 0 := by
      rw [h_sum_le_hyp_20, h_step_hyp_38314]
      intro h
      have h' := congrArg (PowerSeries.constantCoeff (R := K)) h
      simp only [map_mul, map_sub, map_ofNat, map_zero,
        PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X] at h'
      norm_num at h'
    have matrixLinearDef_1086 := abelian_heights_prop_of_prime_lem_30 h_step_hyp_42186 h_finrank_le_hyp_134 h_step_hyp_62236 h_step_hyp_43880 h_step_hyp_18490 h_step_hyp_17436 h_step_hyp_58730 (abelianHeightsDef_486 K 1728)
      _ _ p T x h1 h2 h3 hA hB hp prop_fld_1748 hT hx' h_tot_deg_le_hyp_72 h_step_hyp_59326
    rw [h_sum_le_hyp_20, h_step_hyp_38314] at matrixLinearDef_1086
    have IsCoreArithmeticLePred400 := congrArg (PowerSeries.constantCoeff (R := K)) matrixLinearDef_1086
    simp only [map_mul, map_sub, map_add, map_pow, map_natCast, map_ofNat, map_zero,
      deriv_prop_lem_24, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X] at IsCoreArithmeticLePred400
    set polynomial_rings_le_lem_1128 := PowerSeries.constantCoeff (R := K) (sumDef_382 (PowerSeries.C (-27 : K)) p x) with h_step_hyp_28816
    set val_fld_2500 := PowerSeries.constantCoeff (R := K)
      (sumDef_136 (PowerSeries.C (-27 : K)) (PowerSeries.C (-54 : K) * PowerSeries.X) p x) with h_step_hyp_15532
    have witt_subspace_eq_lem_336 : (wittSubspaceDef_1010 (abelianHeightsDef_358 1728 (0 : K)) p T₀).a₁ = 0 := by
      simp [wittSubspaceDef_1010, abelianHeightsDef_358]
    have core_arithmetic_exists_lem_182 : (wittSubspaceDef_1010 (abelianHeightsDef_358 1728 (0 : K)) p T₀).a₂ = 0 := by
      simp [wittSubspaceDef_1010, abelianHeightsDef_358]
    have matrix_linear_ne_zero_lem_334 : (wittSubspaceDef_1010 (abelianHeightsDef_358 1728 (0 : K)) p T₀).a₃ = 0 := by
      simp [wittSubspaceDef_1010, abelianHeightsDef_358]
    have h_step_hyp_32436 : polynomial_rings_le_lem_1128 = (wittSubspaceDef_1010 (abelianHeightsDef_358 1728 (0 : K)) p T₀).a₄ := by
      rw [h_step_hyp_28816, abelian_heights_eq_lem_3208 (PowerSeries.constantCoeff (R := K)), abelian_heights_eq_lem_1256 _ p hc,
        abelian_heights_eq_lem_3228 _ p T₀ (by simp [abelianHeightsDef_358]) (by simp [abelianHeightsDef_358])
          (by simp [abelianHeightsDef_358])]
      simp [abelianHeightsDef_358]
    have h_step_hyp_61442 : val_fld_2500 = (wittSubspaceDef_1010 (abelianHeightsDef_358 1728 (0 : K)) p T₀).a₆ := by
      rw [h_step_hyp_15532, abelian_heights_eq_lem_706 (PowerSeries.constantCoeff (R := K)), abelian_heights_eq_lem_2734 _ _ p hc,
        abelian_heights_eq_lem_1928 _ p T₀ (by simp [abelianHeightsDef_358]) (by simp [abelianHeightsDef_358])
          (by simp [abelianHeightsDef_358])]
      simp [abelianHeightsDef_358]
    have hκ : (a : K) + b * θ' ≠ 0 := by
      intro h0
      have e : ((p : ℤ) : K) = 0 := by
        rw [← hab]
        push_cast
        have ha : (a : K) = -(b * θ') := by linear_combination h0
        rw [ha]
        linear_combination (b : K) ^ 2 * h_step_hyp_27092
      exact (Nat.cast_ne_zero.mpr hp.ne_zero) (by exact_mod_cast e)
    have ha4 : -48 * polynomial_rings_le_lem_1128 = ((a : K) + b * θ') ^ 4 * 1296 := by
      rw [h_step_hyp_32436, ← abelian_heights_eq_lem_1048 _ witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334]
      exact h_eq_hyp_1426
    have h_ne_zero_hyp_1120 : polynomial_rings_le_lem_1128 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at ha4
      exact pow_ne_zero 4 hκ (by linear_combination -ha4 / 1296)
    have h_step_hyp_34224 : val_fld_2500 = 0 := by
      have e : -864 * val_fld_2500 = 0 := by rw [h_step_hyp_61442, ← abelian_heights_eq_lem_1286 _ witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334]; exact h_step_hyp_53056
      linear_combination -e / 864
    rw [h_step_hyp_34224] at IsCoreArithmeticLePred400
    refine ⟨PowerSeries.C (-48 : K) * sumDef_382 (PowerSeries.C (-27 : K)) p x,
      PowerSeries.C (-864 : K) *
        sumDef_136 (PowerSeries.C (-27 : K)) (PowerSeries.C (-54 : K) * PowerSeries.X) p x,
      ?_, ?_, fun _ => ?_, fun h => by norm_num at h⟩
    · rw [abelian_heights_eq_lem_1048 (wittSubspaceDef_1010 _ p T) h1 h2 h3, abelian_heights_eq_lem_3228 _ p T h1 h2 h3, hA,
        abelian_heights_eq_lem_1256 _ p hx',
        ← abelian_heights_eq_lem_3208, map_mul, HahnSeries.ofPowerSeries_C]
      congr 1
      rw [map_neg, map_ofNat]
    · rw [abelian_heights_eq_lem_1286 (wittSubspaceDef_1010 _ p T) h1 h2 h3, abelian_heights_eq_lem_1928 _ p T h1 h2 h3, hA, hB,
        abelian_heights_eq_lem_2734 _ _ p hx', ← abelian_heights_eq_lem_706, map_mul, HahnSeries.ofPowerSeries_C]
      congr 1
      rw [map_neg, map_ofNat]
    · rw [PowerSeries.coeff_C_mul, map_mul, PowerSeries.constantCoeff_C, ← h_step_hyp_28816]
      apply mul_left_cancel₀ h_ne_zero_hyp_1120
      linear_combination 9216 * IsCoreArithmeticLePred400
  · subst hj
    have h_eq_zero_hyp_50 : θ' ^ 2 + θ' + 1 = 0 ∧ (wittSubspaceDef_1010 (abelianHeightsDef_358 0 (0 : K)) p T₀).c₄ = 0 ∧
        (wittSubspaceDef_1010 (abelianHeightsDef_358 0 (0 : K)) p T₀).c₆ = ((a : K) + b * θ') ^ 6 * 46656 := by
      rcases h_mem_hyp_3830 with ⟨h, _⟩ | ⟨_, h⟩
      · norm_num at h
      · exact h
    obtain ⟨h_step_hyp_27092, h_eq_hyp_1426, h_step_hyp_53056⟩ := h_eq_zero_hyp_50
    have h1 : (abelianHeightsDef_486 K 0).a₁ = 0 := by simp [abelianHeightsDef_486, abelianHeightsDef_358]
    have h2 : (abelianHeightsDef_486 K 0).a₂ = 0 := by simp [abelianHeightsDef_486, abelianHeightsDef_358]
    have h3 : (abelianHeightsDef_486 K 0).a₃ = 0 := by simp [abelianHeightsDef_486, abelianHeightsDef_358]
    have hA : (abelianHeightsDef_486 K 0).a₄ =
        HahnSeries.ofPowerSeries ℤ K (PowerSeries.C (-27 : K) * PowerSeries.X) := by
      rw [map_mul, HahnSeries.ofPowerSeries_X, HahnSeries.ofPowerSeries_C, map_neg, map_ofNat]
      simp [abelianHeightsDef_486, abelianHeightsDef_358]
    have hB : (abelianHeightsDef_486 K 0).a₆ =
        HahnSeries.ofPowerSeries ℤ K (PowerSeries.C (-54 : K)) := by
      rw [HahnSeries.ofPowerSeries_C, map_neg, map_ofNat]
      simp [abelianHeightsDef_486, abelianHeightsDef_358]
    have h_sum_le_hyp_20 : PowerSeries.derivative (R := K) (PowerSeries.C (-27 : K) * PowerSeries.X) =
        PowerSeries.C (-27 : K) := by
      rw [Derivation.leibniz, PowerSeries.derivative_C]
      simp [PowerSeries.derivative_X]
    have h_step_hyp_38314 : PowerSeries.derivative (R := K) (PowerSeries.C (-54 : K)) = 0 :=
      PowerSeries.derivative_C
    have h_tot_deg_le_hyp_72 : 4 * (PowerSeries.C (-27 : K) * PowerSeries.X) ^ 3 + 27 * PowerSeries.C (-54 : K) ^ 2
        ≠ 0 := by
      intro h
      have h' := congrArg (PowerSeries.constantCoeff (R := K)) h
      simp only [map_add, map_mul, map_pow, map_ofNat, map_zero,
        PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X] at h'
      norm_num at h'
    have h_step_hyp_59326 : 2 * (PowerSeries.C (-27 : K) * PowerSeries.X) *
        PowerSeries.derivative (R := K) (PowerSeries.C (-54 : K)) -
        3 * PowerSeries.C (-54 : K) *
          PowerSeries.derivative (R := K) (PowerSeries.C (-27 : K) * PowerSeries.X) ≠ 0 := by
      rw [h_sum_le_hyp_20, h_step_hyp_38314]
      intro h
      have h' := congrArg (PowerSeries.constantCoeff (R := K)) h
      simp only [map_mul, map_sub, map_ofNat, map_zero,
        PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X] at h'
      norm_num at h'
    have matrixLinearDef_1086 := abelian_heights_prop_of_prime_lem_30 h_step_hyp_42186 h_finrank_le_hyp_134 h_step_hyp_62236 h_step_hyp_43880 h_step_hyp_18490 h_step_hyp_17436 h_step_hyp_58730 (abelianHeightsDef_486 K 0)
      _ _ p T x h1 h2 h3 hA hB hp prop_fld_1748 hT hx' h_tot_deg_le_hyp_72 h_step_hyp_59326
    rw [h_sum_le_hyp_20, h_step_hyp_38314] at matrixLinearDef_1086
    have IsCoreArithmeticLePred400 := congrArg (PowerSeries.constantCoeff (R := K)) matrixLinearDef_1086
    simp only [map_mul, map_sub, map_add, map_pow, map_natCast, map_ofNat, map_zero,
      deriv_prop_lem_24, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X] at IsCoreArithmeticLePred400
    set polynomial_rings_le_lem_1128 := PowerSeries.constantCoeff (R := K)
      (sumDef_382 (PowerSeries.C (-27 : K) * PowerSeries.X) p x) with h_step_hyp_28816
    set val_fld_2500 := PowerSeries.constantCoeff (R := K)
      (sumDef_136 (PowerSeries.C (-27 : K) * PowerSeries.X) (PowerSeries.C (-54 : K)) p x) with h_step_hyp_15532
    have witt_subspace_eq_lem_336 : (wittSubspaceDef_1010 (abelianHeightsDef_358 0 (0 : K)) p T₀).a₁ = 0 := by
      simp [wittSubspaceDef_1010, abelianHeightsDef_358]
    have core_arithmetic_exists_lem_182 : (wittSubspaceDef_1010 (abelianHeightsDef_358 0 (0 : K)) p T₀).a₂ = 0 := by
      simp [wittSubspaceDef_1010, abelianHeightsDef_358]
    have matrix_linear_ne_zero_lem_334 : (wittSubspaceDef_1010 (abelianHeightsDef_358 0 (0 : K)) p T₀).a₃ = 0 := by
      simp [wittSubspaceDef_1010, abelianHeightsDef_358]
    have h_step_hyp_32436 : polynomial_rings_le_lem_1128 = (wittSubspaceDef_1010 (abelianHeightsDef_358 0 (0 : K)) p T₀).a₄ := by
      rw [h_step_hyp_28816, abelian_heights_eq_lem_3208 (PowerSeries.constantCoeff (R := K)), abelian_heights_eq_lem_1256 _ p hc,
        abelian_heights_eq_lem_3228 _ p T₀ (by simp [abelianHeightsDef_358]) (by simp [abelianHeightsDef_358])
          (by simp [abelianHeightsDef_358])]
      simp [abelianHeightsDef_358]
    have h_step_hyp_61442 : val_fld_2500 = (wittSubspaceDef_1010 (abelianHeightsDef_358 0 (0 : K)) p T₀).a₆ := by
      rw [h_step_hyp_15532, abelian_heights_eq_lem_706 (PowerSeries.constantCoeff (R := K)), abelian_heights_eq_lem_2734 _ _ p hc,
        abelian_heights_eq_lem_1928 _ p T₀ (by simp [abelianHeightsDef_358]) (by simp [abelianHeightsDef_358])
          (by simp [abelianHeightsDef_358])]
      simp [abelianHeightsDef_358]
    have hκ : (a : K) + b * θ' ≠ 0 := by
      intro h0
      have e : ((p : ℤ) : K) = 0 := by
        rw [← hab]
        push_cast
        have ha : (a : K) = -(b * θ') := by linear_combination h0
        rw [ha]
        linear_combination (b : K) ^ 2 * h_step_hyp_27092
      exact (Nat.cast_ne_zero.mpr hp.ne_zero) (by exact_mod_cast e)
    have h_step_hyp_34224 : -864 * val_fld_2500 = ((a : K) + b * θ') ^ 6 * 46656 := by
      rw [h_step_hyp_61442, ← abelian_heights_eq_lem_1286 _ witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334]
      exact h_step_hyp_53056
    have h_ne_zero_hyp_812 : val_fld_2500 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h_step_hyp_34224
      exact pow_ne_zero 6 hκ (by linear_combination -h_step_hyp_34224 / 46656)
    have ha4 : polynomial_rings_le_lem_1128 = 0 := by
      have e : -48 * polynomial_rings_le_lem_1128 = 0 := by rw [h_step_hyp_32436, ← abelian_heights_eq_lem_1048 _ witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334]; exact h_eq_hyp_1426
      linear_combination -e / 48
    rw [ha4] at IsCoreArithmeticLePred400
    refine ⟨PowerSeries.C (-48 : K) * sumDef_382 (PowerSeries.C (-27 : K) * PowerSeries.X) p x,
      PowerSeries.C (-864 : K) *
        sumDef_136 (PowerSeries.C (-27 : K) * PowerSeries.X) (PowerSeries.C (-54 : K)) p x,
      ?_, ?_, fun h => by norm_num at h, fun _ => ?_⟩
    · rw [abelian_heights_eq_lem_1048 (wittSubspaceDef_1010 _ p T) h1 h2 h3, abelian_heights_eq_lem_3228 _ p T h1 h2 h3, hA,
        abelian_heights_eq_lem_1256 _ p hx', ← abelian_heights_eq_lem_3208, map_mul, HahnSeries.ofPowerSeries_C]
      congr 1
      rw [map_neg, map_ofNat]
    · rw [abelian_heights_eq_lem_1286 (wittSubspaceDef_1010 _ p T) h1 h2 h3, abelian_heights_eq_lem_1928 _ p T h1 h2 h3, hA, hB,
        abelian_heights_eq_lem_2734 _ _ p hx', ← abelian_heights_eq_lem_706, map_mul, HahnSeries.ofPowerSeries_C]
      congr 1
      rw [map_neg, map_ofNat]
    · rw [PowerSeries.coeff_C_mul, map_mul, PowerSeries.constantCoeff_C, ← h_step_hyp_15532]
      apply mul_left_cancel₀ h_ne_zero_hyp_812
      linear_combination (256 / 27) * IsCoreArithmeticLePred400


end Corollaries
