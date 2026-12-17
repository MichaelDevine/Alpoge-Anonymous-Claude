module
public import Proofs.Polynomial.PolyAlgHomFinset2

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve
open scoped Classical PowerSeries Polynomial

private lemma finset_sum_eq_lem_112 {L : Type} [Field L] [CharZero L] (h_step_15384 : auxDef_12720)
    (A B : L) (p : ℕ) (hp : 1 ≤ p) (xs : ℕ → L) :
    finsetSumDef_109 A B p xs = RatFunc.C (p : L) * RatFunc.X -
        RatFunc.C (∑ k ∈ Finset.Ico 1 p, xs k) +
      auxDef_1963 A B (∑ k ∈ Finset.Ico 1 p, (-2 / (RatFunc.X - RatFunc.C (xs k)))) := by
  unfold finsetSumDef_109
  rw [Finset.sum_congr rfl (fun k _ => h_step_15384 L A B (xs k)), Finset.sum_add_distrib,
    Finset.sum_sub_distrib, sum_eq_of_finset_lem_12, map_sum, map_natCast]
  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [Nat.cast_sub hp]
  push_cast
  ring

private lemma aux_lem_30611 {L : Type} [Field L] [CharZero L]
    (h_step_38767 : auxDef_5751) (h_step_16340 : polyDef_158) (h_step_15384 : auxDef_12720)
    (h_step_51990 : polyAevalDef_18) (A B α β α' β' : L) (p : ℕ) (hp : 1 ≤ p) (xs : ℕ → L)
    (h_step_40572 : auxDef_11118 A B p xs)
    (h_step_51027 : ∃ h : RatFunc L, (RatFunc.C α' * finsetSumDef_109 A B p xs + RatFunc.C β') /
        (2 * (finsetSumDef_109 A B p xs ^ 3 + RatFunc.C (finsetSumDef_87 A p xs) * finsetSumDef_109 A B p xs +
          RatFunc.C (finsetSumDef_24 A B p xs))) =
      (RatFunc.C α * RatFunc.X + RatFunc.C β) / (2 * auxDef_11034 A B) + auxDef_1963 A B h)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (h_step_49070 : 4 * finsetSumDef_87 A p xs ^ 3 + 27 * finsetSumDef_24 A B p xs ^ 2 ≠ 0)
    (aux_sym_8036 : 2 * A * β - 3 * B * α ≠ 0) :
    (p : L) * (2 * finsetSumDef_87 A p xs * β' - 3 * finsetSumDef_24 A B p xs * α') * (4 * A ^ 3 + 27 * B ^ 2) =
      (2 * A * β - 3 * B * α) * (4 * finsetSumDef_87 A p xs ^ 3 + 27 * finsetSumDef_24 A B p xs ^ 2) := by
  obtain ⟨h, hh⟩ := h_step_51027
  have h_step_32177 := h_step_40572
  unfold auxDef_11118 at h_step_32177
  set I := finsetSumDef_109 A B p xs with h_step_23368
  set A' := finsetSumDef_87 A p xs with hA'
  set B' := finsetSumDef_24 A B p xs with hB'
  set G := I ^ 3 + RatFunc.C A' * I + RatFunc.C B' with h_step_15761
  have aux_sym_706 := aux_ne_zero_lem_844 A B
  obtain ⟨a, b, U, hU, hb⟩ := h_step_16340 L A B α β hΔ
  obtain ⟨a', b', U', hU', hb'⟩ := h_step_16340 L A' B' α' β' h_step_49070
  have hf : (RatFunc.C α * RatFunc.X + RatFunc.C β) / (2 * auxDef_11034 A B) =
      RatFunc.C a + RatFunc.C b * RatFunc.X +
        auxDef_1963 A B (Polynomial.aeval RatFunc.X U /
          (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B) * polyAlgHomDef_15 RatFunc.X) := by
    have hI := h_step_51990 L A B A B RatFunc.X U (by rw [aux_eq_lem_13386]; simp [auxDef_11034])
      (by rw [aux_eq_lem_13386]; exact one_ne_zero)
    rw [hI]
    have e := congrArg (Polynomial.aeval (RatFunc.X : RatFunc L)) hU
    simp only [map_add, map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X, map_pow,
      map_ofNat, RatFunc.algebraMap_eq_C] at e
    have hf1 : RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B ≠ (0 : RatFunc L) := aux_sym_706
    have hc : Polynomial.aeval RatFunc.X U * (3 * RatFunc.X ^ 2 + RatFunc.C A) /
        (2 * (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B)) *
        (2 * (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B)) =
        Polynomial.aeval RatFunc.X U * (3 * RatFunc.X ^ 2 + RatFunc.C A) :=
      div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hf1)
    unfold auxDef_11034
    rw [div_eq_iff (mul_ne_zero two_ne_zero hf1)]
    linear_combination e + hc
  rcases eq_or_ne G 0 with hG | hG
  ·
    exfalso
    rw [hG, mul_zero, div_zero, hf] at hh
    have key : RatFunc.C a + RatFunc.C b * RatFunc.X = auxDef_1963 A B
        (-(Polynomial.aeval RatFunc.X U /
          (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B) * polyAlgHomDef_15 RatFunc.X) -
          h) := by
      rw [aux_eq_lem_6783, show -(Polynomial.aeval RatFunc.X U /
          (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B) * polyAlgHomDef_15 RatFunc.X) =
          RatFunc.C (-1) * (Polynomial.aeval RatFunc.X U /
          (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B) * polyAlgHomDef_15 RatFunc.X) by
            simp, aux_eq_lem_11789]
      simp only [map_neg, map_one]
      linear_combination -hh
    obtain ⟨_, aux_sym_989⟩ := h_step_38767 L A B a b _ hΔ key
    apply aux_sym_8036
    rw [aux_sym_989] at hb
    linear_combination -hb / 3
  · have aux_sym_5952 : polyAlgHomDef_15 I ≠ 0 := by
      intro h0
      apply hG
      rw [← h_step_32177, h0]
      ring
    have hg : (RatFunc.C α' * I + RatFunc.C β') / (2 * G) = RatFunc.C a' + RatFunc.C b' * I +
        auxDef_1963 A B (Polynomial.aeval I U' / G * polyAlgHomDef_15 I) := by
      rw [h_step_51990 L A B A' B' I U' h_step_32177 aux_sym_5952]
      have e := congrArg (Polynomial.aeval I) hU'
      simp only [map_add, map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X, map_pow,
        map_ofNat, RatFunc.algebraMap_eq_C] at e
      rw [← h_step_15761] at e
      have hc : Polynomial.aeval I U' * (3 * I ^ 2 + RatFunc.C A') / (2 * G) * (2 * G) =
          Polynomial.aeval I U' * (3 * I ^ 2 + RatFunc.C A') :=
        div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hG)
      rw [div_eq_iff (mul_ne_zero two_ne_zero hG)]
      linear_combination e + hc
    rw [hg, hf] at hh
    have hI := finset_sum_eq_lem_112 h_step_15384 A B p hp xs
    rw [← h_step_23368] at hI
    set S := ∑ k ∈ Finset.Ico 1 p, xs k
    set H := ∑ k ∈ Finset.Ico 1 p, (-2 / (RatFunc.X - RatFunc.C (xs k)))
    set aux_sym_4170 := Polynomial.aeval RatFunc.X U /
      (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B) * polyAlgHomDef_15 RatFunc.X
    set aux_sym_10278 := Polynomial.aeval I U' / G * polyAlgHomDef_15 I
    have key : RatFunc.C (a' - b' * S - a) + RatFunc.C (b' * p - b) * RatFunc.X =
        auxDef_1963 A B (aux_sym_4170 + h - RatFunc.C b' * H - aux_sym_10278) := by
      rw [aux_eq_lem_6783, aux_eq_lem_6783, aux_eq_lem_1575, aux_eq_lem_11789]
      simp only [map_sub, map_mul]
      linear_combination hh - RatFunc.C b' * hI
    obtain ⟨_, h_step_51704⟩ := h_step_38767 L A B _ _ _ hΔ key
    linear_combination (-((p : L) * (4 * A ^ 3 + 27 * B ^ 2)) / 3) * hb' +
      ((4 * A' ^ 3 + 27 * B' ^ 2) / 3) * hb +
      (2 * (4 * A ^ 3 + 27 * B ^ 2) * (4 * A' ^ 3 + 27 * B' ^ 2) / 3) * h_step_51704

private lemma eq_of_ring_hom_lem_455 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (A : R) (p : ℕ)
    (x : ℕ → R) : φ (finsetSumDef_87 A p x) = finsetSumDef_87 (φ A) p (fun k => φ (x k)) := by
  simp [finsetSumDef_87, map_sub, map_sum, map_add, map_mul, map_pow, map_ofNat]

private lemma eq_of_ring_hom_lem_111 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (A B : R) (p : ℕ)
    (x : ℕ → R) : φ (finsetSumDef_24 A B p x) = finsetSumDef_24 (φ A) (φ B) p (fun k => φ (x k)) := by
  simp [finsetSumDef_24, map_sub, map_sum, map_add, map_mul, map_pow, map_ofNat]

private lemma eq_of_finset_lem_177 {R : Type} [CommRing R] (A : R) (p : ℕ) {x y : ℕ → R}
    (h : ∀ k ∈ Finset.Ico 1 p, x k = y k) : finsetSumDef_87 A p x = finsetSumDef_87 A p y := by
  unfold finsetSumDef_87
  rw [Finset.sum_congr rfl (fun k hk => by rw [h k hk])]

private lemma eq_of_finset_lem_380 {R : Type} [CommRing R] (A B : R) (p : ℕ) {x y : ℕ → R}
    (h : ∀ k ∈ Finset.Ico 1 p, x k = y k) : finsetSumDef_24 A B p x = finsetSumDef_24 A B p y := by
  unfold finsetSumDef_24
  rw [Finset.sum_congr rfl (fun k hk => by rw [h k hk])]

private lemma eq_of_finset_lem_415 {L : Type} [Field L] (A B : L) (p : ℕ) {x y : ℕ → L}
    (h : ∀ k ∈ Finset.Ico 1 p, x k = y k) : finsetSumDef_109 A B p x = finsetSumDef_109 A B p y := by
  unfold finsetSumDef_109
  rw [Finset.sum_congr rfl (fun k hk => by rw [h k hk])]

private lemma iff_of_finset_lem_48 {L : Type} [Field L] (A B : L) (p : ℕ) {x y : ℕ → L}
    (h : ∀ k ∈ Finset.Ico 1 p, x k = y k) :
    auxDef_11118 A B p x ↔ auxDef_11118 A B p y := by
  unfold auxDef_11118
  rw [eq_of_finset_lem_415 A B p h, eq_of_finset_lem_177 A p h, eq_of_finset_lem_380 A B p h]

private lemma eq_of_weierstrass_lem_32 {F : Type} [CommRing F] (W : WeierstrassCurve F) (h1 : W.a₁ = 0)
    (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) : W.c₄ = -48 * W.a₄ := by
  simp only [c₄, b₂, b₄, h1, h2, h3]
  ring

private lemma eq_of_weierstrass_lem_39 {F : Type} [CommRing F] (W : WeierstrassCurve F) (h1 : W.a₁ = 0)
    (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) : W.c₆ = -864 * W.a₆ := by
  simp only [c₆, b₂, b₄, b₆, h1, h2, h3]
  ring

private lemma eq_of_weierstrass_lem_50 {F : Type} [CommRing F] (W : WeierstrassCurve F) (h1 : W.a₁ = 0)
    (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) : W.Δ = -16 * (4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2) := by
  simp only [Δ, b₂, b₄, b₆, b₈, h1, h2, h3]
  ring

private lemma eq_of_weierstrass_lem_99 {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F)
    (p : ℕ) (T : W.toAffine.Point) (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) :
    (weierstrassDef_74 W p T).a₄ = finsetSumDef_87 W.a₄ p (fun k => (k • T).xRep 0) := by
  have e : ∀ k : ℕ, 6 * (k • T).xRep 0 ^ 2 + W.b₂ * (k • T).xRep 0 + W.b₄ =
      2 * (3 * (k • T).xRep 0 ^ 2 + W.a₄) := fun k => by
    simp only [b₂, b₄, h1, h2, h3]
    ring
  simp only [weierstrassDef_74, weierstrassFinsetSumDef_4, finsetSumDef_87, e, ← Finset.mul_sum]
  ring

private lemma eq_of_weierstrass_lem_63 {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F)
    (p : ℕ) (T : W.toAffine.Point) (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) :
    (weierstrassDef_74 W p T).a₆ = finsetSumDef_24 W.a₄ W.a₆ p (fun k => (k • T).xRep 0) := by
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
  simp only [weierstrassDef_74, weierstrassFinsetSumDef_3, finsetSumDef_24]
  rw [hs, hb]
  ring

private lemma power_series_coeff_eq_lem_6 {K : Type} [CommRing K] (f : K⟦X⟧) :
    PowerSeries.constantCoeff (PowerSeries.derivative (R := K) f) = PowerSeries.coeff 1 f := by
  have h := PowerSeries.coeff_derivative f 0
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  rw [h]
  simp

private lemma power_series_of_weierstrass_laurent_lem {K : Type} [Field K] [CharZero K]
    (h_step_37208 : weierstrassPrimeFinsetDef_3) (h_step_45425 : weierstrassPrimeDef_14) (h_step_55103 : powerSeriesLaurentDef_2)
    (h_step_38767 : auxDef_5751) (h_step_16340 : polyDef_158) (h_step_15384 : auxDef_12720)
    (h_step_51990 : polyAevalDef_18) (W : WeierstrassCurve (LaurentSeries K)) (A B : K⟦X⟧) (p : ℕ)
    (T : W.toAffine.Point) (x : ℕ → K⟦X⟧) (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0)
    (hA : W.a₄ = HahnSeries.ofPowerSeries ℤ K A) (hB : W.a₆ = HahnSeries.ofPowerSeries ℤ K B)
    (hp : p.Prime) (aux_sym_8215 : 5 ≤ p) (hT : addOrderOf T = p)
    (hx : ∀ k ∈ Finset.Ico 1 p, (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K (x k))
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (aux_sym_8036 : 2 * A * PowerSeries.derivative (R := K) B -
      3 * B * PowerSeries.derivative (R := K) A ≠ 0) :
    (p : K⟦X⟧) * (2 * finsetSumDef_87 A p x * PowerSeries.derivative (R := K) (finsetSumDef_24 A B p x) -
        3 * finsetSumDef_24 A B p x * PowerSeries.derivative (R := K) (finsetSumDef_87 A p x)) *
        (4 * A ^ 3 + 27 * B ^ 2) =
      (2 * A * PowerSeries.derivative (R := K) B - 3 * B * PowerSeries.derivative (R := K) A) *
        (4 * finsetSumDef_87 A p x ^ 3 + 27 * finsetSumDef_24 A B p x ^ 2) := by
  have : CharZero (LaurentSeries K) :=
    charZero_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective
  have hinj : Function.Injective (HahnSeries.ofPowerSeries ℤ K) :=
    HahnSeries.ofPowerSeries_injective
  have h_step_17156 : (-16 : K⟦X⟧) ≠ 0 := by
    intro h
    have h' := congrArg (PowerSeries.constantCoeff (R := K)) h
    rw [map_neg, map_ofNat, map_zero] at h'
    norm_num at h'
  have h_step_10306 : ∀ f : K⟦X⟧, f ≠ 0 → HahnSeries.ofPowerSeries ℤ K f ≠ 0 := fun f hf h0 =>
    hf (hinj (by rw [h0, map_zero]))
  have h_step_32848 : W.Δ ≠ 0 := by
    rw [eq_of_weierstrass_lem_50 W h1 h2 h3, hA, hB]
    have := h_step_10306 _ (mul_ne_zero h_step_17156 hΔ)
    simpa [map_mul, map_add, map_pow, map_neg, map_ofNat] using this
  have hN := h_step_45425 _ W p T h1 h2 h3 h_step_32848 hp aux_sym_8215 hT
  rw [hA, hB, iff_of_finset_lem_48 _ _ p hx] at hN
  have h_step_51027 := h_step_55103 K A B p x hN
  rw [eq_of_ring_hom_lem_455, eq_of_ring_hom_lem_111] at h_step_51027
  have h_step_39509 : 4 * HahnSeries.ofPowerSeries ℤ K A ^ 3 +
      27 * HahnSeries.ofPowerSeries ℤ K B ^ 2 ≠ 0 := by
    have := h_step_10306 _ hΔ
    simpa [map_mul, map_add, map_pow, map_ofNat] using this
  have h_step_49070 : 4 * finsetSumDef_87 (HahnSeries.ofPowerSeries ℤ K A) p
        (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) ^ 3 +
      27 * finsetSumDef_24 (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) p
        (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) ^ 2 ≠ 0 := by
    have hq := h_step_37208 _ W p T h_step_32848 hp aux_sym_8215 hT
    have h_step_48705 : (weierstrassDef_74 W p T).Δ ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hq
      exact pow_ne_zero p h_step_32848 hq.symm
    have aux_sym_1386 : (weierstrassDef_74 W p T).a₁ = 0 := h1
    have aux_sym_5010 : (weierstrassDef_74 W p T).a₂ = 0 := h2
    have hq3 : (weierstrassDef_74 W p T).a₃ = 0 := h3
    rw [eq_of_weierstrass_lem_50 _ aux_sym_1386 aux_sym_5010 hq3, eq_of_weierstrass_lem_99 W p T h1 h2 h3,
      eq_of_weierstrass_lem_63 W p T h1 h2 h3, hA, hB, eq_of_finset_lem_177 _ p hx,
      eq_of_finset_lem_380 _ _ p hx] at h_step_48705
    intro h0
    apply h_step_48705
    rw [h0, mul_zero]
  have h_step_24927 : 2 * HahnSeries.ofPowerSeries ℤ K A *
      HahnSeries.ofPowerSeries ℤ K (PowerSeries.derivative (R := K) B) -
      3 * HahnSeries.ofPowerSeries ℤ K B *
        HahnSeries.ofPowerSeries ℤ K (PowerSeries.derivative (R := K) A) ≠ 0 := by
    have := h_step_10306 _ aux_sym_8036
    simpa [map_mul, map_sub, map_ofNat] using this
  have key := aux_lem_30611 h_step_38767 h_step_16340 h_step_15384 h_step_51990 (HahnSeries.ofPowerSeries ℤ K A)
    (HahnSeries.ofPowerSeries ℤ K B) _ _ _ _ p (by omega)
    (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) hN h_step_51027 h_step_39509 h_step_49070 h_step_24927
  rw [← eq_of_ring_hom_lem_455, ← eq_of_ring_hom_lem_111] at key
  apply hinj
  simp only [map_mul, map_sub, map_add, map_pow, map_natCast, map_ofNat]
  linear_combination key

theorem aux_lem_10179 : auxDef_11434 := by
  intro h_step_41323 h_step_27559 h_step_37208 h_step_45425 h_step_55103 h_step_38767 h_step_16340 h_step_15384 h_step_51990 K _ _ p j₀ a b l θ T x₁ h_step_43829 hp aux_sym_8215 h_step_38998 hT hx₁ h_step_14039
    h_step_47203 aux_sym_3246
  have : CharZero (LaurentSeries K) :=
    charZero_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective
  have hinj : Function.Injective (HahnSeries.ofPowerSeries ℤ K) :=
    HahnSeries.ofPowerSeries_injective
  choose! x hx using aux_sym_3246
  have hx' : ∀ k ∈ Finset.Ico 1 p, (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K (x k) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    exact hx k (by omega) hk.2
  obtain ⟨T₀, hT₀, h_step_23599⟩ := h_step_41323 K j₀ p T x₁ hp aux_sym_8215 hT hx₁
  have hc : ∀ k ∈ Finset.Ico 1 p, PowerSeries.constantCoeff (x k) = (k • T₀).xRep 0 := by
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    obtain ⟨y, hy, hy0⟩ := h_step_23599 k (by omega) hk'.2
    rw [hinj ((hx' k hk).symm.trans hy), hy0]
  have hp1 : 1 < p := hp.one_lt
  have h_step_7035 : 0 < l % p := by
    rcases Nat.eq_zero_or_pos (l % p) with h0 | h0
    · exfalso
      have hdl : (p : ℤ) ∣ (l : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero h0)
      have h1 : (p : ℤ) ∣ 1 := by
        rcases h_step_38998.1 with ⟨_, _, _, hd⟩ | ⟨_, _, _, hd⟩
        · exact (Int.dvd_add_right (dvd_pow hdl two_ne_zero)).mp hd
        · exact (Int.dvd_add_right (dvd_add (dvd_pow hdl two_ne_zero) hdl)).mp hd
      have := Int.eq_one_of_dvd_one (by positivity) h1
      omega
    · exact h0
  have hlt : l % p < p := Nat.mod_lt l hp.pos
  have hxl : h_step_43829 = x (l % p) := by
    apply hinj
    rw [← h_step_14039, ← hx' (l % p) (Finset.mem_Ico.mpr ⟨h_step_7035, hlt⟩)]
    rw [← hT, mod_addOrderOf_nsmul]
  have hx1 : x₁ = x 1 := by
    apply hinj
    rw [← hx₁, ← hx' 1 (Finset.mem_Ico.mpr ⟨le_rfl, hp1⟩), one_nsmul]
  have hl : (l • T₀).xRep 0 = aux_sym_6330 j₀ θ (T₀.xRep 0) := by
    have e1 := hc (l % p) (Finset.mem_Ico.mpr ⟨h_step_7035, hlt⟩)
    have e2 := hc 1 (Finset.mem_Ico.mpr ⟨le_rfl, hp1⟩)
    rw [← hxl] at e1
    rw [← hx1, one_nsmul] at e2
    rw [← hT₀, mod_addOrderOf_nsmul] at e1
    rw [← e1, ← e2]
    exact h_step_47203
  obtain ⟨θ', h_step_49023⟩ := h_step_27559 K p j₀ a b l θ T₀ hp aux_sym_8215 h_step_38998 hT₀ hl
  rcases h_step_38998.1 with ⟨hj, hθ, hab, _⟩ | ⟨hj, hθ, hab, _⟩
  · subst hj
    have h_step_19382 : θ' ^ 2 + 1 = 0 ∧ (weierstrassDef_74 (aux_sym_4300 1728 (0 : K)) p T₀).c₄ =
        ((a : K) + b * θ') ^ 4 * 1296 ∧ (weierstrassDef_74 (aux_sym_4300 1728 (0 : K)) p T₀).c₆ = 0 := by
      rcases h_step_49023 with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · norm_num at h
    obtain ⟨h_step_23956, h_step_8279, h_step_46974⟩ := h_step_19382
    have h1 : (weierstrassLaurentDef K 1728).a₁ = 0 := by simp [weierstrassLaurentDef, aux_sym_4300]
    have h2 : (weierstrassLaurentDef K 1728).a₂ = 0 := by simp [weierstrassLaurentDef, aux_sym_4300]
    have h3 : (weierstrassLaurentDef K 1728).a₃ = 0 := by simp [weierstrassLaurentDef, aux_sym_4300]
    have hA : (weierstrassLaurentDef K 1728).a₄ =
        HahnSeries.ofPowerSeries ℤ K (PowerSeries.C (-27 : K)) := by
      rw [HahnSeries.ofPowerSeries_C, map_neg, map_ofNat]
      simp [weierstrassLaurentDef, aux_sym_4300]
    have hB : (weierstrassLaurentDef K 1728).a₆ =
        HahnSeries.ofPowerSeries ℤ K (PowerSeries.C (-54 : K) * PowerSeries.X) := by
      rw [map_mul, HahnSeries.ofPowerSeries_X, HahnSeries.ofPowerSeries_C, map_neg, map_ofNat]
      simp [weierstrassLaurentDef, aux_sym_4300]
    have h_step_8017 : PowerSeries.derivative (R := K) (PowerSeries.C (-27 : K)) = 0 :=
      PowerSeries.derivative_C
    have h_step_33835 : PowerSeries.derivative (R := K) (PowerSeries.C (-54 : K) * PowerSeries.X) =
        PowerSeries.C (-54 : K) := by
      rw [Derivation.leibniz, PowerSeries.derivative_C]
      simp [PowerSeries.derivative_X]
    have h_step_43856 : 4 * PowerSeries.C (-27 : K) ^ 3 + 27 * (PowerSeries.C (-54 : K) * PowerSeries.X) ^ 2
        ≠ 0 := by
      intro h
      have h' := congrArg (PowerSeries.constantCoeff (R := K)) h
      simp only [map_add, map_mul, map_pow, map_ofNat, map_zero,
        PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X] at h'
      norm_num at h'
    have h_step_52490 : 2 * PowerSeries.C (-27 : K) *
        PowerSeries.derivative (R := K) (PowerSeries.C (-54 : K) * PowerSeries.X) -
        3 * (PowerSeries.C (-54 : K) * PowerSeries.X) *
          PowerSeries.derivative (R := K) (PowerSeries.C (-27 : K)) ≠ 0 := by
      rw [h_step_8017, h_step_33835]
      intro h
      have h' := congrArg (PowerSeries.constantCoeff (R := K)) h
      simp only [map_mul, map_sub, map_ofNat, map_zero,
        PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X] at h'
      norm_num at h'
    have aux_sym_7350 := power_series_of_weierstrass_laurent_lem h_step_37208 h_step_45425 h_step_55103 h_step_38767 h_step_16340 h_step_15384 h_step_51990 (weierstrassLaurentDef K 1728)
      _ _ p T x h1 h2 h3 hA hB hp aux_sym_8215 hT hx' h_step_43856 h_step_52490
    rw [h_step_8017, h_step_33835] at aux_sym_7350
    have aux_sym_8671 := congrArg (PowerSeries.constantCoeff (R := K)) aux_sym_7350
    simp only [map_mul, map_sub, map_add, map_pow, map_natCast, map_ofNat, map_zero,
      power_series_coeff_eq_lem_6, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X] at aux_sym_8671
    set aux_sym_6438 := PowerSeries.constantCoeff (R := K) (finsetSumDef_87 (PowerSeries.C (-27 : K)) p x) with h_step_25457
    set aux_sym_4226 := PowerSeries.constantCoeff (R := K)
      (finsetSumDef_24 (PowerSeries.C (-27 : K)) (PowerSeries.C (-54 : K) * PowerSeries.X) p x) with h_step_13715
    have aux_sym_1323 : (weierstrassDef_74 (aux_sym_4300 1728 (0 : K)) p T₀).a₁ = 0 := by
      simp [weierstrassDef_74, aux_sym_4300]
    have aux_sym_1492 : (weierstrassDef_74 (aux_sym_4300 1728 (0 : K)) p T₀).a₂ = 0 := by
      simp [weierstrassDef_74, aux_sym_4300]
    have aux_sym_4257 : (weierstrassDef_74 (aux_sym_4300 1728 (0 : K)) p T₀).a₃ = 0 := by
      simp [weierstrassDef_74, aux_sym_4300]
    have h_step_28590 : aux_sym_6438 = (weierstrassDef_74 (aux_sym_4300 1728 (0 : K)) p T₀).a₄ := by
      rw [h_step_25457, eq_of_ring_hom_lem_455 (PowerSeries.constantCoeff (R := K)), eq_of_finset_lem_177 _ p hc,
        eq_of_weierstrass_lem_99 _ p T₀ (by simp [aux_sym_4300]) (by simp [aux_sym_4300])
          (by simp [aux_sym_4300])]
      simp [aux_sym_4300]
    have h_step_54368 : aux_sym_4226 = (weierstrassDef_74 (aux_sym_4300 1728 (0 : K)) p T₀).a₆ := by
      rw [h_step_13715, eq_of_ring_hom_lem_111 (PowerSeries.constantCoeff (R := K)), eq_of_finset_lem_380 _ _ p hc,
        eq_of_weierstrass_lem_63 _ p T₀ (by simp [aux_sym_4300]) (by simp [aux_sym_4300])
          (by simp [aux_sym_4300])]
      simp [aux_sym_4300]
    have hκ : (a : K) + b * θ' ≠ 0 := by
      intro h0
      have e : ((p : ℤ) : K) = 0 := by
        rw [← hab]
        push_cast
        have ha : (a : K) = -(b * θ') := by linear_combination h0
        rw [ha]
        linear_combination (b : K) ^ 2 * h_step_23956
      exact (Nat.cast_ne_zero.mpr hp.ne_zero) (by exact_mod_cast e)
    have ha4 : -48 * aux_sym_6438 = ((a : K) + b * θ') ^ 4 * 1296 := by
      rw [h_step_28590, ← eq_of_weierstrass_lem_32 _ aux_sym_1323 aux_sym_1492 aux_sym_4257]
      exact h_step_8279
    have h_step_30527 : aux_sym_6438 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at ha4
      exact pow_ne_zero 4 hκ (by linear_combination -ha4 / 1296)
    have h_step_30172 : aux_sym_4226 = 0 := by
      have e : -864 * aux_sym_4226 = 0 := by rw [h_step_54368, ← eq_of_weierstrass_lem_39 _ aux_sym_1323 aux_sym_1492 aux_sym_4257]; exact h_step_46974
      linear_combination -e / 864
    rw [h_step_30172] at aux_sym_8671
    refine ⟨PowerSeries.C (-48 : K) * finsetSumDef_87 (PowerSeries.C (-27 : K)) p x,
      PowerSeries.C (-864 : K) *
        finsetSumDef_24 (PowerSeries.C (-27 : K)) (PowerSeries.C (-54 : K) * PowerSeries.X) p x,
      ?_, ?_, fun _ => ?_, fun h => by norm_num at h⟩
    · rw [eq_of_weierstrass_lem_32 (weierstrassDef_74 _ p T) h1 h2 h3, eq_of_weierstrass_lem_99 _ p T h1 h2 h3, hA,
        eq_of_finset_lem_177 _ p hx',
        ← eq_of_ring_hom_lem_455, map_mul, HahnSeries.ofPowerSeries_C]
      congr 1
      rw [map_neg, map_ofNat]
    · rw [eq_of_weierstrass_lem_39 (weierstrassDef_74 _ p T) h1 h2 h3, eq_of_weierstrass_lem_63 _ p T h1 h2 h3, hA, hB,
        eq_of_finset_lem_380 _ _ p hx', ← eq_of_ring_hom_lem_111, map_mul, HahnSeries.ofPowerSeries_C]
      congr 1
      rw [map_neg, map_ofNat]
    · rw [PowerSeries.coeff_C_mul, map_mul, PowerSeries.constantCoeff_C, ← h_step_25457]
      apply mul_left_cancel₀ h_step_30527
      linear_combination 9216 * aux_sym_8671
  · subst hj
    have h_step_19382 : θ' ^ 2 + θ' + 1 = 0 ∧ (weierstrassDef_74 (aux_sym_4300 0 (0 : K)) p T₀).c₄ = 0 ∧
        (weierstrassDef_74 (aux_sym_4300 0 (0 : K)) p T₀).c₆ = ((a : K) + b * θ') ^ 6 * 46656 := by
      rcases h_step_49023 with ⟨h, _⟩ | ⟨_, h⟩
      · norm_num at h
      · exact h
    obtain ⟨h_step_23956, h_step_8279, h_step_46974⟩ := h_step_19382
    have h1 : (weierstrassLaurentDef K 0).a₁ = 0 := by simp [weierstrassLaurentDef, aux_sym_4300]
    have h2 : (weierstrassLaurentDef K 0).a₂ = 0 := by simp [weierstrassLaurentDef, aux_sym_4300]
    have h3 : (weierstrassLaurentDef K 0).a₃ = 0 := by simp [weierstrassLaurentDef, aux_sym_4300]
    have hA : (weierstrassLaurentDef K 0).a₄ =
        HahnSeries.ofPowerSeries ℤ K (PowerSeries.C (-27 : K) * PowerSeries.X) := by
      rw [map_mul, HahnSeries.ofPowerSeries_X, HahnSeries.ofPowerSeries_C, map_neg, map_ofNat]
      simp [weierstrassLaurentDef, aux_sym_4300]
    have hB : (weierstrassLaurentDef K 0).a₆ =
        HahnSeries.ofPowerSeries ℤ K (PowerSeries.C (-54 : K)) := by
      rw [HahnSeries.ofPowerSeries_C, map_neg, map_ofNat]
      simp [weierstrassLaurentDef, aux_sym_4300]
    have h_step_8017 : PowerSeries.derivative (R := K) (PowerSeries.C (-27 : K) * PowerSeries.X) =
        PowerSeries.C (-27 : K) := by
      rw [Derivation.leibniz, PowerSeries.derivative_C]
      simp [PowerSeries.derivative_X]
    have h_step_33835 : PowerSeries.derivative (R := K) (PowerSeries.C (-54 : K)) = 0 :=
      PowerSeries.derivative_C
    have h_step_43856 : 4 * (PowerSeries.C (-27 : K) * PowerSeries.X) ^ 3 + 27 * PowerSeries.C (-54 : K) ^ 2
        ≠ 0 := by
      intro h
      have h' := congrArg (PowerSeries.constantCoeff (R := K)) h
      simp only [map_add, map_mul, map_pow, map_ofNat, map_zero,
        PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X] at h'
      norm_num at h'
    have h_step_52490 : 2 * (PowerSeries.C (-27 : K) * PowerSeries.X) *
        PowerSeries.derivative (R := K) (PowerSeries.C (-54 : K)) -
        3 * PowerSeries.C (-54 : K) *
          PowerSeries.derivative (R := K) (PowerSeries.C (-27 : K) * PowerSeries.X) ≠ 0 := by
      rw [h_step_8017, h_step_33835]
      intro h
      have h' := congrArg (PowerSeries.constantCoeff (R := K)) h
      simp only [map_mul, map_sub, map_ofNat, map_zero,
        PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X] at h'
      norm_num at h'
    have aux_sym_7350 := power_series_of_weierstrass_laurent_lem h_step_37208 h_step_45425 h_step_55103 h_step_38767 h_step_16340 h_step_15384 h_step_51990 (weierstrassLaurentDef K 0)
      _ _ p T x h1 h2 h3 hA hB hp aux_sym_8215 hT hx' h_step_43856 h_step_52490
    rw [h_step_8017, h_step_33835] at aux_sym_7350
    have aux_sym_8671 := congrArg (PowerSeries.constantCoeff (R := K)) aux_sym_7350
    simp only [map_mul, map_sub, map_add, map_pow, map_natCast, map_ofNat, map_zero,
      power_series_coeff_eq_lem_6, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X] at aux_sym_8671
    set aux_sym_6438 := PowerSeries.constantCoeff (R := K)
      (finsetSumDef_87 (PowerSeries.C (-27 : K) * PowerSeries.X) p x) with h_step_25457
    set aux_sym_4226 := PowerSeries.constantCoeff (R := K)
      (finsetSumDef_24 (PowerSeries.C (-27 : K) * PowerSeries.X) (PowerSeries.C (-54 : K)) p x) with h_step_13715
    have aux_sym_1323 : (weierstrassDef_74 (aux_sym_4300 0 (0 : K)) p T₀).a₁ = 0 := by
      simp [weierstrassDef_74, aux_sym_4300]
    have aux_sym_1492 : (weierstrassDef_74 (aux_sym_4300 0 (0 : K)) p T₀).a₂ = 0 := by
      simp [weierstrassDef_74, aux_sym_4300]
    have aux_sym_4257 : (weierstrassDef_74 (aux_sym_4300 0 (0 : K)) p T₀).a₃ = 0 := by
      simp [weierstrassDef_74, aux_sym_4300]
    have h_step_28590 : aux_sym_6438 = (weierstrassDef_74 (aux_sym_4300 0 (0 : K)) p T₀).a₄ := by
      rw [h_step_25457, eq_of_ring_hom_lem_455 (PowerSeries.constantCoeff (R := K)), eq_of_finset_lem_177 _ p hc,
        eq_of_weierstrass_lem_99 _ p T₀ (by simp [aux_sym_4300]) (by simp [aux_sym_4300])
          (by simp [aux_sym_4300])]
      simp [aux_sym_4300]
    have h_step_54368 : aux_sym_4226 = (weierstrassDef_74 (aux_sym_4300 0 (0 : K)) p T₀).a₆ := by
      rw [h_step_13715, eq_of_ring_hom_lem_111 (PowerSeries.constantCoeff (R := K)), eq_of_finset_lem_380 _ _ p hc,
        eq_of_weierstrass_lem_63 _ p T₀ (by simp [aux_sym_4300]) (by simp [aux_sym_4300])
          (by simp [aux_sym_4300])]
      simp [aux_sym_4300]
    have hκ : (a : K) + b * θ' ≠ 0 := by
      intro h0
      have e : ((p : ℤ) : K) = 0 := by
        rw [← hab]
        push_cast
        have ha : (a : K) = -(b * θ') := by linear_combination h0
        rw [ha]
        linear_combination (b : K) ^ 2 * h_step_23956
      exact (Nat.cast_ne_zero.mpr hp.ne_zero) (by exact_mod_cast e)
    have h_step_30172 : -864 * aux_sym_4226 = ((a : K) + b * θ') ^ 6 * 46656 := by
      rw [h_step_54368, ← eq_of_weierstrass_lem_39 _ aux_sym_1323 aux_sym_1492 aux_sym_4257]
      exact h_step_46974
    have h_step_23033 : aux_sym_4226 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h_step_30172
      exact pow_ne_zero 6 hκ (by linear_combination -h_step_30172 / 46656)
    have ha4 : aux_sym_6438 = 0 := by
      have e : -48 * aux_sym_6438 = 0 := by rw [h_step_28590, ← eq_of_weierstrass_lem_32 _ aux_sym_1323 aux_sym_1492 aux_sym_4257]; exact h_step_8279
      linear_combination -e / 48
    rw [ha4] at aux_sym_8671
    refine ⟨PowerSeries.C (-48 : K) * finsetSumDef_87 (PowerSeries.C (-27 : K) * PowerSeries.X) p x,
      PowerSeries.C (-864 : K) *
        finsetSumDef_24 (PowerSeries.C (-27 : K) * PowerSeries.X) (PowerSeries.C (-54 : K)) p x,
      ?_, ?_, fun h => by norm_num at h, fun _ => ?_⟩
    · rw [eq_of_weierstrass_lem_32 (weierstrassDef_74 _ p T) h1 h2 h3, eq_of_weierstrass_lem_99 _ p T h1 h2 h3, hA,
        eq_of_finset_lem_177 _ p hx', ← eq_of_ring_hom_lem_455, map_mul, HahnSeries.ofPowerSeries_C]
      congr 1
      rw [map_neg, map_ofNat]
    · rw [eq_of_weierstrass_lem_39 (weierstrassDef_74 _ p T) h1 h2 h3, eq_of_weierstrass_lem_63 _ p T h1 h2 h3, hA, hB,
        eq_of_finset_lem_380 _ _ p hx', ← eq_of_ring_hom_lem_111, map_mul, HahnSeries.ofPowerSeries_C]
      congr 1
      rw [map_neg, map_ofNat]
    · rw [PowerSeries.coeff_C_mul, map_mul, PowerSeries.constantCoeff_C, ← h_step_13715]
      apply mul_left_cancel₀ h_step_23033
      linear_combination (256 / 27) * aux_sym_8671


end AuxNs3019
