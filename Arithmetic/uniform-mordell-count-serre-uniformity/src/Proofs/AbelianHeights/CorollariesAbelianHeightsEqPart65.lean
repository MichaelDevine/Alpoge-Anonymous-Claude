module
public import Proofs.AbelianHeights.CorollariesAbelianHeights358

@[expose] public section

namespace Corollaries

open IsDedekindDomain NumberField WeierstrassCurve Polynomial
open scoped Classical

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private lemma abelian_heights_eq_lem_2 {Γ : Type} [LinearOrderedCommMonoidWithZero Γ] {a b : Γ}
    (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) : a = 1 :=
  le_antisymm ha (h ▸ mul_le_of_le_one_right' hb)

private lemma val_le_of_prime_spectrum_lem_56 (n : ℤ) : w.valuation L (n : L) ≤ 1 := by
  rw [← map_intCast (algebraMap (𝓞 L) L) n]
  exact w.valuation_le_one _

private lemma val_eq_lem_50 {p : ℕ} (h : w.valuation L (6 * p : L) = 1) :
    w.valuation L 2 = 1 ∧ w.valuation L 3 = 1 ∧ w.valuation L 6 = 1 ∧ w.valuation L 12 = 1 ∧
      w.valuation L (p : L) = 1 := by
  have h2 : w.valuation L 2 ≤ 1 := by simpa using val_le_of_prime_spectrum_lem_56 w 2
  have h3 : w.valuation L 3 ≤ 1 := by simpa using val_le_of_prime_spectrum_lem_56 w 3
  have hp : w.valuation L (p : L) ≤ 1 := by simpa using val_le_of_prime_spectrum_lem_56 w p
  have core_arithmetic_eq_lem_23628 : w.valuation L 6 = w.valuation L 2 * w.valuation L 3 := by
    rw [← map_mul]; norm_num
  rw [map_mul, core_arithmetic_eq_lem_23628] at h
  have h23 : w.valuation L 2 * w.valuation L 3 = 1 :=
    abelian_heights_eq_lem_2 (mul_le_one' h2 h3) hp h
  have e2 := abelian_heights_eq_lem_2 h2 h3 h23
  have matrix_linear_eq_lem_9940 := abelian_heights_eq_lem_2 h3 h2 (by rw [mul_comm]; exact h23)
  have tensor_liouville_eq_lem := abelian_heights_eq_lem_2 hp (mul_le_one' h2 h3) (by rw [mul_comm]; exact h)
  refine ⟨e2, matrix_linear_eq_lem_9940, by rw [core_arithmetic_eq_lem_23628, e2, matrix_linear_eq_lem_9940, one_mul], ?_, tensor_liouville_eq_lem⟩
  rw [show (12 : L) = 2 * 2 * 3 by norm_num, map_mul, map_mul, e2, matrix_linear_eq_lem_9940, one_mul, one_mul]

omit [NumberField L] in
private lemma abelian_heights_eq_lem_1518 {W : WeierstrassCurve L} (P : W.toAffine.Point) (hP : P ≠ 0) :
    ∃ (x y : L) (h : W.toAffine.Nonsingular x y), P = Affine.Point.some x y h := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h => exact ⟨x, y, h, rfl⟩

omit [NumberField L] in
private lemma abelian_heights_eq_lem_714 {W : WeierstrassCurve L} {P Q : W.toAffine.Point}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) : P = Q ∨ P = -Q := by
  obtain ⟨x₁, y₁, h₁, rfl⟩ := abelian_heights_eq_lem_1518 P hP
  obtain ⟨x₂, y₂, h₂, rfl⟩ := abelian_heights_eq_lem_1518 Q hQ
  apply Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep
  simp only [Affine.Point.xRep_some] at h ⊢
  simp only [Matrix.cons_val_zero] at h
  rw [h]

private lemma val_le_of_prime_lem_6 (hI : PrimeSpectrumPrimeValStruct14) {W : WeierstrassCurve L}
    (h_le_hyp_10234 : W.Δ ≠ 0) (hΔ : w.valuation L W.Δ = 1) (hc : w.valuation L (W.c₄ ^ 3) ≤ 1)
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) {p : ℕ} (hp : p.Prime)
    (h_step_hyp_16442 : w.valuation L (6 * p : L) = 1) {x y : L} (h : W.toAffine.Nonsingular x y)
    (hP : p • (Affine.Point.some x y h : W.toAffine.Point) = 0) :
    w.valuation L x ≤ 1 ∧ w.valuation L y ≤ 1 := by
  obtain ⟨h2, -, -, h12, -⟩ := val_eq_lem_50 w h_step_hyp_16442
  have hb₂ : W.b₂ = 0 := by simp [WeierstrassCurve.b₂, ha₁, ha₂]
  obtain ⟨hx, hy⟩ := hI L W w p x y h h_le_hyp_10234 hp h_step_hyp_16442 (hc.trans hΔ.ge) hP
  rw [hb₂, add_zero, hΔ, map_pow, pow_le_one_iff (by norm_num), map_mul, h12, one_mul] at hx
  rw [ha₁, ha₃, zero_mul, add_zero, add_zero, hΔ, map_pow, pow_le_one_iff (by norm_num), map_mul,
    h2, one_mul] at hy
  exact ⟨hx, hy⟩

private lemma abelian_heights_prop_of_prime_val_lem_2 (hI : PrimeSpectrumPrimeValStruct14) (matrix_eq_zero_lem_168 : PrimeSpectrumPrimeValStruct22)
    {W : WeierstrassCurve L} (h_le_hyp_10234 : W.Δ ≠ 0) (hΔ : w.valuation L W.Δ = 1)
    (hc : w.valuation L (W.c₄ ^ 3) ≤ 1) (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (h_eq_zero_hyp_52 : w.valuation L W.a₄ ≤ 1) {p : ℕ} (hp : p.Prime) (h_step_hyp_16442 : w.valuation L (6 * p : L) = 1)
    {x₁ y₁ x₂ y₂ : L} (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hP : p • (Affine.Point.some x₁ y₁ h₁ : W.toAffine.Point) = 0)
    (hQ : p • (Affine.Point.some x₂ y₂ h₂ : W.toAffine.Point) = 0)
    (hQP : (Affine.Point.some x₂ y₂ h₂ : W.toAffine.Point) ≠ Affine.Point.some x₁ y₁ h₁)
    (h_ne_hyp_334 : (Affine.Point.some x₂ y₂ h₂ : W.toAffine.Point) ≠ -Affine.Point.some x₁ y₁ h₁) :
    w.valuation L (x₁ - x₂) = 1 := by
  obtain ⟨h2, -, -, h12, -⟩ := val_eq_lem_50 w h_step_hyp_16442
  obtain ⟨hx₁, hy₁⟩ := val_le_of_prime_lem_6 w hI h_le_hyp_10234 hΔ hc ha₁ ha₂ ha₃ hp h_step_hyp_16442 h₁ hP
  obtain ⟨hx₂, hy₂⟩ := val_le_of_prime_lem_6 w hI h_le_hyp_10234 hΔ hc ha₁ ha₂ ha₃ hp h_step_hyp_16442 h₂ hQ
  refine le_antisymm ((w.valuation L).map_sub_le hx₁ hx₂) (not_lt.1 fun hlt => ?_)
  have e₁ := (Affine.equation_iff ..).1 h₁.1
  have e₂ := (Affine.equation_iff ..).1 h₂.1
  have key : (y₁ - y₂) * (y₁ + y₂) = (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₄) := by
    simp only [ha₁, ha₂, ha₃] at e₁ e₂
    linear_combination e₁ - e₂
  have h_prod_mem_hyp_4 : w.valuation L (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₄) ≤ 1 := by
    have s1 : w.valuation L (x₁ ^ 2) ≤ 1 := by rw [map_pow]; exact pow_le_one' hx₁ 2
    have s2 : w.valuation L (x₁ * x₂) ≤ 1 := by rw [map_mul]; exact mul_le_one' hx₁ hx₂
    have witt_subspace_eq_lem_2272 : w.valuation L (x₂ ^ 2) ≤ 1 := by rw [map_pow]; exact pow_le_one' hx₂ 2
    exact (w.valuation L).map_add_le ((w.valuation L).map_add_le
      ((w.valuation L).map_add_le s1 s2) witt_subspace_eq_lem_2272) h_eq_zero_hyp_52
  have h_step_hyp_47216 : w.valuation L (y₁ - y₂) * w.valuation L (y₁ + y₂) < 1 := by
    rw [← map_mul, key, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h_prod_mem_hyp_4) hlt
  have hx12 : w.valuation L ((12 * (x₁ - x₂)) ^ 6) < w.valuation L W.Δ := by
    rw [hΔ, map_pow, pow_lt_one_iff (by norm_num), map_mul, h12, one_mul]; exact hlt
  by_cases hd : w.valuation L (y₁ - y₂) < 1
  · obtain ⟨rfl, rfl⟩ := matrix_eq_zero_lem_168 L W w p x₁ y₁ x₂ y₂ h₁ h₂ h_le_hyp_10234 hp h_step_hyp_16442 (hc.trans hΔ.ge) hP hQ hx12
      (by rw [ha₁, zero_mul, add_zero, hΔ, map_pow, pow_lt_one_iff (by norm_num), map_mul, h2,
        one_mul]; exact hd)
    exact hQP rfl
  · have core_arithmetic_eq_lem_3242 : w.valuation L (y₁ - y₂) = 1 :=
      le_antisymm ((w.valuation L).map_sub_le hy₁ hy₂) (not_lt.1 hd)
    rw [core_arithmetic_eq_lem_3242, one_mul] at h_step_hyp_47216
    have hneg : W.toAffine.negY x₂ y₂ = -y₂ := by simp [Affine.negY, ha₁, ha₃]
    have h_le_hyp_4534 : p • (-Affine.Point.some x₂ y₂ h₂ : W.toAffine.Point) = 0 := by
      rw [smul_neg, hQ, neg_zero]
    rw [Affine.Point.neg_some] at h_le_hyp_4534
    obtain ⟨rfl, hy⟩ := matrix_eq_zero_lem_168 L W w p x₁ y₁ x₂ (W.toAffine.negY x₂ y₂) h₁ _ h_le_hyp_10234 hp h_step_hyp_16442
      (hc.trans hΔ.ge) hP h_le_hyp_4534 hx12
      (by rw [ha₁, zero_mul, add_zero, hΔ, map_pow, pow_lt_one_iff (by norm_num), map_mul, h2,
        one_mul, hneg, sub_neg_eq_add]; exact h_step_hyp_47216)
    have hPQ : (Affine.Point.some x₁ y₁ h₁ : W.toAffine.Point) = -Affine.Point.some x₁ y₂ h₂ := by
      rw [Affine.Point.neg_some]
      subst hy
      rfl
    exact h_ne_hyp_334 (by rw [hPQ, neg_neg])


private lemma val_prop_of_prime_lem_2 (hI : PrimeSpectrumPrimeValStruct14) (matrix_eq_zero_lem_168 : PrimeSpectrumPrimeValStruct22)
    {W : WeierstrassCurve L} (h_le_hyp_10234 : W.Δ ≠ 0) (hΔ : w.valuation L W.Δ = 1)
    (hc : w.valuation L (W.c₄ ^ 3) ≤ 1) (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (h_eq_zero_hyp_52 : w.valuation L W.a₄ ≤ 1) {p : ℕ} (hp : p.Prime) (h_step_hyp_16442 : w.valuation L (6 * p : L) = 1)
    {P Q : W.toAffine.Point} (hP0 : P ≠ 0) (h_ne_zero_hyp_604 : Q ≠ 0) (hP : p • P = 0) (hQ : p • Q = 0)
    (hQP : Q ≠ P) (h_ne_hyp_334 : Q ≠ -P) : w.valuation L (P.xRep 0 - Q.xRep 0) = 1 := by
  obtain ⟨x₁, y₁, h₁, rfl⟩ := abelian_heights_eq_lem_1518 P hP0
  obtain ⟨x₂, y₂, h₂, rfl⟩ := abelian_heights_eq_lem_1518 Q h_ne_zero_hyp_604
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero]
  exact abelian_heights_prop_of_prime_val_lem_2 w hI matrix_eq_zero_lem_168 h_le_hyp_10234 hΔ hc ha₁ ha₂ ha₃ h_eq_zero_hyp_52 hp h_step_hyp_16442 h₁ h₂ hP hQ hQP h_ne_hyp_334

private lemma abelian_heights_prop_of_prime_card_lem (hI : PrimeSpectrumPrimeValStruct14) (matrix_eq_zero_lem_168 : PrimeSpectrumPrimeValStruct22)
    (hR : AbelianHeightsStruct80) {W : WeierstrassCurve L} (h_le_hyp_10234 : W.Δ ≠ 0)
    (hΔ : w.valuation L W.Δ = 1) (hc : w.valuation L (W.c₄ ^ 3) ≤ 1) (ha₁ : W.a₁ = 0)
    (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (h_eq_zero_hyp_52 : w.valuation L W.a₄ ≤ 1) {p : ℕ} (hp : p.Prime)
    (h_step_hyp_16442 : w.valuation L (6 * p : L) = 1) (h5 : 5 ≤ p) (s : Finset W.toAffine.Point)
    (hs : s.card = p ^ 2) (mvpoly_poly_submodule_exists_lem_6 : ∀ Q ∈ s, p • Q = 0) {P : W.toAffine.Point} (hP0 : P ≠ 0)
    (hP : p • P = 0) : w.valuation L ((W.preΨ p).derivative.eval (P.xRep 0)) = 1 := by
  obtain ⟨-, -, -, -, h_step_hyp_45388⟩ := val_eq_lem_50 w h_step_hyp_16442
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hpL : ((p : ℤ) : L) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h_step_hyp_58898 : (p : L) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h_not_hyp_50 : ¬ Even (p : ℤ) := Int.not_even_iff_odd.2 ((Int.odd_coe_nat p).2 hodd)
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ Q : W.toAffine.Point, Q ≠ 0 → p • Q = 0 → (W.preΨ p).IsRoot (Q.xRep 0) :=
    fun Q h_ne_zero_hyp_604 hQ => (hR L W Q p h_le_hyp_10234 hodd h_step_hyp_58898 h_ne_zero_hyp_604).1 hQ
  have core_arithmetic_eq_zero_lem_46 : W.preΨ p ≠ 0 := W.preΨ_ne_zero hpL
  have IsPolyCoeffNatDegLePred6 : (W.preΨ p).natDegree = (p ^ 2 - 1) / 2 := by
    rw [W.natDegree_preΨ hpL]
    simp [h_not_hyp_50]
  have hlc : (W.preΨ p).leadingCoeff = p := by
    rw [W.leadingCoeff_preΨ hpL]
    simp [h_not_hyp_50]
  set t := s.erase 0 with ht
  set xs := t.image (fun Q => Q.xRep 0) with hxs
  have hmem : ∀ a ∈ xs, ∃ Q ∈ t, Q ≠ 0 ∧ p • Q = 0 ∧ Q.xRep 0 = a := by
    intro a ha
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 ha
    exact ⟨Q, hQ, Finset.ne_of_mem_erase hQ, mvpoly_poly_submodule_exists_lem_6 Q (Finset.mem_of_mem_erase hQ), rfl⟩
  have hsub : xs.val ≤ (W.preΨ p).roots := by
    refine (Multiset.le_iff_subset xs.nodup).2 fun a ha => ?_
    obtain ⟨Q, -, h_ne_zero_hyp_604, hQ, rfl⟩ := hmem a ha
    exact (mem_roots core_arithmetic_eq_zero_lem_46).2 (witt_subspace_prop_of_mvpoly_poly_lem_138 Q h_ne_zero_hyp_604 hQ)
  have h_step_hyp_26934 : ∀ b ∈ xs, (t.filter fun Q => Q.xRep 0 = b).card ≤ 2 := by
    intro b hb
    obtain ⟨Q₀, -, h_ne_zero_hyp_1296, -, rfl⟩ := hmem b hb
    calc (t.filter fun Q => Q.xRep 0 = Q₀.xRep 0).card ≤ ({Q₀, -Q₀} : Finset _).card := by
          refine Finset.card_le_card fun Q hQ => ?_
          rw [Finset.mem_filter] at hQ
          rcases abelian_heights_eq_lem_714 (Finset.ne_of_mem_erase hQ.1) h_ne_zero_hyp_1296 hQ.2 with h | h <;>
            simp [h]
      _ ≤ 2 := Finset.card_le_two
  have hcard : t.card ≤ 2 * xs.card := Finset.card_le_mul_card_image t 2 h_step_hyp_26934
  have core_arithmetic_eq_lem_1284 : s.card - 1 ≤ t.card := Finset.pred_card_le_card_erase
  have hle : xs.card ≤ (W.preΨ p).natDegree :=
    (Multiset.card_le_card hsub).trans (card_roots' _)
  have h_card_hyp_144 : xs.card = (W.preΨ p).natDegree := by omega
  have heq : (W.preΨ p).roots = xs.val :=
    (Multiset.eq_of_le_of_card_le hsub (by
      change Multiset.card (W.preΨ p).roots ≤ xs.card
      exact (card_roots' _).trans h_card_hyp_144.ge)).symm
  have mvpoly_poly_tot_deg_le_lem_206 : W.preΨ p = C (p : L) * ∏ b ∈ xs, (X - C b) := by
    have h := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := W.preΨ p)
      (by rw [heq]; exact h_card_hyp_144)
    rw [heq, hlc] at h
    rw [Finset.prod_eq_multiset_prod]
    exact h.symm
  have ha : P.xRep 0 ∈ xs := by
    rw [← Finset.mem_val, ← heq]
    exact (mem_roots core_arithmetic_eq_zero_lem_46).2 (witt_subspace_prop_of_mvpoly_poly_lem_138 P hP0 hP)
  have hderiv : (W.preΨ p).derivative.eval (P.xRep 0) =
      p * ∏ b ∈ xs.erase (P.xRep 0), (P.xRep 0 - b) := by
    rw [mvpoly_poly_tot_deg_le_lem_206, ← Finset.mul_prod_erase xs (fun b => X - C b) ha]
    simp [derivative_mul, eval_prod]
  rw [hderiv, map_mul, h_step_hyp_45388, one_mul, map_prod]
  refine Finset.prod_eq_one fun b hb => ?_
  obtain ⟨hba, hb⟩ := Finset.mem_erase.1 hb
  obtain ⟨Q, -, h_ne_zero_hyp_604, hQ, rfl⟩ := hmem b hb
  exact val_prop_of_prime_lem_2 w hI matrix_eq_zero_lem_168 h_le_hyp_10234 hΔ hc ha₁ ha₂ ha₃ h_eq_zero_hyp_52 hp h_step_hyp_16442 hP0 h_ne_zero_hyp_604 hP hQ
    (fun h => hba (by rw [h])) (fun h => hba (by rw [h, Affine.Point.xRep_neg]))

omit [NumberField L] in
private lemma abelian_heights_eq_zero_lem_50 (j₀ : ℤ) :
    (abelianHeightsDef_358 j₀ (0 : L)).a₁ = 0 ∧ (abelianHeightsDef_358 j₀ (0 : L)).a₂ = 0 ∧
      (abelianHeightsDef_358 j₀ (0 : L)).a₃ = 0 ∧
      ((abelianHeightsDef_358 j₀ (0 : L)).a₄ = -27 ∨ (abelianHeightsDef_358 j₀ (0 : L)).a₄ = 0) ∧
      ((abelianHeightsDef_358 j₀ (0 : L)).Δ = 6 ^ 6 * 3 ^ 3 ∨ (abelianHeightsDef_358 j₀ (0 : L)).Δ = -(6 ^ 6 * 3 ^ 3)) ∧
      ((abelianHeightsDef_358 j₀ (0 : L)).c₄ = 1296 ∨ (abelianHeightsDef_358 j₀ (0 : L)).c₄ = 0) := by
  unfold abelianHeightsDef_358
  split_ifs
  · refine ⟨rfl, rfl, rfl, .inl rfl, .inl ?_, .inl ?_⟩ <;>
      norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈, WeierstrassCurve.c₄]
  · refine ⟨rfl, rfl, rfl, .inr (by simp), .inr ?_, .inr ?_⟩ <;>
      norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈, WeierstrassCurve.c₄]

theorem abelian_heights_eq_lem_214 : IsAbelianHeightsEqPred810 := by
  intro hI matrix_eq_zero_lem_168 hR L _ _ w j₀ p s _ hp h5 h_step_hyp_16442 hs mvpoly_poly_submodule_exists_lem_6 P Q hP hQ hP0
  obtain ⟨ha₁, ha₂, ha₃, h_eq_zero_hyp_52, hΔ, hc₄⟩ := abelian_heights_eq_zero_lem_50 (L := L) j₀
  obtain ⟨-, h3, core_arithmetic_eq_lem_23628, -, -⟩ := val_eq_lem_50 w h_step_hyp_16442
  have h_le_hyp_10234 : (abelianHeightsDef_358 j₀ (0 : L)).Δ ≠ 0 := by rcases hΔ with h | h <;> rw [h] <;> norm_num
  have h_step_hyp_44362 : w.valuation L (abelianHeightsDef_358 j₀ (0 : L)).Δ = 1 := by
    rcases hΔ with h | h <;> simp [h, map_mul, map_pow, core_arithmetic_eq_lem_23628, h3]
  have h_exp_le_hyp_16 : w.valuation L ((abelianHeightsDef_358 j₀ (0 : L)).c₄ ^ 3) ≤ 1 := by
    rcases hc₄ with h | h <;> rw [h]
    · rw [map_pow]; exact pow_le_one' (by simpa using val_le_of_prime_spectrum_lem_56 w 1296) 3
    · simp
  have h_val_hyp_318 : w.valuation L (abelianHeightsDef_358 j₀ (0 : L)).a₄ ≤ 1 := by
    rcases h_eq_zero_hyp_52 with h | h <;> rw [h]
    · rw [Valuation.map_neg]; simpa using val_le_of_prime_spectrum_lem_56 w 27
    · simp
  refine ⟨?_, abelian_heights_prop_of_prime_card_lem w hI matrix_eq_zero_lem_168 hR h_le_hyp_10234 h_step_hyp_44362 h_exp_le_hyp_16 ha₁ ha₂ ha₃ h_val_hyp_318 hp h_step_hyp_16442 h5 s hs mvpoly_poly_submodule_exists_lem_6 hP0 hP,
    fun h_ne_zero_hyp_604 hQP h_ne_hyp_334 => val_prop_of_prime_lem_2 w hI matrix_eq_zero_lem_168 h_le_hyp_10234 h_step_hyp_44362 h_exp_le_hyp_16 ha₁ ha₂ ha₃ h_val_hyp_318 hp h_step_hyp_16442 hP0 h_ne_zero_hyp_604 hP hQ
      hQP h_ne_hyp_334⟩
  obtain ⟨x, y, h, rfl⟩ := abelian_heights_eq_lem_1518 P hP0
  simpa using (val_le_of_prime_lem_6 w hI h_le_hyp_10234 h_step_hyp_44362 h_exp_le_hyp_16 ha₁ ha₂ ha₃ hp h_step_hyp_16442 h hP).1

end Corollaries
