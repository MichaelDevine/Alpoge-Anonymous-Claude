module
public import Proofs.Weierstrass.WeierstrassNumberFieldPoly14

@[expose] public section

namespace AuxNs3019

open IsDedekindDomain NumberField WeierstrassCurve Polynomial
open scoped Classical

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private lemma aux_eq_lem_26 {Γ : Type} [LinearOrderedCommMonoidWithZero Γ] {a b : Γ}
    (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) : a = 1 :=
  le_antisymm ha (h ▸ mul_le_of_le_one_right' hb)

private lemma aux_le_lem_9178 (n : ℤ) : w.valuation L (n : L) ≤ 1 := by
  rw [← map_intCast (algebraMap (𝓞 L) L) n]
  exact w.valuation_le_one _

private lemma aux_eq_lem_1713 {p : ℕ} (h : w.valuation L (6 * p : L) = 1) :
    w.valuation L 2 = 1 ∧ w.valuation L 3 = 1 ∧ w.valuation L 6 = 1 ∧ w.valuation L 12 = 1 ∧
      w.valuation L (p : L) = 1 := by
  have h2 : w.valuation L 2 ≤ 1 := by simpa using aux_le_lem_9178 w 2
  have h3 : w.valuation L 3 ≤ 1 := by simpa using aux_le_lem_9178 w 3
  have hp : w.valuation L (p : L) ≤ 1 := by simpa using aux_le_lem_9178 w p
  have aux_sym_10106 : w.valuation L 6 = w.valuation L 2 * w.valuation L 3 := by
    rw [← map_mul]; norm_num
  rw [map_mul, aux_sym_10106] at h
  have h23 : w.valuation L 2 * w.valuation L 3 = 1 :=
    aux_eq_lem_26 (mul_le_one' h2 h3) hp h
  have e2 := aux_eq_lem_26 h2 h3 h23
  have aux_sym_7858 := aux_eq_lem_26 h3 h2 (by rw [mul_comm]; exact h23)
  have aux_sym_2 := aux_eq_lem_26 hp (mul_le_one' h2 h3) (by rw [mul_comm]; exact h)
  refine ⟨e2, aux_sym_7858, by rw [aux_sym_10106, e2, aux_sym_7858, one_mul], ?_, aux_sym_2⟩
  rw [show (12 : L) = 2 * 2 * 3 by norm_num, map_mul, map_mul, e2, aux_sym_7858, one_mul, one_mul]

omit [NumberField L] in
private lemma eq_of_weierstrass_lem_51 {W : WeierstrassCurve L} (P : W.toAffine.Point) (hP : P ≠ 0) :
    ∃ (x y : L) (h : W.toAffine.Nonsingular x y), P = Affine.Point.some x y h := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h => exact ⟨x, y, h, rfl⟩

omit [NumberField L] in
private lemma aux_sym_2586 {W : WeierstrassCurve L} {P Q : W.toAffine.Point}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) : P = Q ∨ P = -Q := by
  obtain ⟨x₁, y₁, h₁, rfl⟩ := eq_of_weierstrass_lem_51 P hP
  obtain ⟨x₂, y₂, h₂, rfl⟩ := eq_of_weierstrass_lem_51 Q hQ
  apply Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep
  simp only [Affine.Point.xRep_some] at h ⊢
  simp only [Matrix.cons_val_zero] at h
  rw [h]

private lemma le_of_weierstrass_prime_lem_2 (hI : weierstrassNumberFieldPrimeDef_10) {W : WeierstrassCurve L}
    (h_step_36501 : W.Δ ≠ 0) (hΔ : w.valuation L W.Δ = 1) (hc : w.valuation L (W.c₄ ^ 3) ≤ 1)
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) {p : ℕ} (hp : p.Prime)
    (h_step_14477 : w.valuation L (6 * p : L) = 1) {x y : L} (h : W.toAffine.Nonsingular x y)
    (hP : p • (Affine.Point.some x y h : W.toAffine.Point) = 0) :
    w.valuation L x ≤ 1 ∧ w.valuation L y ≤ 1 := by
  obtain ⟨h2, -, -, h12, -⟩ := aux_eq_lem_1713 w h_step_14477
  have hb₂ : W.b₂ = 0 := by simp [WeierstrassCurve.b₂, ha₁, ha₂]
  obtain ⟨hx, hy⟩ := hI L W w p x y h h_step_36501 hp h_step_14477 (hc.trans hΔ.ge) hP
  rw [hb₂, add_zero, hΔ, map_pow, pow_le_one_iff (by norm_num), map_mul, h12, one_mul] at hx
  rw [ha₁, ha₃, zero_mul, add_zero, add_zero, hΔ, map_pow, pow_le_one_iff (by norm_num), map_mul,
    h2, one_mul] at hy
  exact ⟨hx, hy⟩

private lemma eq_of_weierstrass_prime_lem_5 (hI : weierstrassNumberFieldPrimeDef_10) (aux_sym_5952 : weierstrassNumberFieldPrimeDef_16)
    {W : WeierstrassCurve L} (h_step_36501 : W.Δ ≠ 0) (hΔ : w.valuation L W.Δ = 1)
    (hc : w.valuation L (W.c₄ ^ 3) ≤ 1) (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (h_step_19746 : w.valuation L W.a₄ ≤ 1) {p : ℕ} (hp : p.Prime) (h_step_14477 : w.valuation L (6 * p : L) = 1)
    {x₁ y₁ x₂ y₂ : L} (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hP : p • (Affine.Point.some x₁ y₁ h₁ : W.toAffine.Point) = 0)
    (hQ : p • (Affine.Point.some x₂ y₂ h₂ : W.toAffine.Point) = 0)
    (hQP : (Affine.Point.some x₂ y₂ h₂ : W.toAffine.Point) ≠ Affine.Point.some x₁ y₁ h₁)
    (h_step_40650 : (Affine.Point.some x₂ y₂ h₂ : W.toAffine.Point) ≠ -Affine.Point.some x₁ y₁ h₁) :
    w.valuation L (x₁ - x₂) = 1 := by
  obtain ⟨h2, -, -, h12, -⟩ := aux_eq_lem_1713 w h_step_14477
  obtain ⟨hx₁, hy₁⟩ := le_of_weierstrass_prime_lem_2 w hI h_step_36501 hΔ hc ha₁ ha₂ ha₃ hp h_step_14477 h₁ hP
  obtain ⟨hx₂, hy₂⟩ := le_of_weierstrass_prime_lem_2 w hI h_step_36501 hΔ hc ha₁ ha₂ ha₃ hp h_step_14477 h₂ hQ
  refine le_antisymm ((w.valuation L).map_sub_le hx₁ hx₂) (not_lt.1 fun hlt => ?_)
  have e₁ := (Affine.equation_iff ..).1 h₁.1
  have e₂ := (Affine.equation_iff ..).1 h₂.1
  have key : (y₁ - y₂) * (y₁ + y₂) = (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₄) := by
    simp only [ha₁, ha₂, ha₃] at e₁ e₂
    linear_combination e₁ - e₂
  have h_step_12352 : w.valuation L (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₄) ≤ 1 := by
    have s1 : w.valuation L (x₁ ^ 2) ≤ 1 := by rw [map_pow]; exact pow_le_one' hx₁ 2
    have s2 : w.valuation L (x₁ * x₂) ≤ 1 := by rw [map_mul]; exact mul_le_one' hx₁ hx₂
    have aux_sym_7098 : w.valuation L (x₂ ^ 2) ≤ 1 := by rw [map_pow]; exact pow_le_one' hx₂ 2
    exact (w.valuation L).map_add_le ((w.valuation L).map_add_le
      ((w.valuation L).map_add_le s1 s2) aux_sym_7098) h_step_19746
  have h_step_41736 : w.valuation L (y₁ - y₂) * w.valuation L (y₁ + y₂) < 1 := by
    rw [← map_mul, key, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h_step_12352) hlt
  have hx12 : w.valuation L ((12 * (x₁ - x₂)) ^ 6) < w.valuation L W.Δ := by
    rw [hΔ, map_pow, pow_lt_one_iff (by norm_num), map_mul, h12, one_mul]; exact hlt
  by_cases hd : w.valuation L (y₁ - y₂) < 1
  · obtain ⟨rfl, rfl⟩ := aux_sym_5952 L W w p x₁ y₁ x₂ y₂ h₁ h₂ h_step_36501 hp h_step_14477 (hc.trans hΔ.ge) hP hQ hx12
      (by rw [ha₁, zero_mul, add_zero, hΔ, map_pow, pow_lt_one_iff (by norm_num), map_mul, h2,
        one_mul]; exact hd)
    exact hQP rfl
  · have aux_sym_1538 : w.valuation L (y₁ - y₂) = 1 :=
      le_antisymm ((w.valuation L).map_sub_le hy₁ hy₂) (not_lt.1 hd)
    rw [aux_sym_1538, one_mul] at h_step_41736
    have hneg : W.toAffine.negY x₂ y₂ = -y₂ := by simp [Affine.negY, ha₁, ha₃]
    have h_step_16473 : p • (-Affine.Point.some x₂ y₂ h₂ : W.toAffine.Point) = 0 := by
      rw [smul_neg, hQ, neg_zero]
    rw [Affine.Point.neg_some] at h_step_16473
    obtain ⟨rfl, hy⟩ := aux_sym_5952 L W w p x₁ y₁ x₂ (W.toAffine.negY x₂ y₂) h₁ _ h_step_36501 hp h_step_14477
      (hc.trans hΔ.ge) hP h_step_16473 hx12
      (by rw [ha₁, zero_mul, add_zero, hΔ, map_pow, pow_lt_one_iff (by norm_num), map_mul, h2,
        one_mul, hneg, sub_neg_eq_add]; exact h_step_41736)
    have hPQ : (Affine.Point.some x₁ y₁ h₁ : W.toAffine.Point) = -Affine.Point.some x₁ y₂ h₂ := by
      rw [Affine.Point.neg_some]
      subst hy
      rfl
    exact h_step_40650 (by rw [hPQ, neg_neg])


private lemma eq_of_weierstrass_prime_lem_9 (hI : weierstrassNumberFieldPrimeDef_10) (aux_sym_5952 : weierstrassNumberFieldPrimeDef_16)
    {W : WeierstrassCurve L} (h_step_36501 : W.Δ ≠ 0) (hΔ : w.valuation L W.Δ = 1)
    (hc : w.valuation L (W.c₄ ^ 3) ≤ 1) (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (h_step_19746 : w.valuation L W.a₄ ≤ 1) {p : ℕ} (hp : p.Prime) (h_step_14477 : w.valuation L (6 * p : L) = 1)
    {P Q : W.toAffine.Point} (hP0 : P ≠ 0) (h_step_17208 : Q ≠ 0) (hP : p • P = 0) (hQ : p • Q = 0)
    (hQP : Q ≠ P) (h_step_40650 : Q ≠ -P) : w.valuation L (P.xRep 0 - Q.xRep 0) = 1 := by
  obtain ⟨x₁, y₁, h₁, rfl⟩ := eq_of_weierstrass_lem_51 P hP0
  obtain ⟨x₂, y₂, h₂, rfl⟩ := eq_of_weierstrass_lem_51 Q h_step_17208
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero]
  exact eq_of_weierstrass_prime_lem_5 w hI aux_sym_5952 h_step_36501 hΔ hc ha₁ ha₂ ha₃ h_step_19746 hp h_step_14477 h₁ h₂ hP hQ hQP h_step_40650

private lemma eval_eq_of_weierstrass_prime_lem (hI : weierstrassNumberFieldPrimeDef_10) (aux_sym_5952 : weierstrassNumberFieldPrimeDef_16)
    (hR : weierstrassEvalDef_2) {W : WeierstrassCurve L} (h_step_36501 : W.Δ ≠ 0)
    (hΔ : w.valuation L W.Δ = 1) (hc : w.valuation L (W.c₄ ^ 3) ≤ 1) (ha₁ : W.a₁ = 0)
    (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (h_step_19746 : w.valuation L W.a₄ ≤ 1) {p : ℕ} (hp : p.Prime)
    (h_step_14477 : w.valuation L (6 * p : L) = 1) (h5 : 5 ≤ p) (s : Finset W.toAffine.Point)
    (hs : s.card = p ^ 2) (aux_sym_2720 : ∀ Q ∈ s, p • Q = 0) {P : W.toAffine.Point} (hP0 : P ≠ 0)
    (hP : p • P = 0) : w.valuation L ((W.preΨ p).derivative.eval (P.xRep 0)) = 1 := by
  obtain ⟨-, -, -, -, h_step_40064⟩ := aux_eq_lem_1713 w h_step_14477
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hpL : ((p : ℤ) : L) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h_step_52132 : (p : L) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h_step_12956 : ¬ Even (p : ℤ) := Int.not_even_iff_odd.2 ((Int.odd_coe_nat p).2 hodd)
  have aux_sym_5102 : ∀ Q : W.toAffine.Point, Q ≠ 0 → p • Q = 0 → (W.preΨ p).IsRoot (Q.xRep 0) :=
    fun Q h_step_17208 hQ => (hR L W Q p h_step_36501 hodd h_step_52132 h_step_17208).1 hQ
  have aux_sym_706 : W.preΨ p ≠ 0 := W.preΨ_ne_zero hpL
  have aux_sym_8921 : (W.preΨ p).natDegree = (p ^ 2 - 1) / 2 := by
    rw [W.natDegree_preΨ hpL]
    simp [h_step_12956]
  have hlc : (W.preΨ p).leadingCoeff = p := by
    rw [W.leadingCoeff_preΨ hpL]
    simp [h_step_12956]
  set t := s.erase 0 with ht
  set xs := t.image (fun Q => Q.xRep 0) with hxs
  have hmem : ∀ a ∈ xs, ∃ Q ∈ t, Q ≠ 0 ∧ p • Q = 0 ∧ Q.xRep 0 = a := by
    intro a ha
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 ha
    exact ⟨Q, hQ, Finset.ne_of_mem_erase hQ, aux_sym_2720 Q (Finset.mem_of_mem_erase hQ), rfl⟩
  have hsub : xs.val ≤ (W.preΨ p).roots := by
    refine (Multiset.le_iff_subset xs.nodup).2 fun a ha => ?_
    obtain ⟨Q, -, h_step_17208, hQ, rfl⟩ := hmem a ha
    exact (mem_roots aux_sym_706).2 (aux_sym_5102 Q h_step_17208 hQ)
  have h_step_23817 : ∀ b ∈ xs, (t.filter fun Q => Q.xRep 0 = b).card ≤ 2 := by
    intro b hb
    obtain ⟨Q₀, -, h_step_36099, -, rfl⟩ := hmem b hb
    calc (t.filter fun Q => Q.xRep 0 = Q₀.xRep 0).card ≤ ({Q₀, -Q₀} : Finset _).card := by
          refine Finset.card_le_card fun Q hQ => ?_
          rw [Finset.mem_filter] at hQ
          rcases aux_sym_2586 (Finset.ne_of_mem_erase hQ.1) h_step_36099 hQ.2 with h | h <;>
            simp [h]
      _ ≤ 2 := Finset.card_le_two
  have hcard : t.card ≤ 2 * xs.card := Finset.card_le_mul_card_image t 2 h_step_23817
  have aux_sym_799 : s.card - 1 ≤ t.card := Finset.pred_card_le_card_erase
  have hle : xs.card ≤ (W.preΨ p).natDegree :=
    (Multiset.card_le_card hsub).trans (card_roots' _)
  have h_step_44412 : xs.card = (W.preΨ p).natDegree := by omega
  have heq : (W.preΨ p).roots = xs.val :=
    (Multiset.eq_of_le_of_card_le hsub (by
      change Multiset.card (W.preΨ p).roots ≤ xs.card
      exact (card_roots' _).trans h_step_44412.ge)).symm
  have aux_sym_8200 : W.preΨ p = C (p : L) * ∏ b ∈ xs, (X - C b) := by
    have h := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := W.preΨ p)
      (by rw [heq]; exact h_step_44412)
    rw [heq, hlc] at h
    rw [Finset.prod_eq_multiset_prod]
    exact h.symm
  have ha : P.xRep 0 ∈ xs := by
    rw [← Finset.mem_val, ← heq]
    exact (mem_roots aux_sym_706).2 (aux_sym_5102 P hP0 hP)
  have hderiv : (W.preΨ p).derivative.eval (P.xRep 0) =
      p * ∏ b ∈ xs.erase (P.xRep 0), (P.xRep 0 - b) := by
    rw [aux_sym_8200, ← Finset.mul_prod_erase xs (fun b => X - C b) ha]
    simp [derivative_mul, eval_prod]
  rw [hderiv, map_mul, h_step_40064, one_mul, map_prod]
  refine Finset.prod_eq_one fun b hb => ?_
  obtain ⟨hba, hb⟩ := Finset.mem_erase.1 hb
  obtain ⟨Q, -, h_step_17208, hQ, rfl⟩ := hmem b hb
  exact eq_of_weierstrass_prime_lem_9 w hI aux_sym_5952 h_step_36501 hΔ hc ha₁ ha₂ ha₃ h_step_19746 hp h_step_14477 hP0 h_step_17208 hP hQ
    (fun h => hba (by rw [h])) (fun h => hba (by rw [h, Affine.Point.xRep_neg]))

omit [NumberField L] in
private lemma aux_eq_zero_lem_404 (j₀ : ℤ) :
    (aux_sym_4300 j₀ (0 : L)).a₁ = 0 ∧ (aux_sym_4300 j₀ (0 : L)).a₂ = 0 ∧
      (aux_sym_4300 j₀ (0 : L)).a₃ = 0 ∧
      ((aux_sym_4300 j₀ (0 : L)).a₄ = -27 ∨ (aux_sym_4300 j₀ (0 : L)).a₄ = 0) ∧
      ((aux_sym_4300 j₀ (0 : L)).Δ = 6 ^ 6 * 3 ^ 3 ∨ (aux_sym_4300 j₀ (0 : L)).Δ = -(6 ^ 6 * 3 ^ 3)) ∧
      ((aux_sym_4300 j₀ (0 : L)).c₄ = 1296 ∨ (aux_sym_4300 j₀ (0 : L)).c₄ = 0) := by
  unfold aux_sym_4300
  split_ifs
  · refine ⟨rfl, rfl, rfl, .inl rfl, .inl ?_, .inl ?_⟩ <;>
      norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈, WeierstrassCurve.c₄]
  · refine ⟨rfl, rfl, rfl, .inr (by simp), .inr ?_, .inr ?_⟩ <;>
      norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈, WeierstrassCurve.c₄]

theorem aux_lem_2407 : auxDef_9886 := by
  intro hI aux_sym_5952 hR L _ _ w j₀ p s _ hp h5 h_step_14477 hs aux_sym_2720 P Q hP hQ hP0
  obtain ⟨ha₁, ha₂, ha₃, h_step_19746, hΔ, hc₄⟩ := aux_eq_zero_lem_404 (L := L) j₀
  obtain ⟨-, h3, aux_sym_10106, -, -⟩ := aux_eq_lem_1713 w h_step_14477
  have h_step_36501 : (aux_sym_4300 j₀ (0 : L)).Δ ≠ 0 := by rcases hΔ with h | h <;> rw [h] <;> norm_num
  have h_step_39194 : w.valuation L (aux_sym_4300 j₀ (0 : L)).Δ = 1 := by
    rcases hΔ with h | h <;> simp [h, map_mul, map_pow, aux_sym_10106, h3]
  have h_step_8070 : w.valuation L ((aux_sym_4300 j₀ (0 : L)).c₄ ^ 3) ≤ 1 := by
    rcases hc₄ with h | h <;> rw [h]
    · rw [map_pow]; exact pow_le_one' (by simpa using aux_le_lem_9178 w 1296) 3
    · simp
  have h_step_51607 : w.valuation L (aux_sym_4300 j₀ (0 : L)).a₄ ≤ 1 := by
    rcases h_step_19746 with h | h <;> rw [h]
    · rw [Valuation.map_neg]; simpa using aux_le_lem_9178 w 27
    · simp
  refine ⟨?_, eval_eq_of_weierstrass_prime_lem w hI aux_sym_5952 hR h_step_36501 h_step_39194 h_step_8070 ha₁ ha₂ ha₃ h_step_51607 hp h_step_14477 h5 s hs aux_sym_2720 hP0 hP,
    fun h_step_17208 hQP h_step_40650 => eq_of_weierstrass_prime_lem_9 w hI aux_sym_5952 h_step_36501 h_step_39194 h_step_8070 ha₁ ha₂ ha₃ h_step_51607 hp h_step_14477 hP0 h_step_17208 hP hQ
      hQP h_step_40650⟩
  obtain ⟨x, y, h, rfl⟩ := eq_of_weierstrass_lem_51 P hP0
  simpa using (le_of_weierstrass_prime_lem_2 w hI h_step_36501 h_step_39194 h_step_8070 ha₁ ha₂ ha₃ hp h_step_14477 h hP).1

end AuxNs3019
