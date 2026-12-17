module
public import Proofs.Weierstrass.WeierstrassPrime4

@[expose] public section

namespace AuxNs3019

open AuxNs3019.AuxNs531 WeierstrassCurve

section Divisibility

variable {R : Type*} [CommRing R] (q : R)

private lemma aux_lem_18551 {x y : R} {a b m : ℕ} (hx : q ^ a ∣ x) (hy : q ^ b ∣ y)
    (h : m ≤ a + b) : q ^ m ∣ x * y :=
  (pow_dvd_pow q h).trans <| by rw [pow_add]; exact mul_dvd_mul hx hy

private lemma aux_lem_23448 {x : R} {a k m : ℕ} (hx : q ^ a ∣ x) (h : m ≤ a * k) :
    q ^ m ∣ x ^ k :=
  (pow_dvd_pow q h).trans <| by rw [pow_mul]; exact pow_dvd_pow_of_dvd hx k

private lemma aux_lem_11913 {x : R} {a m : ℕ} (hx : q ^ a ∣ x) (h : m ≤ a) : q ^ m ∣ x :=
  (pow_dvd_pow q h).trans hx

private lemma of_weierstrass_lem_28 {W : WeierstrassCurve R} (h₂ : q ∣ W.b₂) (h₄ : q ∣ W.b₄) :
    q ∣ W.c₄ :=
  dvd_sub (dvd_pow h₂ two_ne_zero) (h₄.mul_left 24)

private lemma of_weierstrass_lem_30 {W : WeierstrassCurve R} (k₂ k₄ h_step_1136 h_step_25434 : ℕ) {m : ℕ}
    (h₂ : q ^ k₂ ∣ W.b₂) (h₄ : q ^ k₄ ∣ W.b₄) (h₆ : q ^ h_step_1136 ∣ W.b₆) (h₈ : q ^ h_step_25434 ∣ W.b₈)
    (hm : m ≤ k₂ * 2 + h_step_25434 ∧ m ≤ k₄ * 3 ∧ m ≤ h_step_1136 * 2 ∧ m ≤ k₂ + k₄ + h_step_1136) : q ^ m ∣ W.Δ := by
  obtain ⟨h_step_18461, h_step_12671, h_step_44411, h_step_8885⟩ := hm
  have h_step_49905 : q ^ m ∣ W.b₂ ^ 2 * W.b₈ := aux_lem_18551 q (aux_lem_23448 q h₂ le_rfl) h₈ h_step_18461
  have h_step_23761 : q ^ m ∣ W.b₂ * W.b₄ * W.b₆ :=
    aux_lem_18551 q (aux_lem_18551 q h₂ h₄ le_rfl) h₆ h_step_8885
  rw [Δ, neg_mul, mul_assoc 9, mul_assoc 9]
  exact dvd_add (dvd_sub (dvd_sub (dvd_neg.2 h_step_49905) ((aux_lem_23448 q h₄ h_step_12671).mul_left 8))
    ((aux_lem_23448 q h₆ h_step_44411).mul_left 27)) (h_step_23761.mul_left 9)

end Divisibility

namespace AuxNs531

variable {p : ℕ} [Fact p.Prime]

private lemma aux_lem_22175 {x : ℤ_[p]} (h : (p : ℤ_[p]) ^ 3 ∣ x ^ 2) :
    (p : ℤ_[p]) ^ 2 ∣ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact dvd_zero _
  have aux_sym_6589 := (PadicInt.mem_span_pow_iff_le_valuation _ (pow_ne_zero 2 hx) 3).1
    (Ideal.mem_span_singleton.2 h)
  rw [PadicInt.valuation_pow] at aux_sym_6589
  exact Ideal.mem_span_singleton.1 ((PadicInt.mem_span_pow_iff_le_valuation x hx 2).2 (by omega))

private lemma HasCuspAtOriginInternal.of_weierstrass_lem_68 {W : WeierstrassCurve ℤ_[p]} (h : HasCuspAtOriginInternal W) :
    (p : ℤ_[p]) ∣ W.b₄ ∧ (p : ℤ_[p]) ∣ W.b₆ :=
  ⟨dvd_add (h.2.1.mul_left 2) (h.1.mul_left _),
    dvd_add (dvd_pow h.1 two_ne_zero) (h.2.2.1.mul_left 4)⟩

private lemma HasCuspAtOriginInternal.of_weierstrass_lem_29 {W : WeierstrassCurve ℤ_[p]} (h : HasCuspAtOriginInternal W) :
    (p : ℤ_[p]) ∣ W.b₈ := by
  obtain ⟨h₃, h₄, h₆, -⟩ := h
  exact dvd_sub (dvd_add (dvd_sub (dvd_add (h₆.mul_left _) (h₆.mul_left _)) (h₄.mul_left _))
    ((dvd_pow h₃ two_ne_zero).mul_left _)) (dvd_pow h₄ two_ne_zero)

private lemma of_weierstrass_lem_49 {W : WeierstrassCurve ℤ_[p]} (h₃ : (p : ℤ_[p]) ∣ W.a₃)
    (h₆ : (p : ℤ_[p]) ^ 2 ∣ W.a₆) : (p : ℤ_[p]) ^ 2 ∣ W.b₆ :=
  dvd_add (pow_dvd_pow_of_dvd h₃ 2) (h₆.mul_left 4)

private lemma AuxNs631.aux_lem_30046 {W : WeierstrassCurve ℤ_[p]} {i₂ i₃ i₄ i₆ : ℕ}
    (h : AuxNs631 W 1 i₂ i₃ i₄ i₆) (hi₂ : i₂ ≠ 0) (hi₄ : i₄ ≠ 0) :
    (p : ℤ_[p]) ∣ W.c₄ := by
  obtain ⟨h₁, h₂, -, h₄, -⟩ := h
  rw [pow_one] at h₁
  exact of_weierstrass_lem_28 _
    (dvd_add (dvd_pow h₁ two_ne_zero) (((dvd_pow_self _ hi₂).trans h₂).mul_left 4))
    (dvd_add (((dvd_pow_self _ hi₄).trans h₄).mul_left 2) (h₁.mul_right _))

private lemma AuxNs631.of_weierstrass_lem_23 {W : WeierstrassCurve ℤ_[p]} {i₁ i₂ i₃ i₄ i₆ m : ℕ}
    (h : AuxNs631 W i₁ i₂ i₃ i₄ i₆) (k₂ k₄ h_step_1136 h_step_25434 : ℕ)
    (hk : (k₂ ≤ i₁ * 2 ∧ k₂ ≤ i₂) ∧ (k₄ ≤ i₄ ∧ k₄ ≤ i₁ + i₃) ∧ (h_step_1136 ≤ i₃ * 2 ∧ h_step_1136 ≤ i₆) ∧
      h_step_25434 ≤ i₁ * 2 + i₆ ∧ h_step_25434 ≤ i₂ + i₆ ∧ h_step_25434 ≤ i₁ + i₃ + i₄ ∧ h_step_25434 ≤ i₂ + i₃ * 2 ∧ h_step_25434 ≤ i₄ * 2)
    (hm : m ≤ k₂ * 2 + h_step_25434 ∧ m ≤ k₄ * 3 ∧ m ≤ h_step_1136 * 2 ∧ m ≤ k₂ + k₄ + h_step_1136) :
    (p : ℤ_[p]) ^ m ∣ W.Δ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  obtain ⟨⟨e₁, e₂⟩, ⟨e₃, e₄⟩, ⟨e₅, e₆⟩, e₇, e₈, h_step_24692, h_step_26782, h_step_38993⟩ := hk
  refine of_weierstrass_lem_30 _ k₂ k₄ h_step_1136 h_step_25434 ?_ ?_ ?_ ?_ hm
  · exact dvd_add (aux_lem_23448 _ h₁ e₁) ((aux_lem_11913 _ h₂ e₂).mul_left 4)
  · exact dvd_add ((aux_lem_11913 _ h₄ e₃).mul_left 2) (aux_lem_18551 _ h₁ h₃ e₄)
  · exact dvd_add (aux_lem_23448 _ h₃ e₅) ((aux_lem_11913 _ h₆ e₆).mul_left 4)
  · rw [b₈, mul_assoc 4]
    refine dvd_sub (dvd_add (dvd_sub (dvd_add ?_ ?_) ?_) ?_) ?_
    · exact aux_lem_18551 _ (aux_lem_23448 _ h₁ le_rfl) h₆ e₇
    · exact (aux_lem_18551 _ h₂ h₆ e₈).mul_left 4
    · exact aux_lem_18551 _ (aux_lem_18551 _ h₁ h₃ le_rfl) h₄ h_step_24692
    · exact aux_lem_18551 _ h₂ (aux_lem_23448 _ h₃ le_rfl) h_step_26782
    · exact aux_lem_23448 _ h₄ h_step_38993

end AuxNs531

variable {p : ℕ} [Fact p.Prime]

theorem aux_lem_26262 : auxDef_6475 := by
  intro h_step_14244 p _ W κ hκ aux_sym_1264
  cases κ with
  | ctor_4 n => exact absurd rfl (aux_sym_1264 n)
  | ctor_8 =>
    obtain ⟨hc, -⟩ := hκ
    obtain ⟨h₄, h₆⟩ := hc.of_weierstrass_lem_68
    refine ⟨of_weierstrass_lem_28 _ hc.2.2.2 h₄, of_weierstrass_lem_30 _ 1 1 1 0
      (by simpa using hc.2.2.2) (by simpa using h₄) (by simpa using h₆)
      (by rw [pow_zero]; exact one_dvd _) (by decide)⟩
  | ctor_9 =>
    obtain ⟨hc, h₆, -⟩ := hκ
    refine ⟨of_weierstrass_lem_28 _ hc.2.2.2 hc.of_weierstrass_lem_68.1, of_weierstrass_lem_30 _ 1 1 2 1
      (by simpa using hc.2.2.2) (by simpa using hc.of_weierstrass_lem_68.1) (of_weierstrass_lem_49 hc.1 h₆)
      (by simpa using hc.of_weierstrass_lem_29) (by decide)⟩
  | ctor_3 =>
    obtain ⟨hc, h₆, h₈, -⟩ := hκ
    have h_step_44475 := of_weierstrass_lem_49 hc.1 h₆
    have h_step_11590 : (p : ℤ_[p]) ^ 2 ∣ W.b₄ := by
      refine aux_lem_22175 ?_
      rw [show W.b₄ ^ 2 = W.b₂ * W.b₆ - 4 * W.b₈ by linear_combination W.b_relation]
      exact dvd_sub (aux_lem_18551 _ (by simpa using hc.2.2.2) h_step_44475 le_rfl) (h₈.mul_left 4)
    refine ⟨of_weierstrass_lem_28 _ hc.2.2.2 hc.of_weierstrass_lem_68.1,
      of_weierstrass_lem_30 _ 1 2 2 3 (by simpa using hc.2.2.2) h_step_11590 h_step_44475 h₈ (by decide)⟩
  | ctor_5 n =>
    cases n with
    | zero => exact ⟨hκ.1.aux_lem_30046 one_ne_zero two_ne_zero, hκ.1.of_weierstrass_lem_23 1 2 3 4 (by decide)
        (by decide)⟩
    | succ n => exact ⟨hκ.1.1.aux_lem_30046 one_ne_zero (by omega),
        (h_step_14244 p W (n + 1) (Nat.le_add_left 1 n) hκ.1).1⟩
  | ctor => exact ⟨hκ.1.aux_lem_30046 two_ne_zero three_ne_zero, hκ.1.of_weierstrass_lem_23 2 3 4 6
      (by decide) (by decide)⟩
  | ctor_2 => exact ⟨hκ.1.aux_lem_30046 two_ne_zero three_ne_zero, hκ.1.of_weierstrass_lem_23 2 3 5 6
      (by decide) (by decide)⟩
  | ctor_10 => exact ⟨hκ.1.aux_lem_30046 two_ne_zero four_ne_zero, hκ.1.of_weierstrass_lem_23 2 4 5 7
      (by decide) (by decide)⟩

end AuxNs3019
