module
public import Proofs.WittSubspace.CorollariesWittSubspaceEqPart5

@[expose] public section

namespace Corollaries

open Corollaries.ConductorCount WeierstrassCurve

section Divisibility

variable {R : Type*} [CommRing R] (q : R)

private lemma abelian_heights_dvd_lem_114 {x y : R} {a b m : ℕ} (hx : q ^ a ∣ x) (hy : q ^ b ∣ y)
    (h : m ≤ a + b) : q ^ m ∣ x * y :=
  (pow_dvd_pow q h).trans <| by rw [pow_add]; exact mul_dvd_mul hx hy

private lemma abelian_heights_dvd_lem_152 {x : R} {a k m : ℕ} (hx : q ^ a ∣ x) (h : m ≤ a * k) :
    q ^ m ∣ x ^ k :=
  (pow_dvd_pow q h).trans <| by rw [pow_mul]; exact pow_dvd_pow_of_dvd hx k

private lemma abelian_heights_le_lem_454 {x : R} {a m : ℕ} (hx : q ^ a ∣ x) (h : m ≤ a) : q ^ m ∣ x :=
  (pow_dvd_pow q h).trans hx

private lemma abelian_heights_dvd_lem_72 {W : WeierstrassCurve R} (h₂ : q ∣ W.b₂) (h₄ : q ∣ W.b₄) :
    q ∣ W.c₄ :=
  dvd_sub (dvd_pow h₂ two_ne_zero) (h₄.mul_left 24)

private lemma abelian_heights_dvd_lem_80 {W : WeierstrassCurve R} (k₂ k₄ h_step_hyp_1334 h_step_hyp_28790 : ℕ) {m : ℕ}
    (h₂ : q ^ k₂ ∣ W.b₂) (h₄ : q ^ k₄ ∣ W.b₄) (h₆ : q ^ h_step_hyp_1334 ∣ W.b₆) (h₈ : q ^ h_step_hyp_28790 ∣ W.b₈)
    (hm : m ≤ k₂ * 2 + h_step_hyp_28790 ∧ m ≤ k₄ * 3 ∧ m ≤ h_step_hyp_1334 * 2 ∧ m ≤ k₂ + k₄ + h_step_hyp_1334) : q ^ m ∣ W.Δ := by
  obtain ⟨h_le_hyp_5140, h_le_hyp_3488, h_le_hyp_12372, h_le_hyp_2424⟩ := hm
  have h_dvd_hyp_236 : q ^ m ∣ W.b₂ ^ 2 * W.b₈ := abelian_heights_dvd_lem_114 q (abelian_heights_dvd_lem_152 q h₂ le_rfl) h₈ h_le_hyp_5140
  have h_dvd_hyp_112 : q ^ m ∣ W.b₂ * W.b₄ * W.b₆ :=
    abelian_heights_dvd_lem_114 q (abelian_heights_dvd_lem_114 q h₂ h₄ le_rfl) h₆ h_le_hyp_2424
  rw [Δ, neg_mul, mul_assoc 9, mul_assoc 9]
  exact dvd_add (dvd_sub (dvd_sub (dvd_neg.2 h_dvd_hyp_236) ((abelian_heights_dvd_lem_152 q h₄ h_le_hyp_3488).mul_left 8))
    ((abelian_heights_dvd_lem_152 q h₆ h_le_hyp_12372).mul_left 27)) (h_dvd_hyp_112.mul_left 9)

end Divisibility

namespace ConductorCount

variable {p : ℕ} [Fact p.Prime]

private lemma abelian_heights_dvd_lem_142 {x : ℤ_[p]} (h : (p : ℤ_[p]) ^ 3 ∣ x ^ 2) :
    (p : ℤ_[p]) ^ 2 ∣ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact dvd_zero _
  have core_arithmetic_eq_lem_15176 := (PadicInt.mem_span_pow_iff_le_valuation _ (pow_ne_zero 2 hx) 3).1
    (Ideal.mem_span_singleton.2 h)
  rw [PadicInt.valuation_pow] at core_arithmetic_eq_lem_15176
  exact Ideal.mem_span_singleton.1 ((PadicInt.mem_span_pow_iff_le_valuation x hx 2).2 (by omega))

private lemma HasCuspAtOrigin.abelian_heights_dvd_lem_226 {W : WeierstrassCurve ℤ_[p]} (h : HasCuspAtOrigin W) :
    (p : ℤ_[p]) ∣ W.b₄ ∧ (p : ℤ_[p]) ∣ W.b₆ :=
  ⟨dvd_add (h.2.1.mul_left 2) (h.1.mul_left _),
    dvd_add (dvd_pow h.1 two_ne_zero) (h.2.2.1.mul_left 4)⟩

private lemma HasCuspAtOrigin.abelian_heights_dvd_lem_78 {W : WeierstrassCurve ℤ_[p]} (h : HasCuspAtOrigin W) :
    (p : ℤ_[p]) ∣ W.b₈ := by
  obtain ⟨h₃, h₄, h₆, -⟩ := h
  exact dvd_sub (dvd_add (dvd_sub (dvd_add (h₆.mul_left _) (h₆.mul_left _)) (h₄.mul_left _))
    ((dvd_pow h₃ two_ne_zero).mul_left _)) (dvd_pow h₄ two_ne_zero)

private lemma abelian_heights_dvd_lem_158 {W : WeierstrassCurve ℤ_[p]} (h₃ : (p : ℤ_[p]) ∣ W.a₃)
    (h₆ : (p : ℤ_[p]) ^ 2 ∣ W.a₆) : (p : ℤ_[p]) ^ 2 ∣ W.b₆ :=
  dvd_add (pow_dvd_pow_of_dvd h₃ 2) (h₆.mul_left 4)

private lemma HasCoefficientOrders.abelian_heights_dvd_lem_204 {W : WeierstrassCurve ℤ_[p]} {i₂ i₃ i₄ i₆ : ℕ}
    (h : HasCoefficientOrders W 1 i₂ i₃ i₄ i₆) (hi₂ : i₂ ≠ 0) (hi₄ : i₄ ≠ 0) :
    (p : ℤ_[p]) ∣ W.c₄ := by
  obtain ⟨h₁, h₂, -, h₄, -⟩ := h
  rw [pow_one] at h₁
  exact abelian_heights_dvd_lem_72 _
    (dvd_add (dvd_pow h₁ two_ne_zero) (((dvd_pow_self _ hi₂).trans h₂).mul_left 4))
    (dvd_add (((dvd_pow_self _ hi₄).trans h₄).mul_left 2) (h₁.mul_right _))

private lemma HasCoefficientOrders.abelian_heights_dvd_lem_58 {W : WeierstrassCurve ℤ_[p]} {i₁ i₂ i₃ i₄ i₆ m : ℕ}
    (h : HasCoefficientOrders W i₁ i₂ i₃ i₄ i₆) (k₂ k₄ h_step_hyp_1334 h_step_hyp_28790 : ℕ)
    (hk : (k₂ ≤ i₁ * 2 ∧ k₂ ≤ i₂) ∧ (k₄ ≤ i₄ ∧ k₄ ≤ i₁ + i₃) ∧ (h_step_hyp_1334 ≤ i₃ * 2 ∧ h_step_hyp_1334 ≤ i₆) ∧
      h_step_hyp_28790 ≤ i₁ * 2 + i₆ ∧ h_step_hyp_28790 ≤ i₂ + i₆ ∧ h_step_hyp_28790 ≤ i₁ + i₃ + i₄ ∧ h_step_hyp_28790 ≤ i₂ + i₃ * 2 ∧ h_step_hyp_28790 ≤ i₄ * 2)
    (hm : m ≤ k₂ * 2 + h_step_hyp_28790 ∧ m ≤ k₄ * 3 ∧ m ≤ h_step_hyp_1334 * 2 ∧ m ≤ k₂ + k₄ + h_step_hyp_1334) :
    (p : ℤ_[p]) ^ m ∣ W.Δ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  obtain ⟨⟨e₁, e₂⟩, ⟨e₃, e₄⟩, ⟨e₅, e₆⟩, e₇, e₈, h_eq_hyp_4348, h_eq_hyp_4620, h_step_hyp_44140⟩ := hk
  refine abelian_heights_dvd_lem_80 _ k₂ k₄ h_step_hyp_1334 h_step_hyp_28790 ?_ ?_ ?_ ?_ hm
  · exact dvd_add (abelian_heights_dvd_lem_152 _ h₁ e₁) ((abelian_heights_le_lem_454 _ h₂ e₂).mul_left 4)
  · exact dvd_add ((abelian_heights_le_lem_454 _ h₄ e₃).mul_left 2) (abelian_heights_dvd_lem_114 _ h₁ h₃ e₄)
  · exact dvd_add (abelian_heights_dvd_lem_152 _ h₃ e₅) ((abelian_heights_le_lem_454 _ h₆ e₆).mul_left 4)
  · rw [b₈, mul_assoc 4]
    refine dvd_sub (dvd_add (dvd_sub (dvd_add ?_ ?_) ?_) ?_) ?_
    · exact abelian_heights_dvd_lem_114 _ (abelian_heights_dvd_lem_152 _ h₁ le_rfl) h₆ e₇
    · exact (abelian_heights_dvd_lem_114 _ h₂ h₆ e₈).mul_left 4
    · exact abelian_heights_dvd_lem_114 _ (abelian_heights_dvd_lem_114 _ h₁ h₃ le_rfl) h₄ h_eq_hyp_4348
    · exact abelian_heights_dvd_lem_114 _ h₂ (abelian_heights_dvd_lem_152 _ h₃ le_rfl) h_eq_hyp_4620
    · exact abelian_heights_dvd_lem_152 _ h₄ h_step_hyp_44140

end ConductorCount

variable {p : ℕ} [Fact p.Prime]

theorem abs_eq_lem_1208 : IsPrimeEqPred56 := by
  intro h_eq_hyp_2502 p _ W κ hκ matrix_linear_le_lem_250
  cases κ with
  | val_fld_2236 n => exact absurd rfl (matrix_linear_le_lem_250 n)
  | val_fld_5436 =>
    obtain ⟨hc, -⟩ := hκ
    obtain ⟨h₄, h₆⟩ := hc.abelian_heights_dvd_lem_226
    refine ⟨abelian_heights_dvd_lem_72 _ hc.2.2.2 h₄, abelian_heights_dvd_lem_80 _ 1 1 1 0
      (by simpa using hc.2.2.2) (by simpa using h₄) (by simpa using h₆)
      (by rw [pow_zero]; exact one_dvd _) (by decide)⟩
  | val_fld_5670 =>
    obtain ⟨hc, h₆, -⟩ := hκ
    refine ⟨abelian_heights_dvd_lem_72 _ hc.2.2.2 hc.abelian_heights_dvd_lem_226.1, abelian_heights_dvd_lem_80 _ 1 1 2 1
      (by simpa using hc.2.2.2) (by simpa using hc.abelian_heights_dvd_lem_226.1) (abelian_heights_dvd_lem_158 hc.1 h₆)
      (by simpa using hc.abelian_heights_dvd_lem_78) (by decide)⟩
  | val_fld_2224 =>
    obtain ⟨hc, h₆, h₈, -⟩ := hκ
    have h_eq_hyp_7738 := abelian_heights_dvd_lem_158 hc.1 h₆
    have h_ne_zero_hyp_388 : (p : ℤ_[p]) ^ 2 ∣ W.b₄ := by
      refine abelian_heights_dvd_lem_142 ?_
      rw [show W.b₄ ^ 2 = W.b₂ * W.b₆ - 4 * W.b₈ by linear_combination W.b_relation]
      exact dvd_sub (abelian_heights_dvd_lem_114 _ (by simpa using hc.2.2.2) h_eq_hyp_7738 le_rfl) (h₈.mul_left 4)
    refine ⟨abelian_heights_dvd_lem_72 _ hc.2.2.2 hc.abelian_heights_dvd_lem_226.1,
      abelian_heights_dvd_lem_80 _ 1 2 2 3 (by simpa using hc.2.2.2) h_ne_zero_hyp_388 h_eq_hyp_7738 h₈ (by decide)⟩
  | val_fld_2836 n =>
    cases n with
    | zero => exact ⟨hκ.1.abelian_heights_dvd_lem_204 one_ne_zero two_ne_zero, hκ.1.abelian_heights_dvd_lem_58 1 2 3 4 (by decide)
        (by decide)⟩
    | succ n => exact ⟨hκ.1.1.abelian_heights_dvd_lem_204 one_ne_zero (by omega),
        (h_eq_hyp_2502 p W (n + 1) (Nat.le_add_left 1 n) hκ.1).1⟩
  | val_fld_1134 => exact ⟨hκ.1.abelian_heights_dvd_lem_204 two_ne_zero three_ne_zero, hκ.1.abelian_heights_dvd_lem_58 2 3 4 6
      (by decide) (by decide)⟩
  | val_fld_1782 => exact ⟨hκ.1.abelian_heights_dvd_lem_204 two_ne_zero three_ne_zero, hκ.1.abelian_heights_dvd_lem_58 2 3 5 6
      (by decide) (by decide)⟩
  | val_fld_6626 => exact ⟨hκ.1.abelian_heights_dvd_lem_204 two_ne_zero four_ne_zero, hκ.1.abelian_heights_dvd_lem_58 2 4 5 7
      (by decide) (by decide)⟩

end Corollaries
