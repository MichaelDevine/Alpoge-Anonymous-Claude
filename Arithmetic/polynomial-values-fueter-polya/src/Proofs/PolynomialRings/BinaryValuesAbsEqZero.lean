module

public import Proofs.PolynomialRings.BinaryValuesBinaryPolynomial

@[expose] public section

namespace Arithmetic2.Deduction.BinaryValues

open MvPolynomial

namespace PolynomialRingsNs488

theorem abs_eq_zero_lem_120 (n : ℕ) : 0 ≤ (n : ℤ) * ((n : ℤ) - 1) := by
  rcases n with _ | n
  · simp
  · push_cast
    nlinarith

theorem abs_le_lem_1656 (E : ℕ × ℕ ≃ ℕ) (G c H : ℤ) (hH : 1 ≤ H)
    (hE : ∀ x y : ℕ, 2 * (E (x, y) : ℤ) =
      2 * G + ((x : ℤ) + y) * ((x : ℤ) + y - 1) + 2 * ((x : ℤ) + y) * c + 2 * H * x) :
    H = 1 ∧ c = 1 ∧ G = 0 := by
  have hG : 0 ≤ G := by
    have h := hE 0 0
    norm_num at h
    omega
  have h_ne_zero_hyp_124 : H = 1 ∧ 1 ≤ c := by
    by_contra coeff_ne_zero_of_val_lem
    have matrix_eq_of_mvpoly_poly_lem_14 : c ≤ 0 ∨ 2 ≤ H := by omega
    obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : ℤ) = |c| := ⟨c.natAbs, Int.natCast_natAbs c⟩
    have hct : c ≤ (t : ℤ) := ht ▸ le_abs_self c
    have matrix_linear_exists_lem_1318 : (0 : ℤ) ≤ (t : ℤ) := by positivity
    have hm0 : 0 ≤ (H - 1) * (t : ℤ) - c := by
      rcases matrix_eq_of_mvpoly_poly_lem_14 with h | h
      · nlinarith
      · nlinarith
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = (H - 1) * (t : ℤ) - c :=
      ⟨_, Int.toNat_of_nonneg hm0⟩
    have h1 := hE t m
    have h2 := hE 0 (t + m + 1)
    push_cast at h1 h2
    have hcol : E (t, m) = E (0, t + m + 1) := by
      have h3 : 2 * (E (t, m) : ℤ) = 2 * E (0, t + m + 1) := by
        linear_combination h1 - h2 - 2 * hm
      have h5 : (E (t, m) : ℤ) = E (0, t + m + 1) := by omega
      exact_mod_cast h5
    have h4 := congrArg Prod.snd (E.injective hcol)
    simp only at h4
    omega
  obtain ⟨rfl, hc⟩ := h_ne_zero_hyp_124
  have hc1 : c ≤ 1 := by
    by_contra norm_le_lem_26
    obtain ⟨⟨x, y⟩, hxy⟩ := E.surjective (G + 1).toNat
    have h := hE x y
    rw [hxy, Int.toNat_of_nonneg (by omega)] at h
    rcases Nat.eq_zero_or_pos (x + y) with h0 | h0
    · obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 0 := by omega
      norm_num at h
    · have hn : (1 : ℤ) ≤ (x : ℤ) + y := by exact_mod_cast h0
      have hp := abs_eq_zero_lem_120 (x + y)
      push_cast at hp
      have hx : (0 : ℤ) ≤ x := by positivity
      nlinarith
  obtain rfl : c = 1 := le_antisymm hc1 hc
  refine ⟨rfl, rfl, ?_⟩
  obtain ⟨⟨x, y⟩, hxy⟩ := E.surjective 0
  have h := hE x y
  rw [hxy] at h
  have hp := abs_eq_zero_lem_120 (x + y)
  push_cast at hp h
  have hx : (0 : ℤ) ≤ x := by positivity
  have hy : (0 : ℤ) ≤ y := by positivity
  linarith

theorem polynomial_rings_eq_zero_lem_486 (E : ℕ × ℕ ≃ ℕ) (d e g : ℚ) (hde : e < d)
    (hE : ∀ x y : ℕ, 2 * (E (x, y) : ℚ) = ((x : ℚ) + y) ^ 2 + d * x + e * y + g) :
    g = 0 ∧ d = 3 ∧ e = 1 := by
  obtain ⟨G, hG⟩ : ∃ G : ℤ, (G : ℚ) = E (0, 0) := ⟨E (0, 0), by simp⟩
  obtain ⟨c, hc⟩ : ∃ c : ℤ, (c : ℚ) = E (0, 1) - E (0, 0) := ⟨(E (0, 1) : ℤ) - E (0, 0), by simp⟩
  obtain ⟨H, hH⟩ : ∃ H : ℤ, (H : ℚ) = E (1, 0) - E (0, 1) := ⟨(E (1, 0) : ℤ) - E (0, 1), by simp⟩
  have h_step_hyp_49946 := hE 0 0
  have matrix_linear_le_lem_662 := hE 0 1
  have h_step_hyp_48100 := hE 1 0
  norm_num at h_step_hyp_49946 matrix_linear_le_lem_662 h_step_hyp_48100
  have hg : g = 2 * G := by linarith
  have he : e = 2 * c - 1 := by linarith
  have hd : d = e + 2 * H := by linarith
  have h_le_hyp_1782 : 1 ≤ H := by
    have hpos : (0 : ℚ) < H := by linarith
    have : 0 < H := by exact_mod_cast hpos
    omega
  obtain ⟨rfl, rfl, rfl⟩ := abs_le_lem_1656 E G c H h_le_hyp_1782 fun x y => by
    have h := hE x y
    have h' : ((2 * (E (x, y) : ℤ) : ℤ) : ℚ) = ((2 * G + ((x : ℤ) + y) * ((x : ℤ) + y - 1) +
        2 * ((x : ℤ) + y) * c + 2 * H * x : ℤ) : ℚ) := by
      push_cast
      rw [h, hd, he, hg]
      ring
    exact_mod_cast h'
  norm_num [hg, he, hd]

theorem polynomial_rings_eq_lem_7360 (f : BinaryPolynomial) (d e g : ℚ)
    (hf : 2 * f = (X 0 + X 1) ^ 2 + C d * X 0 + C e * X 1 + C g) (x y : ℕ) :
    2 * val f ((x : ℤ), (y : ℤ)) = ((x : ℚ) + y) ^ 2 + d * x + e * y + g := by
  have h := congrArg (eval ![(x : ℚ), (y : ℚ)]) hf
  simpa [val, ev] using h

end PolynomialRingsNs488

theorem polynomial_rings_eq_lem_2982 : IsPolynomialRingsEqZeroPred10 := by
  intro f d e g ⟨E, hE⟩ hf
  have h : ∀ x y : ℕ, 2 * (E (x, y) : ℚ) = ((x : ℚ) + y) ^ 2 + d * x + e * y + g :=
    fun x y => by
      rw [← hE x y]
      exact PolynomialRingsNs488.polynomial_rings_eq_lem_7360 f d e g hf x y
  rcases lt_trichotomy d e with hlt | heq | hgt
  · obtain ⟨hg, he, hd⟩ := PolynomialRingsNs488.polynomial_rings_eq_zero_lem_486 ((Equiv.prodComm ℕ ℕ).trans E) e d g hlt
      fun x y => by
        simp only [Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
        rw [h y x]
        ring
    exact ⟨hg, Or.inr ⟨hd, he⟩⟩
  · exfalso
    have h_step_hyp_48100 := h 1 0
    have matrix_linear_le_lem_662 := h 0 1
    norm_num at h_step_hyp_48100 matrix_linear_le_lem_662
    have h3 : (E (1, 0) : ℚ) = E (0, 1) := by
      subst heq
      linarith
    have h4 := E.injective (by exact_mod_cast h3 : E (1, 0) = E (0, 1))
    simp at h4
  · obtain ⟨hg, hd, he⟩ := PolynomialRingsNs488.polynomial_rings_eq_zero_lem_486 E d e g hgt h
    exact ⟨hg, Or.inl ⟨hd, he⟩⟩

end Arithmetic2.Deduction.BinaryValues
