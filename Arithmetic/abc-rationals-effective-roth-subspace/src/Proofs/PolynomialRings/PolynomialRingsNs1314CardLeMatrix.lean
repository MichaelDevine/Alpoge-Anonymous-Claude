import Proofs.PolynomialRings.TowerConstantsMvpolyPolyAbs

section

noncomputable section
namespace ExplicitBounds.CountingFieldsBounds.TowerConstants.PolynomialRingsNs1314
open Arithmetic2 Arithmetic2.V _root_.AbcStatement

theorem card_le_of_matrix_lem_2 {g d : ℕ} (hd : d ≤ g) :
    d + (d + (2 * g + 1) ^ d * (d ^ d + 1) ^ (d * d + 1 + 1)) ≤ 2 ^ (g + 3) ^ 4 := by
  have hg : g + 1 ≤ 2 ^ g := Nat.lt_two_pow_self
  have h₁ : (2 * g + 1) ^ d ≤ 2 ^ ((g + 1) * g) := by
    rw [pow_mul]
    refine (Nat.pow_le_pow_left (show 2 * g + 1 ≤ 2 ^ (g + 1) by rw [pow_succ]; omega) d).trans ?_
    exact Nat.pow_le_pow_right (by positivity) hd
  have h₂ : d ^ d + 1 ≤ 2 ^ (g * g + 1) := by
    have h : d ^ d ≤ 2 ^ (g * g) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_left (show d ≤ 2 ^ g by omega) d).trans
          (Nat.pow_le_pow_right (by positivity) hd)
    have h' : 1 ≤ 2 ^ (g * g) := Nat.one_le_two_pow
    rw [pow_succ]
    omega
  have h₃ : (d ^ d + 1) ^ (d * d + 1 + 1) ≤ 2 ^ ((g * g + 1) * (g * g + 2)) := by
    rw [pow_mul]
    refine (Nat.pow_le_pow_left h₂ _).trans (Nat.pow_le_pow_right (by positivity) ?_)
    have := Nat.mul_le_mul hd hd
    omega
  have h₄ : (2 * g + 1) ^ d * (d ^ d + 1) ^ (d * d + 1 + 1) ≤
      2 ^ ((g + 1) * g + (g * g + 1) * (g * g + 2)) := by
    exact (Nat.mul_le_mul h₁ h₃).trans_eq (pow_add 2 _ _).symm
  generalize hE : (g + 1) * g + (g * g + 1) * (g * g + 2) = E at h₄
  have h₅ : g + 1 ≤ E := by nlinarith
  have h₆ : E + 1 ≤ (g + 3) ^ 4 := by nlinarith [Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
  have h₇ : 2 ^ (g + 1) ≤ 2 ^ E := Nat.pow_le_pow_right two_pos h₅
  have h₈ : 2 ^ (E + 1) ≤ 2 ^ (g + 3) ^ 4 := Nat.pow_le_pow_right two_pos h₆
  rw [pow_succ] at h₇ h₈
  omega

end ExplicitBounds.CountingFieldsBounds.TowerConstants.PolynomialRingsNs1314

namespace ExplicitBounds.CountingFieldsBounds.TowerConstants
open Arithmetic2 Arithmetic2.V MvPolynomial _root_.AbcStatement Arithmetic2.V.EffectiveForm PolynomialRingsNs1314
open Fintype (card)

theorem mvpoly_poly_le_lem_184 : PolynomialRingsNs1314 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 speed g d hd
  have mono : ∀ {a b : ℕ} {P : MvPolynomial (Fin d) ℤ}, a ≤ b → Bounded2 a P → Bounded2 b P :=
      fun {a b P} =>
    (witt_subspace_eq_of_mvpoly_poly_lem_350 (Fin d) (Fin d) a b P P).1
  let lam : (Fin d → Fin (2 * g + 1)) → Fin d → ℤ := fun f a => ((f a : ℕ) : ℤ) - g
  let x : (Fin d → Fin (2 * g + 1)) → MvPolynomial (Fin d) ℤ := fun f => ∑ a, C (lam f a) * X a
  have hX : ∀ a : Fin d, Bounded2 1 (X a : MvPolynomial (Fin d) ℤ) :=
      (witt_subspace_eq_of_mvpoly_poly_lem_350 (Fin d) (Fin d) 0 0 0 0).2.2.1
  have hx : ∀ f, Bounded2 ((g + 1 + 2) ^ 2) (x f) := by
    intro f
    have hg : g + 1 ≤ 2 ^ g := Nat.lt_two_pow_self
    have term : ∀ a ∈ (Finset.univ : Finset (Fin d)), Bounded2 (g + 1) (C (lam f a) * X a) := by
      intro a _
      have hC := (witt_subspace_eq_of_mvpoly_poly_lem_350 (Fin d) (Fin d) g 0 0 0).2.2.2.1 (lam f a)
          (by have := (f a).isLt; simp only [lam]; omega)
      exact (witt_subspace_eq_of_mvpoly_poly_lem_350 (Fin d) (Fin d) g 1 (C (lam f a)) (X a)).2.2.2.2.2.2.1 hC (hX a)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsum, -⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350 (Fin d) (Fin d) (g + 1) 0 0 0
    have := (hsum Finset.univ (fun a => C (lam f a) * X a) term).1
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact mono (by nlinarith) this
  choose ξ h_mem_hyp_2296 h_diff_hyp_14 using fun f => speed (g + 1) d (x f) (by omega) (hx f)
  have e : g + 1 + 2 = g + 3 := by omega
  rw [e] at h_mem_hyp_2296 h_diff_hyp_14
  refine ⟨Fin d ⊕ ((Fin d → Fin (2 * g + 1)) × (Option (Option (Fin d × Fin d)) → Fin (d ^ d + 1))),
    inferInstance, Sum.elim X fun p => ξ p.1 p.2, ?_, ?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_option,
        Fintype.card_fin]
    exact card_le_of_matrix_lem_2 hd
  · rintro (a | p)
    · have h1 : 1 ≤ tower 2 ((g + 3) ^ 4) := Nat.one_le_two_pow
      exact mono h1 (hX a)
    · exact h_mem_hyp_2296 p.1 p.2
  · refine ⟨fun a => ⟨Sum.inl a, rfl⟩, fun l hl => ?_⟩
    let f : Fin d → Fin (2 * g + 1) := fun a => ⟨(l a + g).toNat, by have := hl a; omega⟩
    have hf : lam f = l := funext fun a => by have := hl a; simp only [lam, f]; omega
    have hd' := h_diff_hyp_14 f
    simp only [x, hf] at hd'
    intro F _ w θ Λ z β r core_arithmetic_prop_of_prime_lem_8 hz hΛ hξ hr
    exact hd' F w θ Λ z β r core_arithmetic_prop_of_prime_lem_8 hz hΛ (fun i => hξ (Sum.inr (f, i))) hr

end ExplicitBounds.CountingFieldsBounds.TowerConstants
