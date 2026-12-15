import Mathlib
import Proofs.CoreArithmetic.CoreArithmeticNs3352CoreArithmeticExists
import Proofs.CoreArithmetic.CoreArithmeticNs186CoreArithmeticLe

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CoreArithmeticNs3352.CoreArithmeticNs16
open Polynomial

theorem core_arithmetic_eq_lem_18218 {R R' : ℕ} (l : R ≤ R') {z : ℂ} (h : PolynomialRingsNs410 R z) : PolynomialRingsNs410 R' z := by
  obtain ⟨P, p0, d, c, e⟩ := h
  exact ⟨P, p0, d.trans l, fun i => (c i).trans (by exact_mod_cast l), e⟩

theorem core_arithmetic_le_lem_1554 (R : ℕ) : A 1 R ≤ A 9 R := by
  have h : id ≤ ack 6 := fun x => (lt_ack_right 6 x).le
  have := Function.id_le_iterate_of_id_le h 8 (A 1 R)
  simpa [A, ← Function.iterate_add_apply] using this

theorem core_arithmetic_eq_lem_24560 : IsPrimeExistsPred194 := by
  intro R a b hR ha hb
  obtain ⟨-, -, ζ, hζ, -, -, hq, -⟩ := PureShimuraBounds.K.CoreArithmeticNs186.polynomialRingsDef_528 R {a, b} hR (by
    rintro z (rfl | rfl)
    · exact ha
    · simpa using hb)
  refine ⟨ζ, core_arithmetic_eq_lem_18218 (core_arithmetic_le_lem_1554 R) hζ, fun σ hσ => ?_⟩
  have fix : ∀ z ∈ ({a, b} : Set ℂ), σ z = z := fun z m => by
    obtain ⟨q, -, -, e⟩ := hq z m
    rw [← e, PureShimura.TensorLiouvilleNs180.mvpoly_poly_supp_le_lem_98 σ ζ q, hσ]
  exact ⟨fix a (by simp), fix b (by simp)⟩

end PureShimuraBounds.CoreArithmeticNs3352.CoreArithmeticNs16
