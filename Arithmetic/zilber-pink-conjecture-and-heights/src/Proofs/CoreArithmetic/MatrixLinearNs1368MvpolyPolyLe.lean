import Proofs.CoreArithmetic.MatrixLinearNs1368MvpolyPolyCard

set_option autoImplicit false
namespace PureShimuraBounds.MatrixLinearNs1368
variable {R j k : ℕ} {f : ℝ → ℝ} {P : ℕ → Prop}
theorem mvpoly_poly_le_of_submodule_lem (h : ∃ c ≤ A j R, P c) (e : j ≤ k := by decide) : ∃ c ≤ A k R, P c := h.imp fun _ p => ⟨ArtinGaloisNs2270.up p.1 e, p.2⟩
theorem IsMatrixLinearLePred (h : ∃ c ≤ A j (A k R), P c) : ∃ c ≤ A (j + k) R, P c := ArtinGaloisNs2270.core_arithmetic_le_lem_2860 ▸ h
variable (B : ContainsSpecialLinear R)
include B
theorem core_arithmetic_ne_zero_lem_70 : PolynomialRingsNs1260 (A j R) fun _ => 3 := suppCoeffSumDef_2 B (a := 3) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide))
theorem card_abs_prod_le_lem {a : ℝ} (h : |a| ≤ R) : PolynomialRingsNs1260 (A j R) fun _ => |a| := fun x p =>
  ((abs_abs a).trans_le h).trans ((le_abs_self _).trans (suppCoeffSumDef_2 B (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl) x p))
theorem core_arithmetic_exists_lem_564 (h : PolynomialRingsNs1260 (A j R) f) : ∃ a ≤ A (j + 1) R, ∀ x, 2 ≤ x → f x ≤ x ^ a := ⟨2 * A j R, ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide)) le_rfl,
  fun x p => (le_abs_self _).trans ((h x (by linarith)).trans (by rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) (by nlinarith) _))⟩
end PureShimuraBounds.MatrixLinearNs1368
