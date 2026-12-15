module
public import Proofs.MatrixLinear.MatrixLinearNs2836MvpolyPolyMvpoly
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836
open MvPolynomial Arithmetic2.V.EffectiveForm

public theorem mvpoly_poly_le_lem_300 : IsMvpolyPolyNeZeroPred38 := by
  intro G E s s' ι _ w T off F _ x hG hS matrix_linear_le_lem_2438 hy hoff hw hx h0
  have hmono : ∀ {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ}, e ≤ e' → Bounded2 e P → Bounded2 e' P :=
    fun he hP => ⟨hP.1.trans he, hP.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩
  have hw' : ∀ l, AlgOfSize (s + s') E.y (w l) := fun l => by
    obtain ⟨H, hH, hb, h⟩ := matrix_linear_le_lem_2438.2.2 l
    exact ⟨H, hH, hmono (Nat.le_add_right _ _) hb, h⟩
  obtain ⟨H, hH, hb, witt_subspace_eq_zero_lem_174⟩ := hS.1.2.2.2.2.2.2.2.2.1 E (s + s') ι w T off hy hw'
    (hmono (Nat.le_add_left _ _) hoff) hw
  exact ⟨H, hH, hmono (hG.core_arithmetic_le_lem_2330 (i := 1) (by norm_num) le_rfl) hb, witt_subspace_eq_zero_lem_174 F x hx h0⟩

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
