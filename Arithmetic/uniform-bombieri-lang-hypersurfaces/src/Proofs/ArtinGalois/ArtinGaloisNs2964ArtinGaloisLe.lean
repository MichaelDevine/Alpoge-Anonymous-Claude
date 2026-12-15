import Proofs.CoreArithmetic.Grp
import Proofs.ArtinGalois.ArtinGaloisNs2964MatrixLinearNs1586
set_option autoImplicit false
open IntermediateField PolynomialRingsNs ArtinGaloisNs2408 TensorLiouvilleNs102 MatrixLinearNs360.EffectiveForm
open Fintype (card)
open MvPolynomial (aeval)
open scoped Classical
noncomputable section
namespace ArtinGaloisNs2964

def IsArtinGaloisLePred56 : Prop := (∀ j j' x x', j ≤ j' → x ≤ x' → A j x ≤ A j' x') ∧ (∀ j x, PolynomialRingsNs1172.T 99 x ≤ A j x) ∧
  (∀ j n x y, n ≤ y + 99 → x ≤ y → (A j)^[n] x ≤ A (j + 1) y) ∧ ∀ j x, 2 ≤ x → A j x ≤ ack (j + 5) x
def CoreArithmeticNs938 : Prop := ∀ g, {a | MatrixLinearNs1586 g a}.encard ≤ (PolynomialRingsNs1172.T 10 g : ℕ) ∧ (∀ a, MatrixLinearNs1586 g a → log_height_finrank_eq_lem a ≤ g + 1) ∧
  (∀ a ∈ ArtinGaloisNs220 g, log_height_finrank_eq_lem a ≤ g → MatrixLinearNs1586 (PolynomialRingsNs1172.T 20 g) a) ∧ (∀ a, PolynomialRingsNs10 g a → MatrixLinearNs1586 (g + 2) a) ∧ (∀ q : ℤ, q.natAbs ≤ g → MatrixLinearNs1586 (g + 1) q) ∧
  (∀ a, (∀ s : AlgebraicNumbers ≃ₐ[ℚ] AlgebraicNumbers, (∀ c, MatrixLinearNs1586 g c → s c = c) → s a = a) → a ∈ ArtinGaloisNs220 g) ∧
  ∃ _ : NumberField (ArtinGaloisNs220 g), Module.finrank ℚ (ArtinGaloisNs220 g) ≤ PolynomialRingsNs1172.T 15 g ∧ (NumberField.discr (ArtinGaloisNs220 g)).natAbs ≤ PolynomialRingsNs1172.T 20 g
def ComplexAnalyticNs108 : Prop := (∀ a b : AlgebraicNumbers, 0 ≤ log_height_finrank_eq_lem a ∧ log_height_finrank_eq_lem (a + b) ≤ log_height_finrank_eq_lem a + log_height_finrank_eq_lem b + 1 ∧ log_height_finrank_eq_lem (a * b) ≤ log_height_finrank_eq_lem a + log_height_finrank_eq_lem b ∧ ∀ n : ℤ, log_height_finrank_eq_lem (a ^ n) = n.natAbs * log_height_finrank_eq_lem a) ∧
  ∀ (κ : Type) [Fintype κ] (g : ℕ) (w : κ → AlgebraicNumbers), (∀ P, Bounded2 g P → log_height_finrank_eq_lem (aeval w P) ≤ g * (∑ l, log_height_finrank_eq_lem (w l) + 1)) ∧
    ∀ (P : Polynomial (MvPolynomial κ ℤ)) (a : AlgebraicNumbers), PolynomialRingsNs1488 g P → P.map (aeval w).toRingHom ≠ 0 →
      P.eval₂ (aeval w).toRingHom a = 0 → log_height_finrank_eq_lem a ≤ (2 * g + 2) * (∑ l, log_height_finrank_eq_lem (w l) + 1)
def ArtinGaloisStruct436 : Prop := ∀ (L τ κ : Type) [Field L] [Algebra AlgebraicNumbers L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L),
  AlgebraicIndependent AlgebraicNumbers y → card τ ≤ g → card κ ≤ g → (∀ l, MatrixLinearNs466 y g (w l)) →
  (∀ (P : Polynomial (MvPolynomial κ ℤ)) (a : L), PolynomialRingsNs1488 g P → P.map (aeval w).toRingHom ≠ 0 →
    P.eval₂ (aeval w).toRingHom a = 0 → MatrixLinearNs466 y (PolynomialRingsNs1172.T 20 g) a) ∧ (∀ a, QuotOfSize g w a → MatrixLinearNs466 y (PolynomialRingsNs1172.T 20 g) a) ∧
  (∀ a, AlgebraicIndependent AlgebraicNumbers w → MatrixLinearNs466 w g a → MatrixLinearNs466 y (PolynomialRingsNs1172.T 20 g) a) ∧
  (¬ AlgebraicIndependent AlgebraicNumbers w → Exceptional (PolynomialRingsNs1172.T 20 g) w) ∧ (1 ≤ g → ∀ t, MatrixLinearNs466 y g (y t)) ∧ ∀ c, MatrixLinearNs1586 g c → MatrixLinearNs466 y g (algebraMap AlgebraicNumbers L c)
def IsFinrankLogAbsExistsPred : Prop := ArtinGaloisNs2186 fun Ω _ _ _ _ G M => (∀ g u, g ≤ G → MatrixLinearNs466 M.y g u → M.ConvexMeasureNs74 u ∧ (M.val u = 0 → u = 0)) ∧
  (∀ (κ : Type) (w : κ → Ω), (∀ l, M.ConvexMeasureNs74 (w l)) → (∀ P : MvPolynomial κ AlgebraicNumbers, M.ConvexMeasureNs74 (aeval w P) ∧
    M.val (aeval w P) = aeval (fun l => M.val (w l)) P) ∧ ∀ P : MvPolynomial κ ℤ, M.ConvexMeasureNs74 (aeval w P) ∧
    M.val (aeval w P) = aeval (fun l => M.val (w l)) P) ∧
  (∀ u, M.ConvexMeasureNs74 u → M.val u ≠ 0 → M.ConvexMeasureNs74 u⁻¹ ∧ M.val u⁻¹ = (M.val u)⁻¹) ∧
  ∀ (p : Polynomial Ω) (p' : Polynomial AlgebraicNumbers) (c : AlgebraicNumbers), (∀ i, M.ConvexMeasureNs74 (p.coeff i) ∧ M.val (p.coeff i) = p'.coeff i) → p' ≠ 0 →
    p'.eval c = 0 → ∃ z, p.eval z = 0 ∧ M.ConvexMeasureNs74 z ∧ M.val z = c
end ArtinGaloisNs2964
