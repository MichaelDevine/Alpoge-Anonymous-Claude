import Proofs.PolynomialRings.SMvpolyPolyFinrank
import Proofs.PolynomialRings.SOpt
set_option autoImplicit false
namespace UniformPoints2.PolynomialRingsNs558.S
open MvPolynomial
theorem polynomial_rings_eq_lem_4616 (iso : UniformPoints2.S.CardStruct2) : UniformPoints2.S.IsMvpolyPolyIdealExistsPred138 := by
  intro k _ _ _ L _ _ N δ X ξ ⟨T, deriv_coeff_nat_deg_le_lem_2, zmodDef_180⟩ h top c l σ _ a b w artin_galois_eq_lem_276 cont_sum_eq_lem_2 ind n
  subst zmodDef_180
  have H := ideal_exists_of_prime_lem (c := c + 1) (B := (c + 1 + 1) ^ Fintype.card (Fin N)) (T := T) (ξ := ξ) (fun Ω _ _ _ T' d => iso Ω (Fin N) (c + 1) T' d)
    (fun A m => (deriv_coeff_nat_deg_le_lem_2 A m).trans (Nat.le_succ_of_le l)) h top (Nat.le_add_left 1 c) (w := w) (fun i => by
      by_cases z : aeval ξ b = 0
      · exact ⟨0, 1, by simp, by simp, by simp, by simp [w, z]⟩
      · exact ⟨a i, b, (artin_galois_eq_lem_276 i).trans c.le_succ, cont_sum_eq_lem_2.trans c.le_succ, z, rfl⟩) ind n
  rw [Fintype.card_fin] at H
  exact H
end UniformPoints2.PolynomialRingsNs558.S
