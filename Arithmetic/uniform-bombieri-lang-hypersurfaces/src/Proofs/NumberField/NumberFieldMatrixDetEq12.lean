module
public import Proofs.Weierstrass.WeierstrassGaloisNumberField2
import Proofs.General.AuxLemmas1051
import Proofs.Matrix.MatrixNeZero

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

theorem aux_sym_7241 {T : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : ∀ v, T.mulVec v = v ∨ T.mulVec v = -v) : T = 1 ∨ T = -1 := by
  have aux_sym_10327 : T 1 0 = 0 := by
    rcases h ![1, 0] with h0 | h0 <;>
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h0 1
  have h_step_39727 : T 0 1 = 0 := by
    rcases h ![0, 1] with h1 | h1 <;>
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h1 0
  rcases h ![1, 1] with h2 | h2
  · left
    have a := congrFun h2 0
    have b := congrFun h2 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, aux_sym_10327, h_step_39727] at a b
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, aux_sym_10327, h_step_39727]
  · right
    have a := congrFun h2 0
    have b := congrFun h2 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, aux_sym_10327, h_step_39727] at a b
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, aux_sym_10327, h_step_39727]

theorem aux_sym_3792.aux_sym_4216 {σ : ℂ ≃+* ℂ} {τ₁ τ₂ : ℍ} {S S' : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hj : aux_sym_10519 τ₂ ≠ 0 ∧ aux_sym_10519 τ₂ ≠ 1728) (hS : aux_sym_3792 σ τ₁ τ₂ S)
    (hS' : aux_sym_3792 σ τ₁ τ₂ S') (hd : S.det ≠ 0) (hd' : S'.det ≠ 0) : S' = S ∨ S' = -S := by
  have hΔ : complexDef_55 τ₂ ≠ 0 := aux_ne_zero_lem_40 aux_sym_6140 τ₂
  have aux_sym_5952 : aux_sym_4549 τ₂ = aux_sym_10519 τ₂ := aux_lem_26786.2.2.2.1 τ₂
  have hc₄ : complexDef_157 τ₂ ≠ 0 := by
    intro h
    apply hj.1
    rw [← aux_sym_5952, aux_sym_4549, h]
    simp
  have h_step_48336 : complexDef_214 τ₂ ≠ 0 := by
    intro h
    apply hj.2
    rw [← aux_sym_5952, aux_sym_4549, div_eq_iff hΔ, complexDef_55, h]
    ring
  have hx : ∀ v, weierstrassZmodComplexDef p (S'.mulVec v) τ₂ = weierstrassZmodComplexDef p (S.mulVec v) τ₂ := by
    intro v
    have h := (hS' 0 v).symm.trans (hS 0 v)
    simp only [zmodComplexDef_17] at h
    rw [div_left_inj' hΔ] at h
    exact mul_left_cancel₀ (mul_ne_zero hc₄ h_step_48336) h
  have aux_sym_6094 : ∀ v, S'.mulVec v = S.mulVec v ∨ S'.mulVec v = -S.mulVec v := by
    intro v
    by_cases aux_sym_6589 : v = 0
    · subst aux_sym_6589
      simp
    have ha : S'.mulVec v ≠ 0 := fun h => aux_sym_6589 (Matrix.eq_zero_of_mulVec_eq_zero hd' h)
    have hb : S.mulVec v ≠ 0 := fun h => aux_sym_6589 (Matrix.eq_zero_of_mulVec_eq_zero hd h)
    by_contra hc
    rw [not_or] at hc
    exact (aux_lem_16417.2.2.2.2.2.1 p _ _ ha hb hc.1 hc.2).1 τ₂ (hx v)
  have hu : IsUnit S.det := isUnit_iff_ne_zero.mpr hd
  have hT : ∀ v, (S⁻¹ * S').mulVec v = v ∨ (S⁻¹ * S').mulVec v = -v := by
    intro v
    rw [← Matrix.mulVec_mulVec]
    rcases aux_sym_6094 v with h | h
    · left
      rw [h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul S hu, Matrix.one_mulVec]
    · right
      rw [h, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul S hu, Matrix.one_mulVec]
  have h_step_48782 : S' = S * (S⁻¹ * S') := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv S hu, Matrix.one_mul]
  rcases aux_sym_7241 hT with h | h
  · left
    rw [h_step_48782, h, Matrix.mul_one]
  · right
    rw [h_step_48782, h, Matrix.mul_neg, Matrix.mul_one]

end AuxNs3019.AuxNs273
