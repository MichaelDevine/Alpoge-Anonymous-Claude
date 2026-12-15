import Proofs.PolynomialRings.PolynomialRingsNs2264PolynomialRingsNs1424
import Proofs.PolynomialRings.WittSubspaceNs66PolynomialRingsEqPart2

noncomputable section
namespace Arithmetic2.Variants.PointBounds.PolynomialRingsNs2264
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.WittSubspaceNs66.PolynomialRingsNs1728
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)

namespace PolynomialRingsNs1634

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1226 {F γ ι S : Type} [Field F] [CommRing S] [Algebra F S] (c : γ → F) (t : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : abelianHeightsDef_36 (algebraMap F S ∘ c) t f = aeval t (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [abelianHeightsDef_36, subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    rcases k with k | k <;> simp [abelianHeightsDef_36, subst] at hp ⊢ <;> rw [hp]

end PolynomialRingsNs1634

open PolynomialRingsNs1634 in
theorem polynomial_rings_eq_lem_5224 : PolynomialRingsNs1634 := by
  intro F γ ι K _ _ _ _ _ A φ c coreArithmeticDef_2748 h_step_hyp_61688 hφc T ρ xA x h_step_hyp_52698 witt_subspace_eq_zero_lem_174 hx
  classical
  let J : {i // i ∉ T} → {i // i ∉ T} → A := fun i l => abelianHeightsDef_36 coreArithmeticDef_2748 xA (pderiv (.inr l.1) (ρ i.1))
  have zmodDef_48 : ∀ {S : Type} [Field S] [Algebra F S] (y : ι → S) (i l : ι),
      aeval y (pderiv l (subst c (ρ i))) = abelianHeightsDef_36 (algebraMap F S ∘ c) y (pderiv (.inr l) (ρ i)) := by
    intro S _ _ y i l; rw [polynomial_rings_eq_of_mvpoly_poly_lem_1226, deriv_eq_of_mvpoly_poly_lem_56]
  have hK : ∀ i l, (A.subtype (J i l) : K) = aeval (fun l => (xA l : K)) (pderiv l.1 (subst c (ρ i.1))) := by
    intro i l
    simp only [J]; rw [zmodDef_48, deriv_sum_eq_of_mvpoly_poly_lem_70]
    have e1 : (A.subtype ∘ coreArithmeticDef_2748) = algebraMap F K ∘ c := funext h_step_hyp_61688
    rw [e1]; rfl
  have hQ : ∀ i l, φ (J i l) = aeval x (pderiv l.1 (subst c (ρ i.1))) := by
    intro i l
    simp only [J]; rw [zmodDef_48, deriv_sum_eq_of_mvpoly_poly_lem_70]
    have e1 : (φ ∘ coreArithmeticDef_2748) = algebraMap F F ∘ c := funext fun k => by simp [hφc k]
    have e2 : (φ ∘ xA) = x := funext h_step_hyp_52698
    rw [e1, e2]
  have hsum : ∀ (v : {i // i ∉ T} → F) (a : ι → F),
      ∑ l, (if h : l ∈ T then 0 else v ⟨l, h⟩) * a l = ∑ l : {i // i ∉ T}, v l * a l := by
    intro v a
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun i _ => by rw [dite_eq_left i.2, zero_mul]), zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [dite_eq_right l.2]
  have h_step_hyp_1956 : ∀ (v : ι → K) (a : ι → K), (∀ l ∈ T, v l = 0) →
      ∑ l, v l * a l = ∑ l : {i // i ∉ T}, v l * a l := by
    intro v a h_step_hyp_43026
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun i _ => by rw [h_step_hyp_43026 i i.2, zero_mul]), zero_add]
  have diff_det_eq_of_matrix_lem_6 : (Matrix.of fun i l => φ (J i l)).det ≠ 0 := by
    intro h0
    obtain ⟨v, core_arithmetic_eq_lem_15176, h_lt_hyp_794⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have abs_sum_le_lem_246 := hx.2 (fun l => if h : l ∈ T then 0 else v ⟨l, h⟩) (fun l hl => by simp [hl]) (fun i hi => by
      rw [hsum]
      have h1 := congrFun h_lt_hyp_794 ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, hQ, Pi.zero_apply] at h1
      rw [← h1]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _)
    apply core_arithmetic_eq_lem_15176; funext l
    simpa [dite_eq_right l.2] using congrFun abs_sum_le_lem_246 l.1
  have h_matrix_det_ne_zero_hyp_2 : (Matrix.of fun i l => (J i l : K)).det ≠ 0 := by
    have e : (Matrix.of fun i l => (J i l : K)).det = A.subtype (Matrix.of J).det := by
      rw [RingHom.map_det]; rfl
    have e' : φ (Matrix.of J).det = (Matrix.of fun i l => φ (J i l)).det := by
      rw [RingHom.map_det]; rfl
    rw [e]; intro h0; apply diff_det_eq_of_matrix_lem_6; rw [← e']
    have : (Matrix.of J).det = 0 := Subtype.ext (by simpa using h0)
    rw [this, map_zero]
  refine ⟨witt_subspace_eq_zero_lem_174, fun v h_step_hyp_43026 core_arithmetic_eq_lem_15176 => ?_⟩
  have hw := Matrix.eq_zero_of_mulVec_eq_zero h_matrix_det_ne_zero_hyp_2 (v := fun l : {i // i ∉ T} => v l) (funext fun i => by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    have h1 := core_arithmetic_eq_lem_15176 i.1 i.2
    rw [h_step_hyp_1956 v _ h_step_hyp_43026] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm, ← hK]; rfl)
  funext l
  by_cases hl : l ∈ T
  · exact h_step_hyp_43026 l hl
  · exact congrFun hw ⟨l, hl⟩

end Arithmetic2.Variants.PointBounds.PolynomialRingsNs2264
