import Proofs.NumberField.NumberFieldMvpolyPoly29
import Proofs.NumberField.NumberFieldDerivationMvpolyEq3

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs395.AuxNs6676
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391 aux_sym_5167.V.AuxNs391.NumberFieldDerivationNs2
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)

namespace AuxNs4848

theorem aux_sym_9795 {F γ ι S : Type} [Field F] [CommRing S] [Algebra F S] (c : γ → F) (t : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : aux_sym_636 (algebraMap F S ∘ c) t f = aeval t (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [aux_sym_636, subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    rcases k with k | k <;> simp [aux_sym_636, subst] at hp ⊢ <;> rw [hp]

end AuxNs4848

open AuxNs4848 in
theorem aux_lem_23427 : AuxNs4848 := by
  intro F γ ι K _ _ _ _ _ A φ c aux_sym_10311 h_step_54585 hφc T ρ xA x h_step_46656 aux_sym_6647 hx
  classical
  let J : {i // i ∉ T} → {i // i ∉ T} → A := fun i l => aux_sym_636 aux_sym_10311 xA (pderiv (.inr l.1) (ρ i.1))
  have aux_sym_1515 : ∀ {S : Type} [Field S] [Algebra F S] (y : ι → S) (i l : ι),
      aeval y (pderiv l (subst c (ρ i))) = aux_sym_636 (algebraMap F S ∘ c) y (pderiv (.inr l) (ρ i)) := by
    intro S _ _ y i l; rw [aux_sym_9795, aux_sym_3468]
  have hK : ∀ i l, (A.subtype (J i l) : K) = aeval (fun l => (xA l : K)) (pderiv l.1 (subst c (ρ i.1))) := by
    intro i l
    simp only [J]; rw [aux_sym_1515, of_mvpoly_lem_168]
    have e1 : (A.subtype ∘ aux_sym_10311) = algebraMap F K ∘ c := funext h_step_54585
    rw [e1]; rfl
  have hQ : ∀ i l, φ (J i l) = aeval x (pderiv l.1 (subst c (ρ i.1))) := by
    intro i l
    simp only [J]; rw [aux_sym_1515, of_mvpoly_lem_168]
    have e1 : (φ ∘ aux_sym_10311) = algebraMap F F ∘ c := funext fun k => by simp [hφc k]
    have e2 : (φ ∘ xA) = x := funext h_step_46656
    rw [e1, e2]
  have hsum : ∀ (v : {i // i ∉ T} → F) (a : ι → F),
      ∑ l, (if h : l ∈ T then 0 else v ⟨l, h⟩) * a l = ∑ l : {i // i ∉ T}, v l * a l := by
    intro v a
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun i _ => by rw [dite_eq_left i.2, zero_mul]), zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [dite_eq_right l.2]
  have h_step_1697 : ∀ (v : ι → K) (a : ι → K), (∀ l ∈ T, v l = 0) →
      ∑ l, v l * a l = ∑ l : {i // i ∉ T}, v l * a l := by
    intro v a h_step_37996
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun i _ => by rw [h_step_37996 i i.2, zero_mul]), zero_add]
  have aux_sym_6395 : (Matrix.of fun i l => φ (J i l)).det ≠ 0 := by
    intro h0
    obtain ⟨v, aux_sym_6589, h_step_19878⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have aux_sym_10642 := hx.2 (fun l => if h : l ∈ T then 0 else v ⟨l, h⟩) (fun l hl => by simp [hl]) (fun i hi => by
      rw [hsum]
      have h1 := congrFun h_step_19878 ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, hQ, Pi.zero_apply] at h1
      rw [← h1]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _)
    apply aux_sym_6589; funext l
    simpa [dite_eq_right l.2] using congrFun aux_sym_10642 l.1
  have h_step_22608 : (Matrix.of fun i l => (J i l : K)).det ≠ 0 := by
    have e : (Matrix.of fun i l => (J i l : K)).det = A.subtype (Matrix.of J).det := by
      rw [RingHom.map_det]; rfl
    have e' : φ (Matrix.of J).det = (Matrix.of fun i l => φ (J i l)).det := by
      rw [RingHom.map_det]; rfl
    rw [e]; intro h0; apply aux_sym_6395; rw [← e']
    have : (Matrix.of J).det = 0 := Subtype.ext (by simpa using h0)
    rw [this, map_zero]
  refine ⟨aux_sym_6647, fun v h_step_37996 aux_sym_6589 => ?_⟩
  have hw := Matrix.eq_zero_of_mulVec_eq_zero h_step_22608 (v := fun l : {i // i ∉ T} => v l) (funext fun i => by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    have h1 := aux_sym_6589 i.1 i.2
    rw [h_step_1697 v _ h_step_37996] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm, ← hK]; rfl)
  funext l
  by_cases hl : l ∈ T
  · exact h_step_37996 l hl
  · exact congrFun hw ⟨l, hl⟩

end aux_sym_5167.AuxNs105.AuxNs395.AuxNs6676
