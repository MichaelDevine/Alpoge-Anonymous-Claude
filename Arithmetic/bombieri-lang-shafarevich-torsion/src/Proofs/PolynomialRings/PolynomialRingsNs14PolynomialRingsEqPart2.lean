module

public import Proofs.PolynomialRings.PolynomialRingsNs14ArtinGalois40
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySupp

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm.PolynomialRingsNs14
open MvPolynomial Arithmetic2.V.EffectiveForm
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (mvpolyPolySuppDef_48)
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst PolynomialRingsNs1760)

namespace PolynomialRingsNs2186

theorem polynomial_rings_eq_of_mvpoly_poly_lem_232 {σ υ : Type} (p : σ → ℚ) (x : υ → ℚ) (P : MvPolynomial (σ ⊕ υ) ℤ) :
    aeval x (subst p P) = aeval (Sum.elim p x) P := by
  unfold subst
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P k h =>
    simp only [map_mul, h]
    rcases k with a | b <;> simp

theorem deriv_eq_of_mvpoly_poly_lem_56 {σ υ : Type} [DecidableEq υ] (p : σ → ℚ) (i : υ) (P : MvPolynomial (σ ⊕ υ) ℤ) :
    subst p (pderiv (Sum.inr i) P) = pderiv i (subst p P) := by
  unfold subst
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P k h =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, h]
    rcases k with a | b
    · simp
    · by_cases hb : b = i
      · subst hb
        simp
      · have hb' : (Sum.inr b : σ ⊕ υ) ≠ Sum.inr i := fun e => hb (Sum.inr_injective e)
        simp [pderiv_X_of_ne hb', pderiv_X_of_ne hb]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_696 {σ υ h_step_hyp_55390 : Type} (p : σ → ℚ) (f : υ → h_step_hyp_55390) (P : MvPolynomial (σ ⊕ υ) ℤ) :
    subst p (rename (Sum.map id f) P) = rename f (subst p P) := by
  unfold subst
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P k h =>
    simp only [map_mul, h]
    rcases k with a | b <;> simp

theorem deriv_eq_of_mvpoly_poly_lem_150 {σ υ : Type} [DecidableEq υ] (p : σ → ℚ) (ℓ : List υ) (P : MvPolynomial (σ ⊕ υ) ℤ) :
    subst p (ℓ.foldr (fun i Q => pderiv (Sum.inr i) Q) P) = ℓ.foldr (fun i Q => pderiv i Q) (subst p P) := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => simp only [List.foldr_cons, deriv_eq_of_mvpoly_poly_lem_56, ih]

theorem tot_deg_le_of_mvpoly_poly_lem_340 {σ υ : Type} (p : σ → ℚ) (P : MvPolynomial (σ ⊕ υ) ℤ) :
    (subst p P).totalDegree ≤ P.totalDegree := by
  unfold subst
  conv_lhs => rw [P.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans (le_totalDegree hm))
  refine (totalDegree_pow _ _).trans ?_
  rcases k with a | b
  · simp
  · simp [totalDegree_X]

theorem deriv_tot_deg_le_of_mvpoly_poly_lem_20 {α κ : Type} (e : α → κ) (ℓ : List α) (P : MvPolynomial κ ℤ) :
    (ℓ.foldr (fun i Q => pderiv (e i) Q) P).totalDegree ≤ P.totalDegree ∧
      mvpolyPolySuppDef_48 (ℓ.foldr (fun i Q => pderiv (e i) Q) P) ≤ P.totalDegree ^ ℓ.length * mvpolyPolySuppDef_48 P := by
  induction ℓ with
  | nil => simp
  | cons i ℓ ih =>
    refine ⟨(CombinatoricsGraphNs518.deriv_tot_deg_le_of_mvpoly_poly_lem_30 _ _).trans ih.1, ?_⟩
    calc mvpolyPolySuppDef_48 (pderiv (e i) (ℓ.foldr (fun i Q => pderiv (e i) Q) P))
        ≤ (ℓ.foldr (fun i Q => pderiv (e i) Q) P).totalDegree * mvpolyPolySuppDef_48 (ℓ.foldr (fun i Q => pderiv (e i) Q) P) :=
          CombinatoricsGraphNs518.deriv_tot_deg_le_of_mvpoly_poly_lem_8 _ _
      _ ≤ P.totalDegree * (P.totalDegree ^ ℓ.length * mvpolyPolySuppDef_48 P) := Nat.mul_le_mul ih.1 ih.2
      _ = P.totalDegree ^ (i :: ℓ).length * mvpolyPolySuppDef_48 P := by rw [List.length_cons, pow_succ]; ring

end PolynomialRingsNs2186

open PolynomialRingsNs2186 in
theorem polynomial_rings_exists_lem_496 : PolynomialRingsNs2186 := by
  intro h_eq_hyp_4572 σ τ _ _ p U ρ ω H het coeff_ne_zero_of_val_lem witt_subspace_eq_zero_lem_174
  have hx' : ∃ x' : U → ℚ, (∀ t : U, (t : τ) ∈ (∅ : Finset τ) → x' t = ω t) ∧ aeval x' (subst p H) ≠ 0 := by
    by_contra hc
    push Not at hc
    refine coeff_ne_zero_of_val_lem (MvPolynomial.funext fun x => ?_)
    simpa [MvPolynomial.coe_aeval_eq_eval] using hc x (by simp)
  have h_mem_hyp_1406 : aeval (fun t : U => ω t) (subst p H) = 0 := by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_232]
    exact witt_subspace_eq_zero_lem_174
  obtain ⟨ℓ, j, -, hlen, h_step_hyp_30766⟩ := h_eq_hyp_4572 τ ℚ ℚ U ∅ (fun i => subst p (ρ i)) ω (subst p H) het hx' h_mem_hyp_1406
  have hsize := deriv_tot_deg_le_of_mvpoly_poly_lem_20 (Sum.inr : U → σ ⊕ U) ℓ H
  have hD : ℓ.length ≤ H.totalDegree := hlen.trans (tot_deg_le_of_mvpoly_poly_lem_340 p H)
  refine ⟨j, j.2, rename (Sum.map id Subtype.val) (ℓ.foldr (fun i Q => pderiv (Sum.inr i) Q) H),
    (totalDegree_rename_le _ _).trans hsize.1, ?_, ?_⟩
  · refine (CombinatoricsGraphNs518.mvpoly_poly_supp_le_lem_30 _ _).trans (hsize.2.trans (Nat.mul_le_mul_right _ ?_))
    rcases Nat.eq_zero_or_pos H.totalDegree with h0 | hpos
    · have hl : ℓ.length = 0 := by omega
      rw [h0, hl]
    · exact Nat.pow_le_pow_right hpos hD
  · have h_det_eq_hyp_6 : (fun i => subst p (Function.update ρ (j : τ)
        (rename (Sum.map id Subtype.val) (ℓ.foldr (fun i Q => pderiv (Sum.inr i) Q) H)) i)) =
        Function.update (fun i => subst p (ρ i)) (j : τ)
          (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) (subst p H))) := by
      funext i
      rw [Function.apply_update (fun _ => subst p) ρ (j : τ), polynomial_rings_eq_of_mvpoly_poly_lem_696, deriv_eq_of_mvpoly_poly_lem_150]
    rw [h_det_eq_hyp_6]
    exact h_step_hyp_30766

end Arithmetic2.V.SharpForm.PolynomialRingsNs14
