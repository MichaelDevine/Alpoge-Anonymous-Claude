module

public import Proofs.MvPolynomial.MvpolyExpLog
public import Proofs.MvPolynomial.MvpolyPolyMatrix9

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303.AuxNs47
open MvPolynomial aux_sym_5167.V.aux_sym_7037
open aux_sym_5167.aux_sym_10678.AuxNs6472 (mvpolyCoeffSumDef_18)
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst AuxNs5252)

namespace AuxNs6502

theorem aux_sym_2151 {σ υ : Type} (p : σ → ℚ) (x : υ → ℚ) (P : MvPolynomial (σ ⊕ υ) ℤ) :
    aeval x (subst p P) = aeval (Sum.elim p x) P := by
  unfold subst
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P k h =>
    simp only [map_mul, h]
    rcases k with a | b <;> simp

theorem aux_sym_3468 {σ υ : Type} [DecidableEq υ] (p : σ → ℚ) (i : υ) (P : MvPolynomial (σ ⊕ υ) ℤ) :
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

theorem eq_of_mvpoly_lem_156 {σ υ h_step_49049 : Type} (p : σ → ℚ) (f : υ → h_step_49049) (P : MvPolynomial (σ ⊕ υ) ℤ) :
    subst p (rename (Sum.map id f) P) = rename f (subst p P) := by
  unfold subst
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P k h =>
    simp only [map_mul, h]
    rcases k with a | b <;> simp

theorem mvpoly_eq_of_list_lem_5 {σ υ : Type} [DecidableEq υ] (p : σ → ℚ) (ℓ : List υ) (P : MvPolynomial (σ ⊕ υ) ℤ) :
    subst p (ℓ.foldr (fun i Q => pderiv (Sum.inr i) Q) P) = ℓ.foldr (fun i Q => pderiv i Q) (subst p P) := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => simp only [List.foldr_cons, aux_sym_3468, ih]

theorem mvpoly_le_lem_333 {σ υ : Type} (p : σ → ℚ) (P : MvPolynomial (σ ⊕ υ) ℤ) :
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

theorem mvpoly_le_of_list_lem_3 {α κ : Type} (e : α → κ) (ℓ : List α) (P : MvPolynomial κ ℤ) :
    (ℓ.foldr (fun i Q => pderiv (e i) Q) P).totalDegree ≤ P.totalDegree ∧
      mvpolyCoeffSumDef_18 (ℓ.foldr (fun i Q => pderiv (e i) Q) P) ≤ P.totalDegree ^ ℓ.length * mvpolyCoeffSumDef_18 P := by
  induction ℓ with
  | nil => simp
  | cons i ℓ ih =>
    refine ⟨(AuxNs3435.aux_sym_6705 _ _).trans ih.1, ?_⟩
    calc mvpolyCoeffSumDef_18 (pderiv (e i) (ℓ.foldr (fun i Q => pderiv (e i) Q) P))
        ≤ (ℓ.foldr (fun i Q => pderiv (e i) Q) P).totalDegree * mvpolyCoeffSumDef_18 (ℓ.foldr (fun i Q => pderiv (e i) Q) P) :=
          AuxNs3435.mvpoly_le_lem_128 _ _
      _ ≤ P.totalDegree * (P.totalDegree ^ ℓ.length * mvpolyCoeffSumDef_18 P) := Nat.mul_le_mul ih.1 ih.2
      _ = P.totalDegree ^ (i :: ℓ).length * mvpolyCoeffSumDef_18 P := by rw [List.length_cons, pow_succ]; ring

end AuxNs6502

open AuxNs6502 in
theorem aux_lem_19308 : AuxNs6502 := by
  intro h_step_26491 σ τ _ _ p U ρ ω H het aux_sym_8036 aux_sym_6647
  have hx' : ∃ x' : U → ℚ, (∀ t : U, (t : τ) ∈ (∅ : Finset τ) → x' t = ω t) ∧ aeval x' (subst p H) ≠ 0 := by
    by_contra hc
    push Not at hc
    refine aux_sym_8036 (MvPolynomial.funext fun x => ?_)
    simpa [MvPolynomial.coe_aeval_eq_eval] using hc x (by simp)
  have h_step_17180 : aeval (fun t : U => ω t) (subst p H) = 0 := by
    rw [aux_sym_2151]
    exact aux_sym_6647
  obtain ⟨ℓ, j, -, hlen, h_step_27158⟩ := h_step_26491 τ ℚ ℚ U ∅ (fun i => subst p (ρ i)) ω (subst p H) het hx' h_step_17180
  have hsize := mvpoly_le_of_list_lem_3 (Sum.inr : U → σ ⊕ U) ℓ H
  have hD : ℓ.length ≤ H.totalDegree := hlen.trans (mvpoly_le_lem_333 p H)
  refine ⟨j, j.2, rename (Sum.map id Subtype.val) (ℓ.foldr (fun i Q => pderiv (Sum.inr i) Q) H),
    (totalDegree_rename_le _ _).trans hsize.1, ?_, ?_⟩
  · refine (AuxNs3435.le_of_mvpoly_lem_15 _ _).trans (hsize.2.trans (Nat.mul_le_mul_right _ ?_))
    rcases Nat.eq_zero_or_pos H.totalDegree with h0 | hpos
    · have hl : ℓ.length = 0 := by omega
      rw [h0, hl]
    · exact Nat.pow_le_pow_right hpos hD
  · have h_step_28212 : (fun i => subst p (Function.update ρ (j : τ)
        (rename (Sum.map id Subtype.val) (ℓ.foldr (fun i Q => pderiv (Sum.inr i) Q) H)) i)) =
        Function.update (fun i => subst p (ρ i)) (j : τ)
          (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) (subst p H))) := by
      funext i
      rw [Function.apply_update (fun _ => subst p) ρ (j : τ), eq_of_mvpoly_lem_156, mvpoly_eq_of_list_lem_5]
    rw [h_step_28212]
    exact h_step_27158

end aux_sym_5167.V.AuxNs1303.AuxNs47
