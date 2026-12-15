import Proofs.WittSubspace.FixedDegreeSystemSubmodulePrime6Part2
import Proofs.WittSubspace.WittSubspaceNs1060MvpolyPolyAbsPart2

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial Arithmetic2.V
open Arithmetic2.V.WittSubspaceNs60 (specialize)
open Arithmetic2.V.EffectiveForm (Bounded2)
open Arithmetic2.V.EffectiveForm.PolynomialRingsNs52.PolynomialRingsNs1166 (mvpoly_poly_inj_le_lem_8 polynomial_rings_prop_of_mvpoly_poly_lem_916)
open Arithmetic2.V.EffectiveForm.PolynomialRingsNs10.LinearRecurrenceNs88 (polynomial_rings_prop_of_mvpoly_poly_lem_1126 polynomial_rings_prop_of_mvpoly_poly_lem_300 witt_subspace_prop_of_mvpoly_poly_lem_190)
open Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310.WittSubspaceNs218 (polynomial_rings_prop_of_mvpoly_poly_lem_1020)
open Arithmetic2.V.WittSubspaceNs60.PolynomialRingsSubstitutionNs (polynomial_rings_eq_of_mvpoly_poly_lem_540)
open Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities.WittSubspaceNs1060 (mvpoly_poly_eq_lem_34)

variable {γ α β κ : Type}

def mvpolyPolyAbsDef_58 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (ρ : κ → MvPolynomial (γ ⊕ α) ℤ) : Option (β ⊕ κ) → MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ
  | some (.inl l) => rename (Sum.map id (Sum.inl ∘ Sum.inl)) den * X (.inr (.inl (.inr l))) -
      rename (Sum.map id (Sum.inl ∘ Sum.inl)) (num l)
  | some (.inr i) => rename (Sum.map id (Sum.inl ∘ Sum.inl)) (ρ i)
  | none => X (.inr (.inr true)) - (1 + X (.inr (.inr false)) * rename
              (Sum.map id (Sum.inl ∘ Sum.inl)) den)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1066 {R : Type} [CommRing R] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (ρ : κ → MvPolynomial (γ ⊕ α) ℤ) (c : γ → R)
    (i : Option (β ⊕ κ)) :
    specialize c (mvpolyPolyAbsDef_58 den num ρ i) =
      IsMvpolyPolyPropPred212 (specialize c den) (fun l => specialize c (num l))
          (fun i => specialize c (ρ i)) i := by
  have hX : ∀ v : (α ⊕ β) ⊕ Bool, specialize c
      (X (Sum.inr v) : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ) = X v :=
    fun v => by simp [specialize]
  have hsub : ∀ P Q : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ, specialize c (P - Q) =
      specialize c P - specialize c Q :=
    fun P Q => map_sub _ P Q
  have matrix_linear_le_lem_250 : ∀ P Q : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ, specialize c (P + Q) =
      specialize c P + specialize c Q :=
    fun P Q => map_add _ P Q
  have hmul : ∀ P Q : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ, specialize c (P * Q) =
      specialize c P * specialize c Q :=
    fun P Q => map_mul _ P Q
  have matrix_linear_le_lem_796 : specialize c (1 : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ) = 1 := map_one _
  rcases i with _ | l | i
  · simp only [mvpolyPolyAbsDef_58, IsMvpolyPolyPropPred212, hsub, matrix_linear_le_lem_250, hmul, matrix_linear_le_lem_796, hX, polynomial_rings_eq_of_mvpoly_poly_lem_540]
  · simp only [mvpolyPolyAbsDef_58, IsMvpolyPolyPropPred212, hsub, hmul, hX, polynomial_rings_eq_of_mvpoly_poly_lem_540]
  · simp only [mvpolyPolyAbsDef_58, IsMvpolyPolyPropPred212, polynomial_rings_eq_of_mvpoly_poly_lem_540]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_726 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (ρ : κ → MvPolynomial (γ ⊕ α) ℤ) {g : ℕ} (hden : Bounded2 g den) (hnum : ∀ l, Bounded2 g (num l))
    (hρ : ∀ i, Bounded2 g (ρ i)) (i : Option (β ⊕ κ)) :
        Bounded2 (2 * g + 4) (mvpolyPolyAbsDef_58 den num ρ i) := by
  rcases i with _ | l | i
  · simp only [mvpolyPolyAbsDef_58]
    have h1 := polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_inj_le_lem_8 (Sum.inr (Sum.inr false) : γ ⊕ ((α ⊕ β) ⊕ Bool)))
      (polynomial_rings_prop_of_mvpoly_poly_lem_1020 (Sum.map id (Sum.inl ∘ Sum.inl)) hden)
    have h2 := polynomial_rings_prop_of_mvpoly_poly_lem_1126 (witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.zero_le (1 + g)) mvpoly_poly_eq_lem_34) h1
    exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_916
        (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega : 1 ≤ 1 + g + 1) (mvpoly_poly_inj_le_lem_8 _)) h2)
  · simp only [mvpolyPolyAbsDef_58]
    exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_916 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 _ hden) (mvpoly_poly_inj_le_lem_8 _))
      (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_1020 _ (hnum l))))
  · simp only [mvpolyPolyAbsDef_58]
    exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_1020 _ (hρ i))

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_38 {R : Type} [CommRing R] (den : MvPolynomial α R) (num : β → MvPolynomial α R)
    (ρ : κ → MvPolynomial α R) (x : (α ⊕ β) ⊕ Bool → R)
    (hw : ∀ l, eval (fun a => x (.inl (.inl a))) den * x (.inl (.inr l)) =
        eval (fun a => x (.inl (.inl a))) (num l))
    (hρ : ∀ i, eval (fun a => x (.inl (.inl a))) (ρ i) = 0)
    (hU : x (.inr true) = 1 + x (.inr false) * eval (fun a => x (.inl (.inl a))) den)
    (i : Option (β ⊕ κ)) :
    eval x (IsMvpolyPolyPropPred212 den num ρ i) = 0 := by
  have hr : ∀ P : MvPolynomial α R, eval x (rename (Sum.inl ∘ Sum.inl) P) =
      eval (fun a => x (.inl (.inl a))) P :=
    fun P => by rw [eval_rename]; rfl
  rcases i with _ | l | i
  · simp only [IsMvpolyPolyPropPred212, map_sub, map_add, map_mul, map_one, eval_X, hr, hU, sub_self]
  · simp only [IsMvpolyPolyPropPred212, map_sub, map_mul, eval_X, hr, hw, sub_self]
  · simp only [IsMvpolyPolyPropPred212, hr, hρ]

end Arithmetic2.FixedDegree
