import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace103
import Mathlib

section

noncomputable section
namespace aux_sym_5167.V.AuxNs296
open NumberField Height Module aux_sym_4157 MvPolynomial

structure AuxNs100 (P : Pair) : Type 1 where
  B : Type
  [fintype : Fintype B]
  u : B → Fin P.n → P.K
  ne_zero : ∀ β i, u β i ≠ 0
  aux_sym_3190 : ∀ β, P.aux_sym_10671 (u β) ≠ 0

attribute [instance] AuxNs100.fintype

def aux_sym_226 (P : Pair) {F : Type} [Field F] [NumberField F] (z : AuxStruct13 P.K F) : ℝ :=
  logHeight (fun i => z.val (P.x i)) / finrank ℚ F

def mvpolyIdealAevalDef_14 {γ σ L : Type} [CommRing L] (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ))
    (h : MvPolynomial (γ ⊕ σ) ℤ)
    (c : γ → L) (v : σ → L) : Prop :=
  (∀ f ∈ I, aeval (Sum.elim c v) f = 0) ∧ aeval (Sum.elim c v) h ≠ 0

def intermediateFieldMvpolyIdealDef_5 {γ σ : Type} (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (h : MvPolynomial (γ ⊕ σ) ℤ)
    (s : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (c : γ → L) (v : σ → L), mvpolyIdealAevalDef_14 I h c v →
    ∀ T : Fin s → σ, ¬ AlgebraicIndependent (IntermediateField.adjoin ℚ (Set.range c)) (v ∘ T)

def AuxNs4911 {γ σ K : Type} [CommRing K] (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (e : σ → K) : Prop :=
  ∀ f : MvPolynomial σ ℤ, rename Sum.inr f ∈ I ↔ aeval e f = 0

namespace AuxNs100
variable {P : Pair} (𝒰 : AuxNs100 P)

abbrev AuxNs73 : Type := Fin (P.M + 1) ⊕ (𝒰.B × Fin P.n) ⊕ 𝒰.B

def gen : 𝒰.AuxNs73 → P.K := Sum.elim P.x (Sum.elim (fun q => 𝒰.u q.1 q.2) fun β =>
    P.aux_sym_10671 (𝒰.u β))

end AuxNs100

end aux_sym_5167.V.AuxNs296

end

end

section

noncomputable section
namespace aux_sym_5167.V.AuxNs296
open NumberField Height Module aux_sym_4157

variable {F : Type} [Field F] [NumberField F]

theorem place_log_eq_zero_of_finset_lem (ψ : F) (hψ : ψ ≠ 0) (S : Finset (FinitePlace F))
    (hS : ∀ w : FinitePlace F, w ∉ S → w ψ = 1) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ψ) + ∑ w ∈ S, Real.log (w ψ) = 0 := by
  have aux_sym_6589 : ∀ v : InfinitePlace F, 0 < v ψ := fun v => v.1.pos hψ
  have hw : ∀ w : FinitePlace F, 0 < w ψ := fun w => w.1.pos hψ
  have hfin : ∏ᶠ w : FinitePlace F, w ψ = ∏ w ∈ S, w ψ := by
    apply finprod_eq_prod_of_mulSupport_subset
    intro w hw'
    by_contra h
    exact hw' (hS w h)
  have aux_sym_8200 := NumberField.prod_abs_eq_one hψ
  rw [hfin] at aux_sym_8200
  have h := congrArg Real.log aux_sym_8200
  rw [Real.log_one, Real.log_mul (Finset.prod_pos fun v _ => pow_pos (aux_sym_6589 v) _).ne'
    (Finset.prod_pos fun w _ => hw w).ne', Real.log_prod, Real.log_prod] at h
  · simpa only [Real.log_pow] using h
  · intro w _
    exact (hw w).ne'
  · intro v _
    exact (pow_pos (aux_sym_6589 v) _).ne'

end aux_sym_5167.V.AuxNs296

end

end
