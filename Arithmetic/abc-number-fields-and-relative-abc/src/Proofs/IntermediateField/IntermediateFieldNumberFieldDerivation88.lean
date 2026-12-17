import Proofs.NumberField.NumberFieldMvpolyCardDefs
import Proofs.Topology.PrimeFilterFinset

section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934
open aux_sym_4157 NumberField MvPolynomial Module Matrix aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field aux_sym_5167.V.aux_sym_6479
open aux_sym_5167.V.aux_sym_6479.aux_sym_66 (aux_sym_195)
open Fintype (card)

def AuxNs245 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) : Prop :=
  ∀ f ∈ z.A, z.val f ≠ 0 → f⁻¹ ∈ z.A

structure AuxStruct121 : Type 1 extends AuxStruct16 where
  γ : Type
  ι : Type
  [h_step_37851 : Fintype γ]
  [h_step_49356 : Fintype ι]
  c : γ → K
  w : ι → K
  m : ℕ
  j : Fin m → γ
  z : AuxStruct13 K ℚ
  isLocal : AuxNs245 z
  mem : (∀ k, c k ∈ z.A) ∧ (∀ l, w l ∈ z.A) ∧ ∀ i, T i ∈ z.A

attribute [instance] AuxStruct121.h_step_37851 AuxStruct121.h_step_49356

namespace AuxStruct121
variable (X : AuxStruct121)

def y : Fin X.m ⊕ Fin X.s → X.K := Sum.elim (X.c ∘ X.j) X.T

def AuxNs32 (g : ℕ) : Prop := AuxNs302 g X.toAuxStruct16 X.y X.c X.w

def row {κ : Type} (v : κ → Derivation ℚ X.K X.K) (f : X.K) : κ → ℚ := fun a => X.z.val (v a f / f)

end AuxStruct121

variable (G G' : ℕ → ℕ)

end aux_sym_5167.V.AuxNs1934

end

end

section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.AuxNs47
open aux_sym_4157 NumberField MvPolynomial aux_sym_5167.V.aux_sym_7037
open Fintype (card)
variable (G G' : ℕ → ℕ)

def subst {π ι F : Type} [CommRing F] (p : π → F) (f : MvPolynomial (π ⊕ ι) ℤ) : MvPolynomial ι F :=
  aeval (Sum.elim (fun k => C (p k)) X) f

def intermediateFieldMvpolyAlgHomDef : Prop := ∀ (K F π ι : Type) [Field K] [CharZero K] [Field F] [CharZero F]
    [Fintype ι] (z : AuxStruct13 K F)
  (p : π → K) (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F), (∀ k, p k ∈ z.A) →
  Subfield.closure (z.A : Set K) = ⊤ → mvpolyFinsetAevalDef_14 T (fun i => subst (z.val ∘ p) (ρ i)) x →
    ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (x' : ι → K') (z' : AuxStruct13 K' F), AuxNs245 z' ∧
      (∀ f ∈ z.A, algebraMap K K' f ∈ z'.A ∧ z'.val (algebraMap K K' f) = z.val f) ∧
      (∀ i, x' i ∈ z'.A ∧ z'.val (x' i) = x i) ∧
          (∀ i ∉ T, aeval (Sum.elim (algebraMap K K' ∘ p) x') (ρ i) = 0) ∧
      (AlgebraicIndependent K fun t : T => x' t) ∧ IntermediateField.adjoin K (Set.range x') = ⊤

end aux_sym_5167.V.AuxNs1934.AuxNs47

end

end
