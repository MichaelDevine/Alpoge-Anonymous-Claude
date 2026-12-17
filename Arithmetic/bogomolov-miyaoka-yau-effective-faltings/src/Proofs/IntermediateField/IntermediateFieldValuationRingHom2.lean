import Proofs.Valuation.ValuationDerivationSubmoduleDefs
import Proofs.Galois.GaloisIntermediateFieldValuationDefs
import Proofs.Galois.GaloisIntermediateFieldDerivation3
import Proofs.IntermediateField.IntermediateFieldRingHomAlgHomDefs

noncomputable section

namespace aux_sym_5167.AuxNs727

open AuxNs6291 IntermediateField
open scoped NNReal

def size {K : Type} (v : K → ℝ≥0) (A : Finset K) : ℝ≥0 := 1 ⊔ A.sup v

def ht (L : Type) {Ω K : Type} [Field L] [Field Ω] [Algebra L Ω] (t : Ω) (i : K → Ω) (A : Finset K) : ℝ :=
  aux_sym_181 fun b : aux_sym_3292 L t => Real.log (size (fun a => b.1 (i a)) A)

def aux_decl_511 {K : Type} (v : K → ℝ≥0) (P N : Finset K) (c : K) : ℝ :=
  Real.log (size v P) - Real.log (size v N) + aux_sym_6360 (v c)

def auxDef_1259 {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (X : Frame Ω F)
    (p : ∀ (L Ω' F' : Type) [Field L] [Field Ω'] [Field F'] [Algebra L Ω'] [Algebra Ω' F'] [AuxNs699 Ω' F'] (_ : Ω')
      (_ : Frame Ω' F') (_ : Ω →+* Ω'), (F →+* F') → Prop) : Prop :=
  ∀ (L Ω' F' : Type) [Field L] [Field Ω'] [Field F'] [Algebra L Ω'] [Algebra Ω' F'] [AuxNs699 Ω' F'] (t : Ω'),
    AuxNs311 L t → ∀ (X' : Frame Ω' F') (i : Ω →+* Ω') (j : F →+* F'), AuxNs5990 i j → X'.x = j X.x →
      p L Ω' F' t X' i j

def Dual : Prop := ∀ (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [CharZero k] [IsAlgClosed Ω]
  (P N H Z : Finset Ω) (ε : ℝ), 0 < ε → Algebra.IsAlgebraic (adjoin k (H : Set Ω)) Ω →
  (∀ (L Ω' : Type) [Field L] [Field Ω'] [Algebra L Ω'] (t : Ω'), AuxNs311 L t → ∀ i : Ω →+* Ω',
    (∀ c, ∃ l, i (algebraMap k Ω c) = algebraMap L Ω' l) → ε * ht L t i H ≤ ht L t i P - ht L t i N) →
  ∃ (n : ℕ) (f : Ω), f ≠ 0 ∧ ∀ v : Valuation Ω ℝ≥0, (∀ c, c ≠ 0 → v (algebraMap k Ω c) = 1) →
    v f * size v N ^ n * size v Z ≤ size v P ^ n

def AuxNs100 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [AuxNs699 Ω F] (X : Frame Ω F),
  2 ≤ aux_sym_2928 Ω F → ∀ n ≥ (2 : ℤ), ∃ (s : ℕ) (l : Fin s → F → Ω) (ψ : Finset Ω),
    auxDef_1259 X fun L Ω' _ _ _ _ _ _ _ t X' i j => ∀ (b : aux_sym_3292 L t) (r : ℕ) (e : Fin r → F) (a : Fin r → Ω'),
      (∀ u, e u ∈ X.R n 0) → aux_sym_5384 X' n b.1 (∑ u, a u • j (e u)) * size (fun c => b.1 (i c)) ψ =
        Finset.univ.sup fun τ => b.1 (∑ u, a u * i (l τ (e u)))

end aux_sym_5167.AuxNs727
