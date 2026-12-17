import Proofs.Measure.MeasureIntermediateFieldValuationDefs

noncomputable section

namespace aux_sym_5167.AuxNs6225

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def AuxNs1608 (b : Valuation Ω ℝ≥0) (V : ValuationSubring F) : Prop := ∀ a, b a ≤ 1 → algebraMap Ω F a ∈ V

def valuationNnrealDef_9 (P : aux_sym_9762 Ω F) (b : Valuation Ω ℝ≥0) : ValuationSubring F :=
  Classical.epsilon fun V => ∀ f, f ∈ V ↔ P.aux_decl_218 0 f ∧ b (P.val f) ≤ 1

section Model

variable {S : AuxNs5357 L} (M : AuxStruct121 Ω F S) (G : S.aux_sym_10325 → F)

def auxDef_2326 (β : S.aux_sym_10325) : ValuationSubring F :=
  Classical.epsilon fun V => ∀ f, f ∈ V ↔ M.v β.1 f ≤ 1 ∧ β.2.aux_decl_218 0 (M.red β.1 f)

structure AuxStruct59 : Prop where
  ne : ∀ β, G β ≠ 0
  aux_sym_2786 : ∀ β, G (S.aux_sym_2786 β) / G β ∈ M.AuxStruct4 β
  size : ∀ i P P', M.v i (G ⟨i, P⟩) = M.v i (G ⟨i, P'⟩)
  fin : {x : aux_sym_9762 Ω F | x.aux_sym_61 (G (M.sp x)) ≠ 0}.Finite

def aux_sym_2075 : AuxNs84 Ω F := .auxDef_165 fun x => -x.aux_sym_61 (G (M.sp x))

def auxDef_3210 (i : S.ι) : AuxNs84 L (S.K i) := .auxDef_165 fun P => -M.aux_sym_120 Ω ⟨i, P⟩ (G ⟨i, P⟩)

def auxDef_3817 (i : S.ι) : ℤ := (auxDef_3210 M G i).aux_sym_377

def nnrealISupDef (i : S.ι) : ℝ≥0 := ⨆ P, M.v i (G ⟨i, P⟩)

def aux_sym_10002 (φ : F) : ℝ≥0 := Finset.univ.sup fun i => M.v i φ / nnrealISupDef M G i

def auxDef_3305 : Set F := {φ | ∀ β, φ / G β ∈ M.AuxStruct4 β}

def AuxNs6177 (T : Set S.ι) : Prop :=
  S.AuxNs2807 T ∧ (∀ i ∈ T, 2 * (aux_sym_2928 L (S.K i) : ℤ) - 2 < auxDef_3817 M G i) ∧ ∀ i ∉ T, S.d i < auxDef_3817 M G i

def AuxNs1035 (Φ : Finset F) : Prop := ∀ u ∈ Φ, ∀ β, u ∈ M.AuxStruct4 β ∨ u⁻¹ ∈ M.AuxStruct4 β

end Model

structure AuxStruct20 (L F : Type) {Ω : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (t : Ω) where
  S : aux_sym_3292 L t → AuxNs5357 L
  M : ∀ b, AuxStruct121 Ω F (S b)

structure aux_decl_856 {t : Ω} (𝒜 : AuxStruct20 L F t) (X : Frame Ω F) (Φ : Finset F) : Prop where
  model : ∀ b, AuxNs4937 b.1 (𝒜.M b)
  aux_sym_1605 : ∀ b, AuxNs1035 (𝒜.M b) Φ
  flat : AuxNs1717 fun b => Subsingleton (𝒜.S b).ι ∧ ∀ i, AuxNs4021 b.1 ((𝒜.M b).v i) X.x
  type : ∃ Z : Finset (F → L), ∀ b, Subsingleton (𝒜.S b).ι ∨ ∃ R : Set (𝒜.S b).aux_sym_10325,
    (∀ i, ∃ β ∈ R, β.1 = i) ∧ (∀ β ∈ (𝒜.S b).aux_decl_114, β ∈ R) ∧
      ∀ β ∈ R, ∃ ζ ∈ Z, ∀ u ∈ Φ, (𝒜.M b).ev β u = ζ u

end aux_sym_5167.AuxNs6225
