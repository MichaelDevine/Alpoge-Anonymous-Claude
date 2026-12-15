import Proofs.ArtinGalois.ParshinBundleArtinGaloisNs206

noncomputable section

namespace Arithmetic2.Parshin

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def MatrixLinearNs622 (b : Valuation Ω ℝ≥0) (V : ValuationSubring F) : Prop := ∀ a, b a ≤ 1 → algebraMap Ω F a ∈ V

def IsArtinGaloisIffPred48 (P : Place Ω F) (b : Valuation Ω ℝ≥0) : ValuationSubring F :=
  Classical.epsilon fun V => ∀ f, f ∈ V ↔ P.suppSumProdDef 0 f ∧ b (P.val f) ≤ 1

section Model

variable {S : MatrixLinearNs2202 L} (M : ComplexAnalyticNs64 Ω F S) (G : S.CoreArithmeticNs3758 → F)

def IsArtinGaloisIffPred16 (β : S.CoreArithmeticNs3758) : ValuationSubring F :=
  Classical.epsilon fun V => ∀ f, f ∈ V ↔ M.v β.1 f ≤ 1 ∧ β.2.suppSumProdDef 0 (M.red β.1 f)

structure AbsStruct16 : Prop where
  ne : ∀ β, G β ≠ 0
  matrix_linear_eq_lem_3368 : ∀ β, G (S.matrix_linear_eq_lem_3368 β) / G β ∈ M.CoreArithmeticNs16 β
  size : ∀ i P P', M.v i (G ⟨i, P⟩) = M.v i (G ⟨i, P'⟩)
  fin : {x : Place Ω F | x.nat_deg_exists_lem (G (M.sp x)) ≠ 0}.Finite

def log_height_le_lem_26 : SchemesCurvesNs8 Ω F := .wittCoeffWittDef fun x => -x.nat_deg_exists_lem (G (M.sp x))

def artinGaloisDef_404 (i : S.ι) : SchemesCurvesNs8 L (S.K i) := .wittCoeffWittDef fun P => -M.idealIdealDef Ω ⟨i, P⟩ (G ⟨i, P⟩)

def artinGaloisDef_464 (i : S.ι) : ℤ := (artinGaloisDef_404 M G i).deg_ne_lem

def artinGaloisDef_732 (i : S.ι) : ℝ≥0 := ⨆ P, M.v i (G ⟨i, P⟩)

def artinGaloisDef_1494 (φ : F) : ℝ≥0 := Finset.univ.sup fun i => M.v i φ / artinGaloisDef_732 M G i

def IsAbsMemPred10 : Set F := {φ | ∀ β, φ / G β ∈ M.CoreArithmeticNs16 β}

def ConvexMeasureConeNs24 (T : Set S.ι) : Prop :=
  S.CoreArithmeticNs1634 T ∧ (∀ i ∈ T, 2 * (genus L (S.K i) : ℤ) - 2 < artinGaloisDef_464 M G i) ∧ ∀ i ∉ T, S.d i < artinGaloisDef_464 M G i

def MatrixLinearNs364 (Φ : Finset F) : Prop := ∀ u ∈ Φ, ∀ β, u ∈ M.CoreArithmeticNs16 β ∨ u⁻¹ ∈ M.CoreArithmeticNs16 β

end Model

structure MatrixLinearNs52 (L F : Type) {Ω : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (t : Ω) where
  S : ArtinGaloisDefsNs6 L t → MatrixLinearNs2202 L
  M : ∀ b, ComplexAnalyticNs64 Ω F (S b)

structure IsAbsExistsPred288 {t : Ω} (𝒜 : MatrixLinearNs52 L F t) (X : Frame Ω F) (Φ : Finset F) : Prop where
  model : ∀ b, CoreArithmeticNs2878 b.1 (𝒜.M b)
  convex_measure_eq_zero_lem_160 : ∀ b, MatrixLinearNs364 (𝒜.M b) Φ
  flat : WittSubspaceNs266 fun b => Subsingleton (𝒜.S b).ι ∧ ∀ i, ArtinGaloisNs1820 b.1 ((𝒜.M b).v i) X.x
  type : ∃ Z : Finset (F → L), ∀ b, Subsingleton (𝒜.S b).ι ∨ ∃ R : Set (𝒜.S b).CoreArithmeticNs3758,
    (∀ i, ∃ β ∈ R, β.1 = i) ∧ (∀ β ∈ (𝒜.S b).convexMeasureDef_14, β ∈ R) ∧
      ∀ β ∈ R, ∃ ζ ∈ Z, ∀ u ∈ Φ, (𝒜.M b).ev β u = ζ u

end Arithmetic2.Parshin
