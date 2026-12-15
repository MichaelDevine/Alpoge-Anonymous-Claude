module
public import Proofs.SchemesCurves.CompleteVarietiesPlace

@[expose] public section

namespace Arithmetic2.CompleteVarieties
open NumberField Module TopologicalSpace

def CoreArithmeticStruct320 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (K A : V.SchemesCurvesNs8) (p : ℕ) (D : Fin p → V.SchemesCurvesNs8),
    K.WittSubspaceNs614 → A.MatrixLinearNs2662 → (∀ i, (D i).IsClosedExistsPred2) → ∀ (r : ℕ) (ε : ℝ), 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (h_step_hyp_62784 abelianHeightsDef_64 : V.SchemesCurvesNs790) (discrLogAbsDef_6 : Fin p → V.SchemesCurvesNs790),
    K.IsLogAbsExistsPred14 h_step_hyp_62784 → A.IsLogAbsExistsPred14 abelianHeightsDef_64 → (∀ i, (D i).IsLogAbsExistsPred14 (discrLogAbsDef_6 i)) →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.CoreArithmeticNs62 F, P.pt ∉ Z →
    ∀ (T : Finset (Place F)) (j : T → Fin p),
      h_step_hyp_62784.height_2 P + (∑ w : T, (discrLogAbsDef_6 (j w) F P w - w.1.logNorm)) / finrank k F ≤ discrFinrankLogDef_2 k F + ε * abelianHeightsDef_64.height_2 P + C

def CoreArithmeticStruct510 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (K A : V.SchemesCurvesNs8) (p : ℕ) (D : Fin p → V.SchemesCurvesNs8),
    K.WittSubspaceNs614 → A.MatrixLinearNs2662 → (∀ i, (D i).IsClosedExistsPred2) → ∀ ε : ℝ, 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (h_step_hyp_62784 abelianHeightsDef_64 : V.SchemesCurvesNs790) (discrLogAbsDef_6 : Fin p → V.SchemesCurvesNs790),
    K.IsLogAbsExistsPred14 h_step_hyp_62784 → A.IsLogAbsExistsPred14 abelianHeightsDef_64 → (∀ i, (D i).IsLogAbsExistsPred14 (discrLogAbsDef_6 i)) → ∀ r : ℕ,
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.CoreArithmeticNs62 F, P.pt ∉ Z →
    ∀ (T : Finset (Place F)) (j : T → Fin p),
      h_step_hyp_62784.height_2 P + (∑ w : T, (discrLogAbsDef_6 (j w) F P w - w.1.logNorm)) / finrank k F ≤
        ε * abelianHeightsDef_64.height_2 P + C * (1 + Real.log |(discr F : ℝ)|)

def FinrankStruct140 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (K D A : V.SchemesCurvesNs8),
    K.WittSubspaceNs614 → D.IsClosedExistsPred2 → A.MatrixLinearNs2662 → ∀ (r : ℕ) (ε : ℝ), 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (S : Finset (Place k)) (h_step_hyp_62784 discrLogAbsDef_6 abelianHeightsDef_64 : V.SchemesCurvesNs790),
    K.IsLogAbsExistsPred14 h_step_hyp_62784 → D.IsLogAbsExistsPred14 discrLogAbsDef_6 → A.IsLogAbsExistsPred14 abelianHeightsDef_64 →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.CoreArithmeticNs62 F, P.pt ∉ Z →
    h_step_hyp_62784.height_2 P + discrLogAbsDef_6.IsFinrankSumExistsPred P S ≤ discrFinrankLogDef_2 k F + ε * abelianHeightsDef_64.height_2 P + C

def FinrankStruct38 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (K D A : V.SchemesCurvesNs8),
    K.WittSubspaceNs614 → D.IsClosedExistsPred2 → A.MatrixLinearNs2662 → ∀ (r : ℕ) (ε : ℝ), 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (S : Finset (Place k)) (h_step_hyp_62784 discrLogAbsDef_6 abelianHeightsDef_64 : V.SchemesCurvesNs790),
    K.IsLogAbsExistsPred14 h_step_hyp_62784 → D.IsLogAbsExistsPred14 discrLogAbsDef_6 → A.IsLogAbsExistsPred14 abelianHeightsDef_64 →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.CoreArithmeticNs62 F, P.pt ∉ Z →
    h_step_hyp_62784.height_2 P + discrLogAbsDef_6.height_2 P ≤ discrLogAbsDef_6.idealDef_112 P S + discrFinrankLogDef_2 k F + ε * abelianHeightsDef_64.height_2 P + C

def SumStruct140 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (K D A : V.SchemesCurvesNs8),
    K.WittSubspaceNs614 → D.IsClosedExistsPred2 → A.MatrixLinearNs2662 → ∀ ε : ℝ, 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (S : Finset (Place F))
    (h_step_hyp_62784 discrLogAbsDef_6 abelianHeightsDef_64 : V.SchemesCurvesNs790), K.IsLogAbsExistsPred14 h_step_hyp_62784 → D.IsLogAbsExistsPred14 discrLogAbsDef_6 → A.IsLogAbsExistsPred14 abelianHeightsDef_64 →
  ∃ C : ℝ, ∀ P : V.CoreArithmeticNs62 F, P.pt ∉ Z →
    h_step_hyp_62784.height_2 P + (∑ w ∈ S, discrLogAbsDef_6 F P w) / finrank k F ≤ ε * abelianHeightsDef_64.height_2 P + C

end Arithmetic2.CompleteVarieties
