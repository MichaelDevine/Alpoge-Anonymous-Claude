import Proofs.ArtinGalois.SharpFormLogPrimeEq

noncomputable section
namespace Arithmetic2.V.SharpForm
open NumberField Module TopologicalSpace Arithmetic2.CompleteVarieties
open AbcStatement (tower)

def coreArithmeticDef_1056 (G : ℕ → ℕ) (n β : ℕ) : ℕ := n + 2 ^ β * (1 + 2 ^ β * G (2 ^ β))

def polynomialRingsDef_964 (g j : ℕ) : ℕ := tower 3 (10 ^ 15 * (coreArithmeticDef_1056 (WittSubspaceNs66.coreArithmeticDef_1626 0)^[9] g (artinGaloisDef_780 g j) + 1) ^ 5) +
  (tower 3 (sumDef_256 g 3) + tower 4 (sumDef_256 g 4) + 1)

def IsLogEqPred8 : Prop := CoreArithmeticNs2792 (fun g j _ => polynomialRingsDef_964 g j) fun g j d L =>
  polynomialRingsDef_964 g j * (d * (1 + Real.log d) ^ polynomialRingsDef_964 g j + L)

def CoreArithmeticStruct210 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (K A : V.SchemesCurvesNs8) (p : ℕ) (D : Fin p → V.SchemesCurvesNs8),
    K.WittSubspaceNs614 → A.MatrixLinearNs2662 → (∀ i, (D i).IsClosedExistsPred2) → ∀ ε : ℝ, 0 < ε →
  ∃ (B : ℕ) (Z : Closeds V.X), Z ≠ ⊤ ∧ ∀ (h_step_hyp_62784 abelianHeightsDef_64 : V.SchemesCurvesNs790) (discrLogAbsDef_6 : Fin p → V.SchemesCurvesNs790),
    K.IsLogAbsExistsPred14 h_step_hyp_62784 → A.IsLogAbsExistsPred14 abelianHeightsDef_64 → (∀ i, (D i).IsLogAbsExistsPred14 (discrLogAbsDef_6 i)) →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F), P.pt ∉ Z →
    ∀ (T : Finset (Place F)) (j : T → Fin p),
      h_step_hyp_62784.height_2 P + (∑ w : T, (discrLogAbsDef_6 (j w) F P w - w.1.logNorm)) / finrank k F ≤ ε * abelianHeightsDef_64.height_2 P +
        C * ((1 + Real.log (finrank ℚ F)) ^ B + Real.log |(discr F : ℝ)| / finrank ℚ F)

def CoreArithmeticStruct426 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (K D A : V.SchemesCurvesNs8),
    K.WittSubspaceNs614 → D.IsClosedExistsPred2 → A.MatrixLinearNs2662 → ∀ ε : ℝ, 0 < ε →
  ∃ (B : ℕ) (Z : Closeds V.X), Z ≠ ⊤ ∧ ∀ (S : Finset (Place k)) (h_step_hyp_62784 discrLogAbsDef_6 abelianHeightsDef_64 : V.SchemesCurvesNs790),
    K.IsLogAbsExistsPred14 h_step_hyp_62784 → D.IsLogAbsExistsPred14 discrLogAbsDef_6 → A.IsLogAbsExistsPred14 abelianHeightsDef_64 →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F), P.pt ∉ Z →
    h_step_hyp_62784.height_2 P + discrLogAbsDef_6.height_2 P ≤ discrLogAbsDef_6.idealDef_112 P S + ε * abelianHeightsDef_64.height_2 P +
      C * Real.log (2 * finrank ℚ F) ^ B * (1 + Real.log |(discr F : ℝ)| / finrank ℚ F)

end Arithmetic2.V.SharpForm
