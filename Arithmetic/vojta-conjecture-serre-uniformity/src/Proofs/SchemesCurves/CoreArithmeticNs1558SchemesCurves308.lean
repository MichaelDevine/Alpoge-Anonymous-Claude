module
public import Proofs.SchemesCurves.CoreArithmeticNs2554DefsLinearRecurrence166
public import Proofs.CoreArithmetic.AbcStatementTower

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs1558
open AbcStatement AlgebraicGeometry NumberField Module TopologicalSpace Arithmetic2.V.EffectiveForm Arithmetic2.CompleteVarieties Arithmetic2.CompleteVarieties.CoreArithmeticNs2554 SchemesCurvesPointsNs

def schemesCurvesDef_308 (a j : ℕ) : ℕ := tower 3 ((j + 2) ^ tower 2 (10 ^ 11 * (a + 1) ^ 2))

def schemesCurvesDef_872 (g : ℕ) : ℕ := tower 6 (10 ^ 12 * (g + 1) ^ 2)

def CoreArithmeticNs2792 (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g n : ℕ) (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (q s : ℕ) (𝒜 : V.MatrixLinearNs52 q s) (K A : V.SchemesCurvesNs8)
    (φ : V.K) (κ a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.PolynomialRingsNs10 g →
    K.IsSchemesCurvesIffPred46 (φ • finrankSubmoduleMatrixDef 𝒜.τ) → AlgOfSize g 𝒜.τ φ → (∀ i, 𝒜.MvpolyPolyStruct58 g K i (κ i)) →
    A.IsCoreArithmeticNeZeroPred6 m σ → m ≤ g → (∀ l, AlgOfSize g 𝒜.τ (σ l)) → (∀ i, 𝒜.MvpolyPolyStruct58 g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    Exceptional (e g n (finrank ℚ F)) (P.value_2 ∘ 𝒜.τ) ∨
    ∀ (b : Place F → Fin (q + 1)) (T : Finset (Place F)) (Y W : T → V.X.IdealSheafData) (c : T → ℚ≥0)
      (h j : T → Fin g → V.K), (∀ w, 𝒜.IsCoprimeLePred18 P w (b w)) → (∀ w, IsIdealValProdExistsPred (Y w) (c w) (W w) ∧
        (c w).num + (c w).den ≤ g ∧ IsSumIffPred4 (Y w) (𝒜.U (b w)) (h w) ∧ IsSumIffPred4 (W w) (𝒜.U (b w)) (j w) ∧
        ∀ i, AlgOfSize g 𝒜.τ (h w i) ∧ AlgOfSize g 𝒜.τ (j w i)) →
      (∑ᶠ w : Place F, -Real.log (w.norm (P.value_2 (κ (b w))))) +
          ∑ w : T, (-(c w : ℝ) * Real.log (⨆ i, w.1.norm (P.value_2 (h w i))) +
            Real.log (⨆ i, w.1.norm (P.value_2 (j w i))) - w.1.logNorm) ≤
        1 / (n + 1) * (∑ᶠ w : Place F, -Real.log (w.norm (P.value_2 (a (b w))))) +
          err g n (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def IsCoreArithmeticEqPred600 : Prop := CoreArithmeticNs2792 (fun g n d => schemesCurvesDef_308 (g + d) n) fun g n d L => L + schemesCurvesDef_308 (g + d) n

def IsLogEqPred4 : Prop := CoreArithmeticNs2792 (fun g n _ => schemesCurvesDef_308 g n) fun g n d L =>
  schemesCurvesDef_308 g n * (d * (1 + Real.log d) ^ schemesCurvesDef_308 g n + L)

def IdealStruct46 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (K A : V.SchemesCurvesNs8) (p : ℕ) (Y W : Fin p → V.X.IdealSheafData)
    (c : Fin p → ℚ≥0), K.WittSubspaceNs614 → A.MatrixLinearNs2662 → (∀ i, IsIdealValProdExistsPred (Y i) (c i) (W i)) → ∀ ε : ℝ, 0 < ε →
  ∃ (B : ℕ) (Z : Closeds V.X), Z ≠ ⊤ ∧ ∀ (h_step_hyp_62784 abelianHeightsDef_64 : V.SchemesCurvesNs790) (val_fld_2586 ideal_mem_lem_64 : Fin p → V.SchemesCurvesNs790),
    K.IsLogAbsExistsPred14 h_step_hyp_62784 → A.IsLogAbsExistsPred14 abelianHeightsDef_64 → (∀ i, IsLogAbsExistsPred14 (Y i) (val_fld_2586 i)) →
    (∀ i, IsLogAbsExistsPred14 (W i) (ideal_mem_lem_64 i)) →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F), P.pt ∉ Z →
    ∀ (T : Finset (Place F)) (j : T → Fin p),
      h_step_hyp_62784.height_2 P + (∑ w : T, ((c (j w) : ℝ) * val_fld_2586 (j w) F P w - ideal_mem_lem_64 (j w) F P w - w.1.logNorm)) / finrank k F ≤
        ε * abelianHeightsDef_64.height_2 P + C * ((1 + Real.log (finrank ℚ F)) ^ B + Real.log |(discr F : ℝ)| / finrank ℚ F)

end Arithmetic2.CoreArithmeticNs1558
