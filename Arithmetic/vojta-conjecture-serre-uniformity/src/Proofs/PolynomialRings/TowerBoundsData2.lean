import Proofs.CoreArithmetic.TowerBoundsCoreArithmeticPred46

noncomputable section
namespace Arithmetic2.TowerBounds
open NumberField Module TopologicalSpace Arithmetic2.V.EffectiveForm Arithmetic2.CompleteVarieties SchemesCurvesPointsNs

section
variable {k : Type} [Field k] [NumberField k] {V : SchemesCurvesPointsNs k}

structure Data2 (K D A : V.SchemesCurvesNs8) (g : ℕ) where
  q : ℕ
  s : ℕ
  atlas : V.MatrixLinearNs52 q s
  φ : V.K
  κ : Fin (q + 1) → V.K
  h : Fin (q + 1) → V.K
  a : Fin (q + 1) → V.K
  m : ℕ
  σ : Fin (V.dim + 1) → V.K
  nonempty : ∀ i, ∃ x, x ∈ (atlas.U i).1
  size : atlas.PolynomialRingsNs10 g
  form : K.IsSchemesCurvesIffPred46 (φ • finrankSubmoduleMatrixDef atlas.τ) ∧ AlgOfSize g atlas.τ φ
  equations : ∀ i, atlas.MvpolyPolyStruct58 g K i (κ i) ∧ atlas.MvpolyPolyStruct58 g D i (h i) ∧ atlas.MvpolyPolyStruct58 g A i (a i)
  sections : A.IsCoreArithmeticNeZeroPred6 m σ ∧ m ≤ g ∧ ∀ l, AlgOfSize g atlas.τ (σ l)

variable {K D A : V.SchemesCurvesNs8} {g : ℕ}

def Data2.mvpoly_poly_tot_deg_ne_zero_lem_28 (Δ : Data2 K D A g) (e : ℕ) : Set V.X :=
  K.supp_eventually_lem ∪ D.supp_eventually_lem ∪ A.supp_eventually_lem ∪ ({x | ∃ i, x ∉ (Δ.atlas.U i).1} ∪ {x | ¬ IsUnitAt x (Δ.σ 0)} ∪
    {x | ∃ H : MvPolynomial (Fin V.dim) ℤ, H ≠ 0 ∧ Bounded2 e H ∧ ¬ IsUnitAt x (MvPolynomial.aeval Δ.atlas.τ H)})

def Data2.IsAbelianHeightsNeZeroPred52 (Δ : Data2 K D A g) (e : ℕ) (ε : ℝ) (h_step_hyp_62784 discrLogAbsDef_6 abelianHeightsDef_64 : V.SchemesCurvesNs790) (N : ℕ+) : Prop :=
  IsCoreArithmeticPropPred46 Δ.atlas K Δ.κ h_step_hyp_62784 (factorial_2 e) N ∧ IsCoreArithmeticPropPred46 Δ.atlas D Δ.h discrLogAbsDef_6 (factorial_2 e) N ∧
    IsCoreArithmeticPropPred46 Δ.atlas A Δ.a abelianHeightsDef_64 (factorial_2 e) N ∧
    (1 < ε → ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F), P.pt ∉ Δ.mvpoly_poly_tot_deg_ne_zero_lem_28 e →
      -Real.log (N : ℕ) ≤ abelianHeightsDef_64.height_2 P / finrank ℚ k)

def IsPrimeSpectrumFinrankLogExistsPred (h_step_hyp_62784 discrLogAbsDef_6 abelianHeightsDef_64 : V.SchemesCurvesNs790) (S : Finset (Place k)) (ε : ℝ) {F : Type} [Field F] [NumberField F]
    [Algebra k F] (P : V.CoreArithmeticNs62 F) (err : ℝ) : Prop :=
  h_step_hyp_62784.height_2 P / finrank ℚ k + discrLogAbsDef_6.height_2 P / finrank ℚ k ≤
    discrLogAbsDef_6.idealDef_112 P S / finrank ℚ k + ε * (abelianHeightsDef_64.height_2 P / finrank ℚ k) + err

def weilTerm (S : Finset (Place k)) (ε : ℝ) (N : ℕ+) : ℝ :=
  (8 + ε) * Real.log (N : ℕ) + 2 * (Real.log 2 + ∑ v ∈ S, v.logNorm)
end

def logRoot (F : Type) [Field F] [NumberField F] : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F

def ClosedStruct4 (G : ℕ → ℕ) (T : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (K D A : V.SchemesCurvesNs8),
    K.WittSubspaceNs614 → D.IsClosedExistsPred2 → A.MatrixLinearNs2662 → (∃ g, Nonempty (Data2 K D A g)) ∧ ∀ (g : ℕ) (Δ : Data2 K D A g),
  (∀ e, IsClosed (Δ.mvpoly_poly_tot_deg_ne_zero_lem_28 e) ∧ Δ.mvpoly_poly_tot_deg_ne_zero_lem_28 e ≠ Set.univ) ∧ ∀ ε > (0 : ℝ), ∀ h_step_hyp_62784 discrLogAbsDef_6 abelianHeightsDef_64 : V.SchemesCurvesNs790,
    (K.IsLogAbsExistsPred14 h_step_hyp_62784 → D.IsLogAbsExistsPred14 discrLogAbsDef_6 → A.IsLogAbsExistsPred14 abelianHeightsDef_64 → ∃ N, Δ.IsAbelianHeightsNeZeroPred52 (G g) ε h_step_hyp_62784 discrLogAbsDef_6 abelianHeightsDef_64 N) ∧
  ∀ N, Δ.IsAbelianHeightsNeZeroPred52 (G g) ε h_step_hyp_62784 discrLogAbsDef_6 abelianHeightsDef_64 N →
    ∀ (S : Finset (Place k)) (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F) (B : ℕ),
      P.pt ∉ Δ.mvpoly_poly_tot_deg_ne_zero_lem_28 (max (G g) B) →
      (∀ r, finrank k F ≤ r → B = T (g + r * finrank ℚ k) ⌊ε⁻¹⌋₊ →
        IsPrimeSpectrumFinrankLogExistsPred h_step_hyp_62784 discrLogAbsDef_6 abelianHeightsDef_64 S ε P (logRoot F + (B + weilTerm S ε N))) ∧
      (B = T g ⌊ε⁻¹⌋₊ → IsPrimeSpectrumFinrankLogExistsPred h_step_hyp_62784 discrLogAbsDef_6 abelianHeightsDef_64 S ε P
        (2 ^ B * (B + weilTerm S ε N) * Real.log (2 * finrank ℚ F) ^ B * (1 + logRoot F)))

def PolynomialRingsStruct450 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (K D A : V.SchemesCurvesNs8),
    K.WittSubspaceNs614 → D.IsClosedExistsPred2 → A.MatrixLinearNs2662 → ∀ ε > (0 : ℝ),
  (∀ r : ℕ, ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ K.supp_eventually_lem ∪ D.supp_eventually_lem ∪ A.supp_eventually_lem ⊆ Z ∧
    ∀ (S : Finset (Place k)) (h_step_hyp_62784 discrLogAbsDef_6 abelianHeightsDef_64 : V.SchemesCurvesNs790),
      K.IsLogAbsExistsPred14 h_step_hyp_62784 → D.IsLogAbsExistsPred14 discrLogAbsDef_6 → A.IsLogAbsExistsPred14 abelianHeightsDef_64 → ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.CoreArithmeticNs62 F, P.pt ∉ Z →
      IsPrimeSpectrumFinrankLogExistsPred h_step_hyp_62784 discrLogAbsDef_6 abelianHeightsDef_64 S ε P (logRoot F + C)) ∧
  ∃ (Z : Closeds V.X) (B : ℕ), Z ≠ ⊤ ∧ K.supp_eventually_lem ∪ D.supp_eventually_lem ∪ A.supp_eventually_lem ⊆ Z ∧
    ∀ (S : Finset (Place k)) (h_step_hyp_62784 discrLogAbsDef_6 abelianHeightsDef_64 : V.SchemesCurvesNs790),
      K.IsLogAbsExistsPred14 h_step_hyp_62784 → D.IsLogAbsExistsPred14 discrLogAbsDef_6 → A.IsLogAbsExistsPred14 abelianHeightsDef_64 → ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F), P.pt ∉ Z →
      IsPrimeSpectrumFinrankLogExistsPred h_step_hyp_62784 discrLogAbsDef_6 abelianHeightsDef_64 S ε P (C * Real.log (2 * finrank ℚ F) ^ B * (1 + logRoot F))

end Arithmetic2.TowerBounds
