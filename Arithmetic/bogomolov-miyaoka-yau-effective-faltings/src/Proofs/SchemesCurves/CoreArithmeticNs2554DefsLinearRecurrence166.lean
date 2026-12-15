module
public import Proofs.CoreArithmetic.CompleteVarietiesLinearRecurrence166
public import Proofs.PolynomialRings.SchemeSettingPolynomialRingsNs1224

@[expose] public section

namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs2554
def linearRecurrenceDef_166 : ℕ → ℕ := V.EffectiveForm.jump^[3] V.MatrixLinearNs768.coreArithmeticDef_2614
def coreArithmeticDef_2840 : ℕ → ℕ := V.EffectiveForm.jump^[3] V.MatrixLinearNs768.coreArithmeticDef_2840
end Arithmetic2.CompleteVarieties.CoreArithmeticNs2554

noncomputable section
namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs2554
open AlgebraicGeometry NumberField Module IsLocalRing TopologicalSpace Arithmetic2.V.EffectiveForm Arithmetic2.V.SchemeSetting SchemesCurvesPointsNs

section Defs
variable {k : Type} [Field k] {V : SchemesCurvesPointsNs k} (Y : V.X.IdealSheafData)

def IsAbsExistsPred368 (x : V.X) : Set V.K :=
  {f | ∃ (U : V.X.affineOpens) (hx : x ∈ U.1), ∃ a ∈ Y.ideal U, algebraMap _ V.K (V.X.presheaf.germ U.1 x hx a) = f}

def IsSumIffPred4 (U : V.X.affineOpens) {n : ℕ} (h : Fin n → V.K) : Prop :=
  ∀ x ∈ U.1, ∀ f, f ∈ IsAbsExistsPred368 Y x ↔ ∃ c : Fin n → V.K, (∀ i, PolynomialRingsNs314 x (c i)) ∧ f = ∑ i, c i * h i

def IsLogAbsExistsPred14 (l : V.SchemesCurvesNs790) : Prop :=
  ∀ x : V.X, ∃ (U : V.X.affineOpens) (n : ℕ) (h : Fin n → V.K) (s : ℕ) (t : Fin s → V.K), x ∈ U.1 ∧
    IsSumIffPred4 Y U h ∧ MvpolyPolyIdealStruct80 U t ∧ ∀ N, ∃ N', ∀ (F : Type) [Field F] [NumberField F] [Algebra k F]
      (P : V.CoreArithmeticNs62 F) (w : Place F), P.pt ∈ U.1 → P.pt ∉ Y.support → (∀ j, w.norm (P.value_2 (t j)) ≤ w.bound N) →
        |l F P w + Real.log (⨆ i, w.norm (P.value_2 (h i)))| ≤ Real.log (w.bound N')

def IsIdealValProdExistsPred (c : ℚ≥0) (W : V.X.IdealSheafData) : Prop := Y ≠ ⊥ ∧ W ≠ ⊥ ∧
  ∀ (x : V.X) (O : ValuationSubring V.K), IsDivisorial k V.dim O → (∀ f, PolynomialRingsNs314 x f → f ∈ O) →
  (∀ a ∈ maximalIdeal (V.X.presheaf.stalk x), O.valuation (algebraMap _ V.K a) < 1) →
  ∀ η, IsIdealSumExistsPred x η → ∀ j ∈ IsAbsExistsPred368 W x, ∃ (u : Fin V.dim → V.K) (g : V.K), ∃ h ∈ IsAbsExistsPred368 Y x, h ≠ 0 ∧
    η = (g / ∏ i, u i) • finrankSubmoduleMatrixDef u ∧ (j * g) ^ c.den / h ^ c.num ∈ O

def IsSchemesCurvesEqPred374 (c : ℚ≥0) : Prop := IsIdealValProdExistsPred Y c ⊤
end Defs

def IdealStruct84 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (K A : V.SchemesCurvesNs8) (p : ℕ) (Y W : Fin p → V.X.IdealSheafData)
    (c : Fin p → ℚ≥0), K.WittSubspaceNs614 → A.MatrixLinearNs2662 → (∀ i, IsIdealValProdExistsPred (Y i) (c i) (W i)) → ∀ (r : ℕ) (ε : ℝ), 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (h_step_hyp_62784 abelianHeightsDef_64 : V.SchemesCurvesNs790) (val_fld_2586 ideal_mem_lem_64 : Fin p → V.SchemesCurvesNs790), K.IsLogAbsExistsPred14 h_step_hyp_62784 →
    A.IsLogAbsExistsPred14 abelianHeightsDef_64 → (∀ i, IsLogAbsExistsPred14 (Y i) (val_fld_2586 i)) → (∀ i, IsLogAbsExistsPred14 (W i) (ideal_mem_lem_64 i)) →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.CoreArithmeticNs62 F, P.pt ∉ Z →
    ∀ (T : Finset (Place F)) (j : T → Fin p),
      h_step_hyp_62784.height_2 P + (∑ w : T, ((c (j w) : ℝ) * val_fld_2586 (j w) F P w - ideal_mem_lem_64 (j w) F P w - w.1.logNorm)) / finrank k F ≤
        discrFinrankLogDef_2 k F + ε * abelianHeightsDef_64.height_2 P + C

def IdealStruct86 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (K A : V.SchemesCurvesNs8) (p : ℕ) (Y W : Fin p → V.X.IdealSheafData)
    (c : Fin p → ℚ≥0), K.WittSubspaceNs614 → A.MatrixLinearNs2662 → (∀ i, IsIdealValProdExistsPred (Y i) (c i) (W i)) → ∀ ε : ℝ, 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (h_step_hyp_62784 abelianHeightsDef_64 : V.SchemesCurvesNs790) (val_fld_2586 ideal_mem_lem_64 : Fin p → V.SchemesCurvesNs790), K.IsLogAbsExistsPred14 h_step_hyp_62784 →
    A.IsLogAbsExistsPred14 abelianHeightsDef_64 → (∀ i, IsLogAbsExistsPred14 (Y i) (val_fld_2586 i)) → (∀ i, IsLogAbsExistsPred14 (W i) (ideal_mem_lem_64 i)) → ∀ r : ℕ,
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.CoreArithmeticNs62 F, P.pt ∉ Z →
    ∀ (T : Finset (Place F)) (j : T → Fin p),
      h_step_hyp_62784.height_2 P + (∑ w : T, ((c (j w) : ℝ) * val_fld_2586 (j w) F P w - ideal_mem_lem_64 (j w) F P w - w.1.logNorm)) / finrank k F ≤
        ε * abelianHeightsDef_64.height_2 P + C * (1 + Real.log |(discr F : ℝ)|)

def IdealStruct54 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (K A : V.SchemesCurvesNs8) (p : ℕ) (Y : Fin p → V.X.IdealSheafData)
    (c : Fin p → ℚ≥0), K.WittSubspaceNs614 → A.MatrixLinearNs2662 → (∀ i, IsSchemesCurvesEqPred374 (Y i) (c i)) → ∀ (r : ℕ) (ε : ℝ), 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (h_step_hyp_62784 abelianHeightsDef_64 : V.SchemesCurvesNs790) (val_fld_2586 : Fin p → V.SchemesCurvesNs790),
    K.IsLogAbsExistsPred14 h_step_hyp_62784 → A.IsLogAbsExistsPred14 abelianHeightsDef_64 → (∀ i, IsLogAbsExistsPred14 (Y i) (val_fld_2586 i)) →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.CoreArithmeticNs62 F, P.pt ∉ Z →
    ∀ (T : Finset (Place F)) (j : T → Fin p),
      h_step_hyp_62784.height_2 P + (∑ w : T, ((c (j w) : ℝ) * val_fld_2586 (j w) F P w - w.1.logNorm)) / finrank k F ≤
        discrFinrankLogDef_2 k F + ε * abelianHeightsDef_64.height_2 P + C

def IsCoreArithmeticLePred134 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (q s : ℕ) (𝒜 : V.MatrixLinearNs52 q s) (K A : V.SchemesCurvesNs8)
    (φ : V.K) (κ a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.PolynomialRingsNs10 g →
    K.IsSchemesCurvesIffPred46 (φ • finrankSubmoduleMatrixDef 𝒜.τ) → AlgOfSize g 𝒜.τ φ → (∀ i, 𝒜.MvpolyPolyStruct58 g K i (κ i)) →
    A.IsCoreArithmeticNeZeroPred6 m σ → m ≤ g → (∀ l, AlgOfSize g 𝒜.τ (σ l)) → (∀ i, 𝒜.MvpolyPolyStruct58 g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    Exceptional (e g (finrank ℚ F)) (P.value_2 ∘ 𝒜.τ) ∨
    ∀ (b : Place F → Fin (q + 1)) (T : Finset (Place F)) (Y W : T → V.X.IdealSheafData) (c : T → ℚ≥0)
      (h j : T → Fin g → V.K), (∀ w, 𝒜.IsCoprimeLePred18 P w (b w)) → (∀ w, IsIdealValProdExistsPred (Y w) (c w) (W w) ∧
        (c w).num + (c w).den ≤ g ∧ IsSumIffPred4 (Y w) (𝒜.U (b w)) (h w) ∧ IsSumIffPred4 (W w) (𝒜.U (b w)) (j w) ∧
        ∀ i, AlgOfSize g 𝒜.τ (h w i) ∧ AlgOfSize g 𝒜.τ (j w i)) →
      (∑ᶠ w : Place F, -Real.log (w.norm (P.value_2 (κ (b w))))) +
          ∑ w : T, (-(c w : ℝ) * Real.log (⨆ i, w.1.norm (P.value_2 (h w i))) +
            Real.log (⨆ i, w.1.norm (P.value_2 (j w i))) - w.1.logNorm) ≤
        1 / (g + 1) * (∑ᶠ w : Place F, -Real.log (w.norm (P.value_2 (a (b w))))) +
          err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

variable (G : ℕ → ℕ)

def IsSchemesCurvesEqPred234 : Prop := IsCoreArithmeticLePred134 (wittSubspaceDef_390 G) fun g d L => L + G (g + d)
def IsSchemesCurvesEqPred322 : Prop := IsCoreArithmeticLePred134 (fun g _ => G g) fun g d L => G (g + d) * (1 + L)

def ExplicitInequalities : Prop := (Computable linearRecurrenceDef_166 ∧ IsSchemesCurvesEqPred234 linearRecurrenceDef_166) ∧
  Computable coreArithmeticDef_2840 ∧ IsSchemesCurvesEqPred322 coreArithmeticDef_2840

end Arithmetic2.CompleteVarieties.CoreArithmeticNs2554
