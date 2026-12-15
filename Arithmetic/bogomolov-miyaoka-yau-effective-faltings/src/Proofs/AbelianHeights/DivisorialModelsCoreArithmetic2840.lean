module
public import Proofs.ArtinGalois.SchemeSettingMvpolyPoly54

@[expose] public section

namespace Arithmetic2.DivisorialModels
def coreArithmeticDef_2840 : ℕ → ℕ := V.EffectiveForm.jump^[3] V.MatrixLinearNs768.coreArithmeticDef_2840
def linearRecurrenceDef_166 : ℕ → ℕ := V.EffectiveForm.jump^[3] V.MatrixLinearNs768.coreArithmeticDef_2614
end Arithmetic2.DivisorialModels

noncomputable section
namespace Arithmetic2.DivisorialModels
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.SchemeSetting Arithmetic2.PolynomialRingsNs264

def IsValExistsPred36 (P : Pair) (m k : ℕ) (f : P.K) : Prop :=
  ∀ (O : ValuationSubring P.K) (b : Fin (P.M + 1)), IsDivisorial ℚ P.n O → (∀ i, P.x i / P.x b ∈ O) →
    ∃ u : Fin P.n → P.K, P.matrixDetDef_90 u ≠ 0 ∧ f / (P.x b ^ k * P.matrixDetDef_90 u ^ m) ∈ O ∧
      ((∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1) → ∀ l, O.valuation (u l) = 1)

def WittSubspaceNs612 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), IsWittSubspaceLePred192 g P T m k f →
    (∀ i, IsValExistsPred36 P m k (f i)) → (∀ i, Bounded2 g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises P.x y →
      Exceptional (e g (finrank ℚ F)) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.IsPrimeSpectrumIdealNormIdealLtPred4 y +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + err g m (finrank ℚ F) (Real.log |(discr F : ℝ)|)

variable (G : ℕ → ℕ)

def IsWittSubspaceEqPred666 : Prop := WittSubspaceNs612 (fun g _ => G g) fun g _ d L => G (g + d) * (1 + L)
def IsMvpolyPolyLogHeightLePred6 : Prop := WittSubspaceNs612 (wittSubspaceDef_390 G) fun g m d L => m * (L / d) + G (g + d)
def LangVojtaWith : Prop :=
  IsWittSubspacePropPred18 (fun _ P m f => ∀ i, IsValExistsPred36 P m 0 (f i)) G (fun g _ => G g) fun g d L => G (g + d) * (1 + L)
def IsWittSubspaceEqPred1030 : Prop :=
  IsWittSubspacePropPred18 (fun _ P m f => ∀ i, IsValExistsPred36 P m 0 (f i)) G (wittSubspaceDef_390 G) fun g d L => G g * (L / d) + G (g + d)

def ExplicitInequalities : Prop :=
  (Computable coreArithmeticDef_2840 ∧ IsWittSubspaceEqPred666 coreArithmeticDef_2840 ∧ LangVojtaWith coreArithmeticDef_2840 ∧ SchemeSetting.BombieriLangWith coreArithmeticDef_2840) ∧
    Computable linearRecurrenceDef_166 ∧ IsMvpolyPolyLogHeightLePred6 linearRecurrenceDef_166 ∧ IsWittSubspaceEqPred1030 linearRecurrenceDef_166

end Arithmetic2.DivisorialModels
