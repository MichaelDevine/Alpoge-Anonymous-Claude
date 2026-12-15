module
public import Proofs.AbelianHeights.DivisorialModelsCoreArithmetic2840
public import Proofs.CoreArithmetic.AbcStatementTower

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs1842
open AbcStatement NumberField MvPolynomial Module Arithmetic2.V.EffectiveForm Arithmetic2.V.SchemeSetting Arithmetic2.PolynomialRingsNs264 Arithmetic2.DivisorialModels

def artinGaloisDef_874 (g : ℕ) : ℕ := tower 8 (10 ^ 25 * (g + 1) ^ 2)

def artinGaloisDef_770 (g : ℕ) : ℕ := tower 8 (10 ^ 27 * (g + 1) ^ 4)

def logDef_40 (B d : ℕ) (L : ℝ) : ℝ := B * (L / d + (1 + Real.log d) ^ B)

def IsArtinGaloisEqPred1506 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : PolynomialRingsNs1224 k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal)
    (n m : ℕ) (T : Fin n → Fin (V.M + 1)) (f : Fin (n + 1) → V.SchemesCurvesStruct8),
    let w := IsCardAbsSumLePred2 V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M + m ≤ g → AlgebraicIndependent ℚ t → (∀ o, AlgOfSize g t (w o)) →
      (∀ i, QuotOfSize g w (f i)) → BigDivisorial k m t f →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (x : Fin (V.M + 1) → F), V.IsWittSubspacePropPred52 x → x b ≠ 0 →
        (Exceptional (e g (finrank ℚ F)) fun l => x (T l) / x b) ∨
          Height.logHeight x / finrank ℚ F ≤ err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def IsCoreArithmeticExistsPred522 : Prop := WittSubspaceNs612 (fun g _ => artinGaloisDef_874 g) fun g _ d L => logDef_40 (artinGaloisDef_874 g) d L
def IsArtinGaloisEqPred1860 : Prop := IsWittSubspacePropPred18 (fun _ P m f => ∀ i, IsValExistsPred36 P m 0 (f i)) artinGaloisDef_874
  (fun g _ => artinGaloisDef_874 g) fun g d L => logDef_40 (artinGaloisDef_874 g) d L
def IsArtinGaloisEqPred1256 : Prop :=
  IsArtinGaloisEqPred1506 (fun g _ => artinGaloisDef_770 g) fun g d L => logDef_40 (artinGaloisDef_770 g) d L
def IsArtinGaloisEqPred1706 : Prop := DivisorialModels.IsMvpolyPolyLogHeightLePred6 artinGaloisDef_874
def IsArtinGaloisEqPred1298 : Prop := DivisorialModels.IsWittSubspaceEqPred1030 artinGaloisDef_874
def IsArtinGaloisEqPred174 : Prop :=
  IsArtinGaloisEqPred1506 (wittSubspaceDef_390 artinGaloisDef_770) fun g d L => artinGaloisDef_770 g * (L / d) + artinGaloisDef_770 (g + d)

end Arithmetic2.PolynomialRingsNs1842
