module
public import Proofs.SchemesCurves.SchemeSettingBombieriLang
public import Proofs.WittSubspace.PolynomialRingsNs264CoreArithmetic2072

@[expose] public section

namespace Arithmetic2.V.SchemeSetting
def mvpolyPolyDef_1370 : ℕ → ℕ := EffectiveForm.jump PolynomialRingsNs264.coreArithmeticDef_2072
end Arithmetic2.V.SchemeSetting

noncomputable section
namespace Arithmetic2.V.SchemeSetting
open NumberField Module MvPolynomial Arithmetic2.V.EffectiveForm

def IsCardAbsSumLePred2 {k : Type} [Field k] (V : PolynomialRingsNs1224 k) (θ : k) {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) :
    Option (Fin (V.M + 1)) → V.SchemesCurvesStruct8 := fun o => o.elim (algebraMap k _ θ) fun i =>
  ⟨V.artinGaloisDef_50 i / V.artinGaloisDef_50 b, IntermediateField.subset_adjoin _ _ ⟨i, b, hb, rfl⟩⟩

def IsArtinGaloisPropPred6 {k K : Type} [Field k] [Field K] [Algebra k K] (Y : ArtinGaloisNs80 k K) (m : ℕ) {n : ℕ} (t : Fin n → K)
    (f : Fin (n + 1) → K) : Prop :=
  let ω : Fin (n + 1) → PluriForm k K n m := fun i =>
    f i • (PiTensorProduct.tprod K fun _ : Fin m => wedgeD k n t : PluriForm k K n m)
  IndependentRatios k n m ω ∧ ∀ i c (q : PrimeSpectrum (Y.artin_galois_eq_lem_7100 c)), IsRegularOn k n m (Y.localRing c q) (ω i)

def IsArtinGaloisEqPred1180 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : PolynomialRingsNs1224 k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal)
    (n m : ℕ) (T : Fin n → Fin (V.M + 1)) (Y : ArtinGaloisNs80 k V.SchemesCurvesStruct8) (f : Fin (n + 1) → V.SchemesCurvesStruct8),
    let w := IsCardAbsSumLePred2 V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M + Y.M + m ≤ g → AlgebraicIndependent ℚ t → (∀ o, AlgOfSize g t (w o)) →
      (∀ j, QuotOfSize g w (Y.x j)) → (∀ i, QuotOfSize g w (f i)) → IsArtinGaloisPropPred6 Y m t f →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (x : Fin (V.M + 1) → F), V.IsWittSubspacePropPred52 x → x b ≠ 0 →
        (Exceptional (G g) fun l => x (T l) / x b) ∨
          Height.logHeight x / finrank ℚ F ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def IsArtinGaloisEqPred494 : Prop := SchemesCurvesStruct278 → SchemesCurvesStruct112 → MatrixDetInjStruct2 → IsMatrixDetSumExistsPred8 →
  ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → Field.IsMvpolyPolyExistsPred206 G → IsSumLePred28 G → PolynomialRingsNs264.BombieriLangWith G →
    IsArtinGaloisEqPred1180 G'
def IsArtinGaloisEqPred556 : Prop := ∀ G, IsArtinGaloisEqPred1180 G → SchemesCurvesStruct96

def IsComputableEqPred66 : Prop := Computable mvpolyPolyDef_1370 ∧ IsArtinGaloisEqPred1180 mvpolyPolyDef_1370

end Arithmetic2.V.SchemeSetting
