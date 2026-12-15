module
public import Proofs.ArtinGalois.PolynomialRingsNs1842ArtinGalois874
public import Proofs.SchemesCurves.SchemeSettingSchemesCurves790

@[expose] public section

noncomputable section
namespace Arithmetic2.TowerBounds
open AbcStatement MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.SchemeSetting Arithmetic2.DivisorialModels Arithmetic2.PolynomialRingsNs1842

def IsPolynomialRingsEqPred122 : Prop := IsSchemesCurvesEqPred344 artinGaloisDef_770

def IsLogEqPred16 : Prop := IsIdealSuppLePred2 (fun g _ => artinGaloisDef_770 g) fun g r L _ =>
  artinGaloisDef_770 g * (L / r + (1 + Real.log (g * r)) ^ artinGaloisDef_770 g)

def finrankLogDef_4 (g : ℕ) : ℕ := 2 ^ (3 * (g + 2) ^ 3)

def PolynomialRingsNs896 : Prop := ∀ (g : ℕ) (K τ : Type) [Field K] [CharZero K] (t : τ → K) (θ : K), AlgebraicIndependent ℚ t →
  IsAlgebraic ℚ θ → AlgOfSize g t θ → Exceptional g fun _ : Unit => θ

def PolynomialRingsNs152 : Prop := ∀ (g : ℕ) (K F : Type) [Field K] [CharZero K] [Field F] (n s : ℕ) (x : Fin s → K)
  (T : Fin n → Fin s) (p : MvPolynomial (Fin s) ℤ) (y : Fin s → F), s ≤ g → gen x = ⊤ → AlgebraicIndependent ℚ (x ∘ T) →
  (∀ b, AlgOfSize g (x ∘ T) (x b)) → Bounded2 g p → aeval x p ≠ 0 → Specialises x y → aeval y p = 0 →
    Exceptional (tower 2 (10 ^ 6 * (g + 1))) (y ∘ T)

def IsPolynomialRingsEqPred372 : Prop := IsLogHeightDiscrFinrankExistsPred32 finrankLogDef_4
def IsPolynomialRingsEqPred314 : Prop := ∀ G, IsLogHeightDiscrFinrankExistsPred32 G → IsMvpolyPolyIdealExistsPred186 fun g => g * G g
def CoreArithmeticNs3608 : Prop := InjStruct16 → MvpolyPolyIdealStruct194 → IdealStruct12 →
  (∀ (P : Pair) (k : ℕ) (f : P.K), P.IsSumProdExistsPred2 1 k f → IsValExistsPred36 P 1 k f) → PolynomialRingsNs896 → PolynomialRingsNs152 →
  IsPolynomialRingsEqPred372 → (IsMvpolyPolyIdealExistsPred186 fun g => g * finrankLogDef_4 g) →
    (IsArtinGaloisEqPred1706 → IsPolynomialRingsEqPred122) ∧ (IsCoreArithmeticExistsPred522 → IsLogEqPred16)

end Arithmetic2.TowerBounds
