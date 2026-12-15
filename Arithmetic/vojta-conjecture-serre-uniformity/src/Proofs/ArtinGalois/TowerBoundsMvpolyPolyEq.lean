module
public import Proofs.ArtinGalois.PolynomialRingsNs1842ArtinGalois874
public import Proofs.CoreArithmetic.SharpFormCoreArithmeticNs2792

@[expose] public section

noncomputable section
namespace Arithmetic2.TowerBounds
open AbcStatement NumberField MvPolynomial Module Arithmetic2.V.EffectiveForm Arithmetic2.V.SharpForm Arithmetic2.CompleteVarieties Arithmetic2.PolynomialRingsNs1842

def IsMvpolyPolyEqPred92 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (n N : ℕ) (Φ : MvPolynomial (Option (Fin (n + 2))) ℤ),
    let Ψ : MvPolynomial (Fin (n + 2)) k := aeval (fun o : Option (Fin (n + 2)) => o.elim (C θ) X) Φ
    IntermediateField.adjoin ℚ {θ} = ⊤ → θ ≠ 0 → (Exceptional g fun _ : Unit => θ) → Bounded2 g Φ → 0 < n → n + 2 < N →
      Ψ.IsHomogeneous N → (∀ x : Fin (n + 2) → AlgebraicClosure k, (∀ i, aeval x (pderiv i Ψ) = 0) → x = 0) →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (x : Fin (n + 2) → F), aeval x Ψ = 0 → x 0 ≠ 0 →
        (Exceptional (e g (finrank ℚ F)) fun l : Fin n => x l.succ.castSucc / x 0) ∨
          Height.logHeight x / finrank ℚ F ≤ err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def IsArtinGaloisEqPred2054 : Prop :=
  IsMvpolyPolyEqPred92 (fun g _ => artinGaloisDef_874 ((g + 2) ^ 6)) fun g d L => logDef_40 (artinGaloisDef_874 ((g + 2) ^ 6)) d L

def IsArtinGaloisEqPred780 : Prop := IsMvpolyPolyEqPred92 (fun g => wittSubspaceDef_390 artinGaloisDef_874 ((g + 2) ^ 6)) fun g d L =>
  artinGaloisDef_874 ((g + 2) ^ 6) * (L / d) + artinGaloisDef_874 ((g + 2) ^ 6 + d)

def IsArtinGaloisLePred102 (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g j : ℕ) (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (q s : ℕ) (𝒜 : V.MatrixLinearNs52 q s) (K D A : V.SchemesCurvesNs8)
    (φ : V.K) (κ h a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.PolynomialRingsNs10 g →
    K.IsSchemesCurvesIffPred46 (φ • SchemesCurvesPointsNs.finrankSubmoduleMatrixDef 𝒜.τ) → AlgOfSize g 𝒜.τ φ → (∀ i, 𝒜.MvpolyPolyStruct58 g K i (κ i)) →
    D.IsClosedExistsPred2 → (∀ i, 𝒜.MvpolyPolyStruct58 g D i (h i)) →
    A.IsCoreArithmeticNeZeroPred6 m σ → m ≤ g → (∀ l, AlgOfSize g 𝒜.τ (σ l)) → (∀ i, 𝒜.MvpolyPolyStruct58 g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    Exceptional (e g j (finrank ℚ F)) (P.value_2 ∘ 𝒜.τ) ∨
    ∀ (c : Place F → Fin (q + 1)) (S : Finset (Place F)), (∀ w, 𝒜.IsCoprimeLePred18 P w (c w)) →
      (∑ᶠ w : Place F, -Real.log (w.norm (P.value_2 (κ (c w))))) +
          (∑ᶠ w : Place F, -Real.log (w.norm (P.value_2 (h (c w))))) ≤
        (∑ᶠ (w : Place F) (_ : w ∉ S), min (-Real.log (w.norm (P.value_2 (h (c w))))) w.logNorm) + ∑ w ∈ S, w.logNorm +
          1 / (j + 1) * (∑ᶠ w : Place F, -Real.log (w.norm (P.value_2 (a (c w))))) +
            err g j (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def IsArtinGaloisEqPred1560 : Prop :=
  IsArtinGaloisLePred102 (fun g j d => threeFold (g + d) j) fun g j d L => L + threeFold (g + d) j

def IsLogEqPred18 : Prop := CoreArithmeticNs2792 (fun g j _ => threeFold g j) fun g j d L =>
  threeFold g j * (d * (1 + Real.log d) ^ threeFold g j + L)

def IsLogEqPred6 : Prop := IsArtinGaloisLePred102 (fun g j _ => threeFold g j) fun g j d L =>
  threeFold g j * (d * (1 + Real.log d) ^ threeFold g j + L)

end Arithmetic2.TowerBounds
