import Proofs.WittSubspace.EffectiveFormTangent2
import Proofs.AbelianHeights.AllDegreesFormDiscrFinrankLog

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
open NumberField Height MvPolynomial Module Arithmetic2.V
open Arithmetic2.V.EffectiveForm (Bounded2 Exceptional Specialises Tangent2 matrixDetDef_4 IsWittSubspaceLePred70 IsWittSubspaceLePred178)

variable (G : ℕ → ℕ)

def IsMvpolyPolyInfPlaceNeZeroPred4 : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Bounded2 g (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), Tangent2 ρ x v →
      Exceptional (G g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
        (∀ w, matrixDetDef_4 x v (a w) ≠ 0) → (∀ w, matrixDetDef_4 x v (b w) ≠ 0) →
        infPlaceFinPlaceDef_4 (matrixDetDef_4 x v) (fun I s => x (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + finrank ℚ F * artinGaloisDef_10 (G g) F

def PolynomialRingsNs780 : Prop :=
  ∀ (n : ℕ) (σ ν B : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype B] [DecidableEq B]
    (β : σ ⊕ ν → B) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ), Fintype.card (σ ⊕ ν) ≤ n → (∀ i, WittSubspaceNs424.ConvexMeasurePermNs β n (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), Tangent2 ρ x v →
      (∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ WittSubspaceNs424.ConvexMeasurePermNs (β ∘ .inl) (G n) H ∧ aeval (x ∘ .inl) H = 0) ∨
        logHeight (fun I : {I : σ → σ ⊕ ν // β ∘ I = β ∘ .inl} => (Matrix.of fun s t => v s (I.1 t)).det) ≤
          ∑ s, WittSubspaceNs424.logHeightDef β x (β (.inl s)) + (1 / (n + 1) : ℝ) * ∑ b, WittSubspaceNs424.logHeightDef β x b +
            finrank ℚ F * artinGaloisDef_10 (G n) F

def IsFinPlaceLogHeightFinrankExistsPred : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ (F : Type) [Field F] [NumberField F] (x : Fin n → F), Exceptional (G g) x ∨
    logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ (1 + 1 / (g + 1) : ℝ) *
      (∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), WittSubspaceNs1084.logNorm w) +
      finrank ℚ F * artinGaloisDef_10 (G g) F

def WittSubspaceNs218 : Prop :=
  ∀ (g n N : ℕ) (Φ : MvPolynomial (Option (Fin n)) ℤ), n + 1 < N → Φ.IsHomogeneous N → Bounded2 g Φ →
    (∀ x : Option (Fin n) → AlgebraicClosure ℚ, (∀ i, aeval x (pderiv i Φ) = 0) → x = 0) →
    ∀ (F : Type) [Field F] [NumberField F] (x : Option (Fin n) → F), aeval x Φ = 0 → aeval x (pderiv none Φ) ≠ 0 →
      (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ Bounded2 (G g) H ∧ aeval (x ∘ some) H = 0) ∨
        logHeight x ≤ finrank ℚ F * artinGaloisDef_10 (G g) F

def MatrixLinearNs1126 : Prop :=
  ∀ (g : ℕ) (P : AbcStatement.Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : WittSubspaceNs1084.CombinatoricsGraphNs30 P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), IsWittSubspaceLePred70 g P T → IsWittSubspaceLePred178 g 𝒞 →
    (∀ i, Bounded2 g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises P.x y → Exceptional (G g) (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.IsPrimeSpectrumIdealNormIdealLtPred4 y +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + artinGaloisDef_10 (G g) F

def PolynomialRingsNs2120 : Prop := IsMvpolyPolyInfPlaceNeZeroPred4 G ∧ PolynomialRingsNs780 G ∧ IsFinPlaceLogHeightFinrankExistsPred G ∧ WittSubspaceNs218 G ∧ MatrixLinearNs1126 G

end Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
