import Proofs.AbelianHeights.PolynomialRingsNs70MatrixLinearNs1008
import Proofs.PolynomialRings.WittSubspaceNs66MatrixLinearNs598
import Proofs.WittSubspace.RelativeFormDefsOrder

noncomputable section
namespace Arithmetic2.PointBounds
open MvPolynomial NumberField Module Height Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612
open Arithmetic2.RelativeForm (ArtinGaloisNs1958 height_2 MatrixMatrixStruct2 IsInfPlaceFinPlaceFinrankExistsPred4)
open AbcStatement (ht tower)
open Fintype (card)

def IsMvpolyPolyInfPlaceNeZeroPred4 (E : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    card (σ ⊕ ν) ≤ g → (∀ i, Bounded2 (2 ^ 2 ^ g) (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), Tangent2 ρ x v →
      Exceptional (E g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
        (∀ w, matrixDetDef_4 x v (a w) ≠ 0) → (∀ w, matrixDetDef_4 x v (b w) ≠ 0) →
        infPlaceFinPlaceDef_4 (matrixDetDef_4 x v) (fun I s => x (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + finrank ℚ F * artinGaloisDef_10 (E g) F

def IsWittSubspaceEqPred1382 : Prop := IsMvpolyPolyInfPlaceNeZeroPred4 fun g => tower 3 (10 ^ 15 * (g + 1) ^ 5)

variable (a : ℕ) (G : ℕ → ℕ)

def AbelianHeightsNs502 (Y : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ)
  (𝓛 : PolynomialRingsNs116 σ r) (c₀ : 𝓛.γ → F) (g : ℕ) (x : σ ⊕ Fin r → F) V A, (card σ + r + 1) ^ (card σ + 1) ≤ a →
  (∀ i, ∃ f, 𝓛.ρ i = rename .inr f) → 𝓛.PolynomialRingsNs10 g → ArtinGaloisNs1958 𝓛 c₀ x V A → Exceptional (Y g) (x ∘ .inl) ∨
    (IsMvpolyPolyExistsPred246 (G g) (Y g * (height_2 c₀ + finrankLogDef_14 F)) fun i => x (.inl (𝓛.e i))) ∨
    MatrixMatrixStruct2 𝓛 c₀ x A (G g) (Y g * (height_2 c₀ + finrankLogDef_14 F))

def IsFinrankCardCoeffExistsPred : Prop := ∀ (F γ σ E : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ] [DecidableEq σ] [Field E]
  [NumberField E] [Algebra F E] (s r n N : ℕ) (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) ρ (c : γ → F) (h : ℝ) (y : Finset E)
  (z : Fin (card σ) → γ → E) q t₀ h_step_hyp_47282, 𝒮.ConvexMeasureNs10 ρ (algebraMap F E ∘ c) n z q t₀ h_step_hyp_47282 → finrank F E ≤ N → y.card ≤ N →
  (n + 1) ^ ((card σ + r) ^ s + 1) ≤ N → 1 ≤ h → (∀ x ∈ y, ht x ≤ h) → (∀ b k, z b k ∈ y) →
  (∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (y : Set E)) → ∃ z' : Fin (card σ) → γ → F,
    (∀ b k, ht (z' b k) ≤ (N + 2) ^ 6 * (h + finrankLogDef_14 F)) ∧
    𝒮.IsMvpolyPolySumExistsPred (algebraMap F E ∘ c) t₀ h_step_hyp_47282 (fun b k => algebraMap F E (z' b k)) ∧
    ∀ (t : Fin s → F) (ϑ : F), 𝒮.Regular2 c t ϑ → ∀ b, 𝒮.IsDerivSumEqZeroPred2 ρ c t ϑ (z' b) ∧ ∀ I v, 𝒮.mvpolyPolyMvpolyDef c t ϑ I ≠ 0 →
      (∀ j, 𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim (z' b) v) (I j) = 0) → ∀ l,
        (∀ w : FinitePlace F, (∀ I', w (𝒮.mvpolyPolyMvpolyDef c t ϑ I') ≤ w (𝒮.mvpolyPolyMvpolyDef c t ϑ I)) →
          w (𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim (z' b) v) l) ≤ 1) ∧
        ∀ w : InfinitePlace F, (∀ I', w (𝒮.mvpolyPolyMvpolyDef c t ϑ I') ≤ w (𝒮.mvpolyPolyMvpolyDef c t ϑ I)) →
          w (𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim (z' b) v) l) ≤ Real.exp ((N + 2) ^ 6 * (h + finrankLogDef_14 F))

def MvpolyPolyStruct408 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ)
  (𝓛 : PolynomialRingsNs116 σ r) (c₀ : 𝓛.γ → F) (g : ℕ) (x : σ ⊕ Fin r → F) V A (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), card σ + r ≤ a →
  (∀ i, 𝓛.ρ i = rename .inr (ρ i)) → 𝓛.PolynomialRingsNs10 g → ArtinGaloisNs1958 𝓛 c₀ x V A →
  let t := fun i => x (.inl (𝓛.e i))
  IsMvpolyPolyExistsPred246 (G g) (G g * height_2 c₀) t ∨ ∃ (γ : Type) (_ : Fintype γ) (𝒮 : MatrixLinearNs598 γ 𝓛.s (σ ⊕ Fin r)) (c : γ → F) (ϑ : F),
    𝒮.PolynomialRingsNs10 ρ (G g) ∧ (∀ k, ht (c k) ≤ G g * height_2 c₀) ∧ 𝒮.CoreArithmeticModelNs ρ c 𝓛.e ∧ 𝒮.Regular2 c t ϑ ∧ 𝒮.artinGaloisDef_50 c t ϑ = x ∧
    QuotOfSize (G g) (Sum.elim c x) ϑ ∧ (∀ j l, 𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim 0 (Pi.single j 1)) l = A j l / x l) ∧
    ∀ (E : Type) [Field E] [Algebra F E] (z : Fin (card σ) → γ → F) (t₀ : Fin 𝓛.s → E) (h_step_hyp_47282 : E) (h : ℝ),
      (∀ b k, ht (z b k) ≤ h) → 𝒮.Regular2 (algebraMap F E ∘ c) t₀ h_step_hyp_47282 →
      𝒮.IsMvpolyPolySumExistsPred (algebraMap F E ∘ c) t₀ h_step_hyp_47282 (fun b k => algebraMap F E (z b k)) →
        IsMvpolyPolyExistsPred246 (G g) (G g * (height_2 c₀ + |h|)) t ∨ 𝒮.IsMvpolyPolySumExistsPred c t ϑ z

def WittSubspaceStruct86 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ)
  (𝓛 : PolynomialRingsNs116 σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) V A (h : ℝ), card σ ≤ a → 𝓛.PolynomialRingsNs10 g → ArtinGaloisNs1958 𝓛 c₀ x V A →
  (IsMvpolyPolyExistsPred246 g h fun i => x (.inl (𝓛.e i))) → ∃ (h_step_hyp_10992 : PolynomialRingsNs116 σ r) (c' : h_step_hyp_10992.γ → F) (A' : _), h_step_hyp_10992.PolynomialRingsNs10 (G g) ∧
    ArtinGaloisNs1958 h_step_hyp_10992 c' x V A' ∧ h_step_hyp_10992.s < 𝓛.s ∧ height_2 c' ≤ height_2 c₀ + G g * h ∧ ∀ i f, 𝓛.ρ i = rename .inr f → h_step_hyp_10992.ρ i = rename .inr f

def SumStruct64 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ)
  (𝓛 : PolynomialRingsNs116 σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) V A, card σ + r ≤ a → 𝓛.PolynomialRingsNs10 g → ArtinGaloisNs1958 𝓛 c₀ x V A → 𝓛.s = 0 →
  ∑ l, ht (x l) ≤ G g * height_2 c₀

def MvpolyPolyMatrixStruct30 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (x : σ ⊕ Fin r → F) (v : σ → σ ⊕ Fin r → F), (∀ i, Bounded2 g (ρ i)) →
  (∀ l, x l ≠ 0) → Tangent2 ρ x v → ∃ (𝓛 : PolynomialRingsNs116 σ r) (c₀ : 𝓛.γ → F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), 𝓛.PolynomialRingsNs10 g ∧
    ArtinGaloisNs1958 𝓛 c₀ x (Matrix.of v) A ∧ 𝓛.s = card σ ∧ height_2 c₀ = 1 ∧ ∀ i, 𝓛.ρ i = rename .inr (ρ i)

def IsSubmodulePrimeExistsPred4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ]
  (r K k δ l y g Q : ℕ) (𝓛 : PolynomialRingsNs116 σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F)
  (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (H η : ℝ), 0 < r → 0 < 𝓛.s → 0 < k → card σ + r ≤ K →
  (∀ i, ∃ f : MvPolynomial (σ ⊕ Fin r) ℤ, 𝓛.ρ i = rename .inr f ∧ f.totalDegree ≤ 2 ^ δ) →
  (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y → 100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a →
  𝓛.PolynomialRingsNs10 g → ArtinGaloisNs1958 𝓛 c₀ x V A → ∑ i, ht (x i) = H → IsInfPlaceFinPlaceFinrankExistsPred4 x V (H / k) → mvpolyPolyIdealDef_30 (G (G g)) F ≤ η →
  ((Q : ℝ) + 2) ^ G (G g) * (1 + 2 ^ G g) * (height_2 c₀ + η) ≤ H →
    Exceptional (2 ^ G g) (x ∘ .inl) ∨ ∃ (h_step_hyp_10992 : PolynomialRingsNs116 σ r) (c' : h_step_hyp_10992.γ → F) (A' : Matrix (Fin h_step_hyp_10992.s) (σ ⊕ Fin r) F),
      h_step_hyp_10992.PolynomialRingsNs10 (G^[3] g) ∧ ArtinGaloisNs1958 h_step_hyp_10992 c' x V A' ∧ h_step_hyp_10992.s < 𝓛.s ∧ (∀ i f, 𝓛.ρ i = rename .inr f → h_step_hyp_10992.ρ i = rename .inr f) ∧
      height_2 c' ≤ height_2 c₀ + G^[3] g * max (2 ^ G g * (height_2 c₀ + η)) (H / ((Q : ℝ) + 1))

def MvpolyPolyTotDegStruct8 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r K k δ l y g : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (x : σ ⊕ Fin r → F) (v : σ → σ ⊕ Fin r → F), 0 < r → 0 < k → card σ + r ≤ K →
  (∀ i, (ρ i).totalDegree ≤ 2 ^ δ ∧ Bounded2 g (ρ i)) → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y →
  100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a → (∀ l, x l ≠ 0) → Tangent2 ρ x v →
  (2 ^ G^[3 * K + 3] g ^ (2 * K + 2) : ℕ) * (1 + mvpolyPolyIdealDef_30 (G^[3 * K + 3] g) F) ≤ ∑ l, ht (x l) →
  IsInfPlaceFinPlaceFinrankExistsPred4 x (Matrix.of v) ((∑ l, ht (x l)) / k) → Exceptional (2 ^ G^[3 * K + 3] g) (x ∘ .inl)

def IsInfPlaceFinPlaceFinrankNeZeroPred18 : Prop := ∀ (F σ ι ι' : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] [Fintype ι] (x : ι → F)
  (v : σ → ι → F) (x' : ι' → F) (v' : σ → ι' → F) (f : ι → ι') (a : InfinitePlace F → σ → ι) (b : FinitePlace F → σ → ι),
  (∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l) → (∀ w, matrixDetDef_4 x v (a w) ≠ 0) →
  (∀ w, matrixDetDef_4 x v (b w) ≠ 0) →
    IsInfPlaceFinPlaceFinrankExistsPred4 x' (Matrix.of v') (infPlaceFinPlaceDef_4 (matrixDetDef_4 x v) (fun I s => x (I s)) a b / finrank ℚ F - card σ ^ 2)

def MvpolyPolyTotDegStruct24 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), 0 < g → (∀ i, Bounded2 g (ρ i)) →
  Tangent2 ρ x v → (∀ s, x (.inl s) ≠ 0) → ∃ (ρ' : Fin (card ν + 1) → MvPolynomial (σ ⊕ Fin (card ν + 1)) ℤ) (x' : _ → F)
    (v' : σ → _ → F) (f : σ ⊕ ν → σ ⊕ Fin (card ν + 1)), (∀ i, (ρ' i).totalDegree ≤ g ∧ Bounded2 (2 * g) (ρ' i)) ∧
      Tangent2 ρ' x' v' ∧ (∀ l, x' l ≠ 0) ∧ x' ∘ .inl = x ∘ .inl ∧ ∑ l, logHeight₁ (x' l) = ∑ l, logHeight₁ (x l) ∧
      ∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l

def MatrixLinearNs2646 : Prop := WittSubspaceNs136 → IsFinrankCardCoeffExistsPred
def PolynomialRingsNs2264 : Prop := MatrixLinearNs768.PolynomialRingsNs14.IsMvpolyPolyExistsPred24 → ∀ a G G', CoreArithmeticNs24 a G G' → IsSumLePred28 G →
  PolynomialRingsNs1758 a G → AbelianHeightsNs20 a G → PolynomialRingsNs1234 G → IsMvpolyPolyCoeffExistsPred44 a G → MvpolyPolyStruct408 a G'
def PolynomialRingsNs1542 : Prop := WittSubspaceStruct50 → PolynomialRingsNs86.HeightTransfer → PolynomialRingsNs86.IsSumExistsPred72 → IsFinrankCardCoeffExistsPred →
  ∀ a G G', CoreArithmeticNs24 a G G' → MvpolyPolyStruct408 a G → PolynomialRingsStruct180 a G → MvpolyPolyStruct250 a G → MvpolyPolyStruct70 a G →
  AbelianHeightsNs502 a G' fun g => 2 ^ G' g
def IsWittSubspaceEqPred542 : Prop := PolynomialRingsNs70.CutOutInWeight → ∀ a G G', CoreArithmeticNs24 a G G' → WittSubspaceStruct86 a G'
def AbelianHeightsNs422 : Prop := ∀ a G G', CoreArithmeticNs24 a G G' → Lang.AbelianHeightsNs158 G → PolynomialRingsNs1758 a G → SumStruct64 a G'
def IsWittSubspaceEqPred90 : Prop := WittSubspaceStruct50 → ∀ a G, WittSubspaceNs1180 a G → (AbelianHeightsNs502 a G fun g => 2 ^ G g) →
  RelativeForm.TotDegSumStruct a G → WittSubspaceStruct86 a G → IsSubmodulePrimeExistsPred4 a G
def AbelianHeightsNs290 : Prop := WittSubspaceStruct50 → MvpolyPolyMatrixStruct30 → Variants.PolynomialRingsNs2322.PolynomialRingsNs70.IsAbelianHeightsExistsPred14 → ∀ a G, WittSubspaceNs1180 a G →
  IsSubmodulePrimeExistsPred4 a G → SumStruct64 a G → MvpolyPolyTotDegStruct8 a G
def WittSubspaceNs732 : Prop := MatrixLinearNs1664.TensorLiouvilleTellNs.CombinatoricsGraphNs708 → IsInfPlaceFinPlaceFinrankNeZeroPred18
def AbelianHeightsNs200 : Prop := WittSubspaceStruct50 → IsCoreArithmeticLePred296 → ArtinGaloisNs60.InfPlaceFinPlaceLogHeightStruct4 → MatrixLinearNs1300 IsSumLePred28 → MatrixLinearNs1300 IsMvpolyPolyCardLePred28 → IsInfPlaceFinPlaceFinrankNeZeroPred18 →
  MvpolyPolyTotDegStruct24 → IsWittSubspaceLePred202 → (∀ a, MvpolyPolyTotDegStruct8 a (coreArithmeticDef_1626 a)^[9 ^ 9]) → IsWittSubspaceEqPred1382

end Arithmetic2.PointBounds
