module
public import Proofs.PolynomialRings.FieldSized2
public import Proofs.WittSubspace.PolynomialRingsNs106System

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.PolynomialRingsNs106 Arithmetic2.V.WittSubspaceNs1084
open Fintype (card)
variable (G : ℕ → ℕ)

def IsMvpolyPolyLePred30 : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) + card κ ≤ g →
    (∀ i, Bounded2 g (ρ i)) → (∀ k, Bounded2 g (p k) ∧ Bounded2 g (q k)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (u : κ → F) (v' : σ → κ → F),
      Tangent2 ρ x v → (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k = ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      Exceptional (G g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → κ) (b : FinitePlace F → σ → κ),
        (∀ w, matrixDetDef_4 u v' (a w) ≠ 0) → (∀ w, matrixDetDef_4 u v' (b w) ≠ 0) →
        infPlaceFinPlaceDef_4 (matrixDetDef_4 u v') (fun I s => u (I s)) a b ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) +
          G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def IsInfPlaceFinPlaceLogHeightExistsPred : Prop := ∀ (S : System) (lead : S.B → S.σ), S.IsWittSubspaceEqPred1426 lead →
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.MatrixLinearNs104 x v →
    S.IsWittSubspaceNeZeroPred14 lead x → ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.wittSubspaceDef_178 lead x v (a w) ≠ 0) ∧ (∀ w, S.wittSubspaceDef_178 lead x v (b w) ≠ 0) ∧
      logHeight (S.wittSubspaceDef_430 v) ≤ infPlaceFinPlaceDef_4 (S.wittSubspaceDef_178 lead x v) (S.wittSubspaceDef_840 lead x) a b +
        ∑ s, WittSubspaceNs424.logHeightDef S.β x (S.β (.inl s)) + G (card (S.σ ⊕ S.ν)) * finrank ℚ F

def PolynomialRingsNs1824 : Prop := ∀ (S : System) (lead : S.B → S.σ) (g : ℕ), S.IsWittSubspaceEqPred1426 lead → card S.σ ≤ g →
  ∀ (F : Type) [Field F] (x : S.σ ⊕ S.ν → F), S.IsWittSubspaceNeZeroPred14 lead x →
    (Exceptional g fun t : S.WittSubspaceNs64 lead => x (.inl t)) → S.Exceptional (G g) x

def AbelianHeightsNs230 : Prop := ∀ (S : System) (lead : S.B → S.σ) (n : ℕ), S.IsWittSubspaceEqPred1426 lead → card (S.σ ⊕ S.ν) ≤ n →
  (∀ i, WittSubspaceNs424.ConvexMeasurePermNs S.β n (S.ρ i)) → S.AbelianHeightsNs86 lead (1 / (n + 1)) (G n) fun d => G (n + d)

def AbelianHeightsNs134 : Prop := ∀ (S : System) (ε : ℝ) (e : ℕ) (C : ℕ → ℝ), 0 < ε → 1 ≤ e → (∀ d, 0 ≤ C d) →
  (∀ lead, S.IsWittSubspaceEqPred1426 lead → S.AbelianHeightsNs86 lead ε e C) → S.ConvexMeasureNs48 ε e C

def MatrixLinearNs1978 : Prop := ∀ (g m : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℤ),
  card ι + card κ + m ≤ g → (∀ k, (f k).IsHomogeneous m ∧ Bounded2 g (f k)) →
  (∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) →
    ∃ (M R : ℕ) (a : ι → κ → MvPolynomial ι ℤ), 0 < R ∧ R ≤ G g ∧
      ∀ i, (∀ k, (a i k).IsHomogeneous M ∧ Bounded2 (G g) (a i k)) ∧ ∑ k, a i k * f k = C (R : ℤ) * X i ^ (M + m)

def AbelianHeightsNs480 : Prop := ∀ (g m : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℤ),
  card ι + card κ + m ≤ g → (∀ k, (f k).IsHomogeneous m ∧ Bounded2 g (f k)) →
  (∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) →
    ∀ (F : Type) [Field F] [NumberField F] (x : ι → F),
      m * logHeight x ≤ logHeight (fun k => aeval x (f k)) + G g * finrank ℚ F

def IsWittSubspaceEqPred632 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) : Prop := ∀ i j, P.deriv_sum_eq_of_coeff_lem j (P.x (T i)) = if i = j then 1 else 0

def AbelianHeightsPointNs4 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
  (u : B → Fin P.n → P.K), IsWittSubspaceLePred70 g P T → IsWittSubspaceEqPred632 P T → card B ≤ g → (∀ β i, QuotOfSize g P.x (u β i)) →
  (∀ β, P.matrixDetDef_90 (u β) ≠ 0) → ∃ 𝒢 : Finset P.K, FewOptimal (G g) (P.x ∘ T) 𝒢 ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 P.K F), (∀ f ∈ 𝒢, f ∈ z.A) →
      (Exceptional (G g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
        infPlaceFinPlaceDef_4 (fun β => z.val (P.matrixDetDef_90 (u β))) (fun β i => z.val (u β i)) a b ≤
          (1 / (g + 1) : ℝ) * logHeight (fun i => z.val (P.x i)) + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def WittSubspaceNs774 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
  (𝒞 : WittSubspaceNs1084.CombinatoricsGraphNs30 P m k f), f ≠ 0 → IsWittSubspaceLePred70 g P T → IsWittSubspaceEqPred632 P T → IsWittSubspaceLePred178 g 𝒞 →
  ∃ (n R : ℕ) (u : Fin n → Fin P.n → P.K) (𝒢 : Finset P.K), n + R ≤ G g ∧ FewOptimal (G g) (P.x ∘ T) 𝒢 ∧ (∀ i, f i ∈ 𝒢) ∧
    0 < R ∧ (∀ a i, QuotOfSize g P.x (u a i)) ∧ (∀ a, P.matrixDetDef_90 (u a) ≠ 0) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 P.K F), (∀ y ∈ 𝒢, y ∈ z.A) →
      (fun i => z.val (f i)) ≠ 0 ∧ (∀ a, z.val (P.matrixDetDef_90 (u a)) ≠ 0) ∧ (∀ a i, z.val (u a i) ≠ 0) ∧
      (∃ j, aeval (fun b => z.val (P.x b)) (P.g j) ≠ 0) ∧
      ∃ (IsArtinGaloisLePred110 : Fin m → InfinitePlace F → Fin n) (h_fin_place_finite_hyp_6 : Fin m → FinitePlace F → Fin n),
        InfPlaceFinPlaceStruct12 k R (fun i => z.val (f i)) (fun b => z.val (P.x b)) (fun a => z.val (P.matrixDetDef_90 (u a)))
          (fun a i => z.val (u a i)) (IsInfPlaceFinPlaceFinPlaceExistsPred P fun b => z.val (P.x b)) IsArtinGaloisLePred110 h_fin_place_finite_hyp_6

def AbelianHeightsBoundsNs : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : WittSubspaceNs1084.CombinatoricsGraphNs30 P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), IsWittSubspaceEqPred632 P T → IsWittSubspaceLePred70 g P T → IsWittSubspaceLePred178 g 𝒞 →
    (∀ i, Bounded2 g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises P.x y → Exceptional (G g) (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.IsPrimeSpectrumIdealNormIdealLtPred4 y + (k + 1 / (g + 1) : ℝ) *
        (logHeight y / finrank ℚ F) + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def IsWittSubspaceEqPred562 : Prop := ArtinGaloisNs60.InfPlaceFinPlaceLogHeightStruct4 → ∀ G G', Lift G G' → IsSumLePred28 G → IsMvpolyPolyCardLePred28 G → IsMvpolyPolyCardLePred4 G →
  IsMvpolyPolyInfPlaceNeZeroPred4 G' (wittSubspaceDef_390 G')
def IsWittSubspaceEqPred1148 : Prop := ∀ G G', Lift G G' → IsSumLePred28 G → IsMvpolyPolyInfPlaceNeZeroPred4 G (wittSubspaceDef_390 G) → IsMvpolyPolyLePred30 G'
def IsWittSubspaceEqPred174 : Prop := ∀ G G', Lift G G' → IsInfPlaceFinPlaceLogHeightExistsPred G'
def IsWittSubspaceEqPred1250 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs1824 G'
def AbelianHeightsNs76 : Prop := IsWittSubspaceEqZeroPred10 → ∀ G G', Lift G G' → IsMvpolyPolyLePred30 G → IsInfPlaceFinPlaceLogHeightExistsPred G →
  PolynomialRingsNs1824 G → AbelianHeightsNs230 G'
def AbelianHeightsNs478 : Prop := AbelianHeightsNs134 → ∀ G G', Lift G G' → AbelianHeightsNs230 G → WittSubspaceNs424.PolynomialRingsNs780 G' (wittSubspaceDef_390 G')
def IsWittSubspaceEqPred70 : Prop := ∀ G G', Lift G G' → IsMvpolyPolyLePred30 G → IsFinPlaceLogHeightFinrankExistsPred G' (wittSubspaceDef_390 G')
def IsWittSubspaceEqPred1394 : Prop := ∀ G G', Lift G G' → IsFinPlaceLogHeightFinrankExistsPred G (wittSubspaceDef_390 G) → WittSubspaceNs100 G' G'
def IsWittSubspaceEqPred1118 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → MatrixLinearNs1978 G'
def IsWittSubspaceEqPred1372 : Prop := ∀ G G', Lift G G' → MatrixLinearNs1978 G → AbelianHeightsNs480 G'
def AbelianHeightsNs486 : Prop := ∀ G G', Lift G G' → AbelianHeightsNs480 G → WittSubspaceNs424.PolynomialRingsNs780 G (wittSubspaceDef_390 G) →
  WittSubspaceNs218 G' (wittSubspaceDef_390 G')
def ArtinGaloisNs2356 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsSumExistsPred92 G → IsMvpolyPolyInfPlaceNeZeroPred4 G (wittSubspaceDef_390 G) →
  AbelianHeightsPointNs4 G'
def IsWittSubspaceEqPred1298 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → WittSubspaceNs774 G'
def AbelianHeightsNs66 : Prop := CombinatoricsGraphNs824 → IsFinrankAbsSumExistsPred2 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsMvpolyPolyExistsPred206 G →
  WittSubspaceNs774 G → AbelianHeightsPointNs4 G → AbelianHeightsBoundsNs G'
def IsWittSubspaceEqPred1370 : Prop := AbelianHeightsStruct214 → MatrixLinearNs2526.PolynomialRingsStruct226 → ∀ G, AbelianHeightsBoundsNs G → MatrixLinearNs1126 G (wittSubspaceDef_390 G)

end Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
