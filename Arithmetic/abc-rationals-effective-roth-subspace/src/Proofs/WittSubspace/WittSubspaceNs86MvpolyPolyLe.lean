import Proofs.WittSubspace.WittSubspaceNs86CardLePred108
import Proofs.PolynomialRings.FieldPolynomialRingsStruct222
import Proofs.WittSubspace.PolynomialRingsNs106SystemPart2
import Proofs.WittSubspace.EffectiveFormTangent2Part2

noncomputable section

namespace ExplicitBounds.WittSubspaceNs86

open _root_.AbcStatement NumberField Height MvPolynomial Module
open Fintype (card)

variable (G : ℕ → ℕ)

def _root_.Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310.IsMvpolyPolyLePred30 : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ),
    card (σ ⊕ ν) + card κ ≤ g → (∀ i, Arithmetic2.V.EffectiveForm.Bounded2 g (ρ i)) →
    (∀ k, Arithmetic2.V.EffectiveForm.Bounded2 g (p k) ∧ Arithmetic2.V.EffectiveForm.Bounded2 g (q k)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (u : κ → F)
      (v' : σ → κ → F), Arithmetic2.V.EffectiveForm.Tangent2 ρ x v →
      (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k =
        ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      Arithmetic2.V.EffectiveForm.Exceptional (G g) (x ∘ .inl) ∨
      ∀ (a : InfinitePlace F → σ → κ) (b : FinitePlace F → σ → κ),
        (∀ w, Arithmetic2.V.EffectiveForm.matrixDetDef_4 u v' (a w) ≠ 0) → (∀ w, Arithmetic2.V.EffectiveForm.matrixDetDef_4 u v' (b w) ≠ 0) →
        Arithmetic2.V.infPlaceFinPlaceDef_4 (Arithmetic2.V.EffectiveForm.matrixDetDef_4 u v') (fun I s => u (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) +
            G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def _root_.Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310.IsInfPlaceFinPlaceLogHeightExistsPred : Prop :=
  ∀ (S : PolynomialRingsNs106.System) (lead : S.B → S.σ), S.IsWittSubspaceEqPred1426 lead →
    ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
      S.IsDerivSumMatrixEqZeroPred x v → S.IsWittSubspaceNeZeroPred2 lead x →
      ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
        (∀ w, S.wittSubspaceDef_992 lead x v (a w) ≠ 0) ∧
        (∀ w, S.wittSubspaceDef_992 lead x v (b w) ≠ 0) ∧
        logHeight (S.wittSubspaceDef_430 v) ≤
          Arithmetic2.V.infPlaceFinPlaceDef_4 (S.wittSubspaceDef_992 lead x v) (S.absDef_554 lead x) a b +
          ∑ s, WittSubspaceNs424.logHeightDef S.β x (S.β (.inl s)) + G (card (S.σ ⊕ S.ν)) * finrank ℚ F

def _root_.Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310.PolynomialRingsNs1824 : Prop :=
  ∀ (S : PolynomialRingsNs106.System) (lead : S.B → S.σ) (g : ℕ), S.IsWittSubspaceEqPred1426 lead → card S.σ ≤ g →
    ∀ (F : Type) [Field F] (x : S.σ ⊕ S.ν → F), S.IsWittSubspaceNeZeroPred2 lead x →
      (Arithmetic2.V.EffectiveForm.Exceptional g fun t : S.WittSubspaceNs64 lead => x (.inl t)) → S.Exceptional (G g) x

def IsWittSubspaceLePred164 : Prop :=
  ∀ (S : PolynomialRingsNs106.System) (lead : S.B → S.σ) (n : ℕ), S.IsWittSubspaceEqPred1426 lead → card (S.σ ⊕ S.ν) ≤ n →
    (∀ i, WittSubspaceNs424.ConvexMeasurePermNs S.β n (S.ρ i)) → S.AbelianHeightsNs86 lead (1 / (n + 1)) (G n) fun d => G (n + d)

def _root_.Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310.MatrixLinearNs1978 : Prop :=
  ∀ (g m : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℤ),
    card ι + card κ + m ≤ g → (∀ k, (f k).IsHomogeneous m ∧ Arithmetic2.V.EffectiveForm.Bounded2 g (f k)) →
    (∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) →
      ∃ (M R : ℕ) (a : ι → κ → MvPolynomial ι ℤ), 0 < R ∧ R ≤ G g ∧
        ∀ i, (∀ k, (a i k).IsHomogeneous M ∧ Arithmetic2.V.EffectiveForm.Bounded2 (G g) (a i k)) ∧
          ∑ k, a i k * f k = C (R : ℤ) * X i ^ (M + m)

def _root_.Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310.AbelianHeightsNs480 : Prop :=
  ∀ (g m : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℤ),
    card ι + card κ + m ≤ g → (∀ k, (f k).IsHomogeneous m ∧ Arithmetic2.V.EffectiveForm.Bounded2 g (f k)) →
    (∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) →
      ∀ (F : Type) [Field F] [NumberField F] (x : ι → F),
        m * logHeight x ≤ logHeight (fun k => aeval x (f k)) + G g * finrank ℚ F

def _root_.Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310.IsWittSubspaceEqPred632 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) : Prop :=
  ∀ i j, P.deriv_sum_eq_of_coeff_lem j (P.x (T i)) = if i = j then 1 else 0

def _root_.Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310.AbelianHeightsPointNs4 : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
    (u : B → Fin P.n → P.K), Arithmetic2.V.EffectiveForm.IsWittSubspaceLePred70 g P T → Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310.IsWittSubspaceEqPred632 P T →
    card B ≤ g → (∀ β i, Arithmetic2.V.EffectiveForm.QuotOfSize g P.x (u β i)) → (∀ β, P.matrixDetDef_90 (u β) ≠ 0) →
    ∃ 𝒢 : Finset P.K, Arithmetic2.V.EffectiveForm.Field.FewOptimal (G g) (P.x ∘ T) 𝒢 ∧
      ∀ (F : Type) [Field F] [NumberField F] (z : Arithmetic2.V.CoreArithmeticNs62 P.K F), (∀ f ∈ 𝒢, f ∈ z.A) →
        (Arithmetic2.V.EffectiveForm.Exceptional (G g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
          Arithmetic2.V.infPlaceFinPlaceDef_4 (fun β => z.val (P.matrixDetDef_90 (u β))) (fun β i => z.val (u β i)) a b ≤
            (1 / (g + 1) : ℝ) * logHeight (fun i => z.val (P.x i)) +
              G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def IsWittSubspaceExistsPred250 : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (𝒞 : Arithmetic2.V.WittSubspaceNs1084.CombinatoricsGraphNs30 P m k f), f ≠ 0 → Arithmetic2.V.EffectiveForm.IsWittSubspaceLePred70 g P T →
    Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310.IsWittSubspaceEqPred632 P T → Arithmetic2.V.EffectiveForm.IsWittSubspaceLePred178 g 𝒞 →
    ∃ (n R : ℕ) (u : Fin n → Fin P.n → P.K) (𝒢 : Finset P.K), n + R ≤ G g ∧
      Arithmetic2.V.EffectiveForm.Field.FewOptimal (G g) (P.x ∘ T) 𝒢 ∧ (∀ i, f i ∈ 𝒢) ∧ 0 < R ∧
      (∀ a i, Arithmetic2.V.EffectiveForm.QuotOfSize g P.x (u a i)) ∧
      (∀ a, P.matrixDetDef_90 (u a) ≠ 0) ∧
      ∀ (F : Type) [Field F] [NumberField F] (z : Arithmetic2.V.CoreArithmeticNs62 P.K F), (∀ y ∈ 𝒢, y ∈ z.A) →
        (fun i => z.val (f i)) ≠ 0 ∧ (∀ a, z.val (P.matrixDetDef_90 (u a)) ≠ 0) ∧
        (∀ a i, z.val (u a i) ≠ 0) ∧ (∃ j, aeval (fun b => z.val (P.x b)) (P.g j) ≠ 0) ∧
        ∃ (IsArtinGaloisLePred110 : Fin m → InfinitePlace F → Fin n) (h_fin_place_finite_hyp_6 : Fin m → FinitePlace F → Fin n),
          Arithmetic2.V.WittSubspaceNs1084.InfPlaceFinPlaceStruct12 k R (fun i => z.val (f i)) (fun b => z.val (P.x b))
            (fun a => z.val (P.matrixDetDef_90 (u a))) (fun a i => z.val (u a i))
            (Arithmetic2.V.WittSubspaceNs1084.IsInfPlaceFinPlaceFinPlaceExistsPred P fun b => z.val (P.x b)) IsArtinGaloisLePred110 h_fin_place_finite_hyp_6

def IsMvpolyPolyEqPred42 : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (𝒞 : Arithmetic2.V.WittSubspaceNs1084.CombinatoricsGraphNs30 P m k f) (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K),
    Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310.IsWittSubspaceEqPred632 P T → Arithmetic2.V.EffectiveForm.IsWittSubspaceLePred70 g P T → Arithmetic2.V.EffectiveForm.IsWittSubspaceLePred178 g 𝒞 →
    (∀ i, Arithmetic2.V.EffectiveForm.Bounded2 g (p i)) →
    (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Arithmetic2.V.EffectiveForm.Specialises P.x y →
      Arithmetic2.V.EffectiveForm.Exceptional (G g) (y ∘ T) ∨
        logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.IsPrimeSpectrumIdealNormIdealLtPred4 y +
          (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
            G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def _root_.Arithmetic2.V.EffectiveForm.Lang.AbelianHeightsNs158 : Prop :=
  ∀ (g : ℕ) (F τ : Type) [Field F] [NumberField F] [Fintype τ] (w : τ → F) (x : F)
    (R : Polynomial (MvPolynomial τ ℤ)), Arithmetic2.V.EffectiveForm.PolynomialRingsNs1488 g R →
    (∃ k, aeval w (R.coeff k) ≠ 0) →
    R.eval₂ (aeval w).toRingHom x = 0 → ht x ≤ G g * (1 + ∑ l, ht (w l))

def _root_.Arithmetic2.V.EffectiveForm.Lang.IsMvpolyPolyLogHeightExistsPred46 : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (f : Fin (P.n + 1) → P.K),
    Arithmetic2.V.EffectiveForm.IsWittSubspaceLePred70 g P T → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, Arithmetic2.V.EffectiveForm.QuotOfSize g P.x (f i / f 0)) →
    ∃ (p : Fin (P.n + 1) → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K),
      (∀ i, Arithmetic2.V.EffectiveForm.Bounded2 (G g) (p i) ∧ q * f i = aeval P.x (p i)) ∧
      ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Arithmetic2.V.EffectiveForm.Specialises P.x y →
        Arithmetic2.V.EffectiveForm.Exceptional (G g) (y ∘ T) ∨
          logHeight y ≤ G g * (finrank ℚ F + logHeight fun i => aeval y (p i))

def _root_.Arithmetic2.V.EffectiveForm.Lang.IsLogHeightFinrankLePred12 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K)
    (𝒞 : Arithmetic2.V.WittSubspaceNs1084.CombinatoricsGraphNs30 P m 0 f), Arithmetic2.V.EffectiveForm.IsWittSubspaceLePred70 g P T → Arithmetic2.V.EffectiveForm.IsWittSubspaceLePred178 g 𝒞 →
    (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, Arithmetic2.V.EffectiveForm.QuotOfSize g P.x (f i / f 0)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Arithmetic2.V.EffectiveForm.Specialises P.x y →
      Arithmetic2.V.EffectiveForm.Exceptional (e g) (y ∘ T) ∨
        logHeight y / finrank ℚ F ≤
          e g * P.IsPrimeSpectrumIdealNormIdealLtPred4 y + C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def _root_.Arithmetic2.V.EffectiveForm.Lang.IsLogHeightFinrankLePred16 (A e : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K)
    (𝒞 : Arithmetic2.V.WittSubspaceNs1084.CombinatoricsGraphNs30 P m 0 f), Arithmetic2.V.EffectiveForm.IsWittSubspaceLePred70 g P T → Arithmetic2.V.EffectiveForm.IsWittSubspaceLePred178 g 𝒞 →
    (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, Arithmetic2.V.EffectiveForm.QuotOfSize g P.x (f i / f 0)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Arithmetic2.V.EffectiveForm.Specialises P.x y →
      Arithmetic2.V.EffectiveForm.Exceptional (e (g + finrank ℚ F)) (y ∘ T) ∨ logHeight y / finrank ℚ F ≤
        A g * (P.IsPrimeSpectrumIdealNormIdealLtPred4 y + Real.log |(discr F : ℝ)| / finrank ℚ F) + e (g + finrank ℚ F)

end ExplicitBounds.WittSubspaceNs86
