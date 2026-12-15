import Proofs.PolynomialRings.PolynomialRingsNs70CutOutIn
import Proofs.WittSubspace.CoreArithmeticNs3310MvpolyPolyLe
import Proofs.WittSubspace.ExplicitInequalitiesMvpolyPolyInf
import Proofs.WittSubspace.ExplicitInequalitiesMvpolyPolyPred164

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
open NumberField Height MvPolynomial Module Arithmetic2.V
open AbcStatement (ht)
open Arithmetic2.V.EffectiveForm (CoreArithmeticNs3170 jump Lift CoreArithmeticNs78 CoreArithmeticNs3494 Bounded2 Exceptional AlgOfSize QuotOfSize Specialises Tangent2 matrixDetDef_4
  IsWittSubspaceLePred70 IsWittSubspaceLePred178 MatrixLinearStateNs IsCardExistsPred100 IsSumLePred28 IsMvpolyPolyCardLePred28)
open Arithmetic2.V.EffectiveForm.Field (Sized2 FewOptimal)
open Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310 (IsWittSubspaceEqPred632)
open Arithmetic2.V.PolynomialRingsNs106 (System)
open Fintype (card)

variable (G : ℕ → ℕ)

def IsWittSubspaceExistsPred102 : Prop := ∀ (g : ℕ) (X : PolynomialRingsNs44) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), Sized2 g X y c w → 0 < X.s → ∀ (B : Type) [Fintype B]
  (ξ : B → Fin X.s → X.K), card B ≤ g → (∀ β i, AlgOfSize g y (ξ β i)) → (∀ β, abelianHeightsDef_608 X.D (ξ β) ≠ 0) →
    ∃ 𝒢 : Finset X.K, FewOptimal (G g) y 𝒢 ∧ ∀ (g₁ : ℕ) (δ C : ℝ), g ≤ g₁ → 1 ≤ g₁ * δ → C ≤ g₁ →
      ∀ (F : Type) [Field F] [NumberField F] (g₂ : ℕ) (r : ℝ), g₁ ≤ g₂ → 1 ≤ g₂ * r →
        ∀ (z : CoreArithmeticNs62 X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) → artinGaloisDef_10 (G g₂) F ≤ J →
          (∀ j, G g₂ * ht (z.val (c j)) ≤ J) → (∀ f ∈ 𝒢, ht (z.val f) ≤ C * J) → ∀ a b,
          δ * finrank ℚ F * J ≤ infPlaceFinPlaceDef_4 (fun β => z.val (abelianHeightsDef_608 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          IsMvpolyPolyExistsPred246 (G g₁) (r * J) fun i => z.val (X.T i)

def IsWittSubspaceNeZeroPred18 : Prop := ∀ (g : ℕ) (X : PolynomialRingsNs44) (τ γ μ : Type) [Fintype τ] [Fintype γ] [Fintype μ]
  (y : τ → X.K) (c : γ → X.K) (w : μ → X.K), Sized2 g X y c w → ∀ (K₀ : Type) [Field K₀] [CharZero K₀],
  (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ) (deriv_sum_eq_of_coeff_lem : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀))
  (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), n + card B ≤ g →
  (∀ a i, AlgOfSize g y (ι (u a i))) → (∀ a, abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u a) ≠ 0 ∧ AlgOfSize g y (ι (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u a)))) →
    ∃ 𝒢 : Finset X.K, FewOptimal (G g) y 𝒢 ∧ ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ),
      g ≤ g' → 1 ≤ g' * r → ∀ (z : CoreArithmeticNs62 X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) →
        artinGaloisDef_10 (G g') F ≤ J → (∀ j, G g' * ht (z.val (c j)) ≤ J) →
        (∀ l, ht (z.val (w l)) ≤ J) → ∀ a b, finrank ℚ F * J ≤ (g + 1) *
          infPlaceFinPlaceDef_4 (fun β => z.val (ι (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u β)))) (fun β i => z.val (ι (u β i))) a b →
          IsMvpolyPolyExistsPred246 (G g) (r * J) fun i => z.val (X.T i)

def IsMvpolyPolyCardLePred14 : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ)
    (S : MatrixLinearStateNs σ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Bounded2 g (ρ i)) → S.PolynomialRingsNs10 g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g ≤ g' → 1 ≤ g' * r →
      ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), Tangent2 ρ x v → S.ArtinGaloisNs1958 c (x ∘ .inl) → EffectiveForm.IsMvpolyPolyLogHeightExistsPred58 g x v →
        artinGaloisDef_10 (G g') F ≤ ∑ l, ht (x l) → (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
        Exceptional (G g) (x ∘ .inl) ∨ Exceptional (G g) (S.ncard_supp_eq_zero_of_lin_indep_lem c (x ∘ .inl)) ∨
          IsMvpolyPolyExistsPred246 (G g) (r * ∑ l, ht (x l)) fun i : S.T => x (.inl i)

def CoreArithmeticNs172 : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ)
    (S : MatrixLinearStateNs σ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Bounded2 g (ρ i)) → S.PolynomialRingsNs10 g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g ≤ g' → 1 ≤ g' * r →
      ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), Tangent2 ρ x v → S.ArtinGaloisNs1958 c (x ∘ .inl) → EffectiveForm.IsMvpolyPolyLogHeightExistsPred58 g x v →
        artinGaloisDef_10 (G g') F ≤ ∑ l, ht (x l) → (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
        Exceptional (G g) (x ∘ .inl) ∨ ∃ (S' : MatrixLinearStateNs σ) (c' : S'.γ → F), S'.PolynomialRingsNs10 (G g) ∧ S'.ArtinGaloisNs1958 c' (x ∘ .inl) ∧
          (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card

def IsMvpolyPolyCardLePred4 : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Bounded2 g (ρ i)) → ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F)
      (v : σ → σ ⊕ ν → F), Tangent2 ρ x v → EffectiveForm.IsMvpolyPolyLogHeightExistsPred58 g x v →
      artinGaloisDef_10 (G g) F ≤ ∑ l, ht (x l) → Exceptional (G g) (x ∘ .inl)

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
          finrank ℚ F * artinGaloisDef_10 (G g) F

def AbelianHeightsPointNs4 : Prop := ∀ (g : ℕ) (P : AbcStatement.Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
  (u : B → Fin P.n → P.K), IsWittSubspaceLePred70 g P T → IsWittSubspaceEqPred632 P T → card B ≤ g → (∀ β i, QuotOfSize g P.x (u β i)) →
  (∀ β, P.matrixDetDef_90 (u β) ≠ 0) → ∃ 𝒢 : Finset P.K, FewOptimal (G g) (P.x ∘ T) 𝒢 ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 P.K F), (∀ f ∈ 𝒢, f ∈ z.A) →
      (Exceptional (G g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
        infPlaceFinPlaceDef_4 (fun β => z.val (P.matrixDetDef_90 (u β))) (fun β i => z.val (u β i)) a b ≤
          (1 / (g + 1) : ℝ) * logHeight (fun i => z.val (P.x i)) + finrank ℚ F * artinGaloisDef_10 (G g) F

def AbelianHeightsBoundsNs : Prop :=
  ∀ (g : ℕ) (P : AbcStatement.Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : WittSubspaceNs1084.CombinatoricsGraphNs30 P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), IsWittSubspaceEqPred632 P T → IsWittSubspaceLePred70 g P T → IsWittSubspaceLePred178 g 𝒞 →
    (∀ i, Bounded2 g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises P.x y → Exceptional (G g) (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.IsPrimeSpectrumIdealNormIdealLtPred4 y + (k + 1 / (g + 1) : ℝ) *
        (logHeight y / finrank ℚ F) + artinGaloisDef_10 (G g) F

def AbelianHeightsNs230 : Prop := ∀ (S : System) (lead : S.B → S.σ) (n : ℕ), S.IsWittSubspaceEqPred1426 lead → card (S.σ ⊕ S.ν) ≤ n →
  (∀ i, WittSubspaceNs424.ConvexMeasurePermNs S.β n (S.ρ i)) → ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F), S.MatrixLinearNs104 x v → S.IsWittSubspaceNeZeroPred14 lead x → S.Exceptional (G n) x ∨
      logHeight (S.wittSubspaceDef_430 v) ≤ S.rhs (1 / (n + 1)) 0 x + finrank ℚ F * artinGaloisDef_10 (G n) F
end Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities

namespace Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
open Arithmetic2.V
open Arithmetic2.V.EffectiveForm (CoreArithmeticNs3170 jump Lift CoreArithmeticNs78 IsCardExistsPred100 IsSumLePred28 IsMvpolyPolyCardLePred28)

def baseBound (B : ℕ → ℕ) (k : ℕ) : ℕ := (k + 2) ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), B j
def vojtaBound (B : ℕ → ℕ) : ℕ → ℕ := jump^[7] (baseBound B)

def CoreArithmeticNs2410 : Prop := FinrankLogStruct6 → ∀ B, IsWittSubspaceEqPred1580 B → CoreArithmeticNs3170 (baseBound B) ∧ IsWittSubspaceEqPred1580 (baseBound B)
def IsWittSubspaceEqPred168 : Prop := WittSubspaceStruct50 → ∀ G G', Lift G G' → EffectiveForm.PolynomialRingsNs10.CoreArithmeticNs134 G → EffectiveForm.Field.IsPolynomialRingsExistsPred48 G →
  IsMvpolyPolyIdealExistsPred148 G → IsWittSubspaceExistsPred102 G'
def IsWittSubspaceEqPred932 : Prop := FinrankLogStruct6 → ArtinGaloisNs60.IsFinrankExistsPred114 → ∀ G G', Lift G G' → EffectiveForm.PolynomialRingsNs10.CoreArithmeticNs134 G →
  EffectiveForm.Field.IsSumExistsPred92 G → EffectiveForm.Field.IsPolynomialRingsNeZeroPred20 G → IsWittSubspaceExistsPred102 G → IsWittSubspaceNeZeroPred18 G'
def IsWittSubspaceEqPred450 : Prop := FinrankLogStruct6 → EffectiveForm.Field.PolynomialRingsStruct82 → ∀ G G', Lift G G' → EffectiveForm.PolynomialRingsNs10.CoreArithmeticNs134 G → IsMvpolyPolyCardLePred28 G →
  EffectiveForm.Field.IsMvpolyPolyExistsPred48 G → EffectiveForm.Field.IsMvpolyPolyExistsPred206 G → IsWittSubspaceNeZeroPred18 G → IsMvpolyPolyCardLePred14 G'
def IsCoreArithmeticEqPred1928 : Prop := FinrankLogStruct6 → ∀ G G', CoreArithmeticNs78 1 G G' → IsCardExistsPred100 G → IsMvpolyPolyCardLePred14 G → CoreArithmeticNs172 G'
def IsWittSubspaceEqPred384 : Prop := FinrankLogStruct6 → ∀ G G', CoreArithmeticNs78 1 G G' → CoreArithmeticNs172 G → IsMvpolyPolyCardLePred4 G'
def IsWittSubspaceEqPred562 : Prop := FinrankLogStruct6 → ArtinGaloisNs60.InfPlaceFinPlaceLogHeightStruct4 → ∀ G G', Lift G G' → IsSumLePred28 G → IsMvpolyPolyCardLePred28 G →
  IsMvpolyPolyCardLePred4 G → IsMvpolyPolyInfPlaceNeZeroPred4 G'
def IsWittSubspaceEqPred1148 : Prop := FinrankLogStruct6 → ∀ G G', Lift G G' → IsSumLePred28 G → IsMvpolyPolyInfPlaceNeZeroPred4 G → IsMvpolyPolyLePred30 G'
def AbelianHeightsNs76 : Prop := FinrankLogStruct6 → PolynomialRingsNs106.IsWittSubspaceEqZeroPred10 → ∀ G G', Lift G G' → IsMvpolyPolyLePred30 G →
  EffectiveForm.CoreArithmeticNs3310.IsInfPlaceFinPlaceLogHeightExistsPred G → EffectiveForm.CoreArithmeticNs3310.PolynomialRingsNs1824 G → AbelianHeightsNs230 G'
def AbelianHeightsNs478 : Prop := FinrankLogStruct6 → ∀ G G', Lift G G' → AbelianHeightsNs230 G → PolynomialRingsNs780 G'
def IsWittSubspaceEqPred70 : Prop := FinrankLogStruct6 → ∀ G G', Lift G G' → IsMvpolyPolyLePred30 G → IsFinPlaceLogHeightFinrankExistsPred G'
def AbelianHeightsNs486 : Prop := FinrankLogStruct6 → ∀ G G', Lift G G' → EffectiveForm.CoreArithmeticNs3310.AbelianHeightsNs480 G → PolynomialRingsNs780 G →
  WittSubspaceNs218 G'
def ArtinGaloisNs2356 : Prop := FinrankLogStruct6 → ∀ G G', Lift G G' → EffectiveForm.PolynomialRingsNs10.CoreArithmeticNs134 G → EffectiveForm.Field.IsSumExistsPred92 G →
  IsMvpolyPolyInfPlaceNeZeroPred4 G → AbelianHeightsPointNs4 G'
def AbelianHeightsNs66 : Prop := FinrankLogStruct6 → WittSubspaceNs1084.CombinatoricsGraphNs824 → WittSubspaceNs1084.IsFinrankAbsSumExistsPred2 → ∀ G G', Lift G G' →
  EffectiveForm.PolynomialRingsNs10.CoreArithmeticNs134 G → EffectiveForm.Field.IsMvpolyPolyExistsPred206 G → EffectiveForm.CoreArithmeticNs3310.WittSubspaceNs774 G → AbelianHeightsPointNs4 G → AbelianHeightsBoundsNs G'
def IsWittSubspaceEqPred1370 : Prop := AbelianHeightsStruct214 → MatrixLinearNs2526.PolynomialRingsStruct226 → ∀ G, AbelianHeightsBoundsNs G → MatrixLinearNs1126 G
def CoreArithmeticNs2112 : Prop := EffectiveForm.IsComputableEqPred2 → ∀ B, Computable B → Computable (vojtaBound B)
def IsWittSubspaceEqPred1044 : Prop := ∀ G, MatrixLinearNs1126 G → IsLogExistsPred58

end Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
