module
public import Proofs.MatrixLinear.MatrixLinearNs2264SubmoduleExistsPred32
public import Proofs.WittSubspace.CoreArithmeticNs3310MvpolyPolyLe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.TensorLiouvilleTellNs
open AbcStatement NumberField Height MvPolynomial Module Matrix Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310 Arithmetic2.V.MatrixLinearNs1664.TensorLiouvilleTellNs
open Arithmetic2.V.MatrixLinearNs768.HeightTransfer Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14
open Fintype (card)
variable (G : ℕ → ℕ)

def FinrankCoeffStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (k : ℕ),
  ht ((minpoly ℚ x).coeff k) ≤ finrank ℚ F * (ht x + 1)

def PolynomialRingsNs1948 : Prop := ∀ (X : ComplexAnalyticNs64) (g : ℕ) (μ F : Type) [Fintype μ] [Field F] [CharZero F] (x : μ → F)
  (f : μ → MvPolynomial (X.ι ⊕ Unit) ℤ), X.PolynomialRingsNs10 g → (∀ l, Bounded2 g (f l)) →
  (∀ l, aeval (Sum.elim (fun k => (X.z.val (X.w k) : F)) fun _ => x l) (f l) = 0 ∧
    aeval (Sum.elim (fun k => (X.z.val (X.w k) : F)) fun _ => x l) (pderiv (.inr ()) (f l)) ≠ 0) → card μ ≤ g →
    ∃ (K₁ : Type) (_ : Field K₁) (_ : CharZero K₁) (_ : Algebra X.K K₁) (𝒯 : TowerConstants X.K K₁ X.s) (x' : μ → K₁)
      (z : CoreArithmeticNs62 K₁ F), IsPolynomialRingsEqPred4 X 𝒯 ∧ (∀ a y, 𝒯.D a (algebraMap X.K K₁ y) = algebraMap X.K K₁ (X.D a y)) ∧
      (∀ l, AlgOfSize (G g) (algebraMap X.K K₁ ∘ X.y) (x' l) ∧ z.val (x' l) = x l) ∧
      (∀ y ∈ X.z.A, algebraMap X.K K₁ y ∈ z.A ∧ z.val (algebraMap X.K K₁ y) = X.z.val y) ∧
      ∀ e ≥ g, Exceptional (G e) (X.z.val ∘ X.y) ∨ IsWittSubspaceMemPred14 e (algebraMap X.K K₁ ∘ X.y) z

def MatrixLinearNs710 : Prop := ∀ (X : ComplexAnalyticNs64) (g : ℕ) (K₁ : Type) [Field K₁] [CharZero K₁] [Algebra X.K K₁]
  (𝒯 : TowerConstants X.K K₁ X.s) (K₀ μ : Type) [Field K₀] [CharZero K₀] [Fintype μ] (ι : K₀ →+* K₁) (x : μ → K₀) (n : ℕ)
  (deriv_sum_eq_of_coeff_lem : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (B : Type) [Fintype B] (u : B → Fin n → K₀), X.PolynomialRingsNs10 g → IsPolynomialRingsEqPred4 X 𝒯 →
  gen x = ⊤ → n + card μ + card B ≤ g → (∀ l, AlgOfSize g (algebraMap X.K K₁ ∘ X.y) (ι (x l))) →
  (∀ β i, AlgOfSize g (algebraMap X.K K₁ ∘ X.y) (ι (u β i))) →
  (∀ β, abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u β) ≠ 0 ∧ AlgOfSize g (algebraMap X.K K₁ ∘ X.y) (ι (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u β)))) →
    ∃ (n' : ℕ) (B' : Type) (_ : Fintype B') (t : Fin n' → μ) (u' : B' → Fin n' → K₁)
      (A : B' → Matrix (Fin n') (Fin n') K₁), n' ≤ card μ ∧ LinearIndependent K₁ (fun k a => 𝒯.D a (ι (x (t k)))) ∧
      (∀ β, (A β).det ≠ 0 ∧ ∀ k, u' β k ≠ 0 ∧ AlgOfSize g (algebraMap X.K K₁ ∘ X.y) (u' β k) ∧
        (∀ l, AlgOfSize (G g) (algebraMap X.K K₁ ∘ X.y) (A β l k)) ∧
        ∀ a, 𝒯.D a (u' β k) / u' β k = ∑ l, 𝒯.D a (ι (x (t l))) * A β l k) ∧
      ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 K₁ F), IsWittSubspaceMemPred14 (G g) (algebraMap X.K K₁ ∘ X.y) z → ∀ a b,
        ∃ a' b', infPlaceFinPlaceDef_4 (fun β => z.val (ι (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u β)))) (fun β k => z.val (ι (u β k))) a b ≤
          infPlaceFinPlaceDef_4 (fun β => z.val (A β).det) (fun β k => z.val (u' β k)) a' b' +
            finrank ℚ F * (G g * (1 + ∑ k, ht (z.val (algebraMap X.K K₁ (X.c k)))))

def ArtinGaloisValuesNs6 : Prop := ∀ (X : ComplexAnalyticNs64) (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) (J : ℝ), X.IsMatrixLinearPropPred40 G g J →
  FewOptimal g X.y Φ → (∀ f ∈ Φ, f ≠ 0) → ∃ e : Matrix (Fin X.s) (Fin X.s) ℚ, e.det ≠ 0 ∧
    IsPadicNormPadicValExpExistsPred E (mass_2 E + J / (g + 1)) (fun f : Φ => X.z.val f) fun (f : Φ) a => (e *ᵥ X.row X.D f) a

def WittSubspaceNs498 : Prop := ∀ (n N : ℕ) (F B Φ : Type) [Field F] [NumberField F] [Fintype B] [Fintype Φ]
  (j : B → F) (u : B → Fin n → F) (ℓ : B → Matrix (Fin n) (Fin n) F) (c : F) (f : Φ → ℚ) (m : Φ → Fin n → ℚ)
  (E : Finset Nat.Primes) (Λ : ℝ), 0 < N → c ≠ 0 →
    (∀ β, j β ≠ 0 ∧ (∀ k, u β k ≠ 0) ∧ c * j β = (ℓ β).det) → (∀ φ, f φ ≠ 0) →
    (∀ q : Nat.Primes, (q : ℕ) ∣ N → q ∈ E) → IsPadicNormPadicValExpExistsPred E Λ f m →
    (∀ β k, ArtinGaloisNs134 N (u β k) (fun a => ℓ β a k) (fun φ => (f φ : F)) fun φ a => (m φ a : F)) →
    ∀ a b, infPlaceFinPlaceDef_4 j u a b ≤ Real.log |(discr F : ℝ)| + finrank ℚ F * (n * Λ + G (n + N + card Φ))

def CoreArithmeticNs3956 : Prop := ∀ (X : ComplexAnalyticNs64) (g : ℕ) (J : ℝ) (K₁ : Type) [Field K₁] [CharZero K₁] [Algebra X.K K₁]
  (𝒯 : TowerConstants X.K K₁ X.s) (K₀ μ : Type) [Field K₀] [CharZero K₀] [Fintype μ] (ι : K₀ →+* K₁) (x : μ → K₀) (n : ℕ)
  (deriv_sum_eq_of_coeff_lem : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (B : Type) [Fintype B] (u : B → Fin n → K₀), X.IsMatrixLinearPropPred40 G g J →
  IsPolynomialRingsEqPred4 X 𝒯 → (∀ a y, 𝒯.D a (algebraMap X.K K₁ y) = algebraMap X.K K₁ (X.D a y)) → gen x = ⊤ →
  n + card μ + card B ≤ g → (∀ l, AlgOfSize g (algebraMap X.K K₁ ∘ X.y) (ι (x l))) →
  (∀ β i, AlgOfSize g (algebraMap X.K K₁ ∘ X.y) (ι (u β i))) →
  (∀ β, abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u β) ≠ 0 ∧ AlgOfSize g (algebraMap X.K K₁ ∘ X.y) (ι (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u β)))) →
  ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 K₁ F), IsWittSubspaceMemPred14 (G g) (algebraMap X.K K₁ ∘ X.y) z →
    (∀ y ∈ X.z.A, z.val (algebraMap X.K K₁ y) = X.z.val y) → ∀ a b,
      infPlaceFinPlaceDef_4 (fun β => z.val (ι (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u β)))) (fun β k => z.val (ι (u β k))) a b ≤
        Real.log |(discr F : ℝ)| + finrank ℚ F * (J / (g + 1))

def IsMvpolyPolyFinrankLePred : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) + card κ ≤ g →
    (∀ i, Bounded2 g (ρ i)) → (∀ k, Bounded2 g (p k) ∧ Bounded2 g (q k)) →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
    ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (u : κ → F) (v' : σ → κ → F),
      Tangent2 ρ x v → (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k = ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      Exceptional (G g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → κ) (b : FinitePlace F → σ → κ),
        (∀ w, matrixDetDef_4 u v' (a w) ≠ 0) → (∀ w, matrixDetDef_4 u v' (b w) ≠ 0) →
        infPlaceFinPlaceDef_4 (matrixDetDef_4 u v') (fun I s => u (I s)) a b ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) +
          Real.log |(discr F : ℝ)| + G g

def IsFinrankExistsPred64 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
  (u : B → Fin P.n → P.K), IsWittSubspaceLePred70 g P T → IsWittSubspaceEqPred632 P T → card B ≤ g → (∀ β i, QuotOfSize g P.x (u β i)) →
  (∀ β, P.matrixDetDef_90 (u β) ≠ 0) → ∃ 𝒢 : Finset P.K, FewOptimal (G g) (P.x ∘ T) 𝒢 ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 P.K F), finrank ℚ F ≤ g → (∀ f ∈ 𝒢, f ∈ z.A) →
      (Exceptional (G g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
        infPlaceFinPlaceDef_4 (fun β => z.val (P.matrixDetDef_90 (u β))) (fun β i => z.val (u β i)) a b ≤
          (1 / (g + 1) : ℝ) * logHeight (fun i => z.val (P.x i)) + Real.log |(discr F : ℝ)| + G g

def AbelianHeightsNs580 : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : WittSubspaceNs1084.CombinatoricsGraphNs30 P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), IsWittSubspaceEqPred632 P T → IsWittSubspaceLePred70 g P T → IsWittSubspaceLePred178 g 𝒞 →
    (∀ i, Bounded2 g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g → ∀ y : Fin (P.M + 1) → F, Specialises P.x y →
      Exceptional (G g) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
        m * (P.IsPrimeSpectrumIdealNormIdealLtPred4 y + Real.log |(discr F : ℝ)| / finrank ℚ F) +
          (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + G g

def ArtinGaloisNs494 : Prop := AbelianHeightsStruct214 → MatrixLinearNs2526.PolynomialRingsStruct226 → IsMvpolyPolyExistsPred24 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G →
  IsPolyCoeffNatDegNeZeroPred4 G → PolynomialRingsNs1948 G'
def SchemesCurvesNs486 : Prop := AbelianHeightsStruct214 → MatrixLinearNs2526.PolynomialRingsStruct226 → ArtinGaloisNs60.IsFinrankExistsPred114 → ∀ G G', Lift G G' →
  PolynomialRingsNs10.CoreArithmeticNs134 G → IsSumLePred28 G → IsPolynomialRingsNeZeroPred20 G → MatrixLinearNs710 G'
def IsWittSubspaceEqPred1056 : Prop := IsWittSubspaceLePred140 → MatrixLinearNs2526.PolynomialRingsStruct226 → MatrixLinearNs1664.MatrixLinearNs12.WittSubspaceNs188 → MatrixLinearNs12.IsLogCardExistsPred6 →
  ∀ G G₁ H G', IsWittSubspaceLePred52 G G₁ H G' → PolynomialRingsNs10.CoreArithmeticNs134 G → SchemesCurvesNs258 G → (IsMatrixLinearEqPred282 G fun _ => True) → IsWittSubspaceLePred G₁ H →
    ArtinGaloisValuesNs6 G'
def IsWittSubspaceEqPred1090 : Prop := WittSubspaceNs912 → CombinatoricsGraphNs708 → ∀ G G', Lift G G' → WittSubspaceNs498 G'
def PolynomialRingsNs336 : Prop := IsWittSubspaceLePred140 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → SchemesCurvesNs258 G → MatrixLinearNs710 G →
  IsPolynomialRingsExistsPred144 G → ArtinGaloisValuesNs6 G → WittSubspaceNs498 G → CoreArithmeticNs3956 G'
def IsWittSubspaceEqPred380 : Prop := IsWittSubspaceLePred140 → PolynomialRingsNs404 → FinrankCoeffStruct → PolynomialRingsStruct82 → ∀ G G₁ H G', IsWittSubspaceLePred52 G G₁ H G' →
  PolynomialRingsNs10.CoreArithmeticNs134 G → IsMvpolyPolyCardLePred28 G → PolynomialRingsNs1948 G → CoreArithmeticNs3956 G → IsWittSubspaceLePred G₁ H → WittSubspacePointNs2 G'
def IsWittSubspaceEqPred1066 : Prop := ArtinGaloisNs60.InfPlaceFinPlaceLogHeightStruct4 → ∀ G G', Lift G G' → IsSumLePred28 G → IsMvpolyPolyCardLePred28 G → WittSubspacePointNs2 G →
  IsMvpolyPolyInfPlaceLePred G' G'
def IsWittSubspaceEqPred646 : Prop := ∀ G G', Lift G G' → IsSumLePred28 G → IsMvpolyPolyInfPlaceLePred G G → IsMvpolyPolyFinrankLePred G'
def IsWittSubspaceEqPred818 : Prop := ∀ G G', Lift G G' → IsMvpolyPolyFinrankLePred G → IsFinPlaceLogHeightDiscrExistsPred2 G' G'
def IsWittSubspaceEqPred1244 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsSumExistsPred92 G → IsMvpolyPolyInfPlaceLePred G G →
  IsFinrankExistsPred64 G'
def IsWittSubspaceEqPred284 : Prop := WittSubspaceNs1084.CombinatoricsGraphNs824 → WittSubspaceNs1084.IsFinrankAbsSumExistsPred2 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G →
  IsMvpolyPolyExistsPred206 G → WittSubspaceNs774 G → IsFinrankExistsPred64 G → AbelianHeightsNs580 G'
def IsWittSubspaceEqPred1310 : Prop := AbelianHeightsStruct214 → MatrixLinearNs2526.PolynomialRingsStruct226 → ∀ G, AbelianHeightsNs580 G → IsMvpolyPolyLogHeightLePred6 G G

end Arithmetic2.V.MatrixLinearNs768.TensorLiouvilleTellNs
