import Proofs.WittSubspace.WittSubspaceNs64InfPlaceFin
import Proofs.CoreArithmetic.CoreArithmeticUnitPart10
import Proofs.PolynomialRings.HeightTransferNcardAbsStruct10

noncomputable section
namespace Arithmetic2.WittSubspaceNs64.WittSubspaceNs38
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Height Module AbcStatement V V.CoreArithmeticNs174 V.EffectiveForm V.EffectiveForm.Field V.EffectiveForm.PolynomialRingsNs52
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)
open Fintype (card)
variable (G : ℕ → ℕ)

def IsMvpolyPolyIdealExistsPred92 (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : CombinatoricsGraphNs30 γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e d g : ℕ) (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n → 𝒜.ArtinGaloisNs90 I →
    IsWittMvpolyPolyExistsPred50 𝒜 I n k e → n + k + e + d + card γ + card σ + card ν + card ζ + card φ ≤ g → PolynomialRingsNs1084 g 𝒜 →
    1 ≤ g * δ → C ≤ g → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ IsMvpolyPolyPropPred164 𝒜 I d e δ C r ρ

def IsWittMvpolyPolyExistsPred26 : Prop := ∀ (γ Φ B ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype B] [Fintype ψ] [Nonempty ψ] [Fintype ζ] (s : ℕ)
  (𝓜 : ArtinGaloisNs80 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)) (β : ψ → Φ) (z : ψ → ζ → Option Φ) (n g : ℕ),
  PolyDerivProdStruct 𝓜 I → IsPolyDerivMvpolyExistsPred 𝓜 I → PolynomialRingsNs1628 g 𝓜 → 0 < n →
  ∃ D' ≤ G (g + n), ∀ k a : ℕ, ∃ e ≤ G (g + n + k + a), ∀ (p : ℕ) [Fact p.Prime], e < p →
    ∀ c : γ → WittVector p (AlgClosureLoc6 p), MatrixLinearNs402 I c → IsWittPrimePropPred4 𝓜 β z p n k c →
      ∃ (m : ℕ) (A : Fin m → CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Fin s => n) (R : Fin m → ψ × Φ → CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : ζ ⊕ Option Φ => n)
        (h : MvPolynomial (Fin s) (AlgClosureLoc6 p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧
        (∀ i, A i ∈ IsSubmoduleAbsLePred p _ _ 1 e ∧ ∀ f, R i f ∈ IsSubmoduleAbsLePred p _ _ 1 e) ∧
        ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (AlgClosureLoc6 p) S] T Θ (v : ArtinGaloisNs1088 p Φ S),
          WittSubspaceNs48.IsWittSubspacePropPred52 𝓜 (fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c g)) T Θ v →
          ∃ q : Fin m → S, (∀ i f, q i = mvpolyPolyDef_66 (v (β f.1) ^ a * v f.2 ^ D') (R i f)
              (Sum.elim (fun j => (z f.1 j).elim 0 v) fun o => o.elim 1 v * v (𝓜.inv f.2))) ∧
            ev (AlgClosureLoc6 p) _ T (IsPolynomialRingsExistsPred102 p (fun _ : Fin s => n) _ h) = ∑ i, ev (AlgClosureLoc6 p) _ T (A i) * q i

def IsWittSubspaceExistsPred148 : Prop := ∀ (g : ℕ) (X : PolynomialRingsNs44) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) (𝒢 : Finset X.K), Sized2 g X y c w → FewOptimal g y 𝒢 → 0 < X.s →
    ∃ (Φ : Type) (_ : Fintype Φ) (𝓜 : ArtinGaloisNs80 γ X.s Φ Unit) (ϑ : X.K) (v : Φ → X.K) (A : Subring X.K) (hc : ∀ j, c j ∈ A)
      (core_arithmetic_eq_lem_15176 : ∀ f, v f ∈ A), PolynomialRingsNs1628 (G g) 𝓜 ∧ AlgOfSize (G g) y ϑ ∧ (∀ f, AlgOfSize (G g) y (v f)) ∧
      PolyDerivProdStruct 𝓜 (ArtinGaloisNs3096.primePrimeDef c) ∧ IsPolyDerivMvpolyExistsPred 𝓜 (ArtinGaloisNs3096.primePrimeDef c) ∧ WittSubspaceNs48.IsWittSubspacePropPred52 𝓜 c X.T ϑ v ∧
      (∀ x ∈ 𝒢, x = 0 ∨ ∃ f, v f = x) ∧
      ∀ (S : Type) [CommRing S] (c' : γ → S) T Θ (v' : Φ → S), MatrixLinearNs402 (ArtinGaloisNs3096.primePrimeDef c) c' →
        WittSubspaceNs48.IsWittSubspacePropPred52 𝓜 c' T Θ v' → ∃ χ : A →+* S, (∀ j, χ ⟨c j, hc j⟩ = c' j) ∧ ∀ f, χ ⟨v f, core_arithmetic_eq_lem_15176 f⟩ = v' f

def IsWittPrimeExistsPred14 (X : PolynomialRingsNs44) (S 𝒢 : Finset X.K) {ψ ζ : Type} (β : ψ → X.K) (z : ψ → ζ → X.K) (n k : ℕ) : Prop :=
  (∀ y ∈ S, y ∈ X.κ) ∧ ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : X.K → WittVector p (AlgClosureLoc6 p),
    ∃ (m : ℕ) (R : Fin m → ψ → CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : ζ => n), (∀ i f, R i f ∈ IsSubmoduleAbsLePred p _ _ 1 k) ∧
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (AlgClosureLoc6 p) Ω] (A : Subring X.K) (χ : A →+* WittVector p Ω)
        (hβ : ∀ f, β f ∈ A) (hz : ∀ f j, z f j ∈ A) (hT : ∀ i, X.T i ∈ A), (∀ y ∈ 𝒢, y ∈ A) →
        (∀ y ∈ S, ∃ hy : y ∈ A, χ ⟨y, hy⟩ = WittVector.map (algebraMap (AlgClosureLoc6 p) Ω) (c y)) →
        ∃ q : Fin m → Ω, (∀ i f, q i = mvpolyPolyDef_66 (χ ⟨β f, hβ f⟩) (R i f) fun j => χ ⟨z f j, hz f j⟩) ∧
          (Function.Injective (ev (AlgClosureLoc6 p) (fun _ : Fin X.s => n) fun i => χ ⟨X.T i, hT i⟩) → q ≠ 0)

def IsWittSubspaceExistsPred20 : Prop := ∀ (g : ℕ) (X : PolynomialRingsNs44) (τ γ ι ψ ζ : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  [Fintype ψ] [Fintype ζ] (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) (β : ψ → X.K) (z : ψ → ζ → X.K) (n k : ℕ)
  (S 𝒢 : Finset X.K), Sized2 g X y c w → n + k + card ψ + card ζ ≤ g → FewOptimal g y S → FewOptimal g y 𝒢 →
    (∀ f, β f ≠ 0 ∧ AlgOfSize g y (β f) ∧ ∀ j, AlgOfSize g y (z f j)) → 0 < n → IsWittPrimeExistsPred14 X S 𝒢 β z n k →
    ∃ 𝒢' : Finset X.K, FewOptimal (G g) y 𝒢' ∧ ∀ (E : Type) [Field E] [NumberField E] (g₁ g₂ : ℕ) (δ C r : ℝ),
      g + finrank ℚ E ≤ g₁ → 1 ≤ g₁ * δ → C ≤ g₁ → g₁ ≤ g₂ → 1 ≤ g₂ * r → ∀ (x : CoreArithmeticNs62 X.K E) (J : ℝ)
        (a : InfinitePlace E → ψ) (b : FinitePlace E → ψ), (∀ f ∈ 𝒢', f ∈ x.A) →
        G g₂ * (1 + Real.log |(discr E : ℝ)|) ≤ J → (∀ j, G g₂ * ht (x.val (c j)) ≤ J) → (∀ l, ht (x.val (w l)) ≤ C * J) →
        (∀ (v : FinitePlace E) j, v (x.val (z (b v) j)) ≤ 1) → (∀ (v : InfinitePlace E) j, v (x.val (z (a v) j)) ≤ 1) →
        δ * J ≤ infPlaceFinPlaceDef_2 (fun f => x.val (β f)) a b → IsMvpolyPolyExistsPred246 (G g₁) (r * J) fun i => x.val (X.T i)

def IsWittPrimeSumExistsPred : Prop := ∀ n d : ℕ, ∃ c ≤ G (n + d), ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type)
  [CommRing S] [Algebra K S] (x : η → WittVector p S) (g a : Fin d → η) (θ : WittVector p S),
    θ ^ d + ∑ j, x (g j) * θ ^ (j : ℕ) = 0 →
    let u := ((d : WittVector p S) * θ ^ (d - 1) + ∑ j, x (g j) * ((j : ℕ) * θ ^ ((j : ℕ) - 1))).coeff 0
    IsUnit u → ∀ j < n, u ^ (n * j * p ^ j) * (∑ i, x (a i) * θ ^ (i : ℕ)).coeff j ∈
      CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p K n (fun o : Option η => o.elim (WittVector.teichmuller p (θ.coeff 0)) x) (c * (p : ℝ) ^ (j + 1) / p ^ n)

def IsWittPrimeExistsPred4 : Prop := ∀ n d k : ℕ, 0 < n → ∃ k' ≤ G (n + d + k), ∀ (p : ℕ) [Fact p.Prime], d < p → ∀ (η : Type) [Fintype η]
  (R : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : η => n), R ∈ IsSubmoduleAbsLePred p _ _ 1 k → ∃ R' : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Fin d ⊕ η × Fin d => n,
    R' ∈ IsSubmoduleAbsLePred p _ _ 1 k' ∧ ∀ (Ω : Type) [Field Ω] [Algebra (AlgClosureLoc6 p) Ω] (θ : Fin d → WittVector p Ω)
      (a : η × Fin d → WittVector p Ω),
      let g := ∏ s, (Polynomial.X - Polynomial.C (θ s))
      ∏ s, mvpolyPolyDef_66 ((Polynomial.derivative g).eval (θ s) ^ (n ^ 2 * k)) R (fun l => ∑ j, a (l, j) * θ s ^ (j : ℕ)) =
        ev (AlgClosureLoc6 p) _ (Sum.elim (fun j : Fin d => g.coeff j) a) R'

def IsFinrankSumLePred6 : Prop := ∀ (g : ℕ) (X : PolynomialRingsNs44) (τ γ ι L : Type) [Fintype τ] [Fintype γ] [Fintype ι] [Field L]
  [Algebra X.K L] [FiniteDimensional X.K L] (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) (θ : L), Sized2 g X y c w →
    finrank X.K L ≤ g → IntermediateField.adjoin X.K {θ} = ⊤ → AlgOfSize g (algebraMap X.K L ∘ y) θ →
    ∀ a : Fin (finrank X.K L) → X.K, AlgOfSize g (algebraMap X.K L ∘ y) (∑ j, a j • θ ^ (j : ℕ)) →
      ∀ j, AlgOfSize (G g) y (a j)

def IsPolyCoeffNatDegExistsPred6 : Prop := ∀ (g : ℕ) (X : PolynomialRingsNs44) (τ γ ι L μ : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  [Field L] [Algebra X.K L] [FiniteDimensional X.K L] [Fintype μ] (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) (x : μ → L),
  Sized2 g X y c w → card μ ≤ g → (∀ i, AlgOfSize g (algebraMap X.K L ∘ y) (x i)) →
    (∃ (h : μ → L) (i₀ : μ), h i₀ = 1 ∧ ∑ i, h i * x i = 0 ∧ ∀ i, AlgOfSize (G g) (algebraMap X.K L ∘ y) (h i) ∧
      ∃ q : Polynomial X.κ, q.Monic ∧ q.natDegree ≤ G g ∧ (∀ j, AlgOfSize (G g) y (q.coeff j : X.K)) ∧
        (q.map X.κ.subtype).aeval (h i) = 0) ∨
    (∀ h : μ → L, (∀ i, ∃ q : Polynomial X.κ, q ≠ 0 ∧ (q.map X.κ.subtype).aeval (h i) = 0) → ∑ i, h i * x i = 0 → h = 0) ∧
    ∃ H : Finset L, FewOptimal (G g) (algebraMap X.K L ∘ y) H ∧ ∀ (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω]
      (z : CoreArithmeticNs62 L Ω), (∀ f ∈ H, f ∈ z.A) → (∀ j, z.val (algebraMap _ L (c j)) ∈ Set.range (algebraMap k Ω)) →
      AlgebraicIndependent k (fun i => z.val (algebraMap _ L (X.T i))) → LinearIndependent k fun i => z.val (x i)

def IsMvpolyPolyIdealLePred24 : Prop := ∀ (γ σ ν ζ φ ψ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
  [Fintype ψ] (𝒜 : CombinatoricsGraphNs30 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e p₀ d g : ℕ) (X : PolynomialRingsNs44) (L : Type)
  [Field L] [Algebra X.K L] (c : γ → X.K) (t : σ ⊕ ν → L) (ϑ : L)
  (τ γ' ι : Type) [Fintype τ] [Fintype γ'] [Fintype ι] (y : τ → X.K) (c₀ : γ' → X.K) (w : ι → X.K), Sized2 g X y c₀ w →
    n + k + e + p₀ + d + card γ + card σ + card ν + card ζ + card φ + card ψ ≤ g → PolynomialRingsNs1084 g 𝒜 →
    (∀ j, AlgOfSize g y (c j)) → (∀ l, AlgOfSize g (algebraMap X.K L ∘ y) (t l)) → AlgOfSize g (algebraMap X.K L ∘ y) ϑ →
    0 < n → 0 < d → 𝒜.ArtinGaloisNs90 I → IsWittMvpolyPolyExistsPred6 𝒜 I n k e p₀ →
    finrank X.K L = d → (∀ g, c g ∈ X.κ) → MatrixLinearNs402 I c →
    let c' := fun g => algebraMap X.K L (c g)
    let β := fun f => mvpolyPolyDef_1352 c' t ϑ (𝒜.β f) / abelianHeightsDef_36 c' t 𝒜.D
    mvpolyPolyDef_1352 c' t ϑ 𝒜.W = 0 → abelianHeightsDef_36 c' t 𝒜.D ≠ 0 → (∀ f, β f ≠ 0) →
    (∀ H : MvPolynomial σ L, H.totalDegree ≤ e →
      (∀ α, ∃ q : Polynomial X.κ, q ≠ 0 ∧ (q.map X.κ.subtype).aeval (H.coeff α) = 0) →
      eval (fun l => t (.inl l)) H = 0 → H = 0) →
    ∀ κ : ψ → ComplexAnalyticNs64 X.K L d fun f i => mvpolyPolyDef_1352 c' t ϑ (𝒜.z f i) / abelianHeightsDef_36 c' t 𝒜.D, (∀ j, (κ j).mvpolyPolyIdealDef β (n * k) ≠ 0) →
      (∀ j i, AlgOfSize g y ((κ j).tower i)) → ∃ k' ≤ G g, ∃ S 𝒢, FewOptimal (G g) y S ∧ FewOptimal (G g) y 𝒢 ∧
        IsWittPrimeExistsPred14 X S 𝒢 (fun j => (κ j).wittSubspaceDef_534 β (n * k) (n ^ 3 * k)) (fun j => (κ j).tower) n k'

def IsDiscrFinrankLogExistsPred20 : Prop := ∀ d : ℕ, ∃ C ≤ (G d : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  (∀ (x : 𝓞 F) (m : ℕ), m ≠ 0 → ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
    ht (y : F) ≤ Real.log m + C * (1 + Real.log |(discr F : ℝ)|)) ∧
  ∀ (x : (F →+* ℂ) → ℂ) (L : ℝ), 0 ≤ L → (∀ τ, x (ComplexEmbedding.conjugate τ) = star (x τ) ∧ ‖x τ‖ ≤ 1) →
    ∃ y : F, (∀ τ : F →+* ℂ, ‖τ y - x τ‖ ≤ Real.exp (-L)) ∧ ht y ≤ L + C * (1 + Real.log |(discr F : ℝ)|)

def InfPlaceFinPlaceIdealNormStruct : Prop := ∀ (φ ζ : Type) [Fintype φ] [Fintype ζ] (d₀ N M g : ℕ) (C : ℝ), 0 < N →
  card φ + card ζ + d₀ + N + M ≤ g → C ≤ g → ∃ C' ≤ (G g : ℝ),
  ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), finrank ℚ F = d₀ →
    (∀ 𝔭 : Ideal (𝓞 E), 𝔭.IsMaximal → finrank E F ^ 2 < Ideal.absNorm 𝔭) → 1 ≤ J → Real.log |(discr F : ℝ)| ≤ C * J →
    (∀ f i, ht (z f i) ≤ C * J) → (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (w : InfinitePlace F) i, w (z (a w) i) ≤ 1) →
    ∃ (κ : Fin 3 → ComplexAnalyticNs64 E F (finrank E F) z) (b' : FinitePlace E → Fin 3),
      (∀ j, (κ j).mvpolyPolyIdealDef β N ≠ 0 ∧ ht (κ j).θ ≤ C' * J ∧ ∀ f, ht ((κ j).ε f) ≤ C' * J) ∧
      (∀ (v : FinitePlace E) i, v ((κ (b' v)).tower i) ≤ 1) ∧ (∀ (v : InfinitePlace E) i, v ((κ 0).tower i) ≤ 1) ∧
      infPlaceFinPlaceDef_2 β a b - M * Real.log |(discr F : ℝ)| - C' ≤ infPlaceFinPlaceDef_2 (fun j => (κ j).wittSubspaceDef_534 β N M) (fun _ => 0) b'

def IsDiscrFinrankLogExistsPred26 : Prop := ∀ d₀ : ℕ, ∃ C ≤ (G d₀ : ℝ), ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra E F], finrank ℚ F = d₀ →
    (∀ (θ : F) (a : Fin (finrank E F) → E), IntermediateField.adjoin E {θ} = ⊤ →
      ∀ j, ht (a j) ≤ C * (1 + ht θ + ht (∑ i, a i • θ ^ (i : ℕ)))) ∧
    ∀ (s : Set E) (L : ℝ), 0 ≤ L → IntermediateField.adjoin ℚ s = ⊤ → (∀ y ∈ s, ht y ≤ L) →
      Real.log |(discr E : ℝ)| ≤ C * (1 + L)

def IsCardExistsPred44 : Prop := ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : MatrixLinearStateNs σ)
  (c : S.γ → F) (t : σ → F), card σ ≤ g → S.PolynomialRingsNs10 g → S.ArtinGaloisNs1958 c t →
  (Exceptional g (S.ncard_supp_eq_zero_of_lin_indep_lem c t) → ∃ (S' : MatrixLinearStateNs σ) (c' : S'.γ → F), S'.PolynomialRingsNs10 (G g) ∧ S'.ArtinGaloisNs1958 c' t ∧
    Set.range c' = Set.range c ∧ (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card)) ∧
  ∀ r : ℝ, (IsMvpolyPolyExistsPred246 g r fun i : S.T => t i) → ∃ (S' : MatrixLinearStateNs σ) (c' : S'.γ → F), S'.PolynomialRingsNs10 (G g) ∧ S'.ArtinGaloisNs1958 c' t ∧
    (∀ j, ∃ j', c' j' = c j) ∧ (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧ S'.T.card < S.T.card

def ArtinGaloisConstantsNs2 : Prop := ∀ G G', CoreArithmeticNs78 2 G G' → IsCardExistsPred44 G → ∀ (g₀ : ℕ) (γ τ E : Type) [Fintype γ] [Fintype τ]
  [Field E] [NumberField E] (J : ℝ) (c : γ → E) (y : τ → E), card γ + card τ ≤ g₀ → (∀ j, G' g₀ * ht (c j) ≤ J) → 0 ≤ J →
    ¬ ∀ (g g' : ℕ) (r : ℝ) (S : MatrixLinearStateNs τ) (c' : S.γ → E), g₀ ≤ g → g ≤ g' → G g' ≤ G' g₀ → 1 ≤ g' * r → S.PolynomialRingsNs10 g →
      S.ArtinGaloisNs1958 c' y → (∀ j, ∃ j', c' j' = c j) → (∀ j', G g' * ht (c' j') ≤ J) →
      Exceptional (G g) (S.ncard_supp_eq_zero_of_lin_indep_lem c' y) ∨ IsMvpolyPolyExistsPred246 (G g) (r * J) fun i : S.T => y i

def IsMvpolyPolyPropPred32 {γ σ ν ζ φ : Type} (𝒜 : CombinatoricsGraphNs30 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (d e B : ℕ) (δ C r ρ : ℝ)
    (good : ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → good F →
    ∀ (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
      1 ≤ ρ * J → Real.log |(discr F : ℝ)| ≤ C * J → MatrixLinearNs402 I c → (∀ g, ht (c g) ≤ ρ * J) → (∀ l, ht (t l) ≤ C * J) →
      ht ϑ ≤ C * J → abelianHeightsDef_36 c t 𝒜.D ≠ 0 → mvpolyPolyDef_1352 c t ϑ 𝒜.W = 0 → (∀ f, mvpolyPolyDef_1352 c t ϑ (𝒜.β f) ≠ 0) →
      (∀ (w : FinitePlace F) i, w (mvpolyPolyDef_1352 c t ϑ (𝒜.z (b w) i) / abelianHeightsDef_36 c t 𝒜.D) ≤ 1) →
      (∀ (v : InfinitePlace F) i, v (mvpolyPolyDef_1352 c t ϑ (𝒜.z (a v) i) / abelianHeightsDef_36 c t 𝒜.D) ≤ 1) →
      δ * J + B * Real.log |(discr F : ℝ)| ≤ infPlaceFinPlaceDef_2 (fun f => mvpolyPolyDef_1352 c t ϑ (𝒜.β f) / abelianHeightsDef_36 c t 𝒜.D) a b →
      IsMvpolyPolyExistsPred246 e (r * J) fun l => t (.inl l)

def IsMvpolyPolyIdealExistsPred188 (g : ℕ) {γ : Type} (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∃ s : Set (MvPolynomial γ ℤ), (∀ f ∈ s, Bounded2 g f) ∧ I = Ideal.span s

def IsMvpolyPolyIdealExistsPred76 (good : ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : CombinatoricsGraphNs30 γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e p₀ d g : ℕ) (δ C r : ℝ), 0 < n → 0 < k → 𝒜.ArtinGaloisNs90 I →
    IsWittMvpolyPolyExistsPred6 𝒜 I n k e p₀ → n + k + e + p₀ + d + card γ + card σ + card ν + card ζ + card φ ≤ g → PolynomialRingsNs1084 g 𝒜 → IsMvpolyPolyIdealExistsPred188 g I →
    1 ≤ g * δ → C ≤ g → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ IsMvpolyPolyPropPred32 𝒜 I d e (n ^ 3 * k) δ C r ρ good

def IsWittSubspaceEqPred1134 : Prop := ∀ G G', Lift G G' → IsMvpolyPolyFinrankExistsPred20 G → InfPlaceFinPlaceStruct8 G → IsNatDegExistsPred10 G →
  MvpolyPolyCoeffStruct52 G → IsSumLePred28 G → IsMvpolyPolyIdealExistsPred92 G' (· = 1)
def IsWittSubspaceEqPred58 : Prop := ∀ G G', Lift G G' → IsWittTeichmullerDerivExistsPred G → IsMvpolyPolyExistsPred22 G → IsMvpolyPolyNatDegExistsPred16 G →
  IsMvpolyPolyIdealExistsPred92 G (· = 1) → IsMvpolyPolyIdealExistsPred92 G' fun _ => True
def IsWittSubspaceEqPred354 : Prop := ∀ G G', Lift G G' → IsWittTeichmullerDerivExistsPred G → WittMvpolyPolyStruct8 G → IsMvpolyPolyPrimeExistsPred48 G →
  IsWittMvpolyPolyExistsPred26 G'
def IsWittSubspaceEqPred238 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsMvpolyPolyDerivExistsPred16 G → IsWittSubspaceExistsPred148 G'
def IsWittSubspaceEqPred992 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsSumExistsPred92 G → IsWittSubspaceExistsPred148 G →
  IsWittMvpolyPolyExistsPred26 G → (IsMvpolyPolyIdealExistsPred92 G fun _ => True) → IsWittSubspaceExistsPred20 G'
def IsWittSubspaceEqPred1434 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → FinrankStruct148 G → PolynomialRingsNs10.CoreArithmeticNs134 G → IsPolynomialRingsEqPred1040 G →
  IsWittPrimeSumExistsPred G' ∧ IsWittPrimeExistsPred4 G' ∧ IsFinrankSumLePred6 G' ∧ IsPolyCoeffNatDegExistsPred6 G' ∧ IsDiscrFinrankLogExistsPred20 G' ∧ InfPlaceFinPlaceIdealNormStruct G' ∧
    IsDiscrFinrankLogExistsPred26 G' ∧ IsCardExistsPred44 G'
def IsWittSubspaceEqPred1592 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsWittPrimeExistsPred4 G → IsFinrankSumLePred6 G →
  IsPolyCoeffNatDegExistsPred6 G → IsMvpolyPolyIdealLePred24 G'
def IsWittSubspaceEqPred1112 : Prop := ArtinGaloisConstantsNs2 → ∀ G G', CoreArithmeticNs78 3 G G' → PolynomialRingsNs10.CoreArithmeticNs134 G →
  V.MatrixLinearNs768.HeightTransfer.IsPolyCoeffNatDegNeZeroPred4 G → IsMvpolyPolyExistsPred48 G → IsMvpolyPolyExistsPred206 G →
  IsSumExistsPred92 G → IsSumLePred28 G → IsWittSubspaceExistsPred20 G → IsMvpolyPolyIdealLePred24 G → IsFinrankSumLePred6 G →
  IsPolyCoeffNatDegExistsPred6 G → InfPlaceFinPlaceIdealNormStruct G → IsDiscrFinrankLogExistsPred26 G → CoreArithmeticNs3494 G IsCardExistsPred44 → IsMvpolyPolyIdealExistsPred76 G' CombinatoricsGraphNs340
def IsWittSubspaceEqPred1114 : Prop := ∀ G G', Lift G G' → IsMvpolyPolyIdealExistsPred76 G CombinatoricsGraphNs340 → IsMvpolyPolyIdealExistsPred76 G' fun _ _ _ => True

end Arithmetic2.WittSubspaceNs64.WittSubspaceNs38
