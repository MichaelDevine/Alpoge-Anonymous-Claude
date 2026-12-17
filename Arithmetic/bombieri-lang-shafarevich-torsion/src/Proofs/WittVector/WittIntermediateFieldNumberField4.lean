import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace5
import Proofs.General.AuxModule14
import Proofs.NumberField.NumberFieldDerivationMvpoly14

noncomputable section
namespace aux_sym_5167.aux_sym_311.AuxNs239
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Height Module aux_sym_4157 V V.aux_sym_286 V.aux_sym_7037 V.aux_sym_7037.Field V.aux_sym_7037.AuxNs207
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)
open Fintype (card)
variable (G : ℕ → ℕ)

def mvpolyPolyIdealDef_11 (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : aux_sym_280 γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e d g : ℕ) (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n → 𝒜.AuxNs454 I →
    wittMvpolyIdealDef_9 𝒜 I n k e → n + k + e + d + card γ + card σ + card ν + card ζ + card φ ≤ g → AuxNs3237 g 𝒜 →
    1 ≤ g * δ → C ≤ g → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ numberFieldPlaceMvpolyDef_31 𝒜 I d e δ C r ρ

def wittMvpolyIdealDef_4 : Prop := ∀ (γ Φ B ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype B] [Fintype ψ] [Nonempty ψ] [Fintype ζ] (s : ℕ)
  (𝓜 : AuxNs400 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)) (β : ψ → Φ) (z : ψ → ζ → Option Φ) (n g : ℕ),
  mvpolyPolyIdealDef_4 𝓜 I → mvpolyPolyIdealDef_6 𝓜 I → AuxNs4843 g 𝓜 → 0 < n →
  ∃ D' ≤ G (g + n), ∀ k a : ℕ, ∃ e ≤ G (g + n + k + a), ∀ (p : ℕ) [Fact p.Prime], e < p →
    ∀ c : γ → WittVector p (aux_sym_7932 p), AuxNs1139 I c → wittAlgHomPrimeDef_4 𝓜 β z p n k c →
      ∃ (m : ℕ) (A : Fin m → AuxStruct4 (aux_sym_7932 p) fun _ : Fin s => n) (R : Fin m → ψ × Φ → AuxStruct4 (aux_sym_7932 p) fun _ : ζ ⊕ Option Φ => n)
        (h : MvPolynomial (Fin s) (aux_sym_7932 p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧
        (∀ i, A i ∈ submoduleDef_45 p _ _ 1 e ∧ ∀ f, R i f ∈ submoduleDef_45 p _ _ 1 e) ∧
        ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (aux_sym_7932 p) S] T Θ (v : aux_sym_3628 p Φ S),
          AuxNs272.aux_decl_954 𝓜 (fun g => WittVector.map (algebraMap (aux_sym_7932 p) S) (c g)) T Θ v →
          ∃ q : Fin m → S, (∀ i f, q i = aux_sym_530 (v (β f.1) ^ a * v f.2 ^ D') (R i f)
              (Sum.elim (fun j => (z f.1 j).elim 0 v) fun o => o.elim 1 v * v (𝓜.inv f.2))) ∧
            ev (aux_sym_7932 p) _ T (aux_sym_2528 p (fun _ : Fin s => n) _ h) = ∑ i, ev (aux_sym_7932 p) _ T (A i) * q i

def ringHomSubringFinsetDef : Prop := ∀ (g : ℕ) (X : AuxStruct16) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) (𝒢 : Finset X.K), AuxNs302 g X y c w → AuxNs1384 g y 𝒢 → 0 < X.s →
    ∃ (Φ : Type) (_ : Fintype Φ) (𝓜 : AuxNs400 γ X.s Φ Unit) (ϑ : X.K) (v : Φ → X.K) (A : Subring X.K) (hc : ∀ j, c j ∈ A)
      (aux_sym_6589 : ∀ f, v f ∈ A), AuxNs4843 (G g) 𝓜 ∧ aux_sym_9536 (G g) y ϑ ∧ (∀ f, aux_sym_9536 (G g) y (v f)) ∧
      mvpolyPolyIdealDef_4 𝓜 (AuxNs6735.aux_decl_31 c) ∧ mvpolyPolyIdealDef_6 𝓜 (AuxNs6735.aux_decl_31 c) ∧ AuxNs272.aux_decl_954 𝓜 c X.T ϑ v ∧
      (∀ x ∈ 𝒢, x = 0 ∨ ∃ f, v f = x) ∧
      ∀ (S : Type) [CommRing S] (c' : γ → S) T Θ (v' : Φ → S), AuxNs1139 (AuxNs6735.aux_decl_31 c) c' →
        AuxNs272.aux_decl_954 𝓜 c' T Θ v' → ∃ χ : A →+* S, (∀ j, χ ⟨c j, hc j⟩ = c' j) ∧ ∀ f, χ ⟨v f, aux_sym_6589 f⟩ = v' f

def wittRingHomAlgHomDef (X : AuxStruct16) (S 𝒢 : Finset X.K) {ψ ζ : Type} (β : ψ → X.K) (z : ψ → ζ → X.K) (n k : ℕ) : Prop :=
  (∀ y ∈ S, y ∈ X.κ) ∧ ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : X.K → WittVector p (aux_sym_7932 p),
    ∃ (m : ℕ) (R : Fin m → ψ → AuxStruct4 (aux_sym_7932 p) fun _ : ζ => n), (∀ i f, R i f ∈ submoduleDef_45 p _ _ 1 k) ∧
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (aux_sym_7932 p) Ω] (A : Subring X.K) (χ : A →+* WittVector p Ω)
        (hβ : ∀ f, β f ∈ A) (hz : ∀ f j, z f j ∈ A) (hT : ∀ i, X.T i ∈ A), (∀ y ∈ 𝒢, y ∈ A) →
        (∀ y ∈ S, ∃ hy : y ∈ A, χ ⟨y, hy⟩ = WittVector.map (algebraMap (aux_sym_7932 p) Ω) (c y)) →
        ∃ q : Fin m → Ω, (∀ i f, q i = aux_sym_530 (χ ⟨β f, hβ f⟩) (R i f) fun j => χ ⟨z f j, hz f j⟩) ∧
          (Function.Injective (ev (aux_sym_7932 p) (fun _ : Fin X.s => n) fun i => χ ⟨X.T i, hT i⟩) → q ≠ 0)

def numberFieldPlaceFinrankDef : Prop := ∀ (g : ℕ) (X : AuxStruct16) (τ γ ι ψ ζ : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  [Fintype ψ] [Fintype ζ] (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) (β : ψ → X.K) (z : ψ → ζ → X.K) (n k : ℕ)
  (S 𝒢 : Finset X.K), AuxNs302 g X y c w → n + k + card ψ + card ζ ≤ g → AuxNs1384 g y S → AuxNs1384 g y 𝒢 →
    (∀ f, β f ≠ 0 ∧ aux_sym_9536 g y (β f) ∧ ∀ j, aux_sym_9536 g y (z f j)) → 0 < n → wittRingHomAlgHomDef X S 𝒢 β z n k →
    ∃ 𝒢' : Finset X.K, AuxNs1384 (G g) y 𝒢' ∧ ∀ (E : Type) [Field E] [NumberField E] (g₁ g₂ : ℕ) (δ C r : ℝ),
      g + finrank ℚ E ≤ g₁ → 1 ≤ g₁ * δ → C ≤ g₁ → g₁ ≤ g₂ → 1 ≤ g₂ * r → ∀ (x : AuxStruct13 X.K E) (J : ℝ)
        (a : InfinitePlace E → ψ) (b : FinitePlace E → ψ), (∀ f ∈ 𝒢', f ∈ x.A) →
        G g₂ * (1 + Real.log |(discr E : ℝ)|) ≤ J → (∀ j, G g₂ * ht (x.val (c j)) ≤ J) → (∀ l, ht (x.val (w l)) ≤ C * J) →
        (∀ (v : FinitePlace E) j, v (x.val (z (b v) j)) ≤ 1) → (∀ (v : InfinitePlace E) j, v (x.val (z (a v) j)) ≤ 1) →
        δ * J ≤ numberFieldPlaceLogDef_2 (fun f => x.val (β f)) a b → mvpolyDef_257 (G g₁) (r * J) fun i => x.val (X.T i)

def wittPrimeCoeffDef_13 : Prop := ∀ n d : ℕ, ∃ c ≤ G (n + d), ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type)
  [CommRing S] [Algebra K S] (x : η → WittVector p S) (g a : Fin d → η) (θ : WittVector p S),
    θ ^ d + ∑ j, x (g j) * θ ^ (j : ℕ) = 0 →
    let u := ((d : WittVector p S) * θ ^ (d - 1) + ∑ j, x (g j) * ((j : ℕ) * θ ^ ((j : ℕ) - 1))).coeff 0
    IsUnit u → ∀ j < n, u ^ (n * j * p ^ j) * (∑ i, x (a i) * θ ^ (i : ℕ)).coeff j ∈
      aux_sym_280.submoduleDef_114 p K n (fun o : Option η => o.elim (WittVector.teichmuller p (θ.coeff 0)) x) (c * (p : ℝ) ^ (j + 1) / p ^ n)

def wittPolyPrimeDef_4 : Prop := ∀ n d k : ℕ, 0 < n → ∃ k' ≤ G (n + d + k), ∀ (p : ℕ) [Fact p.Prime], d < p → ∀ (η : Type) [Fintype η]
  (R : AuxStruct4 (aux_sym_7932 p) fun _ : η => n), R ∈ submoduleDef_45 p _ _ 1 k → ∃ R' : AuxStruct4 (aux_sym_7932 p) fun _ : Fin d ⊕ η × Fin d => n,
    R' ∈ submoduleDef_45 p _ _ 1 k' ∧ ∀ (Ω : Type) [Field Ω] [Algebra (aux_sym_7932 p) Ω] (θ : Fin d → WittVector p Ω)
      (a : η × Fin d → WittVector p Ω),
      let g := ∏ s, (Polynomial.X - Polynomial.C (θ s))
      ∏ s, aux_sym_530 ((Polynomial.derivative g).eval (θ s) ^ (n ^ 2 * k)) R (fun l => ∑ j, a (l, j) * θ s ^ (j : ℕ)) =
        ev (aux_sym_7932 p) _ (Sum.elim (fun j : Fin d => g.coeff j) a) R'

def intermediateFieldFinrankAlgHomDef_2 : Prop := ∀ (g : ℕ) (X : AuxStruct16) (τ γ ι L : Type) [Fintype τ] [Fintype γ] [Fintype ι] [Field L]
  [Algebra X.K L] [FiniteDimensional X.K L] (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) (θ : L), AuxNs302 g X y c w →
    finrank X.K L ≤ g → IntermediateField.adjoin X.K {θ} = ⊤ → aux_sym_9536 g (algebraMap X.K L ∘ y) θ →
    ∀ a : Fin (finrank X.K L) → X.K, aux_sym_9536 g (algebraMap X.K L ∘ y) (∑ j, a j • θ ^ (j : ℕ)) →
      ∀ j, aux_sym_9536 (G g) y (a j)

def polyLinIndepAlgHomDef_2 : Prop := ∀ (g : ℕ) (X : AuxStruct16) (τ γ ι L μ : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  [Field L] [Algebra X.K L] [FiniteDimensional X.K L] [Fintype μ] (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) (x : μ → L),
  AuxNs302 g X y c w → card μ ≤ g → (∀ i, aux_sym_9536 g (algebraMap X.K L ∘ y) (x i)) →
    (∃ (h : μ → L) (i₀ : μ), h i₀ = 1 ∧ ∑ i, h i * x i = 0 ∧ ∀ i, aux_sym_9536 (G g) (algebraMap X.K L ∘ y) (h i) ∧
      ∃ q : Polynomial X.κ, q.Monic ∧ q.natDegree ≤ G g ∧ (∀ j, aux_sym_9536 (G g) y (q.coeff j : X.K)) ∧
        (q.map X.κ.subtype).aeval (h i) = 0) ∨
    (∀ h : μ → L, (∀ i, ∃ q : Polynomial X.κ, q ≠ 0 ∧ (q.map X.κ.subtype).aeval (h i) = 0) → ∑ i, h i * x i = 0 → h = 0) ∧
    ∃ H : Finset L, AuxNs1384 (G g) (algebraMap X.K L ∘ y) H ∧ ∀ (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω]
      (z : AuxStruct13 L Ω), (∀ f ∈ H, f ∈ z.A) → (∀ j, z.val (algebraMap _ L (c j)) ∈ Set.range (algebraMap k Ω)) →
      AlgebraicIndependent k (fun i => z.val (algebraMap _ L (X.T i))) → LinearIndependent k fun i => z.val (x i)

def mvpolyPolyFinrankDef : Prop := ∀ (γ σ ν ζ φ ψ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
  [Fintype ψ] (𝒜 : aux_sym_280 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e p₀ d g : ℕ) (X : AuxStruct16) (L : Type)
  [Field L] [Algebra X.K L] (c : γ → X.K) (t : σ ⊕ ν → L) (ϑ : L)
  (τ γ' ι : Type) [Fintype τ] [Fintype γ'] [Fintype ι] (y : τ → X.K) (c₀ : γ' → X.K) (w : ι → X.K), AuxNs302 g X y c₀ w →
    n + k + e + p₀ + d + card γ + card σ + card ν + card ζ + card φ + card ψ ≤ g → AuxNs3237 g 𝒜 →
    (∀ j, aux_sym_9536 g y (c j)) → (∀ l, aux_sym_9536 g (algebraMap X.K L ∘ y) (t l)) → aux_sym_9536 g (algebraMap X.K L ∘ y) ϑ →
    0 < n → 0 < d → 𝒜.AuxNs454 I → wittMvpolyIdealDef 𝒜 I n k e p₀ →
    finrank X.K L = d → (∀ g, c g ∈ X.κ) → AuxNs1139 I c →
    let c' := fun g => algebraMap X.K L (c g)
    let β := fun f => mvpolyPolyEvalDef_14 c' t ϑ (𝒜.β f) / aux_sym_636 c' t 𝒜.D
    mvpolyPolyEvalDef_14 c' t ϑ 𝒜.W = 0 → aux_sym_636 c' t 𝒜.D ≠ 0 → (∀ f, β f ≠ 0) →
    (∀ H : MvPolynomial σ L, H.totalDegree ≤ e →
      (∀ α, ∃ q : Polynomial X.κ, q ≠ 0 ∧ (q.map X.κ.subtype).aeval (H.coeff α) = 0) →
      eval (fun l => t (.inl l)) H = 0 → H = 0) →
    ∀ κ : ψ → AuxStruct121 X.K L d fun f i => mvpolyPolyEvalDef_14 c' t ϑ (𝒜.z f i) / aux_sym_636 c' t 𝒜.D, (∀ j, (κ j).aux_sym_257 β (n * k) ≠ 0) →
      (∀ j i, aux_sym_9536 g y ((κ j).aux_sym_8097 i)) → ∃ k' ≤ G g, ∃ S 𝒢, AuxNs1384 (G g) y S ∧ AuxNs1384 (G g) y 𝒢 ∧
        wittRingHomAlgHomDef X S 𝒢 (fun j => (κ j).aux_sym_5421 β (n * k) (n ^ 3 * k)) (fun j => (κ j).aux_sym_8097) n k'

def numberFieldFinrankLogDef_83 : Prop := ∀ d : ℕ, ∃ C ≤ (G d : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  (∀ (x : 𝓞 F) (m : ℕ), m ≠ 0 → ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
    ht (y : F) ≤ Real.log m + C * (1 + Real.log |(discr F : ℝ)|)) ∧
  ∀ (x : (F →+* ℂ) → ℂ) (L : ℝ), 0 ≤ L → (∀ τ, x (ComplexEmbedding.conjugate τ) = star (x τ) ∧ ‖x τ‖ ≤ 1) →
    ∃ y : F, (∀ τ : F →+* ℂ, ‖τ y - x τ‖ ≤ Real.exp (-L)) ∧ ht y ≤ L + C * (1 + Real.log |(discr F : ℝ)|)

def numberFieldPlaceFinrankDef_19 : Prop := ∀ (φ ζ : Type) [Fintype φ] [Fintype ζ] (d₀ N M g : ℕ) (C : ℝ), 0 < N →
  card φ + card ζ + d₀ + N + M ≤ g → C ≤ g → ∃ C' ≤ (G g : ℝ),
  ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), finrank ℚ F = d₀ →
    (∀ 𝔭 : Ideal (𝓞 E), 𝔭.IsMaximal → finrank E F ^ 2 < Ideal.absNorm 𝔭) → 1 ≤ J → Real.log |(discr F : ℝ)| ≤ C * J →
    (∀ f i, ht (z f i) ≤ C * J) → (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (w : InfinitePlace F) i, w (z (a w) i) ≤ 1) →
    ∃ (κ : Fin 3 → AuxStruct121 E F (finrank E F) z) (b' : FinitePlace E → Fin 3),
      (∀ j, (κ j).aux_sym_257 β N ≠ 0 ∧ ht (κ j).θ ≤ C' * J ∧ ∀ f, ht ((κ j).ε f) ≤ C' * J) ∧
      (∀ (v : FinitePlace E) i, v ((κ (b' v)).aux_sym_8097 i) ≤ 1) ∧ (∀ (v : InfinitePlace E) i, v ((κ 0).aux_sym_8097 i) ≤ 1) ∧
      numberFieldPlaceLogDef_2 β a b - M * Real.log |(discr F : ℝ)| - C' ≤ numberFieldPlaceLogDef_2 (fun j => (κ j).aux_sym_5421 β N M) (fun _ => 0) b'

def intermediateFieldNumberFieldFinrankDef_48 : Prop := ∀ d₀ : ℕ, ∃ C ≤ (G d₀ : ℝ), ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra E F], finrank ℚ F = d₀ →
    (∀ (θ : F) (a : Fin (finrank E F) → E), IntermediateField.adjoin E {θ} = ⊤ →
      ∀ j, ht (a j) ≤ C * (1 + ht θ + ht (∑ i, a i • θ ^ (i : ℕ)))) ∧
    ∀ (s : Set E) (L : ℝ), 0 ≤ L → IntermediateField.adjoin ℚ s = ⊤ → (∀ y ∈ s, ht y ≤ L) →
      Real.log |(discr E : ℝ)| ≤ C * (1 + L)

def numberFieldCardDef_4 : Prop := ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : AuxNs343 σ)
  (c : S.γ → F) (t : σ → F), card σ ≤ g → S.AuxNs32 g → S.aux_sym_6738 c t →
  (aux_sym_6190 g (S.aux_decl_202 c t) → ∃ (S' : AuxNs343 σ) (c' : S'.γ → F), S'.AuxNs32 (G g) ∧ S'.aux_sym_6738 c' t ∧
    Set.range c' = Set.range c ∧ (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card)) ∧
  ∀ r : ℝ, (mvpolyDef_257 g r fun i : S.T => t i) → ∃ (S' : AuxNs343 σ) (c' : S'.γ → F), S'.AuxNs32 (G g) ∧ S'.aux_sym_6738 c' t ∧
    (∀ j, ∃ j', c' j' = c j) ∧ (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧ S'.T.card < S.T.card

def AuxNs3049 : Prop := ∀ G G', AuxNs156 2 G G' → numberFieldCardDef_4 G → ∀ (g₀ : ℕ) (γ τ E : Type) [Fintype γ] [Fintype τ]
  [Field E] [NumberField E] (J : ℝ) (c : γ → E) (y : τ → E), card γ + card τ ≤ g₀ → (∀ j, G' g₀ * ht (c j) ≤ J) → 0 ≤ J →
    ¬ ∀ (g g' : ℕ) (r : ℝ) (S : AuxNs343 τ) (c' : S.γ → E), g₀ ≤ g → g ≤ g' → G g' ≤ G' g₀ → 1 ≤ g' * r → S.AuxNs32 g →
      S.aux_sym_6738 c' y → (∀ j, ∃ j', c' j' = c j) → (∀ j', G g' * ht (c' j') ≤ J) →
      aux_sym_6190 (G g) (S.aux_decl_202 c' y) ∨ mvpolyDef_257 (G g) (r * J) fun i : S.T => y i

def numberFieldPlaceMvpolyDef_6 {γ σ ν ζ φ : Type} (𝒜 : aux_sym_280 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (d e B : ℕ) (δ C r ρ : ℝ)
    (good : ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → good F →
    ∀ (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
      1 ≤ ρ * J → Real.log |(discr F : ℝ)| ≤ C * J → AuxNs1139 I c → (∀ g, ht (c g) ≤ ρ * J) → (∀ l, ht (t l) ≤ C * J) →
      ht ϑ ≤ C * J → aux_sym_636 c t 𝒜.D ≠ 0 → mvpolyPolyEvalDef_14 c t ϑ 𝒜.W = 0 → (∀ f, mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f) ≠ 0) →
      (∀ (w : FinitePlace F) i, w (mvpolyPolyEvalDef_14 c t ϑ (𝒜.z (b w) i) / aux_sym_636 c t 𝒜.D) ≤ 1) →
      (∀ (v : InfinitePlace F) i, v (mvpolyPolyEvalDef_14 c t ϑ (𝒜.z (a v) i) / aux_sym_636 c t 𝒜.D) ≤ 1) →
      δ * J + B * Real.log |(discr F : ℝ)| ≤ numberFieldPlaceLogDef_2 (fun f => mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f) / aux_sym_636 c t 𝒜.D) a b →
      mvpolyDef_257 e (r * J) fun l => t (.inl l)

def mvpolyIdealDef_44 (g : ℕ) {γ : Type} (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∃ s : Set (MvPolynomial γ ℤ), (∀ f ∈ s, aux_sym_388 g f) ∧ I = Ideal.span s

def numberFieldMvpolyIdealDef_5 (good : ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : aux_sym_280 γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e p₀ d g : ℕ) (δ C r : ℝ), 0 < n → 0 < k → 𝒜.AuxNs454 I →
    wittMvpolyIdealDef 𝒜 I n k e p₀ → n + k + e + p₀ + d + card γ + card σ + card ν + card ζ + card φ ≤ g → AuxNs3237 g 𝒜 → mvpolyIdealDef_44 g I →
    1 ≤ g * δ → C ≤ g → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ numberFieldPlaceMvpolyDef_6 𝒜 I d e (n ^ 3 * k) δ C r ρ good

def auxDef_9998 : Prop := ∀ G G', Lift G G' → wittNumberFieldMvpolyDef_7 G → numberFieldPlaceFinrankDef_58 G → polyCardDef_2 G →
  numberFieldMvpolyCoeffDef_5 G → numberFieldSumDef_3 G → mvpolyPolyIdealDef_11 G' (· = 1)
def auxDef_762 : Prop := ∀ G G', Lift G G' → wittPolyPrimeDef_8 G → mvpolyDef_20 G → mvpolyPolyCardDef_8 G →
  mvpolyPolyIdealDef_11 G (· = 1) → mvpolyPolyIdealDef_11 G' fun _ => True
def auxDef_2987 : Prop := ∀ G G', Lift G G' → wittPolyPrimeDef_8 G → wittMvpolyIdealDef_2 G → mvpolyPrimeSumDef_2 G →
  wittMvpolyIdealDef_4 G'
def auxDef_2163 : Prop := ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → mvpolyPolyDef_12 G → ringHomSubringFinsetDef G'
def auxDef_8796 : Prop := ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → numberFieldFinsetSumDef_3 G → ringHomSubringFinsetDef G →
  wittMvpolyIdealDef_4 G → (mvpolyPolyIdealDef_11 G fun _ => True) → numberFieldPlaceFinrankDef G'
def auxDef_12849 : Prop := ∀ G G', AuxNs156 1 G G' → numberFieldFinrankDef_111 G → AuxNs32.AuxNs263 G → derivationDef_91 G →
  wittPrimeCoeffDef_13 G' ∧ wittPolyPrimeDef_4 G' ∧ intermediateFieldFinrankAlgHomDef_2 G' ∧ polyLinIndepAlgHomDef_2 G' ∧ numberFieldFinrankLogDef_83 G' ∧ numberFieldPlaceFinrankDef_19 G' ∧
    intermediateFieldNumberFieldFinrankDef_48 G' ∧ numberFieldCardDef_4 G'
def auxDef_14232 : Prop := ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → wittPolyPrimeDef_4 G → intermediateFieldFinrankAlgHomDef_2 G →
  polyLinIndepAlgHomDef_2 G → mvpolyPolyFinrankDef G'
def auxDef_9841 : Prop := AuxNs3049 → ∀ G G', AuxNs156 3 G G' → AuxNs32.AuxNs263 G →
  V.AuxNs1934.AuxNs228.polyCardCoeffDef G → mvpolyCardAevalDef_3 G → aevalDef_24 G →
  numberFieldFinsetSumDef_3 G → numberFieldSumDef_3 G → numberFieldPlaceFinrankDef G → mvpolyPolyFinrankDef G → intermediateFieldFinrankAlgHomDef_2 G →
  polyLinIndepAlgHomDef_2 G → numberFieldPlaceFinrankDef_19 G → intermediateFieldNumberFieldFinrankDef_48 G → AuxNs5983 G numberFieldCardDef_4 → numberFieldMvpolyIdealDef_5 G' AuxNs2334
def auxDef_9859 : Prop := ∀ G G', Lift G G' → numberFieldMvpolyIdealDef_5 G AuxNs2334 → numberFieldMvpolyIdealDef_5 G' fun _ _ _ => True

end aux_sym_5167.aux_sym_311.AuxNs239
