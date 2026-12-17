import Proofs.WittVector.WittIntermediateFieldNumberField3
import Proofs.WittVector.WittMvpolyPoly18
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceDefs2
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation13

noncomputable section
namespace aux_sym_5167.aux_sym_311
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_4157 V
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

def wittMvpolyIdealDef {γ σ ν ζ φ : Type} (𝒜 : aux_sym_280 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e p₀ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ c : γ → WittVector p (aux_sym_7932 p), AuxNs1139 I c →
    ∃ (m : ℕ) (Q A : Fin m → AuxStruct4 (aux_sym_7932 p) fun _ : σ => n) (R : Fin m → φ → AuxStruct4 (aux_sym_7932 p) fun _ : ζ => n)
      (h : MvPolynomial σ (aux_sym_7932 p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ aux_sym_2528 p _ _ h = ∑ i, A i * Q i ∧
      ∀ i f, R i f ∈ submoduleDef_45 p _ _ 1 k ∧ 𝒜.AuxNs781 p n c f (Q i) (R i f)

def numberFieldPlaceMvpolyDef_13 {γ σ ν ζ φ : Type} (𝒜 : aux_sym_280 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (d e B : ℕ) (δ C : ℝ)
    (good : ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop := ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → good F →
    ∀ (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
      1 ≤ ρ * J → Real.log |(discr F : ℝ)| ≤ C * J → AuxNs1139 I c → (∀ g, ht (c g) ≤ ρ * J) → (∀ l, ht (t l) ≤ C * J) →
      ht ϑ ≤ C * J → aux_sym_636 c t 𝒜.D ≠ 0 → mvpolyPolyEvalDef_14 c t ϑ 𝒜.W = 0 → (∀ f, mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f) ≠ 0) →
      (∀ (w : FinitePlace F) i, w (mvpolyPolyEvalDef_14 c t ϑ (𝒜.z (b w) i) / aux_sym_636 c t 𝒜.D) ≤ 1) →
      (∀ (v : InfinitePlace F) i, v (mvpolyPolyEvalDef_14 c t ϑ (𝒜.z (a v) i) / aux_sym_636 c t 𝒜.D) ≤ 1) →
      δ * J + B * Real.log |(discr F : ℝ)| ≤ numberFieldPlaceLogDef_2 (fun f => mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f) / aux_sym_636 c t 𝒜.D) a b →
      mvpolyDef_257 e (r * J) fun l => t (.inl l)

def numberFieldMvpolyIdealDef_7 (good : ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : aux_sym_280 γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e p₀ d : ℕ), 0 < n → 0 < k → 𝒜.AuxNs454 I → wittMvpolyIdealDef 𝒜 I n k e p₀ →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, numberFieldPlaceMvpolyDef_13 𝒜 I d e (n ^ 3 * k) δ C good

def AuxNs2334 (F : Type) [Field F] [NumberField F] : Prop :=
  ∃ (m j : ℕ) (ζ : F), m.Prime ∧ IsPrimitiveRoot ζ m ∧ finrank ℚ F = j * (m - 1) ∧ j ^ 2 < m
def auxDef_5401 : Prop := AuxNs3378.intermediateFieldNumberFieldPolyDef_6 → numberFieldMvpolyIdealDef_7 AuxNs2334 → numberFieldMvpolyIdealDef_7 fun _ _ _ => True

structure AuxStruct121 (E F : Type) [Field E] [Field F] [Algebra E F] (d : ℕ) {φ ζ : Type} (z : φ → ζ → F) where
  θ : F
  ε : φ → F
  g : Fin d → E
  a : φ × Option ζ → Fin d → E
  root : θ ^ d + ∑ j, g j • θ ^ (j : ℕ) = 0
  aux_sym_9916 : IntermediateField.adjoin E {θ} = ⊤
  aux_sym_9165 : ∀ f o, o.elim 1 (z f) * ε f = ∑ j, a (f, o) j • θ ^ (j : ℕ)

namespace AuxStruct121
variable {E F : Type} [Field E] [Field F] [Algebra E F] {d : ℕ} {φ ζ : Type} [Fintype φ] {z : φ → ζ → F}
  (κ : AuxStruct121 E F d z)
def aux_sym_257 (β : φ → F) (N : ℕ) : F := ∑ f, κ.ε f ^ N / β f
def aux_sym_654 : F := d * κ.θ ^ (d - 1) + ∑ j, κ.g j • ((j : ℕ) * κ.θ ^ ((j : ℕ) - 1))
def aux_sym_5421 (β : φ → F) (N M : ℕ) : E := (Algebra.norm E (κ.aux_sym_257 β N) * Algebra.norm E κ.aux_sym_654 ^ M)⁻¹
def aux_sym_8097 : Fin d ⊕ (φ × Option ζ) × Fin d → E := Sum.elim κ.g fun q => κ.a q.1 q.2
end AuxStruct121

def wittPrimeCoeffDef_21 : Prop := ∀ n d : ℕ, ∃ c : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type)
  [CommRing S] [Algebra K S] (x : η → WittVector p S) (g a : Fin d → η) (θ : WittVector p S),
    θ ^ d + ∑ j, x (g j) * θ ^ (j : ℕ) = 0 →
    let u := ((d : WittVector p S) * θ ^ (d - 1) + ∑ j, x (g j) * ((j : ℕ) * θ ^ ((j : ℕ) - 1))).coeff 0
    IsUnit u → ∀ j < n, u ^ (n * j * p ^ j) * (∑ i, x (a i) * θ ^ (i : ℕ)).coeff j ∈
      aux_sym_280.submoduleDef_114 p K n (fun o : Option η => o.elim (WittVector.teichmuller p (θ.coeff 0)) x) (c * (p : ℝ) ^ (j + 1) / p ^ n)

def wittPolyPrimeDef_14 : Prop := ∀ n d k : ℕ, 0 < n → ∃ k' : ℕ, ∀ (p : ℕ) [Fact p.Prime], d < p → ∀ (η : Type) [Fintype η]
  (R : AuxStruct4 (aux_sym_7932 p) fun _ : η => n), R ∈ submoduleDef_45 p _ _ 1 k → ∃ R' : AuxStruct4 (aux_sym_7932 p) fun _ : Fin d ⊕ η × Fin d => n,
    R' ∈ submoduleDef_45 p _ _ 1 k' ∧ ∀ (Ω : Type) [Field Ω] [Algebra (aux_sym_7932 p) Ω] (θ : Fin d → WittVector p Ω)
      (a : η × Fin d → WittVector p Ω),
      let g := ∏ s, (Polynomial.X - Polynomial.C (θ s))
      ∏ s, aux_sym_530 ((Polynomial.derivative g).eval (θ s) ^ (n ^ 2 * k)) R (fun l => ∑ j, a (l, j) * θ s ^ (j : ℕ)) =
        ev (aux_sym_7932 p) _ (Sum.elim (fun j : Fin d => g.coeff j) a) R'
def auxDef_11886 : Prop := aux_sym_280.wittPrimeDef_11 → aux_sym_280.wittPrimeCoeffDef_27 → wittPrimeCoeffDef_21 → wittPolyPrimeDef_14

def intermediateFieldPolyRingHomDef : Prop := ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] (θ : L) (H : Finset L),
  IntermediateField.adjoin K {θ} = ⊤ → ∃ G : Finset K, ∀ A : Subring K, (∀ y ∈ G, y ∈ A) →
    ∃ (g : Polynomial A) (A' : Subring L) (hθ : θ ∈ A') (hA : ∀ y : A, algebraMap K L y ∈ A'),
      g.map A.subtype = minpoly K θ ∧ (∀ y ∈ H, y ∈ A') ∧ ∀ (S : Type) [CommRing S] (χ : A →+* S) (θ' : S),
        g.eval₂ χ θ' = 0 → ∃ χ' : A' →+* S, χ' ⟨θ, hθ⟩ = θ' ∧ ∀ y : A, χ' ⟨_, hA y⟩ = χ y

def polyLinIndepAlgHomDef : Prop := ∀ (X : AuxStruct16) (L μ : Type) [Field L] [Algebra X.K L] [FiniteDimensional X.K L]
  [Fintype μ] (y : μ → L),
  (∀ h : μ → L, (∀ i, ∃ q : Polynomial X.κ, q ≠ 0 ∧ (q.map X.κ.subtype).aeval (h i) = 0) → ∑ i, h i * y i = 0 → h = 0) →
    ∃ (S : Finset X.K) (H : Finset L), (∀ s ∈ S, s ∈ X.κ) ∧ ∀ (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω]
      (z : AuxStruct13 L Ω), (∀ g ∈ H, g ∈ z.A) → (∀ s ∈ S, z.val (algebraMap _ L s) ∈ Set.range (algebraMap k Ω)) →
      AlgebraicIndependent k (fun i => z.val (algebraMap _ L (X.T i))) → LinearIndependent k fun i => z.val (y i)

def mvpolyEvalDef_7 : Prop := ∀ (γ σ ν ζ φ ψ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
  [Fintype ψ] (𝒜 : aux_sym_280 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e p₀ d : ℕ) (X : AuxStruct16) (L : Type)
  [Field L] [Algebra X.K L] (c : γ → X.K) (t : σ ⊕ ν → L) (ϑ : L), 0 < n → 0 < d → 𝒜.AuxNs454 I →
    wittMvpolyIdealDef 𝒜 I n k e p₀ →
    finrank X.K L = d → (∀ g, c g ∈ X.κ) → AuxNs1139 I c →
    let c' := fun g => algebraMap X.K L (c g)
    let β := fun f => mvpolyPolyEvalDef_14 c' t ϑ (𝒜.β f) / aux_sym_636 c' t 𝒜.D
    mvpolyPolyEvalDef_14 c' t ϑ 𝒜.W = 0 → aux_sym_636 c' t 𝒜.D ≠ 0 → (∀ f, β f ≠ 0) →
    (∀ H : MvPolynomial σ L, H.totalDegree ≤ e →
      (∀ α, ∃ q : Polynomial X.κ, q ≠ 0 ∧ (q.map X.κ.subtype).aeval (H.coeff α) = 0) →
      eval (fun l => t (.inl l)) H = 0 → H = 0) →
    ∀ κ : ψ → AuxStruct121 X.K L d fun f i => mvpolyPolyEvalDef_14 c' t ϑ (𝒜.z f i) / aux_sym_636 c' t 𝒜.D, (∀ j, (κ j).aux_sym_257 β (n * k) ≠ 0) →
      ∃ k', algHomDef_80 X (fun j => (κ j).aux_sym_5421 β (n * k) (n ^ 3 * k)) (fun j => (κ j).aux_sym_8097) n k'
def auxDef_13232 : Prop :=
  AuxNs272.wittPrimeCoeffDef_6 → aux_sym_280.AuxNs1542 → wittPolyPrimeDef_14 → intermediateFieldPolyRingHomDef → polyLinIndepAlgHomDef → mvpolyEvalDef_7

def AuxNs33 : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  (∀ (x : 𝓞 F) (m : ℕ), m ≠ 0 → ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
    ht (y : F) ≤ Real.log m + C * (1 + Real.log |(discr F : ℝ)|)) ∧
  ∀ (x : (F →+* ℂ) → ℂ) (L : ℝ), 0 ≤ L → (∀ τ, x (ComplexEmbedding.conjugate τ) = star (x τ) ∧ ‖x τ‖ ≤ 1) →
    ∃ y : F, (∀ τ : F →+* ℂ, ‖τ y - x τ‖ ≤ Real.exp (-L)) ∧ ht y ≤ L + C * (1 + Real.log |(discr F : ℝ)|)

def numberFieldFinrankIdealDef_2 : Prop := ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
  (𝔭 : Ideal (𝓞 E)), 𝔭.IsMaximal → finrank E F ^ 2 < Ideal.absNorm 𝔭 →
    ∃ θ : 𝓞 F, (Algebra.adjoin (𝓞 E) {θ}).toSubmodule ⊔ 𝔭 • ⊤ = ⊤

def AuxNs6103 : Prop := ∀ (φ ζ : Type) [Fintype φ] [Fintype ζ] (d₀ N M : ℕ) (C : ℝ), 0 < N → ∃ C' : ℝ,
  ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), finrank ℚ F = d₀ →
    (∀ 𝔭 : Ideal (𝓞 E), 𝔭.IsMaximal → finrank E F ^ 2 < Ideal.absNorm 𝔭) → 1 ≤ J → Real.log |(discr F : ℝ)| ≤ C * J →
    (∀ f i, ht (z f i) ≤ C * J) → (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (w : InfinitePlace F) i, w (z (a w) i) ≤ 1) →
    ∃ (κ : Fin 3 → AuxStruct121 E F (finrank E F) z) (b' : FinitePlace E → Fin 3),
      (∀ j, (κ j).aux_sym_257 β N ≠ 0 ∧ ht (κ j).θ ≤ C' * J ∧ ∀ f, ht ((κ j).ε f) ≤ C' * J) ∧
      (∀ (v : FinitePlace E) i, v ((κ (b' v)).aux_sym_8097 i) ≤ 1) ∧ (∀ (v : InfinitePlace E) i, v ((κ 0).aux_sym_8097 i) ≤ 1) ∧
      numberFieldPlaceLogDef_2 β a b - M * Real.log |(discr F : ℝ)| - C' ≤ numberFieldPlaceLogDef_2 (fun j => (κ j).aux_sym_5421 β N M) (fun _ => 0) b'
def auxDef_11532 : Prop := AuxNs33 → numberFieldFinrankIdealDef_2 → AuxNs6103

def numberFieldFinrankSumDef_2 : Prop := ∀ d₀ : ℕ, ∃ C : ℝ, ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra E F], finrank ℚ F = d₀ →
    (∀ (θ : F) (a : Fin (finrank E F) → E), IntermediateField.adjoin E {θ} = ⊤ →
      ∀ j, ht (a j) ≤ C * (1 + ht θ + ht (∑ i, a i • θ ^ (i : ℕ)))) ∧
    ∀ (s : Set E) (L : ℝ), 0 ≤ L → IntermediateField.adjoin ℚ s = ⊤ → (∀ y ∈ s, ht y ≤ L) →
      Real.log |(discr E : ℝ)| ≤ C * (1 + L)

def intermediateFieldNumberFieldFinsetDef_3 : Prop := ∀ (γ τ : Type) [Fintype γ] [Fintype τ]
  (AuxNs2746 : ℝ → ∀ (E : Type) [Field E] [NumberField E], ℝ → (γ → E) → (τ → E) → Prop),
  (∀ ρ ρ', ρ ≤ ρ' → ∀ (E : Type) [Field E] [NumberField E] J c y, AuxNs2746 ρ E J c y → AuxNs2746 ρ' E J c y) →
  (∀ (γ' : Type) [Fintype γ'] (X : AuxStruct16) (c : γ ⊕ γ' → X.K) (y : τ → X.K) (T₀ : Fin X.s → τ),
    X.κ = IntermediateField.adjoin ℚ (Set.range c) → X.T = y ∘ T₀ →
    IntermediateField.adjoin ℚ (Set.range (Sum.elim c y)) = ⊤ → ∃ (G : Finset X.K) (e : ℕ), ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (E : Type) [Field E] [NumberField E] (J : ℝ) (z : AuxStruct13 X.K E), (∀ g ∈ G, g ∈ z.A) →
        (∀ j, ht (z.val (c j)) ≤ ρ * J) → AuxNs2746 ρ E J (fun j => z.val (c (.inl j))) (fun l => z.val (y l)) →
        mvpolyDef_257 e (η * J) fun i => z.val (X.T i)) →
  ∃ ρ > (0 : ℝ), ∀ (E : Type) [Field E] [NumberField E] (J : ℝ) (c : γ → E) (y : τ → E), 0 ≤ J →
    (∀ j, ht (c j) ≤ ρ * J) → ¬ AuxNs2746 ρ E J c y
def auxDef_14151 : Prop :=
  auxDef_12438 → AuxNs296.intermediateFieldMvpolyFinsetDef_2 → AuxNs296.intermediateFieldMvpolyAevalDef_3 → AuxNs296.intermediateFieldDef_19 → intermediateFieldNumberFieldFinsetDef_3

def auxDef_5762 : Prop := numberFieldPlaceFinrankDef_31 → mvpolyEvalDef_7 → intermediateFieldPolyRingHomDef → AuxNs6103 → numberFieldFinrankSumDef_2 → intermediateFieldNumberFieldFinsetDef_3 →
  AuxNs296.numberFieldDef_66 → numberFieldMvpolyIdealDef_7 AuxNs2334

end aux_sym_5167.aux_sym_311

