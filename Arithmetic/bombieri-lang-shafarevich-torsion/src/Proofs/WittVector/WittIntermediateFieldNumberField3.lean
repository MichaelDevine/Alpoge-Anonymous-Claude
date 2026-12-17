import Proofs.WittVector.WittNumberFieldPlace6
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly63

noncomputable section
namespace aux_sym_5167.aux_sym_311
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_4157 V
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)

def aux_sym_530 {p : ℕ} [Fact p.Prime] {n : ℕ} {ζ S : Type} [CommRing S] [Algebra (aux_sym_7932 p) S] (β : WittVector p S)
    (R : AuxStruct4 (aux_sym_7932 p) fun _ : ζ => n) (z : aux_sym_3628 p ζ S) : S := β.coeff 0 ^ p ^ (n - 1) * ev (aux_sym_7932 p) _ z R

def wittMvpolyIdealDef_9 {γ σ ν ζ φ : Type} (𝒜 : aux_sym_280 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : γ → WittVector p (aux_sym_7932 p), AuxNs1139 I c →
    ∃ (m : ℕ) (A : Fin m → AuxStruct4 (aux_sym_7932 p) fun _ : σ => n) (R : Fin m → φ → AuxStruct4 (aux_sym_7932 p) fun _ : ζ => n)
      (h : MvPolynomial σ (aux_sym_7932 p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ (∀ i, A i ∈ submoduleDef_45 p _ _ 1 k ∧ ∀ f, R i f ∈ submoduleDef_45 p _ _ 1 k) ∧
      ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (aux_sym_7932 p) S] (x : aux_sym_3628 p (σ ⊕ ν) S) (Θ : WittVector p S)
        (β : φ → WittVector p S) (Z : φ → aux_sym_3628 p ζ S), let c' := fun g => WittVector.map (algebraMap (aux_sym_7932 p) S) (c g)
        (aux_sym_636 c' x 𝒜.D).coeff 0 ≠ 0 → mvpolyPolyEvalDef_14 c' x Θ 𝒜.W = 0 →
        (∀ f i, aux_sym_636 c' x 𝒜.D * Z f i = mvpolyPolyEvalDef_14 c' x Θ (𝒜.z f i)) →
        (∀ f, aux_sym_636 c' x 𝒜.D * β f = mvpolyPolyEvalDef_14 c' x Θ (𝒜.β f)) →
        ∃ q : Fin m → S, (∀ i f, q i = aux_sym_530 (β f) (R i f) (Z f)) ∧
          ev (aux_sym_7932 p) _ (fun l => x (.inl l)) (aux_sym_2528 p (fun _ : σ => n) _ h) =
            ∑ i, ev (aux_sym_7932 p) _ (fun l => x (.inl l)) (A i) * q i

def mvpolyPolyIdealDef_16 (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : aux_sym_280 γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e d : ℕ), q 𝒜.W.natDegree → 0 < n → 𝒜.AuxNs454 I → wittMvpolyIdealDef_9 𝒜 I n k e →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, 𝒜.numberFieldPlaceMvpolyDef_9 I d e δ C
def auxDef_6154 : Prop := auxDef_13219 → mvpolyPolyIdealDef_16 (· = 1)
def auxDef_9406 : Prop := mvpolyPolyIdealDef_16 (· = 1) → mvpolyPolyIdealDef_16 fun _ => True

def wittMvpolyIdealDef_7 : Prop := ∀ (γ Φ B : Type) (s : ℕ) (𝓜 : AuxNs400 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)), mvpolyPolyIdealDef_4 𝓜 I →
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (aux_sym_7932 p)) (Q : AuxStruct4 (aux_sym_7932 p) fun _ : Φ => n), AuxNs1139 I c →
    (∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (aux_sym_7932 p) S] T Θ (v : aux_sym_3628 p Φ S),
      AuxNs272.aux_decl_954 𝓜 (fun g => WittVector.map (algebraMap (aux_sym_7932 p) S) (c g)) T Θ v → ev (aux_sym_7932 p) _ v Q = 0) →
    ∀ (S : Type) [CommRing S] [Algebra (aux_sym_7932 p) S] T Θ (v : aux_sym_3628 p Φ S),
      AuxNs272.aux_decl_954 𝓜 (fun g => WittVector.map (algebraMap (aux_sym_7932 p) S) (c g)) T Θ v → ev (aux_sym_7932 p) _ v Q = 0

def wittAlgHomPrimeDef_4 {γ Φ B ψ ζ : Type} {s : ℕ} (𝓜 : AuxNs400 γ s Φ B) (β : ψ → Φ) (z : ψ → ζ → Option Φ)
    (p : ℕ) [Fact p.Prime] (n k : ℕ) (c : γ → WittVector p (aux_sym_7932 p)) : Prop :=
  ∃ (m : ℕ) (R : Fin m → ψ → AuxStruct4 (aux_sym_7932 p) fun _ : ζ => n), (∀ i f, R i f ∈ submoduleDef_45 p _ _ 1 k) ∧
    ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (aux_sym_7932 p) S] T Θ (v : aux_sym_3628 p Φ S),
      AuxNs272.aux_decl_954 𝓜 (fun g => WittVector.map (algebraMap (aux_sym_7932 p) S) (c g)) T Θ v →
      ∃ q : Fin m → S, (∀ i f, q i = aux_sym_530 (v (β f)) (R i f) fun j => (z f j).elim 0 v) ∧
        (Function.Injective (ev (aux_sym_7932 p) (fun _ : Fin s => n) T) → q ≠ 0)

def AuxNs4056 : Prop := ∀ (γ Φ B ψ ζ : Type) [Fintype Φ] [Fintype ψ] [Nonempty ψ] [Fintype ζ] (s : ℕ)
  (𝓜 : AuxNs400 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)) (β : ψ → Φ) (z : ψ → ζ → Option Φ) (n : ℕ),
  mvpolyPolyIdealDef_4 𝓜 I → mvpolyPolyIdealDef_6 𝓜 I → 0 < n → ∃ D' : ℕ, ∀ k a : ℕ, ∃ e : ℕ, ∀ (p : ℕ) [Fact p.Prime], e < p →
    ∀ c : γ → WittVector p (aux_sym_7932 p), AuxNs1139 I c → wittAlgHomPrimeDef_4 𝓜 β z p n k c →
      ∃ (m : ℕ) (A : Fin m → AuxStruct4 (aux_sym_7932 p) fun _ : Fin s => n) (R : Fin m → ψ × Φ → AuxStruct4 (aux_sym_7932 p) fun _ : ζ ⊕ Option Φ => n)
        (h : MvPolynomial (Fin s) (aux_sym_7932 p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧
        (∀ i, A i ∈ submoduleDef_45 p _ _ 1 e ∧ ∀ f, R i f ∈ submoduleDef_45 p _ _ 1 e) ∧
        ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (aux_sym_7932 p) S] T Θ (v : aux_sym_3628 p Φ S),
          AuxNs272.aux_decl_954 𝓜 (fun g => WittVector.map (algebraMap (aux_sym_7932 p) S) (c g)) T Θ v →
          ∃ q : Fin m → S, (∀ i f, q i = aux_sym_530 (v (β f.1) ^ a * v f.2 ^ D') (R i f)
              (Sum.elim (fun j => (z f.1 j).elim 0 v) fun o => o.elim 1 v * v (𝓜.inv f.2))) ∧
            ev (aux_sym_7932 p) _ T (aux_sym_2528 p (fun _ : Fin s => n) _ h) = ∑ i, ev (aux_sym_7932 p) _ T (A i) * q i
def auxDef_4199 : Prop :=
  wittMvpolyIdealDef_7 → AuxNs272.wittMvpolyIdealDef_11 → AuxNs272.wittPrimeCoeffDef_6 → AuxNs272.mvpolyPrimeSumDef_3 → AuxNs4056

def algHomDef_80 (X : AuxStruct16) {ψ ζ : Type} (β : ψ → X.K) (z : ψ → ζ → X.K) (n k : ℕ) : Prop :=
  ∃ (S G : Finset X.K), (∀ y ∈ S, y ∈ X.κ) ∧ ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : X.K → WittVector p (aux_sym_7932 p),
    ∃ (m : ℕ) (R : Fin m → ψ → AuxStruct4 (aux_sym_7932 p) fun _ : ζ => n), (∀ i f, R i f ∈ submoduleDef_45 p _ _ 1 k) ∧
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (aux_sym_7932 p) Ω] (A : Subring X.K) (χ : A →+* WittVector p Ω)
        (hβ : ∀ f, β f ∈ A) (hz : ∀ f j, z f j ∈ A) (hT : ∀ i, X.T i ∈ A), (∀ y ∈ G, y ∈ A) →
        (∀ y ∈ S, ∃ hy : y ∈ A, χ ⟨y, hy⟩ = WittVector.map (algebraMap (aux_sym_7932 p) Ω) (c y)) →
        ∃ q : Fin m → Ω, (∀ i f, q i = aux_sym_530 (χ ⟨β f, hβ f⟩) (R i f) fun j => χ ⟨z f j, hz f j⟩) ∧
          (Function.Injective (ev (aux_sym_7932 p) (fun _ : Fin X.s => n) fun i => χ ⟨X.T i, hT i⟩) → q ≠ 0)

def numberFieldPlaceFinrankDef_31 : Prop := ∀ (X : AuxStruct16) (ψ ζ : Type) [Fintype ψ] [Fintype ζ] (β : ψ → X.K) (z : ψ → ζ → X.K)
  (n k : ℕ), 0 < n → (∀ f, β f ≠ 0) → algHomDef_80 X β z n k →
    ∃ S G : Finset X.K, (∀ y ∈ S, y ∈ X.κ) ∧ ∀ δ > (0 : ℝ), ∀ (C : ℝ) (d : ℕ), ∃ e : ℕ, ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (E : Type) [Field E] [NumberField E], finrank ℚ E = d → ∀ (y : AuxStruct13 X.K E) (J : ℝ) (a : InfinitePlace E → ψ)
        (b : FinitePlace E → ψ), (∀ g ∈ G, g ∈ y.A) → 1 + Real.log |(discr E : ℝ)| ≤ ρ * J →
        (∀ g ∈ S, ht (y.val g) ≤ ρ * J) → (∀ g ∈ G, ht (y.val g) ≤ C * J) →
        (∀ (w : FinitePlace E) j, w (y.val (z (b w) j)) ≤ 1) → (∀ (w : InfinitePlace E) j, w (y.val (z (a w) j)) ≤ 1) →
        δ * J ≤ numberFieldPlaceLogDef_2 (fun f => y.val (β f)) a b → mvpolyDef_257 e (r * J) fun i => y.val (X.T i)
def intermediateFieldRingHomSubringDef : Prop := ∀ (X : AuxStruct16) (γ : Type) (c : γ → X.K) (G : Finset X.K), 0 < X.s →
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → ∃ (Φ : Type) (_ : Fintype Φ) (𝓜 : AuxNs400 γ X.s Φ Unit) (ϑ : X.K)
    (v : Φ → X.K) (A : Subring X.K) (hc : ∀ j, c j ∈ A) (aux_sym_6589 : ∀ f, v f ∈ A),
    mvpolyPolyIdealDef_4 𝓜 (AuxNs6735.aux_decl_31 c) ∧ mvpolyPolyIdealDef_6 𝓜 (AuxNs6735.aux_decl_31 c) ∧ AuxNs272.aux_decl_954 𝓜 c X.T ϑ v ∧
    (∀ g ∈ G, g = 0 ∨ ∃ f, v f = g) ∧
    ∀ (S : Type) [CommRing S] (c' : γ → S) T Θ (v' : Φ → S), AuxNs1139 (AuxNs6735.aux_decl_31 c) c' →
      AuxNs272.aux_decl_954 𝓜 c' T Θ v' → ∃ χ : A →+* S, (∀ j, χ ⟨c j, hc j⟩ = c' j) ∧ ∀ f, χ ⟨v f, aux_sym_6589 f⟩ = v' f
def auxDef_11762 : Prop :=
  intermediateFieldRingHomSubringDef → AuxNs4056 → aux_sym_286.numberFieldPlaceSumDef → (mvpolyPolyIdealDef_16 fun _ => True) → numberFieldPlaceFinrankDef_31

end aux_sym_5167.aux_sym_311
