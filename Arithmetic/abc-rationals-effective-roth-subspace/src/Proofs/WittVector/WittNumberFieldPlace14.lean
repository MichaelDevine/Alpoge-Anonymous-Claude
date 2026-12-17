import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace97
import Proofs.WittVector.WittGaloisNumberField3

noncomputable section

namespace aux_sym_4781

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_8528
open _root_.aux_sym_4157 (ht)

def aux_sym_416 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) :
    MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim c x)

def mvpolyPolyEvalDef_8 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S :=
  a.eval₂ (aux_sym_416 c x) Θ

def mvpolyIdealAevalDef_2 {γ S : Type} [CommRing S] (I : Ideal (MvPolynomial γ ℤ)) (c : γ → S) :
    Prop :=
  ∀ g ∈ I, aeval c g = 0

def mvpolyDef_267 {σ F : Type} [Field F] [NumberField F] (e : ℕ) (r : ℝ) (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ r) ∧
    eval t H = 0

def numberFieldPlaceLogDef_2 {F φ : Type} [Field F] [NumberField F] (β : φ → F) (a : InfinitePlace F → φ)
    (b : FinitePlace F → φ) : ℝ :=
  -(∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) +
    ∑ᶠ w : FinitePlace F, Real.log (w (β (b w))))

structure AuxNs3197 (γ ι ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  z : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  β : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  monic : W.Monic

namespace AuxNs3197

variable {γ σ ν ζ φ : Type} (𝒜 : AuxNs3197 γ (σ ⊕ ν) ζ φ)

def AuxNs6535 (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∀ (S : Type) [Field S] (c : γ → S) (x : σ ⊕ ν → S) (Θ : S), mvpolyIdealAevalDef_2 I c →
    aux_sym_416 c x 𝒜.D ≠ 0 → mvpolyPolyEvalDef_8 c x Θ 𝒜.W = 0 →
    mvpolyPolyEvalDef_8 c x Θ (Polynomial.derivative 𝒜.W) ≠ 0

def auxDef_3387 (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (aux_sym_1256.aux_sym_7932 p)) (f : φ)
    (Q₀ : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : σ => n) (R : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ζ => n) : Prop :=
  ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (aux_sym_1256.aux_sym_7932 p) S] (x : aux_sym_3628 p (σ ⊕ ν) S)
    (Θ β : WittVector p S) (Z : aux_sym_3628 p ζ S),
    let c' := fun g => WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) S) (c g)
    (aux_sym_416 c' x 𝒜.D).coeff 0 ≠ 0 → mvpolyPolyEvalDef_8 c' x Θ 𝒜.W = 0 →
    (∀ i, aux_sym_416 c' x 𝒜.D * Z i = mvpolyPolyEvalDef_8 c' x Θ (𝒜.z f i)) →
    aux_sym_416 c' x 𝒜.D * β = mvpolyPolyEvalDef_8 c' x Θ (𝒜.β f) →
    ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => x (.inl l)) Q₀ =
      β.coeff 0 ^ p ^ (n - 1) * ev (aux_sym_1256.aux_sym_7932 p) _ Z R

def AuxNs664 (I : Ideal (MvPolynomial γ ℤ)) (n k e : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : γ → WittVector p (aux_sym_1256.aux_sym_7932 p),
    mvpolyIdealAevalDef_2 I c →
    ∃ (m : ℕ) (Q A : Fin m → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : σ => n)
      (R : Fin m → φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ζ => n) (h : MvPolynomial σ (aux_sym_1256.aux_sym_7932 p)),
      h ≠ 0 ∧ h.totalDegree ≤ e ∧ aux_sym_2528 p _ _ h = ∑ i, A i * Q i ∧
      ∀ i, A i ∈ submoduleDef_45 p _ _ 1 k ∧ ∀ f, R i f ∈ submoduleDef_45 p _ _ 1 k ∧ 𝒜.auxDef_3387 p n c f (Q i) (R i f)

def numberFieldPlaceMvpolyDef_38 (I : Ideal (MvPolynomial γ ℤ)) (d e : ℕ) (δ C : ℝ) : Prop :=
  ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
      1 + Real.log |(discr F : ℝ)| ≤ ρ * J → mvpolyIdealAevalDef_2 I c →
      (∀ g, ht (c g) ≤ ρ * J) →
      (∀ l, ht (t l) ≤ C * J) → ht ϑ ≤ C * J → aux_sym_416 c t 𝒜.D ≠ 0 →
      mvpolyPolyEvalDef_8 c t ϑ 𝒜.W = 0 → (∀ f, mvpolyPolyEvalDef_8 c t ϑ (𝒜.β f) ≠ 0) →
      (∀ (w : FinitePlace F) i,
        w (mvpolyPolyEvalDef_8 c t ϑ (𝒜.z (b w) i) / aux_sym_416 c t 𝒜.D) ≤ 1) →
      (∀ (v : InfinitePlace F) i,
        v (mvpolyPolyEvalDef_8 c t ϑ (𝒜.z (a v) i) / aux_sym_416 c t 𝒜.D) ≤ 1) →
      δ * J ≤ numberFieldPlaceLogDef_2 (fun f => mvpolyPolyEvalDef_8 c t ϑ (𝒜.β f) / aux_sym_416 c t 𝒜.D) a b →
      mvpolyDef_267 e (r * J) fun l => t (.inl l)

end AuxNs3197

def mvpolyPolyIdealDef_7 (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
    (𝒜 : AuxNs3197 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e d : ℕ),
    q 𝒜.W.natDegree → 0 < n → 𝒜.AuxNs6535 I → 𝒜.AuxNs664 I n k e →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, 𝒜.numberFieldPlaceMvpolyDef_38 I d e δ C

def mvpolyPolyIdealDef_13 {γ Φ B : Type} {s : ℕ} (𝓜 : AuxNs6735 γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S),
    mvpolyIdealAevalDef_2 I c →
    IsUnit (aux_sym_416 c T 𝓜.dl) → mvpolyPolyEvalDef_8 c T Θ 𝓜.W = 0 →
    (∀ f, aux_sym_416 c T 𝓜.dl * v f = mvpolyPolyEvalDef_8 c T Θ (𝓜.el f)) →
    IsUnit (mvpolyPolyEvalDef_8 c T Θ (Polynomial.derivative 𝓜.W)) ∧ (∀ f, v f * v (𝓜.inv f) = 1) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.aux_sym_4184 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, aux_sym_416 c (𝓜.optionDef_10 v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * aux_sym_416 c (𝓜.optionDef_10 v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) *
          aux_sym_416 c (𝓜.optionDef_10 v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      v (𝓜.aux_sym_4184 β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.aux_sym_4184 (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))

def mvpolyPolyIdealDef_10 {γ Φ B : Type} {s : ℕ} (𝓜 : AuxNs6735 γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∃ a a' b e : Φ, ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S),
    mvpolyIdealAevalDef_2 I c → IsUnit (aux_sym_416 c T 𝓜.dl) → mvpolyPolyEvalDef_8 c T Θ 𝓜.W = 0 →
    (∀ f, aux_sym_416 c T 𝓜.dl * v f = mvpolyPolyEvalDef_8 c T Θ (𝓜.el f)) →
    v a - v a' = Θ ∧ v b * aux_sym_416 c T 𝓜.dl = 1 ∧
      v e * mvpolyPolyEvalDef_8 c T Θ (Polynomial.derivative 𝓜.W) = 1

def numberFieldMvpolyFinrankDef_56 (𝒟 : Set ℕ) : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : AuxNs6735 γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)), 0 < s → mvpolyPolyIdealDef_13 𝓜 I → mvpolyPolyIdealDef_10 𝓜 I →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ, ∀ d ∈ 𝒟, ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F),
          1 + Real.log |(discr F : ℝ)| ≤ ρ * J → mvpolyIdealAevalDef_2 I c →
          (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
          (∀ f, ht (v f) ≤ C * J) →
          aux_sym_416 c t 𝓜.dl ≠ 0 → mvpolyPolyEvalDef_8 c t ϑ 𝓜.W = 0 →
          (∀ f, aux_sym_416 c t 𝓜.dl * v f = mvpolyPolyEvalDef_8 c t ϑ (𝓜.el f)) →
          ∀ a b, δ * d * J ≤
              aux_sym_5167.V.aux_sym_5267 (fun β => (v (𝓜.aux_sym_4184 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
            mvpolyDef_267 e (r * J) t

def auxDef_5745 : Prop := ∀ 𝒟, numberFieldMvpolyFinrankDef_56 𝒟 → numberFieldMvpolyFinrankDef_29 𝒟

end aux_sym_4781
