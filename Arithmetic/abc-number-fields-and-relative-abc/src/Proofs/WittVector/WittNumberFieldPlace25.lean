import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace103
import Proofs.WittVector.WittNumberFieldMvpoly62

section

noncomputable section
namespace aux_sym_5167.V
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_4157
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)

def aux_sym_636 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) : MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim c x)

def mvpolyPolyEvalDef_14 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S := a.eval₂ (aux_sym_636 c x) Θ

def AuxNs1139 {γ S : Type} [CommRing S] (I : Ideal (MvPolynomial γ ℤ)) (c : γ → S) : Prop :=
  ∀ g ∈ I, aeval c g = 0

def mvpolyDef_257 {σ F : Type} [Field F] [NumberField F] (e : ℕ) (r : ℝ) (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ r) ∧ eval t H = 0

def numberFieldPlaceLogDef_2 {F φ : Type} [Field F] [NumberField F] (β : φ → F) (a : InfinitePlace F → φ)
    (b : FinitePlace F → φ) :
    ℝ := -(∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) + ∑ᶠ w : FinitePlace F,
        Real.log (w (β (b w))))

structure aux_sym_280 (γ ι ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  z : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  β : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  monic : W.Monic

namespace aux_sym_280
variable {γ σ ν ζ φ : Type} (𝒜 : aux_sym_280 γ (σ ⊕ ν) ζ φ)

def AuxNs454 (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∀ (S : Type) [Field S] (c : γ → S) (x : σ ⊕ ν → S) (Θ : S),
  AuxNs1139 I c → aux_sym_636 c x 𝒜.D ≠ 0 → mvpolyPolyEvalDef_14 c x Θ 𝒜.W = 0 →
      mvpolyPolyEvalDef_14 c x Θ (Polynomial.derivative 𝒜.W) ≠ 0

def AuxNs781 (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (aux_sym_1256.aux_sym_7932 p)) (f : φ)
    (Q₀ : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : σ => n) (R : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ζ => n) : Prop :=
  ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (aux_sym_1256.aux_sym_7932 p) S] (x : aux_sym_3628 p (σ ⊕ ν) S)
      (Θ β : WittVector p S)
    (Z : aux_sym_3628 p ζ S), let c' := fun g => WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) S) (c g)
    (aux_sym_636 c' x 𝒜.D).coeff 0 ≠ 0 → mvpolyPolyEvalDef_14 c' x Θ 𝒜.W = 0 →
    (∀ i, aux_sym_636 c' x 𝒜.D * Z i = mvpolyPolyEvalDef_14 c' x Θ (𝒜.z f i)) → aux_sym_636 c' x 𝒜.D * β =
        mvpolyPolyEvalDef_14 c' x Θ (𝒜.β f) →
    ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => x (.inl l)) Q₀ =
        β.coeff 0 ^ p ^ (n - 1) * ev (aux_sym_1256.aux_sym_7932 p) _ Z R

def AuxNs664 (I : Ideal (MvPolynomial γ ℤ)) (n k e : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : γ → WittVector p (aux_sym_1256.aux_sym_7932 p), AuxNs1139 I c →
    ∃ (m : ℕ) (Q A : Fin m → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : σ => n)
        (R : Fin m → φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ζ => n)
      (h : MvPolynomial σ (aux_sym_1256.aux_sym_7932 p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ aux_sym_2528 p _ _ h = ∑ i,
          A i * Q i ∧
      ∀ i, A i ∈ submoduleDef_45 p _ _ 1 k ∧ ∀ f, R i f ∈ submoduleDef_45 p _ _ 1 k ∧ 𝒜.AuxNs781 p n c f (Q i) (R i f)

end aux_sym_280

def mvpolyPolyIdealDef_4 {γ Φ B : Type} {s : ℕ} (𝓜 : AuxNs400 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S), AuxNs1139 I c →
    IsUnit (aux_sym_636 c T 𝓜.dl) → mvpolyPolyEvalDef_14 c T Θ 𝓜.W = 0 →
        (∀ f, aux_sym_636 c T 𝓜.dl * v f = mvpolyPolyEvalDef_14 c T Θ (𝓜.el f)) →
    IsUnit (mvpolyPolyEvalDef_14 c T Θ (Polynomial.derivative 𝓜.W)) ∧ (∀ f, v f * v (𝓜.inv f) = 1) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.aux_sym_4184 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, aux_sym_636 c (𝓜.arg v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * aux_sym_636 c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) * aux_sym_636 c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      v (𝓜.aux_sym_4184 β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.aux_sym_4184 (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))

def mvpolyPolyIdealDef_6 {γ Φ B : Type} {s : ℕ} (𝓜 : AuxNs400 γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∃ a a' b e : Φ, ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S),
      AuxNs1139 I c →
    IsUnit (aux_sym_636 c T 𝓜.dl) → mvpolyPolyEvalDef_14 c T Θ 𝓜.W = 0 →
        (∀ f, aux_sym_636 c T 𝓜.dl * v f = mvpolyPolyEvalDef_14 c T Θ (𝓜.el f)) →
    v a - v a' = Θ ∧ v b * aux_sym_636 c T 𝓜.dl = 1 ∧
        v e * mvpolyPolyEvalDef_14 c T Θ (Polynomial.derivative 𝓜.W) = 1

end aux_sym_5167.V
