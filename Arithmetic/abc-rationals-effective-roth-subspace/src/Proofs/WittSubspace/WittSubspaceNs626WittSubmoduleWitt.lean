import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLt
import Proofs.WittSubspace.WittSubspaceNs46WittCoeffEq
import Proofs.WittSubspace.ExplicitBoundsMvpolyPoly56

section

noncomputable section

namespace ExplicitBounds.WittSubspaceNs626

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Polynomial

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ)

def wittSubmoduleWittDef_2 {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (k : ℝ) :
    Submodule K S :=
  (IsSubmoduleAbsLePred p (fun _ : η => n) K 1 k).map (ev K _ x).toLinearMap

def WittSubspaceCharPNs {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (c : ℝ)
    (a : WittVector p S) : Prop :=
  ∀ j < n, a.coeff j ∈ wittSubmoduleWittDef_2 p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n)

end

def IsWittPrimeMonoMemPred2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S),
    Monotone (wittSubmoduleWittDef_2 p K n x) ∧ (1 : S) ∈ wittSubmoduleWittDef_2 p K n x 0 ∧
    (∀ a b y z, y ∈ wittSubmoduleWittDef_2 p K n x a → z ∈ wittSubmoduleWittDef_2 p K n x b → y * z ∈ wittSubmoduleWittDef_2 p K n x (a + b)) ∧
    (∀ l, WittSubspaceCharPNs p K n x 1 (x l)) ∧ (∀ m : ℤ, WittSubspaceCharPNs p K n x 0 m) ∧
    (∀ (c : ℕ) a b, WittSubspaceCharPNs p K n x c a → WittSubspaceCharPNs p K n x c b →
      WittSubspaceCharPNs p K n x c (a + b) ∧ WittSubspaceCharPNs p K n x c (-a)) ∧
    (∀ (c c' : ℕ) a b, WittSubspaceCharPNs p K n x c a → WittSubspaceCharPNs p K n x c' b →
      WittSubspaceCharPNs p K n x (c + c' : ℕ) (a * b)) ∧
    ∀ (η' : Type) (y : η' → WittVector p S) (c : ℕ) (k : ℝ), (∀ l, WittSubspaceCharPNs p K n x c (y l)) →
      wittSubmoduleWittDef_2 p K n y k ≤ wittSubmoduleWittDef_2 p K n x (c * k)

def IsWittTeichmullerDerivExistsPred6 : Prop := ∀ G c n : ℕ, ∃ c' : ℕ,
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type) [CommRing S]
      [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S)
      (u : S),
    g.natDegree ≤ G → (∀ k, WittSubspaceCharPNs p K n x c (g.coeff k)) → g.eval θ = 0 →
    u * ((derivative g).eval θ).coeff 0 = 1 →
    WittSubspaceCharPNs p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
    WittSubspaceCharPNs p K n x c (WittVector.teichmuller p u) → WittSubspaceCharPNs p K n x c' θ

def IsWittTeichmullerPrimeLtPred : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S) (v u : S) (c k : ℕ),
    0 < n → v * u = 1 →
    WittSubspaceCharPNs p K n x c (WittVector.teichmuller p v) →
    ∀ y ∈ wittSubmoduleWittDef_2 p K n (fun o : Option η => o.elim (WittVector.teichmuller p u) x) k,
      v ^ (k * p ^ (n - 1)) * y ∈ wittSubmoduleWittDef_2 p K n x ((c + 1) * k : ℕ)

def derivProdDef {S : Type} [CommRing S] {N : ℕ} (ε : Fin N → S) (i : Fin N) : S :=
  (derivative (∏ j, (X - C (ε j)))).eval (ε i) * ε i

def WittSubspaceNs230 : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [CharP Ω p] [IsAlgClosed Ω]
  (W : (WittVector p Ω)[X]), W.Monic → (W.map WittVector.constantCoeff).Separable →
    ∃ Θ : Fin W.natDegree → WittVector p Ω, W = ∏ i, (X - C (Θ i)) ∧
      Function.Injective fun i => (Θ i).coeff 0

theorem witt_subspace_eq_lem_2738 : WittSubspaceNs230 := fun _ _ _ _ _ _ W hW hs =>
  ExplicitBounds.WittSubspaceNs46.witt_inj_eq_of_separable_lem W hW hs

def ArtinGaloisNs2880 : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : WittSubspaceNs526 γ (σ ⊕ ν) ζ φ) (p : ℕ)
  [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) (f : φ)
  (Q₀ : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : σ => n) (k : ℝ), 0 < n → 𝒜.W = X →
    (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) Ω] (x : ArtinGaloisNs1088 p (σ ⊕ ν) Ω)
      (β : WittVector p Ω) (Z : ArtinGaloisNs1088 p ζ Ω),
      let c' := fun g => WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) Ω) (c g)
      Function.Injective (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : σ ⊕ ν => n) x) →
      (mvpolyPolyDef_56 c' x 𝒜.D).coeff 0 ≠ 0 →
      (∀ i, mvpolyPolyDef_56 c' x 𝒜.D * Z i = mvpolyPolyDef_1012 c' x 0 (𝒜.z f i)) →
      mvpolyPolyDef_56 c' x 𝒜.D * β = mvpolyPolyDef_1012 c' x 0 (𝒜.β f) →
      ∃ y ∈ wittSubmoduleWittDef_2 p (MatrixLinearNs370.AlgClosureLoc6 p) n Z k,
        ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => x (.inl l)) Q₀ = β.coeff 0 ^ p ^ (n - 1) * y) →
    ∃ R ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 k, 𝒜.IsMvpolyPolySumExistsPred8 p n c f Q₀ R

abbrev matrixDef_596 (N M : ℕ) (ζ : Type) : Type := Fin N ⊕ Option ζ × Fin (M + 1) ⊕ Unit

structure MvpolyPolyStruct248 {γ σ ν ζ φ : Type} (𝒜 : WittSubspaceNs526 γ (σ ⊕ ν) ζ φ) (M : ℕ)
    (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)
    (ℬ : WittSubspaceNs526 γ (σ ⊕ Option ν) (matrixDef_596 𝒜.W.natDegree M ζ) φ) : Prop where
  trivial : ℬ.W = X
  values : ∀ (S : Type) [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S), IsUnit (mvpolyPolyDef_56 c x
      ℬ.D) →
    let χ := mvpolyPolyDef_56 c (x ∘ Sum.map id some)
    let ϑ := x (.inr none)
    ∃ u : S, u * (derivative (𝒜.W.map χ)).eval ϑ = 1 ∧ IsUnit (χ 𝒜.D) ∧ ∀ f,
        IsUnit (((𝒜.β f).map χ).eval ϑ) ∧
      let η := (𝒜.W.map χ).eval ϑ * u
      (∀ β, mvpolyPolyDef_56 c x ℬ.D * β = mvpolyPolyDef_1012 c x 0 (ℬ.β f) → χ 𝒜.D * β = ((𝒜.β f).map
          χ).eval ϑ) ∧
      ∀ Z : matrixDef_596 𝒜.W.natDegree M ζ → S,
          (∀ w, mvpolyPolyDef_56 c x ℬ.D * Z w = mvpolyPolyDef_1012 c x 0 (ℬ.z f w)) →
        (∀ j, Z (.inl j) = (-1) ^ (𝒜.W.natDegree - j) *
          (hasseDeriv (𝒜.W.natDegree - j) (𝒜.W.map χ)).eval ϑ * η ^ (𝒜.W.natDegree - j - 1) * u) ∧
        (∀ i j, χ 𝒜.D * Z (.inr (.inl (some i, j))) =
          (hasseDeriv j ((𝒜.z f i).map χ)).eval ϑ * (-η) ^ (j : ℕ)) ∧
        (∀ j, ((𝒜.β f).map χ).eval ϑ * Z (.inr (.inl (none, j))) =
          (hasseDeriv j ((𝒜.β f).map χ)).eval ϑ * (-η) ^ (j : ℕ)) ∧
        MvPolynomial.aeval (fun j => Z (.inl j)) τ * Z (.inr (.inr ())) = 1
  ne_zero : ∀ (F : Type) [Field F] (c : γ → F) (x : σ ⊕ Option ν → F),
    let χ := mvpolyPolyDef_56 c (x ∘ Sum.map id some)
    let ϑ := x (.inr none)
    χ 𝒜.D ≠ 0 → (𝒜.W.map χ).eval ϑ = 0 → (derivative (𝒜.W.map χ)).eval ϑ ≠ 0 →
      (∀ f, ((𝒜.β f).map χ).eval ϑ ≠ 0) →
      MvPolynomial.aeval (fun j : Fin 𝒜.W.natDegree =>
          if (j : ℕ) + 1 = 𝒜.W.natDegree then (-1 : F) else 0) τ ≠ 0 →
      mvpolyPolyDef_56 c x ℬ.D ≠ 0

def WittMvpolyPolyStruct34 {N : ℕ} (E : ℕ) (τ : MvPolynomial (Fin N) ℤ) : Prop :=
  ∀ (S : Type) [CommRing S] (ε : Fin N → S),
    MvPolynomial.aeval (fun j : Fin N => (∏ i, (X - C (ε i))).coeff j) τ = ∑ i, derivProdDef ε i ^ E

def SchemesCurvesNs62 {γ σ ν ζ φ : Type} (𝒜 : WittSubspaceNs526 γ (σ ⊕ ν) ζ φ) (p : ℕ) [Fact p.Prime] (n k :
    ℕ)
    (c : γ → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) (f : φ)
    (Q₀ : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : σ => n) : Prop :=
  ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] (x : ArtinGaloisNs1088 p (σ ⊕ ν) S),
    let c' := fun g => WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) S) (c g)
    (mvpolyPolyDef_56 c' x 𝒜.D).coeff 0 ≠ 0 → ∃ R ∈ IsSubmoduleAbsLePred p (fun _ : ζ => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k,
      ∀ (Θ β : WittVector p S) (Z : ArtinGaloisNs1088 p ζ S), mvpolyPolyDef_1012 c' x Θ 𝒜.W = 0 →
        (∀ i, mvpolyPolyDef_56 c' x 𝒜.D * Z i = mvpolyPolyDef_1012 c' x Θ (𝒜.z f i)) →
        mvpolyPolyDef_56 c' x 𝒜.D * β = mvpolyPolyDef_1012 c' x Θ (𝒜.β f) →
        ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => x (.inl l)) Q₀ = β.coeff 0 ^ p ^ (n - 1) * ev
            (MatrixLinearNs370.AlgClosureLoc6 p) _ Z R

end ExplicitBounds.WittSubspaceNs626
