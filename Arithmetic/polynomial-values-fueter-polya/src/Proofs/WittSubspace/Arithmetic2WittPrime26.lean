module
public import Proofs.WittSubspace.Arithmetic2PolyFinrankStruct

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField

def wittPrimeDef_26 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (ι : Type) (d n : ℕ) (c : Fin d → Fin d → WittVector p K) :
    CoreArithmeticNs16 K (fun _ : ι × Fin d => n) →ₐ[K] CoreArithmeticNs16 K (fun _ : ι × Fin d => n) :=
  ev K (fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d,
    WittVector.map (C : K →+* CoreArithmeticNs16 K (fun _ : ι × Fin d => n)) (c q.2 a) * threeSiteGhzOrWittVar p (fun _ : ι × Fin d => n) K (q.1, a))

def IsWittPrimeMemPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (d n : ℕ) (c : Fin d → Fin d → WittVector p K)
    (ω : ι → ℝ) (a : CombinatoricsGraphNs4 (fun _ : ι × Fin d => n)),
    wittPrimeDef_26 p K ι d n c (monomial a 1) ∈ submoduleAbsDef_16 p (fun _ : ι × Fin d => n) K (fun q => ω q.1) (deg_ne_lem p (fun q => ω q.1) a)

def IsWittPrimeSumEqPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (d n : ℕ) (c : Fin d → Fin d → WittVector p K)
    (S : Type) [CommRing S] [Algebra K S] (z : ArtinGaloisNs1088 p (ι × Fin d) S),
    (ev K (fun _ : ι × Fin d => n) z).comp (wittPrimeDef_26 p K ι d n c) =
      ev K (fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d, WittVector.map (algebraMap K S) (c q.2 a) * z (q.1, a))

def IsWittPrimeCoeffEqPred4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) (q : ι × Fin d),
    wittPrimeDef_26 p K ι d n c (IsPolynomialRingsExistsPred102 p (fun _ : ι × Fin d => n) K (X q)) =
      IsPolynomialRingsExistsPred102 p (fun _ : ι × Fin d => n) K (∑ a : Fin d, C (((c q.2 a).coeff 0) ^ p ^ (n - 1)) * X (q.1, a))

def IsPrimeLePred44 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν κ κ' φ : Type) (n k k' s : ℕ)
    (ψ : CoreArithmeticNs16 K (fun _ : ν => n) →ₐ[K] CoreArithmeticNs16 K (fun _ : ν => n)) (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ν => n))
    (r' : ArtinGaloisNs1088 p κ' (CoreArithmeticNs16 K fun _ : ν => n)) (τ τ' : ν → ℝ) (γ γ' : ℕ → ℝ) (U U' : ℕ → φ → CoreArithmeticNs16 K fun _ : ν => n),
    (IsSubmoduleAbsLePred p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤ IsSubmoduleAbsLePred p (fun _ : ν => n) K 1 k' →
    (∀ j < s, (IsSubmoduleAbsLePred p (fun _ : ν => n) K 1 k ⊓ IsSubmoduleAbsLePred p (fun _ : ν => n) K τ (γ j)).map ψ.toLinearMap ≤
      IsSubmoduleAbsLePred p (fun _ : ν => n) K 1 k' ⊓ IsSubmoduleAbsLePred p (fun _ : ν => n) K τ' (γ' j)) →
    (submoduleAbsDef_20 p K n k r).map ψ.toLinearMap ≤ submoduleAbsDef_20 p K n k' r' →
    (∀ j < s, ∀ f, ψ (U j f) ∈ Submodule.span K {U' j f}) →
    (null p K n k r τ γ U s).map ψ.toLinearMap ≤ null p K n k' r' τ' γ' U' s

def IsPrimeLePred10 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν : Type) (n k : ℕ) (τ : ν → ℝ) (δ γ : ℝ), 0 ≤ δ →
    IsSubmoduleAbsLePred p (fun _ : ν => n) K 1 k ⊓ IsSubmoduleAbsLePred p (fun _ : ν => n) K τ γ ≤
      IsSubmoduleAbsLePred p (fun _ : ν => n) K (fun l => τ l + δ) (γ + δ * k)

def IsWittPrimeCoeffLtPred4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν κ : Type) (d n k : ℕ)
    (ψ : CoreArithmeticNs16 K (fun _ : ν => n) →ₐ[K] CoreArithmeticNs16 K (fun _ : ν => n)) (e : Fin d → Fin d → WittVector p K)
    (r r' : ArtinGaloisNs1088 p (κ × Fin d) (CoreArithmeticNs16 K fun _ : ν => n)),
    (∀ i q, ∀ j < n, (WittVector.map ψ.toRingHom (r (i, q))).coeff j =
      (∑ b : Fin d, WittVector.map (C : K →+* CoreArithmeticNs16 K (fun _ : ν => n)) (e q b) * r' (i, b)).coeff j) →
    (submoduleAbsDef_20 p K n k r).map ψ.toLinearMap ≤ submoduleAbsDef_20 p K n k r'

def WittMvpolyPolyStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (ι κ : Type) (n k : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ)
    (co : 𝓞 F →+ (Fin d → ℤ)) (ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ) (ρ : κ → MvPolynomial ι (𝓞 F))
    (p : ℕ) [Fact p.Prime] (σ : Fin d → (𝓞 F →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))),
    PolyStruct14 F d θ f Δ co → ¬ (p : ℤ) ∣ Δ → (∀ i, (ρ i).totalDegree ≤ k) →
    (∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (IsMvpolyPolySuppLePred16 (Δ : 𝓞 F) (k + 1) (ρ i))) →
    ∀ i q, ∀ j < n,
      (WittVector.map (wittPrimeDef_26 p (MatrixLinearNs370.AlgClosureLoc6 p) ι d n
          (fun q a => Ring.inverse (Δ : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) * σ q (θ ^ (a : ℕ)))).toRingHom
        (eval₂ ((WittVector.map C).comp (σ q))
          (fun l => threeSiteGhzOrWittVar p (fun _ : ι × Fin d => n) (MatrixLinearNs370.AlgClosureLoc6 p) (l, q)) (ρ i))).coeff j =
      (∑ b : Fin d, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι × Fin d => n))
          (Ring.inverse (Δ : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) ^ (k + 1) * σ q (θ ^ (b : ℕ))) *
        aeval (threeSiteGhzOrWittVar p (fun _ : ι × Fin d => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (ρ' (i, b))).coeff j

def WittMvpolyPolyStruct40 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ))
    (Nf : MvPolynomial (Fin d) ℤ) (p : ℕ) [Fact p.Prime] (σ : Fin d → (𝓞 F →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))),
    PolyStruct14 F d θ f Δ co → (∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ))) →
    (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) →
    ∏ i : Fin d, ∑ a : Fin d, C (σ i (θ ^ (a : ℕ))) * X a = map (Int.castRingHom _) Nf

def IsWittSubspaceEqPred520 : Prop :=
  IsWittPrimeMemPred → IsWittPrimeSumEqPred → IsWittPrimeCoeffEqPred4 → IsPrimeLePred44 → IsPrimeLePred10 → IsWittPrimeCoeffLtPred4 → WittMvpolyPolyStruct → WittMvpolyPolyStruct40 → WittMvpolyPolyStruct2

def IsWittPolyDerivExistsPred2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (f : Polynomial ℤ) (a : MatrixLinearNs370.AlgClosureLoc6 p), f.Monic → Polynomial.aeval a f = 0 →
    Polynomial.aeval a (Polynomial.derivative f) ≠ 0 →
    ∃ α : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p), Polynomial.aeval α f = 0 ∧ α.coeff 0 = a

def IsWittSubspaceEqPred1386 : Prop := IsWittPolyDerivExistsPred2 → WittPolyPrimeStruct

end Arithmetic2
