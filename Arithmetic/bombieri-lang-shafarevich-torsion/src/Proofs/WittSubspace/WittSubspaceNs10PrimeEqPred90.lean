import Proofs.WittSubspace.WittSubspaceNs10WittSubspaceStruct70

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

def IsPrimeEqPred90 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν ν' κ κ' φ : Type) (n k k' s : ℕ)
    (ψ : CoreArithmeticNs16 K (fun _ : ν => n) →ₐ[K] CoreArithmeticNs16 K (fun _ : ν' => n)) (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ν => n))
    (r' : ArtinGaloisNs1088 p κ' (CoreArithmeticNs16 K fun _ : ν' => n)) (τ : ν → ℝ) (τ' : ν' → ℝ) (γ γ' : ℕ → ℝ)
    (U : ℕ → φ → CoreArithmeticNs16 K fun _ : ν => n) (U' : ℕ → φ → CoreArithmeticNs16 K fun _ : ν' => n),
    (IsSubmoduleAbsLePred p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤ IsSubmoduleAbsLePred p (fun _ : ν' => n) K 1 k' →
    (∀ j < s, (IsSubmoduleAbsLePred p (fun _ : ν => n) K 1 k ⊓ IsSubmoduleAbsLePred p (fun _ : ν => n) K τ (γ j)).map ψ.toLinearMap ≤
      IsSubmoduleAbsLePred p (fun _ : ν' => n) K 1 k' ⊓ IsSubmoduleAbsLePred p (fun _ : ν' => n) K τ' (γ' j)) →
    (submoduleAbsDef_20 p K n k r).map ψ.toLinearMap ≤ submoduleAbsDef_20 p K n k' r' →
    (∀ j < s, ∀ f, Submodule.span K {ψ (U j f)} * (IsSubmoduleAbsLePred p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤
      (Submodule.span K {U' j f} ⊔ submoduleAbsDef_20 p K n k' r') * IsSubmoduleAbsLePred p (fun _ : ν' => n) K 1 k') →
    (null p K n k r τ γ U s).map ψ.toLinearMap ≤ null p K n k' r' τ' γ' U' s

def IsPrimeLePred28 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' : Type) (n : ℕ) (f : ι → ι') (ω : ι → ℝ) (ω' : ι' → ℝ)
    (c γ : ℝ), 0 ≤ c → (∀ l, ω' (f l) = c * ω l) →
    (IsSubmoduleAbsLePred p (fun _ : ι => n) K ω γ).map (wittSubspaceDef_466 K n f).toLinearMap ≤ IsSubmoduleAbsLePred p (fun _ : ι' => n) K ω' (c * γ) ∧
    (IsSubmoduleAbsLePred4 p (fun _ : ι => n) K ω γ).map (wittSubspaceDef_466 K n f).toLinearMap ≤ IsSubmoduleAbsLePred4 p (fun _ : ι' => n) K ω' (c * γ)

def IsPrimeEqPred114 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (S : Type) [CommRing S] [Algebra K S] (ι ι' : Type) (n : ℕ)
    (f : ι → ι') (z : ArtinGaloisNs1088 p ι' S) (G : CoreArithmeticNs16 K fun _ : ι => n),
    ev K (fun _ : ι' => n) z (wittSubspaceDef_466 K n f G) = ev K (fun _ : ι => n) (fun l => z (f l)) G

def IsPrimeEqPred34 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' : Type) (n : ℕ) (f : ι → ι') (l : ι),
    wittSubspaceDef_466 K n f (IsPolynomialRingsExistsPred102 p (fun _ : ι => n) K (X l)) = IsPolynomialRingsExistsPred102 p (fun _ : ι' => n) K (X (f l))

def IsWittMvpolyPolyEqPred6 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι ι' : Type) (n : ℕ) (f : ι → ι') (P : MvPolynomial ι (WittSubspaceNs46 p)),
    eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : ι' => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (rename f P) =
      WittVector.map (wittSubspaceDef_466 (MatrixLinearNs370.AlgClosureLoc6 p) n f).toRingHom
        (eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)) P)

def WittSubspaceNs1050 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' κ κ' : Type) (n k k' : ℕ) (f : ι → ι') (e : κ → κ')
    (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ι => n)) (r' : ArtinGaloisNs1088 p κ' (CoreArithmeticNs16 K fun _ : ι' => n)), k ≤ k' →
    (∀ i, r' (e i) = WittVector.map (wittSubspaceDef_466 K n f).toRingHom (r i)) →
    (submoduleAbsDef_20 p K n k r).map (wittSubspaceDef_466 K n f).toLinearMap ≤ submoduleAbsDef_20 p K n k' r'

def WittSubspaceDegreesNs6 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ν κ : Type) (n k k' g : ℕ) (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ν => n)) (i : κ)
    (m : WittSubspaceNs46 p) (a b c : ν), 0 < n → IsUnit m → g ≤ k → 3 * k ≤ k' →
    r i = eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : ν => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (C m * X a - X b * X c) →
    Submodule.span (MatrixLinearNs370.AlgClosureLoc6 p) {IsPolynomialRingsExistsPred102 p (fun _ : ν => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X a) ^ g} *
        IsSubmoduleAbsLePred p (fun _ : ν => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k ≤
      (Submodule.span (MatrixLinearNs370.AlgClosureLoc6 p) {IsPolynomialRingsExistsPred102 p (fun _ : ν => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X b) ^ g} ⊔
        submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k' r) * IsSubmoduleAbsLePred p (fun _ : ν => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k'

def IsMvpolyPolyPrimeLePred18 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι κ : Type) (n s k k' : ℕ) (z : ι → WittSubspaceNs46 p) (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (U V m : Fin s → WittSubspaceNs46 p),
    0 < n → 3 * k ≤ k' → (∀ j, IsUnit (m j)) → (∀ j < s, g j ≤ k) →
    IsMvpolyPolyPropPred136 p n s k' (mvpolyPolyDef_1106 z U V) (mvpolyPolyMvpolyDef_82 ρ u m) (IsWittSubspaceLtPred54 u s) g (wittSubspaceDef_492 τ) (fun j => γ j / 2) →
    IsMvpolyPolyPropPred136 p n s k z ρ u g τ γ

end Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
