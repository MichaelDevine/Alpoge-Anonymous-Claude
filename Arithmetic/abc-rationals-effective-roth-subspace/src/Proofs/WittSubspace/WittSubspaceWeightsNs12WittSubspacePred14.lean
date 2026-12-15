import Proofs.WittSubspace.WittSubspaceNs940WittMvpolyPoly
import Proofs.WittSubspace.WittSubspaceNs612WittSubspaceNs338

noncomputable section

namespace ExplicitBounds.WittSubspaceWeightsNs12
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

def IsWittSubspacePropPred14 {γ Φ B S : Type} {s : ℕ} [CommRing S] (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ B) (c : γ →
    S)
    (T : Fin s → S) (Θ : S) (v : Φ → S) : Prop :=
  IsUnit (mvpolyPolyDef_56 c T 𝓜.dl) ∧ mvpolyPolyDef_1012 c T Θ 𝓜.W = 0 ∧
    ∀ f, mvpolyPolyDef_56 c T 𝓜.dl * v f = mvpolyPolyDef_1012 c T Θ (𝓜.el f)

def IsWittMvpolyPolyExistsPred20 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S ν κ : Type) [CommRing S] [Fintype ν] [Fintype κ] [DecidableEq κ]
    (Φ : WittJetPolynomials.FilteredRingGrading S) (m c t : ℕ) (N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)), Monotone Φ.F →
    (∀ i a, WittJetPolynomials.LinearRecurrenceNs54 Φ c m ((N i).coeff a)) →
    (∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l)) →
      ∃ η : ArtinGaloisNs1088 p ν (CoreArithmeticNs16 S fun _ : κ => m + 1), ∀ i, ∀ j ≤ m,
        (η i).coeff j ∈ IsSubmoduleAbsLePred4 p _ S 1 ((p : ℝ) ^ j / p ^ m) ∧
        (∀ J, ((η i).coeff j).coeff J ∈ Φ.F (2 * c * ∑ k, (absDef_436 p J k : ℤ))) ∧
        (η i - eval₂ (WittVector.map C) (Sum.elim η (threeSiteGhzOrWittVar p _ S)) (N i)).coeff j ∈ IsSubmoduleAbsLePred4 p _ S 1 t

def IsWittPolyDerivExistsPred4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [CharP A p] (n : ℕ)
    (g : Polynomial (WittVector p A)) (θ : WittVector p A), 0 < n → WittSubspaceNs940.IsCoeffWittLtPred n (g.eval θ) 0
        →
    IsUnit (((Polynomial.derivative g).eval θ).coeff 0) → ∃ θ', g.eval θ' = 0 ∧ WittSubspaceNs940.IsCoeffWittLtPred n
        θ' θ

def IsWittPrimeCoeffExistsPred6 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K ζ : Type) [Field K] [CharP K p] [Fintype ζ] (n k : ℕ)
    (R : WittSubspaceNs940.WittMvpolyPolyStruct12 K n ζ), 0 < n → R ∈ IsSubmoduleAbsLePred p _ K 1 k → ∃ R' : WittSubspaceNs940.WittMvpolyPolyStruct12 K
        n (Option ζ),
      R' ∈ submoduleAbsDef_16 p _ K 1 (n * k : ℕ) ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (x : WittVector p S) (y : ArtinGaloisNs1088 p ζ S),
        ev K _ (fun o : Option ζ => o.elim 1 y * x) R' =
          (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R

def IsWittMvpolyPolyExistsPred14 : Prop :=
  ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ B) (I : Ideal (MvPolynomial γ
      ℤ)),
    IsMvpolyPolyPropPred122 𝓜 I → IsMvpolyPolyPropPred108 𝓜 I → ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type)
        [Field K]
      [CharP K p] (n t : ℕ) (c : γ → WittVector p K), 0 < n → IsMvpolyPolyPropPred66 I c →
      ∃ ρ : ArtinGaloisNs1088 p Φ (CoreArithmeticNs16 (WittSubspaceNs940.WittMvpolyPolyStruct12 K n Φ) fun _ : Fin s => n),
        (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧
          ∀ J, ((ρ f).coeff j).coeff J ∈ IsSubmoduleAbsLePred p _ K 1 (N * deg_ne_lem p 1 J)) ∧
        ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : ArtinGaloisNs1088 p (Fin s) A) (Θ : WittVector p A)
          (v : ArtinGaloisNs1088 p Φ A),
          IsWittSubspacePropPred14 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
          (∀ J : CombinatoricsGraphNs4 fun _ : Fin s => n, t ≤ deg_ne_lem p 1 J → ev K _ ε (monomial J 1) = 0) →
          ∃ (witt_fld : WittVector p A) (v' : ArtinGaloisNs1088 p Φ A),
            IsWittSubspacePropPred14 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) witt_fld v' ∧
            ∀ f, WittSubspaceNs940.IsCoeffWittLtPred n (v' f) (v f *
              (1 + WittVector.map (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2)
                (ρ f)))

def IsAbelianHeightsExistsPred40 : Prop :=
  ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ B) (I : Ideal (MvPolynomial γ
      ℤ)),
    IsMvpolyPolyPropPred122 𝓜 I → IsMvpolyPolyPropPred108 𝓜 I → ∀ n : ℕ, 0 < n → ∃ D' : ℕ, ∀ k a : ℕ, ∃ e : ℕ,
      ∀ (p : ℕ) [Fact p.Prime], e < p →
      ∀ c : γ → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p), IsMvpolyPolyPropPred66 I c →
      ∀ Q₀ : WittSubspaceNs940.WittMvpolyPolyStruct12 (MatrixLinearNs370.AlgClosureLoc6 p) n (Fin s), Q₀ ≠ 0 → Q₀ ∈ IsSubmoduleAbsLePred p _ _ 1 k →
        ∃ (m : ℕ) (Q A : Fin m → WittSubspaceNs940.WittMvpolyPolyStruct12 (MatrixLinearNs370.AlgClosureLoc6 p) n (Fin s))
          (h : MvPolynomial (Fin s) (MatrixLinearNs370.AlgClosureLoc6 p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧
          IsPolynomialRingsExistsPred102 p _ _ h = ∑ i, A i * Q i ∧
          ∀ i, A i ∈ IsSubmoduleAbsLePred p _ _ 1 e ∧ ∀ (κ : WittSubspaceNs612.WittSubspaceNs338 Φ B s) (l E : ℕ) R₀, R₀ ∈ IsSubmoduleAbsLePred p _ _ 1 k
              →
            κ.PolynomialRingsNs232 𝓜 l E p n c Q₀ R₀ →
            ∃ R, R ∈ IsSubmoduleAbsLePred p _ _ 1 e ∧
              WittSubspaceNs612.WittSubspaceNs338.PolynomialRingsNs232 𝓜 { κ with N := a * κ.N } (a * l) (a * E + D') p n c (Q i) R

end ExplicitBounds.WittSubspaceWeightsNs12
