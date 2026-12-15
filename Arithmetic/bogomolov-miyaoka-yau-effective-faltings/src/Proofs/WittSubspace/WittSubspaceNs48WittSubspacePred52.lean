module
public import Proofs.WittSubspace.CoreArithmeticNs174WittSubspaceNs76
public import Proofs.WittSubspace.WittSubspaceNs42MatrixLinearNs166

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs48
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.V.CoreArithmeticNs174
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80 PolynomialRingsNs1582)
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 PolynomialRingsNs54)

def IsWittSubspacePropPred52 {γ Φ B S : Type} {s : ℕ} [CommRing S] (𝓜 : ArtinGaloisNs80 γ s Φ B) (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S) :
    Prop := IsUnit (abelianHeightsDef_36 c T 𝓜.dl) ∧ mvpolyPolyDef_1352 c T Θ 𝓜.W = 0 ∧ ∀ f, abelianHeightsDef_36 c T 𝓜.dl * v f = mvpolyPolyDef_1352 c T Θ (𝓜.el f)

def ComplexAnalyticNs4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (S ν κ : Type) [CommRing S] [Fintype ν] [Fintype κ] [DecidableEq κ]
  (Φ : WittJetPolynomials.FilteredRingGrading S) (m c t : ℕ) (N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)), Monotone Φ.F →
  (∀ i a, WittJetPolynomials.LinearRecurrenceNs54 Φ c m ((N i).coeff a)) →
  (∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l)) →
    ∃ η : ArtinGaloisNs1088 p ν (CoreArithmeticNs16 S fun _ : κ => m + 1), ∀ i, ∀ j ≤ m,
      (η i).coeff j ∈ IsSubmoduleAbsLePred4 p _ S 1 ((p : ℝ) ^ j / p ^ m) ∧
      (∀ J, ((η i).coeff j).coeff J ∈ Φ.F (2 * c * ∑ k, (absDef_436 p J k : ℤ))) ∧
      (η i - eval₂ (WittVector.map C) (Sum.elim η (threeSiteGhzOrWittVar p _ S)) (N i)).coeff j ∈ IsSubmoduleAbsLePred4 p _ S 1 t

def WittSubspaceNs704 : Prop := ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [CharP A p] (n : ℕ)
  (g : Polynomial (WittVector p A)) (θ : WittVector p A), 0 < n → PolynomialRingsNs1582 n (g.eval θ) 0 →
  IsUnit (((Polynomial.derivative g).eval θ).coeff 0) → ∃ θ', g.eval θ' = 0 ∧ PolynomialRingsNs1582 n θ' θ

def IsWittPrimeCoeffExistsPred2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K ζ : Type) [Field K] [CharP K p] [Fintype ζ] (n k : ℕ)
  (R : MatrixLinearNs166 K n ζ), 0 < n → R ∈ IsSubmoduleAbsLePred p _ K 1 k → ∃ R' : MatrixLinearNs166 K n (Option ζ), R' ∈ submoduleAbsDef_16 p _ K 1 (n * k : ℕ) ∧
    ∀ (S : Type) [CommRing S] [Algebra K S] (x : WittVector p S) (y : ArtinGaloisNs1088 p ζ S),
      ev K _ (fun o : Option ζ => o.elim 1 y * x) R' = (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R

def WittMvpolyPolyStruct32 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : ArtinGaloisNs80 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
  PolyDerivProdStruct 𝓜 I → IsPolyDerivMvpolyExistsPred 𝓜 I → ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n t : ℕ)
    (c : γ → WittVector p K), 0 < n → MatrixLinearNs402 I c → ∃ ρ : ArtinGaloisNs1088 p Φ (CoreArithmeticNs16 (MatrixLinearNs166 K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧ ∀ J, ((ρ f).coeff j).coeff J ∈ IsSubmoduleAbsLePred p _ K 1 (N * deg_ne_lem p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : ArtinGaloisNs1088 p (Fin s) A) (Θ : WittVector p A) (v : ArtinGaloisNs1088 p Φ A),
        IsWittSubspacePropPred52 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : CombinatoricsGraphNs4 fun _ : Fin s => n, t ≤ deg_ne_lem p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (witt_fld : WittVector p A) (v' : ArtinGaloisNs1088 p Φ A),
          IsWittSubspacePropPred52 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) witt_fld v' ∧ ∀ f, PolynomialRingsNs1582 n (v' f) (v f *
            (1 + WittVector.map (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2) (ρ f)))

def WittSubspaceMainNs2 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : ArtinGaloisNs80 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
  PolyDerivProdStruct 𝓜 I → IsPolyDerivMvpolyExistsPred 𝓜 I → ∀ n t : ℕ, 0 < n → ∃ D' : ℕ, ∀ (p : ℕ) [Fact p.Prime]
    (c : γ → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)), MatrixLinearNs402 I c → ∀ (κ : WittSubspaceNs76 Φ B s) (l E k : ℕ) Q R,
    R ∈ IsSubmoduleAbsLePred p _ _ 1 k → κ.PolynomialRingsNs232 𝓜 l E p n c Q R → ∀ J, deg_ne_lem p 1 J ≤ t →
      ∃ R', R' ∈ IsSubmoduleAbsLePred p _ _ 1 (k + D' : ℕ) ∧ κ.PolynomialRingsNs232 𝓜 l (E + D') p n c (D p _ J Q) R'

def IsMvpolyPolyPrimeExistsPred50 : Prop := ∀ s n k : ℕ, 0 < n → ∃ e : ℕ, ∀ (p : ℕ) [Fact p.Prime], e < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (Q : MatrixLinearNs166 K n (Fin s)), Q ≠ 0 → Q ∈ IsSubmoduleAbsLePred p _ K 1 k →
    ∃ (m : ℕ) (J : Fin m → CombinatoricsGraphNs4 fun _ : Fin s => n) (A : Fin m → MatrixLinearNs166 K n (Fin s)) (h : MvPolynomial (Fin s) K),
      h ≠ 0 ∧ h.totalDegree ≤ e ∧ IsPolynomialRingsExistsPred102 p _ K h = ∑ i, A i * D p K (J i) Q ∧
      ∀ i, deg_ne_lem p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ IsSubmoduleAbsLePred p _ K 1 e

def WittMvpolyPolyStruct24 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : ArtinGaloisNs80 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
  PolyDerivProdStruct 𝓜 I → IsPolyDerivMvpolyExistsPred 𝓜 I → ∀ n : ℕ, 0 < n → ∃ D' : ℕ, ∀ k a : ℕ, ∃ e : ℕ, ∀ (p : ℕ) [Fact p.Prime], e < p →
    ∀ c : γ → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p), MatrixLinearNs402 I c → ∀ Q₀ : MatrixLinearNs166 (MatrixLinearNs370.AlgClosureLoc6 p) n (Fin s), Q₀ ≠ 0 →
    Q₀ ∈ IsSubmoduleAbsLePred p _ _ 1 k → ∃ (m : ℕ) (Q A : Fin m → MatrixLinearNs166 (MatrixLinearNs370.AlgClosureLoc6 p) n (Fin s))
      (h : MvPolynomial (Fin s) (MatrixLinearNs370.AlgClosureLoc6 p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ IsPolynomialRingsExistsPred102 p _ _ h = ∑ i, A i * Q i ∧
      ∀ i, A i ∈ IsSubmoduleAbsLePred p _ _ 1 e ∧ ∀ (κ : WittSubspaceNs76 Φ B s) (l E : ℕ) R₀, R₀ ∈ IsSubmoduleAbsLePred p _ _ 1 k → κ.PolynomialRingsNs232 𝓜 l E p n c Q₀ R₀ →
        ∃ R, R ∈ IsSubmoduleAbsLePred p _ _ 1 e ∧ WittSubspaceNs76.PolynomialRingsNs232 𝓜 { κ with N := a * κ.N } (a * l) (a * E + D') p n c (Q i) R

def IsWittSubspaceEqPred86 : Prop := PolynomialRingsNs54 → IsWittPrimeCoeffExistsPred2
def IsWittSubspaceEqPred976 : Prop := ComplexAnalyticNs4 → WittSubspaceNs704 → WittMvpolyPolyStruct32
def IsWittSubspaceEqPred170 : Prop := WittMvpolyPolyStruct32 → IsWittPrimeCoeffExistsPred2 → WittSubspaceMainNs2
def IsWittSubspaceEqPred1506 : Prop := IsWittPrimeCoeffExistsPred2 → IsMvpolyPolyPrimeExistsPred50
def IsWittSubspaceEqPred1334 : Prop := WittSubspaceMainNs2 → IsMvpolyPolyPrimeExistsPred50 → WittMvpolyPolyStruct24

theorem witt_subspace_prop_lem_304 (core_arithmetic_eq_lem_14920 : PolynomialRingsNs54) (fixed : ComplexAnalyticNs4) (lift : WittSubspaceNs704) (clear : IsWittSubspaceEqPred86)
    (wittWittDef_4 : IsWittSubspaceEqPred976) (taylor : IsWittSubspaceEqPred170) (combinatorics_graph_eq_lem_238 : IsWittSubspaceEqPred1506) (family : IsWittSubspaceEqPred1334) :
    WittMvpolyPolyStruct24 := family (taylor (wittWittDef_4 fixed lift) (clear core_arithmetic_eq_lem_14920)) (combinatorics_graph_eq_lem_238 (clear core_arithmetic_eq_lem_14920))

end Arithmetic2.V.WittSubspaceNs48
