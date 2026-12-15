module
public import Proofs.WittSubspace.WittSubspaceWeightsNs4WittSubspaceNs1086

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4
open MvPolynomial WittJetPolynomials PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

def IsSubmodulePropPred8 {R : Type} [CommRing R] [Algebra K R] {s m : ℕ} (V : Submodule K R) (κ : ℕ) (q : ArtinGaloisNs2104 R s m)
    (e : Fin s → ℤ) (ε N : ℕ) : Prop :=
  ∃ IsAbsExistsPred146 : MvPolynomial (primeDef_180 s m) R, (∀ a, IsAbsExistsPred146.coeff a ∈ V) ∧ PolynomialRingsNs1934 (logDef_18 p) κ IsAbsExistsPred146 ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (x u' : Fin s → WittVector p A) (u : WittVector p A)
      (x' t : Fin s → A), (∀ i, (x i).coeff 0 * x' i = 1) → IsUnit (u.coeff 0) →
      (∀ i, t i * (u' i).coeff 0 = u.coeff 0 ^ ε) →
      (∀ i, ∀ j ≤ m, (x i * u ^ (-e i).toNat).coeff j = (u ^ (e i).toNat * u' i).coeff j) →
      u.coeff 0 ^ N * eval₂ f.toRingHom (fun v => (x v.1).coeff (v.2 + 1) * x' v.1 ^ p ^ (v.2 + 1 : ℕ)) q =
        eval₂ f.toRingHom (wittDef_70 p u u' t) IsAbsExistsPred146

def SubmoduleCoeffStruct : Prop := ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R) (q : ArtinGaloisNs2104 R s m),
  (∀ b, q.coeff b ∈ V) → PolynomialRingsNs1934 (wittMvpolyPolyDef_78 p) W q → IsSubmodulePropPred8 p K V (2 * W) q 0 0 0

def WittSubspaceUniversalNs2 : Prop := ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R) (q : ArtinGaloisNs2104 R s m),
  (∀ b, q.coeff b ∈ V) → PolynomialRingsNs1934 (wittMvpolyPolyDef_78 p) W q → ∀ (e : Fin s → ℤ) (i₀ : Fin s) (N : ℕ), ¬ (p : ℤ) ∣ e i₀ →
    PolynomialRingsNs1934 (wittSubspaceDef_192 p i₀) N (wittSubspaceDef_594 p R m e i₀ q) → IsSubmodulePropPred8 p K V (4 * W) q e 0 (min N W)

def SubmoduleCoeffStruct2 : Prop := ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R) (q : ArtinGaloisNs2104 R s m),
  (∀ b, q.coeff b ∈ V) → PolynomialRingsNs1934 (wittMvpolyPolyDef_78 p) W q → ∀ e : Fin s → ℤ, IsSubmodulePropPred8 p K V (2 * W) q e 1 W

def WittTeichmullerCoeffStruct : Prop := ∀ (A : Type) [CommRing A] [CharP A p] (m : ℕ) (e : ℤ) (x u u' : WittVector p A) (x' a : A),
  x.coeff 0 * x' = 1 → u.coeff 0 * a = 1 → (∀ j ≤ m, (x * u ^ (-e).toNat).coeff j = (u ^ e.toNat * u').coeff j) →
  ∀ j ≤ m, (WittVector.teichmuller p x' * x).coeff j =
    ((WittVector.teichmuller p a * u) ^ (e % (p : ℤ) ^ m).toNat *
      (WittVector.teichmuller p (x' * u.coeff 0 ^ e.toNat * a ^ (-e).toNat) * u')).coeff j

def IsMvpolyPolySuppMemPred4 : Prop := ∀ (R A ι κ : Type) [CommRing R] [CommRing A] (f : R →+* A) (d : ι → ℕ) (N : ℕ)
  (q : MvPolynomial ι R) (y : ι → A) (G : ι → MvPolynomial κ R) (z : κ → A) (i₀ : κ), PolynomialRingsNs1934 d N q →
  (∀ v, z i₀ ^ d v * y v = eval₂ f z (G v)) →
  z i₀ ^ N * eval₂ f y q = eval₂ f z (∑ b ∈ q.support, C (q.coeff b) * X i₀ ^ (N - Finsupp.weight d b) *
    ∏ v ∈ b.support, G v ^ b v)

def IsMvpolyPolyTotDegExistsPred10 : Prop := ∀ (s g ρ : ℕ) (R G : Type) [CommRing R] [Algebra K R] (T : Fin s → R) (gen : G → R)
  (δ : MvPolynomial (Fin s) K) (ω : Fin (ρ + 1) → R), ω 0 = 1 → IsUnit (aeval T δ) → δ.totalDegree ≤ g → 0 < g →
  (∀ x a, ∃ μ : Fin (ρ + 1) → MvPolynomial (Fin s) K, (∀ b, (μ b).totalDegree ≤ g) ∧
    aeval T δ * gen x * ω a = ∑ b, aeval T (μ b) * ω b) →
  ∃ Φ : PolynomialRingsLemmasNs K R s ((ρ + 1) * g ^ s), ∀ D, Φ.F D = (restrictTotalDegree G K D).map (aeval gen).toLinearMap

def IsWittSubspaceEqPred320 : Prop := WittSubspaceNs392 p K → SubmoduleCoeffStruct p K → WittSubspaceUniversalNs2 p K → SubmoduleCoeffStruct2 p K →
  IsMvpolyPolyTotDegExistsPred10 K → IsWittCardExistsPred p K

def IsWittSubspaceEqPred870 : Prop := IsMvpolyPolySuppMemPred4 → SubmoduleCoeffStruct p K

def IsWittSubspaceEqPred1196 : Prop := WittTeichmullerCoeffStruct p → IsMvpolyPolySuppMemPred4 → WittSubspaceUniversalNs2 p K

def IsWittSubspaceEqPred26 : Prop := WittTeichmullerCoeffStruct p → IsMvpolyPolySuppMemPred4 → SubmoduleCoeffStruct2 p K

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4
