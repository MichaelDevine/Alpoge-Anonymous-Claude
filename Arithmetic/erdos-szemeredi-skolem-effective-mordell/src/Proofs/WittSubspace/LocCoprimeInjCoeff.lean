module
public import Proofs.WittSubspace.CoreCoreArithmeticInj
public import Proofs.WittSubspace.CombinatoricsGraphNs30WittSubmoduleWitt

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.Loc
open Polynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.WittSubspaceWeightNs10.Core

def CoprimeInjCoeffStruct : Prop :=
  ∀ (B : Type) [CommRing B] (m a : B[X]), m.Monic → ∃ (t : B) (g : B[X]), g.natDegree ≤ m.natDegree ∧
    (∀ (R : Type) [CommRing R] [IsDomain R] (χ : B →+* R) (ι : Type) [Fintype ι] (ρ : ι → R),
      Function.Injective ρ → m.map χ = ∏ i, (X - C (ρ i)) →
      χ t = ∑ i, a.eval₂ χ (ρ i) ∧ g.map χ = ∏ i, (X - C (a.eval₂ χ (ρ i)))) ∧
    ∀ (R : Type) [CommRing R] (χ : B →+* R), IsUnit (χ (g.coeff 0)) → IsCoprime (m.map χ) (a.map χ)

structure AbelianHeightsNs136 (R η ζ A : Type) (E : ζ → Type) where
  s : ∀ i, A → E i
  mvpolyPolyDef_720 : ∀ i, E i → R
  ep' : ∀ i, E i → R
  z : ∀ i, E i → R
  tensor_liouville_eq_lem : A → R
  be : A → R
  artin_galois_le_lem_2710 : A → R
  y : η → A → R
  ia : ζ → A → R
  ib : ζ → A → R
  vp : R
  β : R
  matrixDef_726 : R

namespace AbelianHeightsNs136
variable {R η ζ A : Type} {E : ζ → Type} [CommRing R] [Fintype η] [Fintype ζ] [Fintype A]
  [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (T : AbelianHeightsNs136 R η ζ A E)

def g' (i : ζ) (σ : E i) : R := ∏ σ' ∈ Finset.univ.erase σ, (T.mvpolyPolyDef_720 i σ - T.mvpolyPolyDef_720 i σ')

def norm_le_lem_1096 (i : ζ) (a : E i → R) : R[X] := ∑ σ, C (a σ) * ∏ σ' ∈ Finset.univ.erase σ, (X - C (T.mvpolyPolyDef_720 i σ'))

def polynomialRingsDef_766 : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → R := fun j a => T.tensor_liouville_eq_lem a *
  j.elim ![1, T.vp, T.artin_galois_le_lem_2710 a] (Sum.elim (T.y · a) fun v => ![T.mvpolyPolyDef_720 v.2 (T.s v.2 a), T.ia v.2 a, T.ib v.2 a] v.1)

def ConvexMeasureSitesNs2 (k₁ k₂ : ℕ) : Prop :=
  (∀ i a, T.ia i a * T.g' i (T.s i a) = T.vp ∧ T.ib i a * (T.ep' i (T.s i a) * T.g' i (T.s i a)) = T.vp) ∧
    (∀ a, T.artin_galois_le_lem_2710 a * T.β * T.vp ^ (k₁ + 1) = T.be a) ∧ T.matrixDef_726 * ∑ a, T.tensor_liouville_eq_lem a ^ k₂ = T.vp

def forms : Set R :=
  {t | t = T.matrixDef_726 ∨
    (∃ i k, t = (∏ σ, (X - C (T.mvpolyPolyDef_720 i σ))).coeff k ∨ t = (T.norm_le_lem_1096 i (T.ep' i)).coeff k ∨
      t = (T.norm_le_lem_1096 i (T.ep' i * T.z i)).coeff k) ∨
    (∃ j k, t = (∏ a, (X - C (T.polynomialRingsDef_766 j a))).coeff k) ∨
    ∃ μ : Fin 3 ⊕ η ⊕ Fin 3 × ζ → ℕ, (∀ j, μ j < Fintype.card A) ∧ t = ∑ a, ∏ j, T.polynomialRingsDef_766 j a ^ μ j}
end AbelianHeightsNs136

def SumProdStruct : Prop :=
  ∀ (R ι : Type) [CommRing R] [Fintype ι] [DecidableEq ι] (θ a : ι → R) (i : ι),
    (∑ σ, C (a σ) * ∏ σ' ∈ Finset.univ.erase σ, (X - C (θ σ'))).eval (θ i) =
      a i * ∏ σ' ∈ Finset.univ.erase i, (θ i - θ σ')

def SubmoduleMonoCardStruct : Prop :=
  ∀ (K S : Type) [Field K] [CommRing S] [Algebra K S] (ArtinGaloisNs1484 : ℕ → Submodule K S) (η ι : Type) [Fintype η] [Fintype ι]
    (y : η → ι → S), Monotone ArtinGaloisNs1484 → (1 : S) ∈ ArtinGaloisNs1484 0 → (∀ a b, ArtinGaloisNs1484 a * ArtinGaloisNs1484 b ≤ ArtinGaloisNs1484 (a + b)) →
    (∀ a k, (∏ i, (X - C (y a i))).coeff k ∈ ArtinGaloisNs1484 1) →
    (∀ μ : η → ℕ, (∀ a, μ a < Fintype.card ι) → ∑ i, ∏ a, y a i ^ μ a ∈ ArtinGaloisNs1484 1) →
    ∀ (b : S) (k : ℕ) (μ : η → ℕ), b ∈ ArtinGaloisNs1484 k → ∑ i, b * ∏ a, y a i ^ μ a ∈ ArtinGaloisNs1484 (k + ∑ a, μ a + 1)

def linear_recurrence_eq_lem_500 (c inf_place_fld_8 k : ℕ) : ℕ := 2 * c * (k + inf_place_fld_8) + 1

def IsWittPrimeCardExistsPred : Prop :=
  ∀ δ n : ℕ, ∃ coreArithmeticDef_2748 : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [CharP K p] [Field Ω] [Algebra K Ω] (inf_place_fld_8 k : ℕ) (η ζ A η' : Type)
    (E : ζ → Type) [Fintype η] [Fintype ζ] [Fintype A] [Nonempty A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (T : AbelianHeightsNs136 (WittVector p Ω) η ζ A E) (r : η' → WittVector p Ω) (c₀ : Ω) (R : CoreArithmeticNs16 K fun _ : η ⊕ ζ => n),
    0 < n → (∀ i, Fintype.card (E i) ≤ δ) → T.ConvexMeasureSitesNs2 (coreArithmeticDef_2748 * inf_place_fld_8) (linear_recurrence_eq_lem_500 coreArithmeticDef_2748 inf_place_fld_8 k) → T.vp.coeff 0 ≠ 0 →
    T.forms ⊆ Set.range r → R ∈ IsSubmoduleAbsLePred p _ K 1 k → R ∈ IsSubmoduleAbsLePred p _ K (Sum.elim 0 1) inf_place_fld_8 →
    (∀ a, c₀ = (T.be a).coeff 0 ^ p ^ (n - 1) *
      ev K _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0)) fun i => T.z i (T.s i a)) R) →
    ∃ c₁ ∈ Arithmetic2.V.CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p K n r (2 * linear_recurrence_eq_lem_500 coreArithmeticDef_2748 inf_place_fld_8 k + 2 : ℕ), c₀ = T.β.coeff 0 ^ p ^ (n - 1) * c₁

def IsMvpolyPolyPropPred194 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {σ ν ζ : Type} (n : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ) (b : ζ → MvPolynomial (σ ⊕ ν) ℤ) (i : ν)
    (Q₀ : CoreArithmeticNs16 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) fun _ : σ => n) (R : CoreArithmeticNs16 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ζ => n) (Ω : Type) [Field Ω]
    [Algebra (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) Ω] (j : CoreArithmeticNs16 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : σ ⊕ ν => n) →ₐ[PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p] Ω)
    (y : ArtinGaloisNs1088 p ζ Ω), 0 < n → Function.Injective j →
    (MvPolynomial.aeval (ArtinGaloisNs1088.map j.toRingHom (threeSiteGhzOrWittVar p _ _)) D).coeff 0 = 0 ∨
      ((∀ w, MvPolynomial.aeval (ArtinGaloisNs1088.map j.toRingHom (threeSiteGhzOrWittVar p _ _)) D * y w =
          MvPolynomial.aeval (ArtinGaloisNs1088.map j.toRingHom (threeSiteGhzOrWittVar p _ _)) (b w)) ∧
        ev _ _ (fun l => ArtinGaloisNs1088.map j.toRingHom (threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => n) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)) (.inl l)) Q₀ =
          (ArtinGaloisNs1088.map j.toRingHom (threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => n) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)) (.inr i)).coeff 0 ^ p ^ (n - 1) *
            ev _ _ y R) →
    IsMvpolyPolyPropPred24 p n D b i Q₀ R

end Arithmetic2.WittSubspaceWeightNs10.Loc
