module
public import Proofs.WittSubspace.IsValidWittAuxiliaryPolyPolynomialRingsLemmas
public import Foundations.WittJets.WittJetPolynomialsPolynomialRingsEqPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial
open MvPolynomial WittJetPolynomials PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

def WittSubspaceNs514 {S : Type} [CommRing S] (Φ : FilteredRingGrading S) (α : ℕ) (γ : ℤ) (m : ℕ) (a : WittVector p S) : Prop :=
  ∀ j ≤ m, a.coeff j ∈ Φ.F ((γ + α * j) * (p : ℤ) ^ j)

def WittMonoCoeffStruct : Prop := ∀ (S : Type) [CommRing S] [CharP S p] (Φ : FilteredRingGrading S) (α m : ℕ), Monotone Φ.F →
  (∃ Ψ : FilteredRingGrading (WittVector p S), Monotone Ψ.F ∧ ∀ γ a, a ∈ Ψ.F γ ↔ WittSubspaceNs514 p Φ α γ m a) ∧
  (∀ γ a, LinearRecurrenceNs54 Φ γ m a → WittSubspaceNs514 p Φ α γ m a ∧ (a.coeff 0 = 0 → WittSubspaceNs514 p Φ α (γ - α) m a)) ∧
  ∀ γ (ι : Type) (t : Finset ι) (a : ι → WittVector p S), (∀ i ∈ t, WittSubspaceNs514 p Φ α γ m (a i)) →
    ∀ j, 1 ≤ j → j ≤ m →
      (∑ i ∈ t, a i).coeff j - ∑ i ∈ t, (a i).coeff j ∈ Φ.F ((γ - α + α * j) * (p : ℤ) ^ j)

def MvpolyPolyDerivStruct32 : Prop := ∀ (Λ W σ : Type) [CommRing Λ] [CommRing W] [Fintype σ] [DecidableEq σ] (c : Λ →+* W)
  (Ψ : FilteredRingGrading W) (κ δ g : ℕ) (a h : σ → W) (P : MvPolynomial σ Λ), Monotone Ψ.F → (∀ x, c x ∈ Ψ.F 0) →
  (∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ))) → P.totalDegree ≤ g →
  eval₂ c a P ∈ Ψ.F ((κ * g : ℕ) : ℤ) ∧
    eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i ∈ Ψ.F ((κ * g : ℕ) - 2 * (δ : ℤ))

def WittMvpolyPolyStruct26 : Prop := ∀ (Λ S σ : Type) [CommRing Λ] [CommRing S] [CharP S p] [Fintype σ] [DecidableEq σ]
  (c : Λ →+* WittVector p S) (a : σ → WittVector p S) (P : MvPolynomial σ Λ) (j : ℕ),
  (eval₂ c a P).coeff (j + 1) = ∑ i, (eval₂ c a (pderiv i P)).coeff 0 ^ p ^ (j + 1) * (a i).coeff (j + 1) +
    (eval₂ c (fun i => MatrixLinearNs62.mvpoly_poly_eq_lem_4 j (a i)) P).coeff (j + 1)

def IsWittSubspaceEqPred1476 : Prop := MvpolyPolyDerivStruct32 → WittMvpolyPolyStruct26 p

def wittSubspaceDef_606 {s : ℕ} (g : ℕ) (i₀ i : Fin s) : ℕ := if i = i₀ then 4 * g else 8 * g

def sumDef_544 {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ) (b : Fin s × Fin m →₀ ℕ) : ℤ :=
  x - α * Finsupp.weight (wittMvpolyPolyDef_78 p) b + ∑ i, (wittSubspaceDef_606 g i₀ i : ℤ) * Finsupp.weight (wittSubspaceDef_192 p i) b

def IsWittSubspacePropPred2 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : PolynomialRingsLemmasNs K R s H) {m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ)
    (Q : ArtinGaloisNs2104 R s m) : Prop :=
  ∀ b, (sumDef_544 p g α i₀ x b < 0 → Q.coeff b = 0) ∧ Q.coeff b ∈ Φ.F (sumDef_544 p g α i₀ x b).toNat

def IsMonoIffPred : Prop := ∀ (s H m g α : ℕ) (R : Type) [CommRing R] [Algebra K R] (Φ : PolynomialRingsLemmasNs K R s H) (i₀ : Fin s),
  ∃ Ψ : FilteredRingGrading (ArtinGaloisNs2104 R s m), Monotone Ψ.F ∧ (∀ x Q, Q ∈ Ψ.F x ↔ IsWittSubspacePropPred2 p K Φ g α i₀ x Q) ∧
    (∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D) ∧
    ∀ v : Fin s × Fin m, X v ∈ Ψ.F ((α * ((v.2 : ℕ) + 1) - wittSubspaceDef_606 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1))

def WittSubspaceDegreeNs2 : Prop := ∀ (s g H m : ℕ) (R : Type) [CommRing R] [Algebra K R] (Φ : PolynomialRingsLemmasNs K R s H) (y : R)
  (ξ : Fin s → R) (E : WittSubspaceNs68 p K Φ g y ξ), 0 < g → ∃ η : Fin m → ArtinGaloisNs2104 R s m,
    (∀ α ≥ 8 * g, ∀ j : Fin m, IsWittSubspacePropPred2 p K Φ g α E.i₀ ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
      (C (E.M' ^ p ^ ((j : ℕ) + 1)) * η j)) ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A) (x : Fin s → WittVector p A),
      Y.coeff 0 = f y → (∀ i, (x i).coeff 0 = f (ξ i)) →
      (∀ j ≤ m, (wittWittMvpolyDef p K (fun o : Option (Fin s) => o.elim Y x) E.P).coeff j = 0) →
      ∀ j : Fin m, Y.coeff ((j : ℕ) + 1) = eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (η j)

def WittSubspaceConstructionNs : Prop := WittMonoCoeffStruct p → MvpolyPolyDerivStruct32 → WittMvpolyPolyStruct26 p → IsMonoIffPred p K → WittSubspaceDegreeNs2 p K

def IsAbsLePred2 {s m : ℕ} (l y w₀ : ℕ) (b : Fin s × Fin m →₀ ℕ) : Prop :=
  (∀ i, |(Finsupp.weight (wittSubspaceDef_192 p i) b : ℤ) - l * p ^ m| ≤ y * p ^ m) ∧
    Finsupp.weight (wittMvpolyPolyDef_78 p) b ≤ w₀ ∧ w₀ ≤ Finsupp.weight (wittMvpolyPolyDef_78 p) b + y * p ^ m

def wittSubspaceDef_10 {R : Type} [CommRing R] {s m : ℕ} (i₀ : Fin s) (η : Fin m → ArtinGaloisNs2104 R s m) (M' : R) (N : ℕ)
    (Q : ArtinGaloisNs2104 R s m) : ArtinGaloisNs2104 R s m :=
  C (M' ^ N) * aeval (fun v : Fin s × Fin m => if v.1 = i₀ then η v.2 else X v) Q

def IsSuppCoeffMemPred : Prop := ∀ (s H m g l c w₀ D : ℕ) (R : Type) [CommRing R] [Algebra K R] (Φ : PolynomialRingsLemmasNs K R s H)
  (i₀ : Fin s) (M M' : R) (η : Fin m → ArtinGaloisNs2104 R s m) (Q : ArtinGaloisNs2104 R s m), M * M' = 1 → M ∈ Φ.F g → M' ∈ Φ.F g →
  (∀ α ≥ 8 * g, ∀ j : Fin m, IsWittSubspacePropPred2 p K Φ g α i₀ ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
    (C (M' ^ p ^ ((j : ℕ) + 1)) * η j)) →
  (∀ b ∈ Q.support, IsAbsLePred2 p l c w₀ b) → (∀ b, Q.coeff b ∈ Φ.F D) →
  PolynomialRingsNs1934 (wittMvpolyPolyDef_78 p) w₀ (wittSubspaceDef_10 i₀ η M' (l * p ^ m) Q) ∧
    ∀ y ≥ c, ∀ b, IsAbsLePred2 p l y w₀ b → (wittSubspaceDef_10 i₀ η M' (l * p ^ m) Q).coeff b ∈ Φ.F (D + 25 * g * s * y * p ^ m)

def IsWittSubspaceEqPred714 : Prop := IsMonoIffPred p K → IsSuppCoeffMemPred p K

def prodDef_146 {R : Type} [CommRing R] {s m : ℕ} (ξ val_fld_48 : Fin s → R) (N : ℕ) (Q : ArtinGaloisNs2104 R s m) : ArtinGaloisNs2104 R s m :=
  C ((∏ i, val_fld_48 i) ^ N) * aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q

def IsSuppCoeffMemPred2 : Prop := ∀ (s H m l c w₀ D : ℕ) (R : Type) [CommRing R] [Algebra K R] (Φ : PolynomialRingsLemmasNs K R s H)
  (ξ val_fld_48 : Fin s → R) (Q : ArtinGaloisNs2104 R s m),
  (∀ i, ξ i * val_fld_48 i = 1 ∧ ξ i ∈ Φ.F 1 ∧ val_fld_48 i ∈ Φ.F 1) → (∀ b ∈ Q.support, IsAbsLePred2 p l c w₀ b) →
  (∀ b, Q.coeff b ∈ Φ.F D) →
  PolynomialRingsNs1934 (wittMvpolyPolyDef_78 p) w₀ (prodDef_146 p ξ val_fld_48 (l * p ^ m) Q) ∧
    (∀ b, (prodDef_146 p ξ val_fld_48 (l * p ^ m) Q).coeff b ∈ Φ.F (D + s * c * p ^ m)) ∧
    ∀ (A : Type) [CommRing A] (f : R →+* A) (x : Fin s × Fin m → A), eval₂ f x Q =
      f (∏ i, ξ i) ^ (l * p ^ m) *
        eval₂ f (fun v => x v * f (val_fld_48 v.1) ^ p ^ ((v.2 : ℕ) + 1)) (prodDef_146 p ξ val_fld_48 (l * p ^ m) Q)

def IsSubmoduleCoeffMemPred : Prop := ∀ (s m : ℕ) (R : Type) [CommRing R] [Algebra K R] (e : Fin s → ℤ) (i₀ : Fin s) (Q : ArtinGaloisNs2104 R s m),
  (∀ N, PolynomialRingsNs1934 (wittMvpolyPolyDef_78 p) N Q → PolynomialRingsNs1934 (wittMvpolyPolyDef_78 p) N (wittSubspaceDef_594 p R m e i₀ Q)) ∧
  (∀ V : Submodule K R, (∀ b, Q.coeff b ∈ V) → ∀ b, (wittSubspaceDef_594 p R m e i₀ Q).coeff b ∈ V) ∧
  ∀ (A : Type) [CommRing A] (f : R →+* A) (v' : Fin s × Fin m → A), eval₂ f v' (wittSubspaceDef_594 p R m e i₀ Q) =
    eval₂ f (fun v => ((suppCoeffDef p 1 (fun j => v' (i₀, j)) ^ (e v.1 % (p : ℤ) ^ m).toNat *
      (if v.1 = i₀ then 1 else suppCoeffDef p 1 fun j => v' (v.1, j)) : WittVector p A)).coeff ((v.2 : ℕ) + 1)) Q

open Classical in
def sumDef_180 {s m : ℕ} (x : ENNReal) (A : (Fin s × Fin m →₀ ℕ) → Prop) : ENNReal :=
  ∑' b, if A b then x ^ Finsupp.weight (wittMvpolyPolyDef_78 p) b else 0

def IsWittSubspaceExistsPred212 : Prop := ∀ (s l : ℕ), 2 * 2 ^ l ≤ p → ∃ x : ENNReal, 0 < x ∧ x < 1 ∧ x ^ p ^ 2 ^ l = 2⁻¹ ∧
  sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ 0 ∧ sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ ⊤

def IsWittSubspaceLePred82 : Prop := ∀ (s l : ℕ) (x : ENNReal), 2 * 2 ^ l ≤ p → 0 < x → x < 1 → x ^ p ^ 2 ^ l = 2⁻¹ →
  ∀ (i : Fin s) (y : ℕ),
    2 ^ (y / 2) * sumDef_180 p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (wittSubspaceDef_192 p i) b) ≤
      4 * sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True)

def CoreArithmeticNs950 : Prop := ∀ (s l : ℕ) (x : ENNReal), 2 * 2 ^ l ≤ p → 0 < x → x < 1 → x ^ p ^ 2 ^ l = 2⁻¹ →
  ∀ (i : Fin s) (y : ℕ),
    2 ^ y * sumDef_180 p (m := 2 ^ l) x (fun b => Finsupp.weight (wittSubspaceDef_192 p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
      2 * sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True)

def IsWittSubspaceExistsPred136 : Prop := ∀ (s l : ℕ), 2 * 2 ^ l ≤ p → ∃ x : ENNReal, 0 < x ∧ x < 1 ∧ x ^ p ^ 2 ^ l = 2⁻¹ ∧
  sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ 0 ∧ sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ ⊤ ∧
  ∀ (i : Fin s) (y : ℕ),
    2 ^ (y / 2) * sumDef_180 p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (wittSubspaceDef_192 p i) b) ≤
      4 * sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True) ∧
    2 ^ y * sumDef_180 p (m := 2 ^ l) x (fun b => Finsupp.weight (wittSubspaceDef_192 p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
      2 * sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True)

def IsWittSubspaceLePred200 : Prop := ∀ (s g n₀ l c' : ℕ), 0 < s → 0 < g → 0 < n₀ → 2 * 2 ^ l ≤ p →
  100 * n₀ * (2000 * g * s ^ 3) ^ s < 2 ^ c' →
  let m := 2 ^ l; let c := 4 * c'
  ∃ w₀ : ℕ, n₀ * ((∑ᶠ (y : ℕ) (_ : c < y), {b : Fin s × Fin m →₀ ℕ | IsAbsLePred2 p l y w₀ b ∧ ¬ IsAbsLePred2 p l (y - 1) w₀ b}.ncard *
        (52 * g * s ^ 2 * y * p ^ m) ^ s) +
      ∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s), {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (wittMvpolyPolyDef_78 p) b ≤ w₀ ∧
        (l + c + ∑ i, (e i).natAbs) * p ^ m < Finsupp.weight (wittSubspaceDef_192 p i₀) b}.ncard * (52 * g * s ^ 2 * c * p ^ m) ^ s) <
    {b : Fin s × Fin m →₀ ℕ | IsAbsLePred2 p l c w₀ b}.ncard * (p ^ m + 1) ^ s

def IsWittSubspaceEqPred224 : Prop := IsWittSubspaceExistsPred136 p → IsWittSubspaceLePred200 p

def FinrankSubmoduleSumStruct4 : Prop := ∀ (U R ι : Type) [AddCommGroup U] [Module K U] [Module.Finite K U] [AddCommGroup R]
  [Module K R] [Fintype ι] (st : ι → ℕ) (f : ι → U →ₗ[K] R) (W : ι → Submodule K R), (∀ n, Module.Finite K (W n)) →
  (∀ n u, (∀ n', st n' < st n → f n' u = 0) → f n u ∈ W n) →
  ∑ n, Module.finrank K (W n) < Module.finrank K U → ∃ u ≠ 0, ∀ n, f n u = 0

def IsAbsPropPred46 {R : Type} [CommRing R] [Algebra K R] {s H g m : ℕ} {Φ : PolynomialRingsLemmasNs K R s H} {B : Type}
    [DecidableEq B] (𝒯 : WittSubspaceNs32 p K Φ g B) (η : B → Fin m → ArtinGaloisNs2104 R s m) (N : ℕ) (Q₀ : ArtinGaloisNs2104 R s m) :
    ℕ → B → ArtinGaloisNs2104 R s m
  | 0, _ => Q₀
  | n + 1, β => if h : β = 𝒯.root then Q₀ else
      wittSubspaceDef_10 (𝒯.pos β) (η β) (𝒯.E β h).M' N (IsAbsPropPred46 𝒯 η N Q₀ n (𝒯.par β))

def IsWittCoeffEqZeroPred : Prop := ∀ (s g H m N : ℕ) (B R : Type) [DecidableEq B] [CommRing R] [Algebra K R]
  (Φ : PolynomialRingsLemmasNs K R s H) (𝒯 : WittSubspaceNs32 p K Φ g B) (η : B → Fin m → ArtinGaloisNs2104 R s m),
  (∀ β (h : β ≠ 𝒯.root) (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A)
      (x : Fin s → WittVector p A), Y.coeff 0 = f (𝒯.ξ (𝒯.par β) (𝒯.pos β)) → (∀ i, (x i).coeff 0 = f (𝒯.ξ β i)) →
      (∀ j ≤ m, (wittWittMvpolyDef p K (fun o : Option (Fin s) => o.elim Y x) (𝒯.E β h).P).coeff j = 0) →
      ∀ j : Fin m, Y.coeff ((j : ℕ) + 1) = eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (η β j)) →
  ∀ (Q₀ : ArtinGaloisNs2104 R s m) (A : Type) [CommRing A] [Algebra K A] (z : 𝒯.ArtinGaloisNs1088 p K m A) (β : B),
    eval₂ z.f.toRingHom (fun v => (z.x 𝒯.root v.1).coeff ((v.2 : ℕ) + 1)) Q₀ =
      z.f (𝒯.jac β) ^ N *
        eval₂ z.f.toRingHom (fun v => (z.x β v.1).coeff ((v.2 : ℕ) + 1)) (IsAbsPropPred46 p K 𝒯 η N Q₀ (𝒯.rk β) β)

def IsWittSubspaceEqPred710 : Prop := WittSubspaceDegreeNs2 p K → IsSuppCoeffMemPred p K → IsSuppCoeffMemPred2 p K → IsSubmoduleCoeffMemPred p K →
  IsWittSubspaceLePred200 p → FinrankSubmoduleSumStruct4 K → IsWittCoeffEqZeroPred p K → WittSubspaceNs392 p K

end Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial
