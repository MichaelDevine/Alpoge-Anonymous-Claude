import Proofs.ArtinGalois.ProjectiveVarietiesDefsMvpolyPolyPred170
import Proofs.AbelianHeights.EffectiveCaseConvexMeasureNs78
import Proofs.ArtinGalois.EffectiveFormDerivCoeffAbs

noncomputable section

open MvPolynomial SmoothHypersurfaces SmoothHypersurfaces.EffectiveForm
open Filter hiding map

namespace ProjectiveVarieties.E

section CMFieldProperties
variable {s N p : ℕ} {L J V ι : Type} [Field L] [Fintype J] [Fintype ι]

def ArtinGaloisNs846 (Z : Set L) (b : ℕ) (q : MvPolynomial V L) : Prop := q.totalDegree ≤ b ∧ ∀ α, q.coeff α ∈ Z

def IsSumExistsPred2 (Z : Set L) (b : ℕ) (H : J → CombinatoricsGraphNs8 N L) (f : CombinatoricsGraphNs8 N L) : Prop := ∃ q : J → CombinatoricsGraphNs8 N L, (∀ j, ArtinGaloisNs846 Z b (q j)) ∧ f = ∑ j, q j * H j

def artinGaloisDef_1548 (c : ℕ) (G : J → CombinatoricsGraphNs8 N L) : J ⊕ (Fin c → J) × (Fin c → Fin N) → CombinatoricsGraphNs8 N L := Sum.elim G fun u => mvpolyPolyMvpolyDef G u.1 u.2

def artinGaloisDef_934 (y : ι → L) : Set L := insert 0 (Set.range y)

def artinGaloisDef_450 (F : PolynomialRingsNs1434 s N L) (z : ConvexMeasureNs106 s N → L) : CombinatoricsGraphNs8 N L := aeval (fun q => if q.1 = 0 then X q.2 else C (z q)) F

def ArtinGaloisNs1088 (G : J → CombinatoricsGraphNs8 N L) (x : Fin N → L) : Prop := x ≠ 0 ∧ ∀ j, eval x (G j) = 0

def IsMatrixDetDerivExistsPred2 (n a b e : ℕ) (G : J → CombinatoricsGraphNs8 N L) : Prop := ∃ γ : polynomialRingsDef_1168 N n a L,
  (∀ l S, (γ l S).IsHomogeneous (e + a * (n + 1) + b)) ∧ ∀ x, ArtinGaloisNs1088 G x → (∃ l S, eval x (γ l S) ≠ 0) ∧
    ∀ w : Fin (n + 1) → Fin N → L, (∀ i j, ∑ m, eval x (pderiv m (G j)) * w i m = 0) → ∀ l l' S S',
      x l' ^ e * (∏ t, (Matrix.of fun i j => w i (S' t j)).det) * eval x (γ l S) =
        x l ^ e * (∏ t, (Matrix.of fun i j => w i (S t j)).det) * eval x (γ l' S')

def IsProdExistsPred14 (c d e : ℕ) (G : J → CombinatoricsGraphNs8 N L) : Prop := ∀ x, ArtinGaloisNs1088 G x → ∃ (ι : Fin c → J) (κ : Fin c → Fin N),
  eval x (mvpolyPolyMvpolyDef G ι κ) ≠ 0 ∧ ∀ j, IsSumExistsPred2 Set.univ (e + d)
    (Sum.elim (G ∘ ι) fun w : Fin e → Fin N => ∏ i, (X (w i) - C (x (w i)))) (G j)

def IsSumExistsPred10 (d e : ℕ) (G : J → CombinatoricsGraphNs8 N L) : Prop := (∀ l : Fin N → L, (∀ x, ArtinGaloisNs1088 G x → ∑ i, l i * x i = 0) → l = 0) ∧
  (∀ g : Fin N → CombinatoricsGraphNs8 N L, (∀ l, (g l).IsHomogeneous (e + 1)) →
    (∀ x, ArtinGaloisNs1088 G x → ∀ l l', x l' ^ e * eval x (g l) = x l ^ e * eval x (g l')) →
      ∃ f : Fin N → L, ∀ x, ArtinGaloisNs1088 G x → ∀ l, eval x (g l) = x l ^ e * ∑ i, f i * x i) ∧
  ∀ f : CombinatoricsGraphNs8 N L, f.IsHomogeneous d → (∀ x, ArtinGaloisNs1088 G x → eval x f = 0) → IsSumExistsPred2 Set.univ 0 G f

def ConvexMeasureNs14 (n d a b e : ℕ) (G : Fin (s + 1) → CombinatoricsGraphNs8 N L) : Prop := (0 < d ∧ n + 1 ≤ N) ∧ (∀ j, (G j).IsHomogeneous d) ∧
  (∀ Y, derivSumMatrixDef Y (idealMatrixDetDef G) = 0 → Y = 0) ∧ IsProdExistsPred14 (N - (n + 1)) d e G ∧ IsSumExistsPred10 d e G ∧
    ((∀ l, IsSumExistsPred2 Set.univ e (artinGaloisDef_1548 (N - (n + 1)) G) (X l ^ e)) → IsMatrixDetDerivExistsPred2 n a b e G)

def IsMatrixCoeffSumExistsPred2 (Z : Set L) (c e : ℕ) (F : PolynomialRingsNs1434 s N L) : Prop := (∀ α, F.coeff α ∈ Z) ∧ ∃ (z : Fin e → ConvexMeasureNs106 s N → L)
  (m : Fin N × Fin N → Fin e → L), (∀ t, (∀ q, z t q ∈ Z) ∧ ∀ u, m u t ∈ Z) ∧
    (∀ (Y : Matrix (Fin N) (Fin N) L) u, ∑ t, m u t * eval (z t) (derivSumMatrixDef Y F) = Y u.1 u.2) ∧
      ∀ l, IsSumExistsPred2 Z e (artinGaloisDef_1548 c fun t => artinGaloisDef_450 F (z t)) (X l ^ e)

def IsSumExistsPred76 (Z : Set L) (n a b e e' : ℕ) (G : J → CombinatoricsGraphNs8 N L) (γ : polynomialRingsDef_1168 N n a L) : Prop :=
  (∀ l S, (γ l S).IsHomogeneous (e' + a * (n + 1) + b) ∧ ArtinGaloisNs846 Z e (γ l S)) ∧ ∀ l,
    (∃ h : (Fin (N - (n + 1)) → J) × (Fin (N - (n + 1)) → Fin N) → CombinatoricsGraphNs8 N L,
      (∀ u, ArtinGaloisNs846 Z e (h u) ∧ ∀ j, IsSumExistsPred2 Z e (G ∘ u.1) (h u * G j)) ∧
        ∃ k ≤ e, IsSumExistsPred2 Z e G (X l ^ k - ∑ u, h u * mvpolyPolyMvpolyDef G u.1 u.2)) ∧
    (∃ k ≤ e, IsSumExistsPred2 Z e (Sum.elim G fun u : Fin N × _ => γ u.1 u.2) (X l ^ k)) ∧
    ∀ (ι : Fin (N - (n + 1)) → J) κ μ l₁ l₂ S S', ∃ k ≤ e, IsSumExistsPred2 Z e G (X l ^ k * rel e' γ (G ∘ ι) κ μ l₁ l₂ S S')

def CombinatoricsGraphNs4 (Z : Set L) (e : ℕ) (t : L) : Prop := ∃ a : Fin (e + 1) → L, (∀ k, a k ∈ Z) ∧ t ^ (e + 1) = ∑ k, a k * t ^ (k : ℕ)

def IsMatrixExistsPred94 (Z : Set L) (e : ℕ) (G : J → CombinatoricsGraphNs8 N L) : Prop := ∃ P P' : Matrix (Fin N) (Fin N) L, P * P' = 1 ∧
  ∀ i, (∀ j, eval (P i) (G j) = 0) ∧ ∀ j, CombinatoricsGraphNs4 Z e (P i j) ∧ CombinatoricsGraphNs4 Z e (P' i j)

def IsAbsExistsPred192 (n a b e : ℕ) (G : J → CombinatoricsGraphNs8 N L) (y : ι → L) : Prop := ∃ u, u ≠ 0 ∧ EffectiveForm.Val e y u ∧
  (∃ e' ≤ e, ∃ γ, IsSumExistsPred76 {t | EffectiveForm.Val e y (u * t)} n a b e e' G γ) ∧ IsMatrixExistsPred94 {t | EffectiveForm.Val e y (u * t)} e G

def ConvexMeasureNs1152 (e : ℕ) (F : PolynomialRingsNs1434 s N L) (y : ι → L) (τ : Fin p → L) : Prop := ∃ g g' : Matrix (Fin N) (Fin N) L, g * g' = 1 ∧
  (∀ i j, WittSubspaceNs1056 e y (g i j)) ∧ ∀ α, WittSubspaceNs1056 e τ ((matrixSumMatrixDef_20 g F).coeff α)

open Classical in
def artinGaloisDef_752 (x : L) : L := if x = 0 then 1 else x⁻¹

open Classical in
def artinGaloisDef_702 (t : Fin p → L) (x : L) : L := if t = 0 then 1 else x

def IsInjSumExistsPred (E e : ℕ) (y : ι → L) (τ : Fin p → L) : Prop := ∃ k ≤ e, ∃ q ≤ e, ∃ c ≤ e, ∃ m ≤ e, ∃ (f : Fin p → Fin k)
  (ξ : Fin k → L) (z : Fin q → L) (v : Fin q → Fin k → L) (t : Fin c → Fin q → Fin p → L) (π : (Fin m → Fin p) → L),
    EffectiveForm.WittSubspaceNs64 E ξ ∧ f.Injective ∧ τ = ξ ∘ f ∧ π ≠ 0 ∧ (∀ I, IsArtinGaloisExistsPred460 e y (π I)) ∧ (∀ i, ξ i ≠ 0 ∧ IsArtinGaloisExistsPred460 e y (ξ i)) ∧
    (∀ l, z l ≠ 0 ∧ IsArtinGaloisExistsPred460 e y (z l) ∧ EffectiveForm.ComplexAnalyticNs2 e ξ (z l) (v l) ∧ ∀ h a, IsArtinGaloisExistsPred460 e y (t h l a)) ∧
    (∀ h a i, ∑ l, t h l a * (v l i / z l) = if i = f a then 1 else 0) ∧
    CoreArithmeticNs1474 e (fun _ : Unit => (0 : L)) (fun h (u : Option (Fin p) × (Fin m → Fin q)) =>
      artinGaloisDef_752 (u.1.elim 1 τ * convexMeasureDef_624 π (t h ∘ u.2))) (fun _ _ => 0) ∧
    CoreArithmeticNs1474 e y (fun h => Sum.elim (fun u : Option (Fin p) × (Fin m → Fin q) => artinGaloisDef_752 (u.1.elim 1 τ * convexMeasureDef_624 π (t h ∘ u.2)))
      fun l : Fin q ⊕ Fin q => artinGaloisDef_702 (t h (l.elim id id)) (l.elim z fun l => (z l)⁻¹)) fun _ _ => 0

end CMFieldProperties

def IsIdealExistsPred16 : Prop := ∀ (N r : ℕ) (k : Type) [Field k] [Infinite k] (I : Ideal (CombinatoricsGraphNs8 N k)),
  (∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) →
  (∀ l : Fin (r + 1) → CombinatoricsGraphNs8 N k, (∀ i, (l i).IsHomogeneous 1) → ∃ R : CombinatoricsGraphNs8 (r + 1) k, R ≠ 0 ∧ aeval l R ∈ I) →
    ∃ l : Fin r → CombinatoricsGraphNs8 N k, (∀ i, (l i).IsHomogeneous 1) ∧
      ∀ (K : Type) [Field K] (φ : k →+* K) x, ArtinGaloisNs2186 I φ x → ∃ i, eval₂ φ x (l i) ≠ 0

def IsArtinGaloisEqZeroPred18 : Prop := ∀ (N c : ℕ) (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (ξ : Fin N → L)
  (κ : Fin c → Fin N) (G : Fin c → CombinatoricsGraphNs8 N k) (σ : L), IntermediateField.adjoin k (Set.range ξ) = ⊤ →
  (∀ j, aeval ξ (G j) = 0) → (AlgebraicIndependent k fun i : {i // i ∉ Set.range κ} => ξ i) →
  (∀ i, IsIntegral (Algebra.adjoin k (ξ '' (Set.range κ)ᶜ)) (ξ i)) → IsIntegral (Algebra.adjoin k (Set.range ξ)) σ →
    aeval ξ (mvpolyPolyMvpolyDef G id κ) * σ ∈ Algebra.adjoin k (Set.range ξ)

def IsArtinGaloisEqPred414 (Q : ∀ (N _n _a _b : ℕ) (k J : Type) [Field k] (_ : J → CombinatoricsGraphNs8 N k), Prop) : Prop :=
  ∀ (N n d a b : ℕ) (k J : Type) [Field k] [CharZero k] [Fintype J] (G : J → CombinatoricsGraphNs8 N k), (∀ j, (G j).IsHomogeneous d) →
    IsModel n d a b (IsAbsExistsPred10 (gen G)) → Q N n a b k J G

def PolynomialRingsNs22 : Prop := IsArtinGaloisEqPred414 fun N n _ _ k J _ G => ∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L) (σ : L),
  IntermediateField.adjoin k (Set.range ξ) = ⊤ → (∀ f, aeval ξ f = 0 ↔ IsSaturated (gen G) f) →
  IsIntegral (Algebra.adjoin k (Set.range ξ)) σ → ∀ (ι : Fin (N - (n + 1)) → J) κ,
    aeval ξ (mvpolyPolyMvpolyDef G ι κ) * σ ∈ Algebra.adjoin k (Set.range ξ)

def CoreArithmeticNs172 : Prop := IsArtinGaloisEqPred414 fun N n a b _ _ _ G => ∀ e, (∀ l, X l ^ e ∈ gen (artinGaloisDef_1548 (N - (n + 1)) G)) →
  ∃ γ, WittSubspaceNs614 n a b e (gen G) γ

def IsArtinGaloisEqPred2102 (Q : ∀ (N _d : ℕ) (k J : Type) [Field k] [Fintype J] (_ : J → CombinatoricsGraphNs8 N k), Prop) : Prop :=
  ∀ (N d : ℕ) (k J : Type) [Field k] [CharZero k] [IsAlgClosed k] [Fintype J] (G : J → CombinatoricsGraphNs8 N k),
    (∀ j, (G j).IsHomogeneous d) → Q N d k J G

def IsArtinGaloisIffPred110 : Prop := IsArtinGaloisEqPred2102 fun _ d _ _ _ _ G => ∀ c, IdealStruct78 c G ↔ ∀ e, IsProdExistsPred14 c d e G

def IsSubmoduleIffPred38 : Prop := IsArtinGaloisEqPred2102 fun _ d k _ _ _ G => ∀ c, IdealStruct78 c G → ((∀ e, IsSumExistsPred10 d e G) ↔ CoreArithmeticNs2844 (gen G) ∧
  IsMvpolyPolyIdealExistsPred192 (IsAbsExistsPred10 (gen G)) ∧ ∀ f ∈ IsAbsExistsPred10 (gen G), f.IsHomogeneous d → f ∈ Submodule.span k (Set.range G))

def IsArtinGaloisIffPred102 : Prop := IsArtinGaloisEqPred2102 fun N _ _ _ _ _ G => ∀ n a b e, n + 1 ≤ N → IdealStruct78 (N - (n + 1)) G →
  (IsMatrixDetDerivExistsPred2 n a b e G ↔ ∃ γ, WittSubspaceNs614 n a b e (gen G) γ)

def IsArtinGaloisIffPred82 : Prop := ∀ (s N n d a b : ℕ) (G : Fin (s + 1) → CombinatoricsGraphNs8 N ℂ), (∀ j, (G j).IsHomogeneous d) →
  (ComplexAnalyticNs74 n d a b (idealMatrixDetDef G) ↔ ∀ e, ConvexMeasureNs14 n d a b e G)

def IsArtinGaloisLePred66 : Prop := LinearRecurrenceNatNs8 fun σ c => ∀ N ≤ σ, ∀ (k J : Type) [Field k] [Fintype J] (G : J → CombinatoricsGraphNs8 N k) (d : J → ℕ),
  (∀ j, (G j).IsHomogeneous (d j) ∧ d j ≤ σ) → (∀ (K : Type) [Field K] (φ : k →+* K) x, ¬ ArtinGaloisNs2186 (gen G) φ x) →
    ∀ e ≥ c, ∀ f : CombinatoricsGraphNs8 N k, f.IsHomogeneous e → f ∈ gen G

def IsArtinGaloisSubsetPred : Prop := ∀ (s N c d e : ℕ) (K L : Type) [Field K] [Field L] (φ : K →+* L) (F : PolynomialRingsNs1434 s N K), IsSuppSubsetPred d F →
  (∀ Z, IsMatrixCoeffSumExistsPred2 Z c e F → IsMatrixCoeffSumExistsPred2 (φ '' Z) c e (map φ F)) ∧ ∀ (O : ValuationSubring K) (Z : Set L), Z ⊆ φ '' O →
    IsMatrixCoeffSumExistsPred2 Z c e (map φ F) → ArtinGaloisNs3078 c d O F

def IsInjExistsPred18 : Prop := ∀ (N n d a b e e' : ℕ) (A L J : Type) [CommRing A] [Field L] [Fintype J] (ι : A →+* L) (Z : Set L)
  (G : J → CombinatoricsGraphNs8 N A), Function.Injective ι → Z ⊆ Set.range ι → (∀ j, (G j).IsHomogeneous d) →
  (IsMatrixExistsPred94 Z e (complexAnalyticDef_134 ι G) → CoreArithmeticNs2844 (gen G)) ∧ ∀ γ, n + 1 ≤ N → IsSumExistsPred76 Z n a b e e' (complexAnalyticDef_134 ι G) γ →
    IdealStruct78 (N - (n + 1)) G ∧ ∃ γ₀, (∀ l S, map ι (γ₀ l S) = γ l S) ∧ WittSubspaceNs614 n a b e' (gen G) γ₀

def IsArtinGaloisEventuallyPred8 : Prop := ∀ (N n d a b : ℕ) (K J : Type) [Field K] [Fintype J] (G : J → CombinatoricsGraphNs8 N K), n + 1 ≤ N →
  IsMatrixLinearExistsPred82 n d a b G → ∃ (T : Set K) (e' : ℕ) (γ : polynomialRingsDef_1168 N n a K), T.Finite ∧ ∀ᶠ e in atTop, ∀ (L : Type) [Field L]
    (φ : K →+* L) (Z : Set L), φ '' T ⊆ Z → IsSumExistsPred76 Z n a b e e' (complexAnalyticDef_134 φ G) fun l S => map φ (γ l S)

end ProjectiveVarieties.E
