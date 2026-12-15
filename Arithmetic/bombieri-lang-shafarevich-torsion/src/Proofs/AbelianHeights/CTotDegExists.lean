import Proofs.AbelianHeights.AbelianHeightsNs558PolynomialRingsNs966
import Proofs.PolynomialRings.BPolynomialRingsStruct240
import Proofs.PolynomialRings.GeneralPositionBounded2Part2

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces SmoothHypersurfaces.EffectiveForm ProjectiveVarieties.E ProjectiveVarieties.B IntermediateField
open Filter hiding map

namespace ProjectiveVarieties.C

section CMFieldProperties
variable {N p : ℕ} {L J ι : Type} [Field L] [Fintype J] [Fintype ι]

def IsTotDegExistsPred2 (k : ℕ) (G : J → CombinatoricsGraphNs8 N L) : Prop := (∃ x, ArtinGaloisNs1088 G x) ∧ ∀ a b : CombinatoricsGraphNs8 N L, a.totalDegree ≤ k → b.totalDegree ≤ k →
  (∀ x, ArtinGaloisNs1088 G x → eval x (a * b) = 0) → (∀ x, ArtinGaloisNs1088 G x → eval x a = 0) ∨ ∀ x, ArtinGaloisNs1088 G x → eval x b = 0

def core_arithmetic_exists_of_log_surj_lem (n m e : ℕ) (G : J → CombinatoricsGraphNs8 N L) (h : Fin N × (Fin (N - (n + 1)) → J) → CombinatoricsGraphNs8 N L)
    (u u' : Fin N × (Fin (N - (n + 1)) → J)) (κ : Fin (N - (n + 1)) → Fin N) : CombinatoricsGraphNs8 N L :=
  X u'.1 ^ (e + m * (n + 1)) * h u * mvpolyPolyMvpolyDef G u'.2 κ ^ m -
      X u.1 ^ (e + m * (n + 1)) * h u' * mvpolyPolyMvpolyDef G u.2 κ ^ m

def IsDerivSumExistsPred2 (n d m e : ℕ) (G : J → CombinatoricsGraphNs8 N L) : Prop := ∃ h : Fin (n + 1) → Fin N × (Fin (N - (n + 1)) → J) → CombinatoricsGraphNs8 N L,
  (∀ i u, (h i u).IsHomogeneous (e + m * ((N - (n + 1)) * (d - 1))) ∧
    ∀ u' κ x, ArtinGaloisNs1088 G x → eval x (core_arithmetic_exists_of_log_surj_lem n m e G (h i) u u' κ) = 0) ∧ ∃ (x : Fin N → L) (u : _) (w : Fin n → Fin N → L),
    ArtinGaloisNs1088 G x ∧ (∀ a j, ∑ i, eval x (pderiv i (G j)) * w a i = 0) ∧ ∀ c : Fin (n + 1) → L, ∑ i, c i * eval x (h i u) = 0 →
      (∀ a, ∑ i, c i * ∑ j, eval x (pderiv j (h i u)) * w a j = 0) → c = 0

def IsAbelianHeightsEqPred1146 (Z : Set L) (c e : ℕ) (G : J → CombinatoricsGraphNs8 N L) : Prop := (∀ j, ArtinGaloisNs846 Z e (G j)) ∧ ∀ l, IsSumExistsPred2 Z e (artinGaloisDef_1548 c G) (X l ^ e)

def abelianHeightsDef_4 {q m : ℕ} (τ : Fin p → L) (π : (Fin m → Fin p) → L) (Ξ : Fin p × Fin q → L) (t : Fin p → Fin p → L) :
    Option (Fin p) × (Fin m → Fin p) ⊕ Fin p × Fin q → L :=
  Sum.elim (fun u => artinGaloisDef_752 (u.1.elim 1 τ * convexMeasureDef_624 π (t ∘ u.2))) fun u => artinGaloisDef_752 (Ξ u)

def CoreArithmeticNs150 (k : ℕ) {q c m : ℕ} (y : ι → L) (τ : Fin p → L) (π : (Fin m → Fin p) → L) (z : Fin q → L)
    (Ξ : Fin c → Fin p × Fin q → L) (t : Fin c → Fin p → Fin p → L) : Prop :=
  CoreArithmeticNs1474 k (fun _ : Unit => (0 : L)) (fun h => abelianHeightsDef_4 τ π (Ξ h) (t h)) (fun _ _ => 0) ∧
    CoreArithmeticNs1474 k y (fun h => Sum.elim (abelianHeightsDef_4 τ π (Ξ h) (t h)) fun u : Fin p × Fin q ⊕ Fin p × Fin q =>
      artinGaloisDef_702 ![Ξ h (u.elim id id)] (u.elim (fun u => z u.2) fun u => (z u.2)⁻¹))
      fun h => Sum.elim (fun _ => 0) fun u => (Ξ h (u.elim id id))⁻¹

def IsSumExistsPred32 (E k : ℕ) (y : ι → L) (τ : Fin p → L) : Prop := ∃ q ≤ k, ∃ c ≤ k, ∃ m ≤ k, ∃ (z : Fin q → L)
  (v : Fin q → Fin p → L) (Ξ : Fin c → Fin p × Fin q → L) (t : Fin c → Fin p → Fin p → L) (π : (Fin m → Fin p) → L),
    EffectiveForm.WittSubspaceNs64 E τ ∧ π ≠ 0 ∧ (∀ I, IsArtinGaloisExistsPred460 k y (π I)) ∧ (∀ a, τ a ≠ 0 ∧ IsArtinGaloisExistsPred460 k y (τ a)) ∧
    (∀ l, z l ≠ 0 ∧ IsArtinGaloisExistsPred460 k y (z l) ∧ EffectiveForm.ComplexAnalyticNs2 k τ (z l) (v l)) ∧ (∀ h, (∀ u, IsArtinGaloisExistsPred460 k y (Ξ h u)) ∧ ∀ a b, IsArtinGaloisExistsPred460 k y (t h a b) ∧
      ∑ j, t h j a * ∑ l, Ξ h (j, l) * (v l b / z l) = if b = a then 1 else 0) ∧ CoreArithmeticNs150 k y τ π z Ξ t

def IsAbsExistsPred196 (n k : ℕ) (G : J → CombinatoricsGraphNs8 N L) (y : ι → L) (τ : Fin p → L) : Prop := ∃ e ≤ k, ∃ (χ : CombinatoricsGraphNs8 (n + 1) L)
  (a : Option (Fin (n + 1)) → CombinatoricsGraphNs8 N L) (f : Fin N → CombinatoricsGraphNs8 (n + 1) L), χ ≠ 0 ∧ ArtinGaloisNs846 {s | EffectiveForm.Val k τ s} k χ ∧
    (∀ o, (a o).IsHomogeneous e ∧ ArtinGaloisNs846 {s | WittSubspaceNs1056 k y s} k (a o)) ∧ (∀ i, ArtinGaloisNs846 {s | WittSubspaceNs1056 k y s} k (f i)) ∧
    (∀ x t, ArtinGaloisNs1088 G x → eval x (a none) ≠ 0 → (∀ o, eval x (a (some o)) = eval x (a none) * t o) →
      eval t χ = 0 ∧ ∀ i j, x i * eval t (f j) = x j * eval t (f i)) ∧
    ∃ x t i, ArtinGaloisNs1088 G x ∧ eval x (a none) ≠ 0 ∧ (∀ o, eval x (a (some o)) = eval x (a none) * t o) ∧ eval t (f i) ≠ 0

def LogHeightFinrankCoeffStruct (n c : ℕ) (B : ℝ) [NumberField L] (I : Ideal (CombinatoricsGraphNs8 N L)) : Prop := ∃ (L' R : Type) (_ : Field L')
  (_ : NumberField L') (_ : Algebra L L') (_ : Field R) (_ : Algebra L' R) (x : Fin N → R) (t : Fin (n + 1) → R)
  (χ : CombinatoricsGraphNs8 (n + 1) L), finrank ℚ L' ≤ c ∧ BirationalCase.IsFunctionField (I.map (map (algebraMap L L'))) x ∧
    adjoin L' (Set.range t) = ⊤ ∧ χ ≠ 0 ∧ aeval t (map (algebraMap L L') χ) = 0 ∧ χ.totalDegree ≤ c ∧
      ∀ α, Height.logHeight₁ (χ.coeff α) ≤ B

end CMFieldProperties

def IsAbelianHeightsExistsPred282 (D : ArtinGaloisNs2300) (k E : ℕ) : Prop := 0 < D.a ∧ D.n + 1 ≤ D.N → (∀ j, (D.G j).IsHomogeneous D.d) →
  (∀ e ≤ k, IsProdExistsPred14 (D.N - (D.n + 1)) D.d e D.G) → IsTotDegExistsPred2 k D.G → IsDerivSumExistsPred2 D.n D.d D.a D.e D.G →
  IsAbelianHeightsEqPred1146 (artinGaloisDef_934 D.y) (D.N - (D.n + 1)) D.e D.G → ∃ p ≤ k, ∃ τ : Fin p → ℂ, IsSumExistsPred32 E k D.y τ ∧ IsAbsExistsPred196 D.n k D.G D.y τ

def IsAbelianHeightsPropPred30 (Q : ∀ (N n _d : ℕ) (k R J : Type) [Field k] [Field R] [Algebra k R] [Fintype J] (_ : J → CombinatoricsGraphNs8 N k)
    (_ : Fin N → R) (_ : Fin n → Derivation k R R), Prop) : Prop := ∀ (N n d : ℕ) (k R J : Type) [Field k] [CharZero k]
  [IsAlgClosed k] [Field R] [Algebra k R] [Fintype J] (G : J → CombinatoricsGraphNs8 N k) (x : Fin N → R) (y : Fin n → R) D,
    IsMatrixLinearExistsPred82 n d 0 0 G → IsIdealPrimeSchemeEqPred G x → UniformBounds.ArtinGaloisNs1316 y D → Q N n d k R J G x D

def IsAbelianHeightsPropPred28 {N n : ℕ} {k R J : Type} [Field k] [Field R] [Algebra k R] (d : ℕ) (G : J → CombinatoricsGraphNs8 N k) (x : Fin N → R)
    (D : Fin n → Derivation k R R) (ρ : (Fin (N - (n + 1)) → J) → R) : Prop :=
  (∀ ι ι' κ, ρ ι * aeval x (mvpolyPolyMvpolyDef G ι' κ) = ρ ι' * aeval x (mvpolyPolyMvpolyDef G ι κ)) ∧ (∃ ι, ρ ι ≠ 0) ∧ ∀ (m : ℕ) (g : R),
    UniformBounds.ArtinGaloisNs636 D m (fun _ => 1) g ↔ ∀ (O : ValuationSubring R) l ι, Over k O → x l ≠ 0 → (∀ j, x j / x l ∈ O) →
      g * (ρ ι * x l ^ (n + 1) / x l ^ ((N - (n + 1)) * (d - 1))) ^ m ∈ O

def IsSubadditiveTensorNorm : Prop := IsAbelianHeightsPropPred30 fun _ _ d _ _ _ _ _ _ _ G x D => ∃ ρ, IsAbelianHeightsPropPred28 d G x D ρ

def IsAbelianHeightsLtPred36 : Prop := IsAbelianHeightsPropPred30 fun _ n d k R _ _ _ _ _ G _ _ => ∀ m e, 0 < m → IsDerivSumExistsPred2 n d m e G → GT.GeneralType k R

def IsAbelianHeightsExistsPred140 : Prop := IsAbelianHeightsPropPred30 fun N n d k R _ _ _ _ _ G x _ => IsModel n d 0 0 (IsAbsExistsPred10 (gen G)) → ∀ (e s : ℕ) (σ : R),
  (∀ l, X l ^ e ∈ gen (artinGaloisDef_1548 (N - (n + 1)) G)) → (∀ (O : ValuationSubring R) l, Over k O → (∀ j, x j / x l ∈ O) →
    σ / x l ^ s ∈ O) → ∀ l, ∃ h : CombinatoricsGraphNs8 N k, h.IsHomogeneous (e + s) ∧ aeval x h = x l ^ e * σ

def IsAbelianHeightsLePred102 : Prop := LinearRecurrenceNatNs8 fun σ m => 0 < m ∧ IsAbelianHeightsPropPred30 fun N n d k R _ _ _ _ _ G _ _ => n ≤ σ →
  IsModel n d 0 0 (IsAbsExistsPred10 (gen G)) → GT.GeneralType k R → ∀ e, (∀ l, X l ^ e ∈ gen (artinGaloisDef_1548 (N - (n + 1)) G)) → IsDerivSumExistsPred2 n d m e G

def IsPrimeIffPred8 : Prop := IsArtinGaloisEqPred2102 fun _ _ _ _ _ _ G => ∀ c, IdealStruct78 c G → ((IsAbsExistsPred10 (gen G)).IsPrime ↔ ∀ k, IsTotDegExistsPred2 k G)

def ValAbsSumStruct : Prop := ∀ (ι K : Type) [Fintype ι] [Field K] [CharZero K] (p m : ℕ) (y : ι → K) (τ : Fin p → K)
  (π : (Fin m → Fin p) → K), AlgebraicIndependent ℚ τ →
  (∀ O : ValuationSubring K, Over ℚ O → IsMatrixLinearPropPred66 ℚ O {z | (∀ i, y i ∈ O) → O.valuation z = 1} τ π) →
    ∃ (q c : ℕ) (z : Fin q → K) (Ξ : Fin c → Fin p × Fin q → K) (t : Fin c → Fin p → Fin p → K),
      (∀ l, z l ≠ 0 ∧ z l ∈ adjoin ℚ (Set.range τ)) ∧
      (∀ h (D : Derivation ℚ K K) a, D (τ a) = ∑ j, t h j a * ∑ l, Ξ h (j, l) * (D (z l) / z l)) ∧
      ∀ O : ValuationSubring K, Over ℚ O → ∃ h, (∀ i (I : Fin m → Fin p), mvpoly_poly_eq_lem τ i * convexMeasureDef_624 π (t h ∘ I) ∈ O) ∧
        ∀ u, Ξ h u ∈ O ∧ ((∀ i, y i ∈ O) → O.valuation (z u.2) = 1 ∨ O.valuation (Ξ h u) < 1)

def ValAbsStruct12 : Prop := ∀ (ι K : Type) [Fintype ι] [Field K] [CharZero K] (p m : ℕ) (y : ι → K) (τ : Fin p → K)
  (π : (Fin m → Fin p) → K), adjoin ℚ (Set.range y) = ⊤ → AlgebraicIndependent ℚ τ → π ≠ 0 →
  (∀ O : ValuationSubring K, Over ℚ O → IsMatrixLinearPropPred66 ℚ O {z | (∀ i, y i ∈ O) → O.valuation z = 1} τ π) →
    ∀ᶠ k in atTop, ∀ E, IsSumExistsPred32 E k y τ

def AbelianHeightsStruct90 : Prop := ∀ (ι K L : Type) [Fintype ι] [Field K] [Field L] (φ : K →+* L) (E k p : ℕ) (y : ι → K)
  (τ' : Fin p → L), IsSumExistsPred32 E k (φ ∘ y) τ' ↔ ∃ τ, τ' = φ ∘ τ ∧ IsSumExistsPred32 E k y τ

def IsSumNeZeroPred14 : Prop := LinearRecurrenceNatNs8 fun σ c => 0 < c ∧ ∀ (k T p q h m : ℕ) (K : Type) [Field K] [CharZero K] (y : Fin T → K)
  (τ : Fin p → K) (π : (Fin m → Fin p) → K) (z : Fin q → K) (Ξ : Fin h → Fin p × Fin q → K)
  (t : Fin h → Fin p → Fin p → K) (w : AbsoluteValue K ℝ) (v : Fin m → Fin p → K) (matrixLinearDef_900 : Fin m → Fin q → K)
  (o : Option (Fin p)) (Λ : ℝ), k + p + q + h + m ≤ σ → (∀ l, z l ≠ 0) → CoreArithmeticNs150 k y τ π z Ξ t →
  (∀ s i a, v i a = ∑ j, t s j a * ∑ l, Ξ s (j, l) * matrixLinearDef_900 i l) → 1 ≤ Λ → (∀ i l, w (matrixLinearDef_900 i l) ≤ Λ) →
    ((∀ N : ℕ, 0 < N → 1 ≤ w N) → w (o.elim 1 τ * convexMeasureDef_624 π v) ≤ c * Λ ^ m) ∧ (IsNonarchimedean w →
      w (c * (o.elim 1 τ * convexMeasureDef_624 π v)) ≤ Λ ^ m ∧ (w c = 1 → (∀ i, w (y i) ≤ 1) → (∀ b, w b < 1 → w b * Λ ≤ 1) →
        (∀ i l, w (z l) = 1 → w (matrixLinearDef_900 i l) ≤ 1) → w (o.elim 1 τ * convexMeasureDef_624 π v) ≤ 1))

def IsLogHeightDiscrFinrankExistsPred20 : Prop := ∃ E : ℕ → ℕ, Computable E ∧ LinearRecurrenceNatNs8 fun σ c => ∀ (k T p M : ℕ) (K : Type) [Field K] [NumberField K]
  (y : Fin T → K) (τ : Fin p → K), k + p + finrank ℚ K ≤ σ → 0 < M → IsSumExistsPred32 (E σ) k y τ → (MatrixLinearNs2764 M fun O => ∀ i, y i ∈ O) →
    ∀ a, Height.logHeight₁ (τ a) ≤ c * (1 + Real.log M + Real.log |(discr K : ℝ)|)

def IsAbelianHeightsEventuallyPred : Prop := ∀ (N n d p : ℕ) (ι K R J : Type) [Fintype ι] [Field K] [CharZero K] [Field R] [Fintype J]
  [Algebra (AlgebraicClosure K) R] (φ : AlgebraicClosure K →+* ℂ) (y : ι → K) (τ : Fin p → K)
  (G : J → CombinatoricsGraphNs8 N (AlgebraicClosure K)) (x : Fin N → R), adjoin ℚ (Set.range y) = ⊤ → (∀ j, (G j).IsHomogeneous d) →
  IsIdealPrimeSchemeEqPred G x → Algebra.trdeg (AlgebraicClosure K) R = n → IsPolynomialRingsExistsPred504 n R (algebraMap K (AlgebraicClosure K) ∘ τ) →
    ∀ᶠ k in atTop, IsAbsExistsPred196 n k (complexAnalyticDef_134 φ G) (φ ∘ algebraMap K _ ∘ y) (φ ∘ algebraMap K _ ∘ τ)

def IsLogHeightFinrankLePred6 : Prop := LinearRecurrenceNatNs8 fun σ c => ∀ (N n d k T p : ℕ) (K J : Type) [Field K] [NumberField K] [Fintype J] (φ : K →+* ℂ)
  (G : J → CombinatoricsGraphNs8 N K) (y : Fin T → K) (τ : Fin p → K) (B : ℝ), N + n + k + p + finrank ℚ K ≤ σ → 1 ≤ B → IsAbelianHeightsExistsPred108 n d G →
  IsAbsExistsPred196 n k (complexAnalyticDef_134 φ G) (φ ∘ y) (φ ∘ τ) → (∀ a, Height.logHeight₁ (τ a) ≤ B) → LogHeightFinrankCoeffStruct n c (c * B) (IsAbsExistsPred10 (gen G))

def IsAbelianHeightsExistsPred66 : Prop := (∀ (N c e : ℕ) (K L J : Type) [Field K] [Field L] [Fintype J] (φ : K →+* L) (G : J → CombinatoricsGraphNs8 N K),
    (∀ Z, IsAbelianHeightsEqPred1146 Z c e G → IsAbelianHeightsEqPred1146 (φ '' Z) c e (complexAnalyticDef_134 φ G)) ∧ ∀ (O : ValuationSubring K) (Z : Set L), Z ⊆ φ '' O →
      IsAbelianHeightsEqPred1146 Z c e (complexAnalyticDef_134 φ G) → IsPolynomialRingsExistsPred106 c O G) ∧ LinearRecurrenceNatNs8 fun σ e => ∀ (N c d q M : ℕ) (K : Type) [Field K] [NumberField K]
  (G : Fin q → CombinatoricsGraphNs8 N K), N + c + d + q ≤ σ → 0 < M → (∀ j, (G j).IsHomogeneous d) → (MatrixLinearNs2764 M fun O => IsPolynomialRingsExistsPred106 c O G) →
    ∃ e' ≤ e, ∃ y : Fin e → K, IsAbelianHeightsEqPred1146 (artinGaloisDef_934 y) c e' G ∧ MatrixLinearNs2764 M fun O => ∀ i, y i ∈ O

def IsDiscrFinrankLogLePred4 : Prop := LinearRecurrenceNatNs8 fun σ c => ∀ (N n d s M : ℕ) (K : Type) [Field K] [NumberField K] (G : Fin (s + 1) → CombinatoricsGraphNs8 N K),
  N + d + s + finrank ℚ K ≤ σ → 0 < M → IsModel n d 0 0 (IsAbsExistsPred10 (gen G)) → IsAbelianHeightsExistsPred108 n d G →
  (MatrixLinearNs2764 M fun O => IsPolynomialRingsExistsPred106 (N - (n + 1)) O G) →
    LogHeightFinrankCoeffStruct n c (c * (1 + Real.log M + Real.log |(discr K : ℝ)|)) (IsAbsExistsPred10 (gen G))

def IsPrimeSpectrumIdealNormIdealExistsPred24 : Prop := LinearRecurrenceNatNs8 fun σ c => ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))) (I : Ideal (CombinatoricsGraphNs8 N K)), N + d ≤ σ → BirationalCase.ArtinGaloisNs20 n d S I → ∃ D ≤ c,
    ∃ (g : GL (Fin N) K) (t : ℕ) (G : Fin (c + 1) → CombinatoricsGraphNs8 N K), 0 < t ∧ (t : ℝ) ≤ IsMvpolyPolyCardExistsPred10 c (finrank ℚ K) |(discr K : ℝ)| ∧
      IsAbsExistsPred10 (gen G) = move g I ∧ IsModel n D 0 0 (move g I) ∧ IsAbelianHeightsExistsPred108 n D G ∧
        MatrixLinearNs2764 (t * ∏ w ∈ S, Ideal.absNorm w.asIdeal) fun O => IsPolynomialRingsExistsPred106 (N - (n + 1)) O G

def IsPrimeSpectrumPropPred12 (Q : ∀ (_c _N _n _d : ℕ) (K : Type) [Field K] [NumberField K] (_ : Finset (HeightOneSpectrum (𝓞 K))), Prop) :
    Prop := LinearRecurrenceNatNs8 fun σ c => ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K] S, N + d + finrank ℚ K ≤ σ → Q c N n d K S

def IsIdealEqPred4 : Prop := IsPrimeSpectrumPropPred12 fun c N n d K _ _ S => ∀ I : Ideal (CombinatoricsGraphNs8 N K), BirationalCase.ArtinGaloisNs20 n d S I →
  LogHeightFinrankCoeffStruct n c (c * SmoothHypersurfaces.EffectiveCase.cond_2 S) I

def IsIdealExpCardExistsPred : Prop := IsPrimeSpectrumPropPred12 fun c N n d K _ _ S => ∃ T : Finset (Ideal (CombinatoricsGraphNs8 N K)),
  (T.card : ℝ) ≤ Real.exp (c * SmoothHypersurfaces.EffectiveCase.cond_2 S) ∧ ∀ I, BirationalCase.ArtinGaloisNs20 n d S I →
    ∃ J ∈ T, BirationalCase.ArtinGaloisNs20 n d S J ∧ BirationalCase.Birational (AlgebraicClosure K) I J

def IsIdealCardLePred : Prop := IsPrimeSpectrumPropPred12 fun c N n d K _ _ S => ∀ (I : Ideal (CombinatoricsGraphNs8 N K)) (R : Type) [Field R]
  [Algebra (AlgebraicClosure K) R] (x : Fin N → R), BirationalCase.ArtinGaloisNs20 n d S I →
  BirationalCase.IsFunctionField (I.map (map (algebraMap K (AlgebraicClosure K)))) x → ENat.card (R ≃ₐ[AlgebraicClosure K] R) ≤ c

def IsDiscrFinrankCardExistsPred : Prop := LinearRecurrenceNatNs8 fun σ c => ∀ (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  (M : ℕ), finrank ℚ K ≤ σ → 0 < M → ∃ T : Finset (IntermediateField K Ω), (T.card : ℝ) ≤ (2 * M * |(discr K : ℝ)|) ^ c ∧
    ∀ L : IntermediateField K Ω, Module.rank K L ≤ σ → (∀ y ∈ L, ArtinGaloisNs1938 {(M : K)⁻¹} y) → L ∈ T

def CardStruct68 : Prop := ∀ (K Ω R : Type) [Field K] [CharZero K] [Field Ω] [Field R] [Algebra K Ω] [IsAlgClosure K Ω]
  [Algebra Ω R] [Algebra K R] [IsScalarTower K Ω R] (T : Set K) (𝓕 : Set (IntermediateField K R)) (c : ℕ)
  (𝓛 : Finset (IntermediateField K Ω)), (∀ L : IntermediateField K Ω, Module.rank K L ≤ c → (∀ y ∈ L, ArtinGaloisNs1938 T y) → L ∈ 𝓛) →
  ENat.card (R ≃ₐ[Ω] R) ≤ c → (∀ W ∈ 𝓕, UniformBounds.ArtinGaloisNs K W ∧ UniformBounds.CoreArithmeticNs184 K W ∧ adjoin Ω (W : Set R) = ⊤) →
  (∀ W ∈ 𝓕, ∀ W' ∈ 𝓕, ∀ (O : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω) (α β : R ≃+* R), (∀ t ∈ T, algebraMap K Ω t ∈ O) →
    IsCoreArithmeticLePred428 O σ → (∀ c, α (algebraMap Ω R c) = algebraMap Ω R (σ c) ∧ β (algebraMap Ω R c) = algebraMap Ω R (σ c)) →
    (∀ w ∈ W, α w = w) → (∀ w ∈ W', β w = w) → α = β) → 𝓕.encard ≤ (𝓛.card * c ^ c : ℕ)

end ProjectiveVarieties.C
