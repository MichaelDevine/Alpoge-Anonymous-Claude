import Proofs.PolynomialRings.DDefsConvexMeasureNs1308
import Proofs.ArtinGalois.CoreArithmeticNs3902PolynomialRingsNs100

noncomputable section

open MvPolynomial IsLocalRing SmoothHypersurfaces IntermediateField ProjectiveVarieties.B ProjectiveVarieties.SmoothCase

namespace ProjectiveVarieties.D

def mvpolyPolyDef_276 {N : ℕ} {A : Type} [CommRing A] [IsLocalRing A] (J : Ideal (CombinatoricsGraphNs8 N A)) : Ideal (CombinatoricsGraphNs8 N A) :=
  (IsAbsExistsPred10 (J.map (map (residue A)))).comap (map (residue A))

def IsIdealPropPred8 (Q : ∀ (N _n _d _a _b : ℕ) (K : Type) [Field K] (O : ValuationSubring K) (_ : Ideal (CombinatoricsGraphNs8 N K))
    (_ : Ideal (CombinatoricsGraphNs8 N O)), Prop) : Prop := ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K)
  (I : Ideal (CombinatoricsGraphNs8 N K)), IsModel n d a b I → IsSmooth n (I.comap (map O.subtype)) → Q N n d a b K O I (I.comap (map O.subtype))

def IsIdealSubmoduleCardIffPred : Prop := ∀ (N m : ℕ) (K : Type) [Field K] (O : ValuationSubring K) (I : Ideal (CombinatoricsGraphNs8 N K)),
  (∃ G : Fin (mvpolyPolyMatrixDef_40 N m).card → CombinatoricsGraphNs8 N O, ∀ f, f ∈ Submodule.span O (Set.range G) ↔ map O.subtype f ∈ I ∧ f.IsHomogeneous m) ∧
    ∀ f : CombinatoricsGraphNs8 N K, f.IsHomogeneous m → f ∉ I → ∃ (c : K) (f₀ : CombinatoricsGraphNs8 N O), f₀.IsHomogeneous m ∧ f - C c * map O.subtype f₀ ∈ I ∧
      ∀ g : CombinatoricsGraphNs8 N O, map O.subtype g ∈ I → g.IsHomogeneous m → map (residue O) g ≠ map (residue O) f₀

def IsPrimeExistsPred : Prop := IsIdealPropPred8 fun N _ _ _ _ K _ O I J => I.IsPrime ∧ (mvpolyPolyDef_276 J).IsPrime ∧ (∀ l, X l ∉ mvpolyPolyDef_276 J) ∧ ∃ e,
  ∀ (f : CombinatoricsGraphNs8 N K) (m : ℕ), e ≤ m → f.IsHomogeneous m → f ∉ I → ∃ (c : K) (f₀ : CombinatoricsGraphNs8 N O), f₀.IsHomogeneous m ∧
    f₀ ∉ mvpolyPolyDef_276 J ∧ f - C c * map O.subtype f₀ ∈ I

def IsPolynomialRingsPropPred2 : Prop := ∀ (N : ℕ) (A k : Type) [CommRing A] [IsLocalRing A] [Field k] (φ : A →+* k) (x : Fin N → k), x ≠ 0 →
  ∃ (k' : Type) (_ : Field k') (φ' : ResidueField A →+* k') (x' : Fin N → k'), x' ≠ 0 ∧ ∀ (f : CombinatoricsGraphNs8 N A) (m : ℕ),
    f.IsHomogeneous m → eval₂ φ x f = 0 → eval₂ (φ'.comp (residue A)) x' f = 0

def IsSubmoduleIffPred30 : Prop := W.IsIdealIdealLePred4 fun D N n _ _ O J => ∀ (q : ℕ) (G : Fin q → CombinatoricsGraphNs8 N O),
  (∀ f, f ∈ Submodule.span O (Set.range G) ↔ f ∈ J ∧ f.IsHomogeneous D) → ConvexMeasureNs60 (N - (n + 1)) G ∧
    ∀ (k : Type) [Field k] (φ : ResidueField O →+* k) x, ArtinGaloisNs2186 (gen G) (φ.comp (residue O)) x → ArtinGaloisNs2186 J (φ.comp (residue O)) x

def IsIdealMemPred20 : Prop := ∀ (N n : ℕ) (k J : Type) [Field k] [Fintype J] (I : Ideal (CombinatoricsGraphNs8 N k)) (G : J → CombinatoricsGraphNs8 N k), IsSmooth n I →
  (∀ j, G j ∈ I) → ConvexMeasureNs60 (N - (n + 1)) G → (∀ (k' : Type) [Field k'] (φ : k →+* k') x, ArtinGaloisNs2186 (gen G) φ x → ArtinGaloisNs2186 I φ x) →
    IdealStruct78 (N - (n + 1)) G ∧ IsAbsExistsPred10 (gen G) = IsAbsExistsPred10 I

def IsArtinGaloisMemPred18 : Prop := IsIdealPropPred8 fun N _ _ _ _ _ _ O _ J => ∀ (q D : ℕ) (G : Fin q → CombinatoricsGraphNs8 N O),
  (∀ j, G j ∈ J ∧ (G j).IsHomogeneous D) → IsAbsExistsPred10 (gen (complexAnalyticDef_134 (residue O) G)) = IsAbsExistsPred10 (J.map (map (residue O))) → IsAbsExistsPred10 (gen G) = J

def IsArtinGaloisExistsPred102 : Prop := IsIdealPropPred8 fun N n d a b _ _ O _ J => ∀ (q : ℕ) (G : Fin q → CombinatoricsGraphNs8 N O),
  (∀ j, (G j).IsHomogeneous d) → ConvexMeasureNs60 (N - (n + 1)) G → IsAbsExistsPred10 (gen G) = J → ∃ e γ, WittSubspaceNs614 n a b e J γ

def IsIdealExistsPred20 : Prop := ∀ N d : ℕ, ∃ D, ∀ (n a b : ℕ) (K : Type) [Field K] [CharZero K] (I : Ideal (CombinatoricsGraphNs8 N K)),
  IsModel n d a b I → IsModel n D a b I ∧ ∀ O : ValuationSubring K, IsMvpolyPolyExistsPred292 n O I → GoodReduction n D a b O I

def IsMvpolyPolyMatrixIffPred12 : Prop := ∀ s N c d : ℕ, ∃ (t : ℕ) (ψ : Fin t → MvPolynomial (IsMatrixSumEqPred s N d) ℚ)
  (a : IsMatrixSumEqPred s N d → MvPolynomial ((Fin N × Fin N ⊕ Fin 1 × Fin 1) ⊕ IsMatrixSumEqPred s N d) ℚ), MvpolyPolyMvpolyStruct a ψ (matrixAbsDef_16 N 1) ∧
    ∀ (K : Type) [Field K] [CharZero K] (y : IsMatrixSumEqPred s N d → K), (∀ O, CoreArithmeticNs3170 ψ O y ↔ ArtinGaloisNs3078 c d O (sumDef_518 y)) ∧ ∀ γ,
      sumDef_518 (polynomial_rings_eq_lem_5700 a γ y) = C (γ (.inr (0, 0))) * matrixSumMatrixDef_20 (Matrix.of fun i j => γ (.inl (i, j))) (sumDef_518 y)

def IsMvpolyPolyCoeffExistsPred36 : Prop := ∀ (s N d p : ℕ) (E : Type) [Field E] [CharZero E] (x : IsMatrixSumEqPred s N d → E) (τ : Fin p → E)
  (g : GL (Fin N) (AlgebraicClosure E)) (u₀ : MvPolynomial (IsMatrixSumEqPred s N d) ℚ) (w : Fin p → MvPolynomial (IsMatrixSumEqPred s N d) ℚ),
  adjoin ℚ (Set.range x) = ⊤ → (∀ a, aeval x (w a) = aeval x u₀ * τ a) →
  (∀ α, AbelianHeightsNs112 (algebraMap E (AlgebraicClosure E) ∘ τ) ((matrixSumMatrixDef_20 g.val (map (algebraMap E _) (sumDef_518 x))).coeff α)) →
    ∃ u : MvPolynomial (IsMatrixSumEqPred s N d) ℚ, aeval x u ≠ 0 ∧ ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (v : Fin p → Ω),
      ∃ c : Finset (PolynomialRingsNs1434 s N Ω), ∀ y, ConvexMeasureNs1308 x y → aeval y (u * u₀) ≠ 0 → (∀ a, v a = aeval y (w a) / aeval y u₀) →
        ∃ h : GL (Fin N) Ω, matrixSumMatrixDef_20 h.val (sumDef_518 y) ∈ c

def IsMvpolyPolyCoeffExistsPred2 (a b : ℕ) : Prop := ∀ (s N n d t : ℕ) (E : Type) [Field E] [CharZero E] (x : IsMatrixSumEqPred s N d → E)
  (ψ : Fin t → MvPolynomial (IsMatrixSumEqPred s N d) ℚ), adjoin ℚ (Set.range x) = ⊤ → ComplexAnalyticNs74 n d a b (sumDef_518 x) →
  (∀ O, CoreArithmeticNs3170 ψ O x → ArtinGaloisNs3078 (N - (n + 1)) d O (sumDef_518 x)) → ∃ (p : ℕ) (τ : Fin p → E) (g : GL (Fin N) (AlgebraicClosure E)),
    IsFinPlaceFinrankMvpolyExistsPred x ψ τ ∧
      ∀ α, AbelianHeightsNs112 (algebraMap E (AlgebraicClosure E) ∘ τ) ((matrixSumMatrixDef_20 g.val (map (algebraMap E _) (sumDef_518 x))).coeff α)

def IsArtinGaloisExistsPred546 {s N : ℕ} {K : Type} [Field K] (n d a b : ℕ) (T : Finset K) (F : PolynomialRingsNs1434 s N K) : Prop := ComplexAnalyticNs74 n d a b F ∧
  ∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) → ∃ (u : Kˣ) (g : GL (Fin N) K), IsMatrixLinearEqPred534 n d a b O (C (u : K) * matrixSumMatrixDef_20 g.val F)

def IsArtinGaloisExistsPred118 : Prop := ∀ a b, 0 < a → IsMvpolyPolyCoeffExistsPred2 a b → ∀ (s N n d : ℕ) (K : Type) [Field K] [CharZero K] (T : Finset K),
  (⊤ : IntermediateField ℚ K).FG → ∃ c : Finset (PolynomialRingsNs1434 s N (AlgebraicClosure K)), ∀ F : PolynomialRingsNs1434 s N K, IsArtinGaloisExistsPred546 n d a b T F →
    ∃ h : GL (Fin N) (AlgebraicClosure K), matrixSumMatrixDef_20 h.val (map (algebraMap K _) F) ∈ c

def IsAbsEqPred38 : Prop := ∀ (s N n d a b : ℕ) (L : Type) [Field L] [CharZero L] (F : PolynomialRingsNs1434 s N L), ComplexAnalyticNs74 n d a b F →
  {g : GL (Fin N) L | matrixSumMatrixDef_20 g.val F = F}.Finite

def IsMatrixValExistsPred : Prop := ∀ (N e : ℕ) (L : Type) [Field L] (O : ValuationSubring L) (A : Matrix (Fin N) (Fin N) L) (c : L),
  O.valuation (e : L) = 1 → O.valuation c = 1 → A ^ e = c • (1 : Matrix _ _ L) →
  (∀ i j, O.valuation ((A - 1) i j) < 1) → ∃ ζ : L, A = ζ • (1 : Matrix _ _ L)

def IsValExistsPred76 : Prop := ∀ (s N n d a b : ℕ) (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  (T : Finset K) (F F' : PolynomialRingsNs1434 s N K) (g : GL (Fin N) Ω) (O : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω) (e : ℕ), 0 < a →
  IsArtinGaloisExistsPred546 n d a b T F → IsArtinGaloisExistsPred546 n d a b T F' → map (algebraMap K Ω) F' = matrixSumMatrixDef_20 g.val (map (algebraMap K Ω) F) →
  (∀ t ∈ T, algebraMap K Ω t ∈ O) → IsCoreArithmeticLePred428 O σ → O.valuation (e : Ω) = 1 → (g.val.map σ * (g⁻¹).val) ^ e = 1 →
    ∃ ζ : Ω, g.val.map σ = ζ • g.val

def IsMvpolyPolyExistsPred192 : Prop := ∀ (s N n d a b : ℕ) (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  (T : Finset K) (F₀ : PolynomialRingsNs1434 s N K), 0 < a → ArtinGaloisNs30 K → IsArtinGaloisExistsPred546 n d a b T F₀ → ∃ c : Finset (PolynomialRingsNs1434 s N K), ∀ F,
    IsArtinGaloisExistsPred546 n d a b T F → (∃ g : GL (Fin N) Ω, map (algebraMap K Ω) F = matrixSumMatrixDef_20 g.val (map (algebraMap K Ω) F₀)) →
      ∃ (u : Kˣ) (γ : GL (Fin N) K), C (u : K) * matrixSumMatrixDef_20 γ.val F ∈ c

def mvpolyPolyDef_294 (N d q : ℕ) (j : Fin q) : CombinatoricsGraphNs8 N (MvPolynomial (Fin q × mvpolyPolyMatrixDef_40 N d) ℚ) := mvpolyPolySumDef_66 fun α => X (j, α)

def IsMvpolyPolyIffPred40 : Prop := ∀ N c d q : ℕ, ∃ (t : ℕ) (ψ : Fin t → MvPolynomial (Fin q × mvpolyPolyMatrixDef_40 N d) ℚ)
  (a : Fin q × mvpolyPolyMatrixDef_40 N d → MvPolynomial ((Fin N × Fin N ⊕ Fin q × Fin q) ⊕ Fin q × mvpolyPolyMatrixDef_40 N d) ℚ),
  MvpolyPolyMvpolyStruct a ψ (matrixAbsDef_16 N q) ∧ (∀ j, (mvpolyPolyDef_294 N d q j).IsHomogeneous d) ∧ ∀ (K : Type) [Field K] [CharZero K],
    (∀ G : Fin q → CombinatoricsGraphNs8 N K, (∀ j, (G j).IsHomogeneous d) → ∃ y, convex_measure_eq_lem_120 (mvpolyPolyDef_294 N d q) y = G) ∧ ∀ y : _ → K,
      (∀ O, CoreArithmeticNs3170 ψ O y ↔ IsPolynomialRingsExistsPred106 c O (convex_measure_eq_lem_120 (mvpolyPolyDef_294 N d q) y)) ∧ ∀ γ j, convex_measure_eq_lem_120 (mvpolyPolyDef_294 N d q) (polynomial_rings_eq_lem_5700 a γ y) j =
        ∑ j', C (γ (.inr (j, j'))) * subst (Matrix.of fun i i' => γ (.inl (i, i'))) (convex_measure_eq_lem_120 (mvpolyPolyDef_294 N d q) y j')

def IsSubmoduleIdealIffPred {N : ℕ} {K J : Type} [Field K] (D : ℕ) (I : Ideal (CombinatoricsGraphNs8 N K)) (G : J → CombinatoricsGraphNs8 N K) : Prop :=
  ∀ f, f ∈ Submodule.span K (Set.range G) ↔ f ∈ I ∧ f.IsHomogeneous D

def IsIdealExistsPred52 : Prop := ∀ N n d : ℕ, ∃ D q : ℕ, ∀ (K : Type) [Field K] [CharZero K] (T : Finset K) (I : Ideal (CombinatoricsGraphNs8 N K)),
  CoreArithmeticNs3902.ArtinGaloisNs20 n d T I → (∀ (g : GL (Fin N) K) (G : Fin q → CombinatoricsGraphNs8 N K), IsSubmoduleIdealIffPred D (move g I) G →
    IsAbsExistsPred10 (gen G) = move g I ∧ IsAbelianHeightsExistsPred108 n D G) ∧ ∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) →
      ∃ (g : GL (Fin N) K) (G : Fin q → CombinatoricsGraphNs8 N K), IsSubmoduleIdealIffPred D (move g I) G ∧ IsPolynomialRingsExistsPred106 (N - (n + 1)) O G

def IsIdealExistsPred56 {N n : ℕ} {K : Type} [Field K] (I : Ideal (CombinatoricsGraphNs8 N K)) (χ : CombinatoricsGraphNs8 (n + 1) K) : Prop := χ ≠ 0 ∧ ∃ (R : Type)
  (_ : Field R) (_ : Algebra (AlgebraicClosure K) R) (x : Fin N → R) (t : Fin (n + 1) → R),
    BirationalCase.IsFunctionField (I.map (map (algebraMap K (AlgebraicClosure K)))) x ∧ Algebra.trdeg (AlgebraicClosure K) R = n ∧
      adjoin (AlgebraicClosure K) (Set.range t) = ⊤ ∧ aeval t (map (algebraMap K (AlgebraicClosure K)) χ) = 0

def IsMvpolyPolyExistsPred198 : Prop := IsMvpolyPolyPropPred102 fun N n d E _ ι _ _ y G => ∀ (p : ℕ) (τ : Fin p → E) (u₀ : MvPolynomial ι ℚ)
  (w : Fin p → MvPolynomial ι ℚ) (R' : Type) [Field R'] [Algebra (AlgebraicClosure E) R'] (x : Fin N → R'),
  (∀ a, aeval y (w a) = aeval y u₀ * τ a) → IsIdealPrimeSchemeEqPred (complexAnalyticDef_134 (algebraMap E (AlgebraicClosure E)) (convex_measure_eq_lem_120 G y)) x →
  Algebra.trdeg (AlgebraicClosure E) R' = n → IsPolynomialRingsExistsPred504 n R' (algebraMap E (AlgebraicClosure E) ∘ τ) →
  ∃ (u : MvPolynomial ι ℚ) (χ : CombinatoricsGraphNs8 (n + 1) (MvPolynomial (Fin p) ℚ)), aeval y u ≠ 0 ∧ ∀ (K : Type) [Field K] [CharZero K]
    (y' : ι → K), ConvexMeasureNs1308 y y' → aeval y' (u * u₀) ≠ 0 → IsAbelianHeightsExistsPred108 n d (convex_measure_eq_lem_120 G y') → IsIdealExistsPred56 (IsAbsExistsPred10 (gen (convex_measure_eq_lem_120 G y')))
      (map (aeval fun a => aeval y' (w a) / aeval y' u₀ : _ →ₐ[ℚ] K).toRingHom χ)

def IsIdealExistsPred22 : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [CharZero K] (T : Finset K), (⊤ : IntermediateField ℚ K).FG →
  ∃ c : Finset (CombinatoricsGraphNs8 (n + 1) K), ∀ I : Ideal (CombinatoricsGraphNs8 N K), CoreArithmeticNs3902.ArtinGaloisNs20 n d T I → ∃ χ ∈ c, IsIdealExistsPred56 I χ

def MatrixLinearNs1894 : Prop := ∀ (N n : ℕ) (K : Type) [Field K] (χ : CombinatoricsGraphNs8 (n + 1) K) (𝓘 : Set (Ideal (CombinatoricsGraphNs8 N K))),
  (∀ I ∈ 𝓘, IsIdealExistsPred56 I χ) → ∃ s : Finset (Ideal (CombinatoricsGraphNs8 N K)), ∀ I ∈ 𝓘, ∃ J ∈ s, J ∈ 𝓘 ∧ BirationalCase.Birational (AlgebraicClosure K) I J

def IsIdealPropPred16 {N : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] {O : ValuationSubring K} (J : Ideal (CombinatoricsGraphNs8 N O))
    (x : Fin N → R) (V : ValuationSubring R) : Prop := V.comap (algebraMap K R) = O ∧
  (∀ (f : CombinatoricsGraphNs8 N O) (m : ℕ) l, f.IsHomogeneous m → aeval x (map O.subtype f) / x l ^ m ∈ V ∧
    (V.valuation (aeval x (map O.subtype f) / x l ^ m) < 1 ↔ f ∈ mvpolyPolyDef_276 J)) ∧
  ∀ w : R, ∃ (c : K) (f g : CombinatoricsGraphNs8 N O) (m : ℕ), f.IsHomogeneous m ∧ g.IsHomogeneous m ∧ f ∉ mvpolyPolyDef_276 J ∧ g ∉ mvpolyPolyDef_276 J ∧
    w = algebraMap K R c * (aeval x (map O.subtype f) / aeval x (map O.subtype g))

def IsArtinGaloisExistsPred188 : Prop := IsIdealPropPred8 fun N _ _ _ _ K _ O I J => ∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R),
  BirationalCase.IsFunctionField I x → ∃ V, IsIdealPropPred16 J x V

def IsArtinGaloisEqPred1808 : Prop := IsIdealPropPred8 fun N n _ _ _ K _ O I J => ∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R) V
  (y : Fin n → R) (D : Fin n → Derivation K R R), BirationalCase.IsFunctionField I x → IsIdealPropPred16 J x V → UniformBounds.ArtinGaloisNs1316 y D → IsPolynomialRingsPropPred54 O V D

def IsValExistsPred74 : Prop := ∀ (n : ℕ) (K R : Type) [Field K] [CharZero K] [Field R] [Algebra K R] (O : ValuationSubring K)
  (V : Bool → ValuationSubring R) (y : Fin n → R) (D : Fin n → Derivation K R R), UniformBounds.ArtinGaloisNs1316 y D → GT.GeneralType K R →
  (∀ i, (V i).comap (algebraMap K R) = O ∧ IsPolynomialRingsPropPred54 O (V i) D ∧
    ∀ w, ∃ c, (V i).valuation w = (V i).valuation (algebraMap K R c)) → V true = V false

def ValStruct26 : Prop := ∀ (K R : Type) [Field K] [Field R] [Algebra K R] (V : ValuationSubring R) (γ : R ≃ₐ[K] R) (e : ℕ),
  (∀ w, ∃ c, V.valuation w = V.valuation (algebraMap K R c)) → IsCoreArithmeticLePred428 V γ → γ ^ e = 1 → V.valuation (e : R) = 1 → γ = 1

def IsIdealCardValMemPred : Prop := ∀ (N n d : ℕ) (K Ω R : Type) [Field K] [CharZero K] [Field Ω] [Field R] [Algebra K Ω]
  [IsAlgClosure K Ω] [Algebra Ω R] [Finite (R ≃ₐ[Ω] R)] (T : Finset K) (I I' : Ideal (CombinatoricsGraphNs8 N K)) (x x' : Fin N → R)
  (O : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω) (α β : R ≃+* R), CoreArithmeticNs3902.ArtinGaloisNs20 n d T I → CoreArithmeticNs3902.ArtinGaloisNs20 n d T I' →
  BirationalCase.IsFunctionField (I.map (map (algebraMap K Ω))) x → BirationalCase.IsFunctionField (I'.map (map (algebraMap K Ω))) x' →
  (∀ t ∈ T, algebraMap K Ω t ∈ O) → O.valuation (Nat.card (R ≃ₐ[Ω] R) : Ω) = 1 → IsCoreArithmeticLePred428 O σ →
  (∀ c, α (algebraMap Ω R c) = algebraMap Ω R (σ c) ∧ β (algebraMap Ω R c) = algebraMap Ω R (σ c)) →
  (∀ i j, α (x i / x j) = x i / x j ∧ β (x' i / x' j) = x' i / x' j) → α = β

end ProjectiveVarieties.D
