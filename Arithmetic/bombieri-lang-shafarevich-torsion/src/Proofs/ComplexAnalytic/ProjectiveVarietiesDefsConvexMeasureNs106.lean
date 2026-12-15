import Proofs.MatrixLinear.ProjectiveVarietiesDefsCombinatoricsGraphNs8
import Proofs.PolynomialRings.SmoothHypersurfacesSuppAbsLe
import Proofs.ArtinGalois.SmoothHypersurfacesDefsPolynomialRingsNs10
import Proofs.MatrixLinear.CoreArithmeticNs3214SuppCoeff

noncomputable section

open MvPolynomial NumberField Topology SmoothHypersurfaces
open Filter hiding map

namespace ProjectiveVarieties

abbrev ConvexMeasureNs106 (s N : ℕ) : Type := Fin (s + 1) × Fin N

abbrev PolynomialRingsNs1434 (s N : ℕ) (A : Type) [CommRing A] : Type := MvPolynomial (ConvexMeasureNs106 s N) A

abbrev CoreArithmeticNs30 (s N d : ℕ) : Type := ↥(Finset.finsuppAntidiag (Finset.univ : Finset (Fin s × Fin N)) (s * d))

def IsMatrixSumEqPred (s N d : ℕ) : Finset (ConvexMeasureNs106 s N →₀ ℕ) :=
  (Finset.finsuppAntidiag Finset.univ ((s + 1) * d)).filter fun α => ∀ l, ∑ i, α (l, i) = d

section Defs
variable {s N p : ℕ} {A : Type} [CommRing A]

def matrixSumMatrixDef_20 (g : Matrix (Fin N) (Fin N) A) (F : PolynomialRingsNs1434 s N A) : PolynomialRingsNs1434 s N A := aeval (fun q => ∑ j, C (g q.2 j) * X (q.1, j)) F

def derivSumMatrixDef (Y : Matrix (Fin N) (Fin N) A) (F : PolynomialRingsNs1434 s N A) : PolynomialRingsNs1434 s N A :=
  ∑ l, ∑ i, ∑ j, C (Y i j) * (X (l, j) * pderiv (l, i) F)

def mvpolyPolySuppDef_76 {k : Type} [CommRing k] [Algebra k A] (D : Derivation k A A) (F : PolynomialRingsNs1434 s N A) : PolynomialRingsNs1434 s N A :=
  ∑ α ∈ F.support, monomial α (D (F.coeff α))

def mvpolyPolyMatrixDef_16 (F : PolynomialRingsNs1434 s N A) : MvPolynomial (ConvexMeasureNs106 s N →₀ ℕ) ℤ →+* A := eval₂Hom (Int.castRingHom A) fun α => F.coeff α

def matrixDerivCoeffDef_2 (I : Fin N × Fin N → ConvexMeasureNs106 s N →₀ ℕ) (F : PolynomialRingsNs1434 s N A) : Matrix (Fin N × Fin N) (Fin N × Fin N) A :=
  Matrix.of fun q r => (∑ l, X (l, r.2) * pderiv (l, r.1) F).coeff (I q)

def IsSuppSubsetPred (d : ℕ) (F : PolynomialRingsNs1434 s N A) : Prop := F.support ⊆ IsMatrixSumEqPred s N d

def mvpoly_poly_log_height_le_lem_8 (d : ℕ) (F : PolynomialRingsNs1434 s N A) : CoreArithmeticNs30 s N d → CombinatoricsGraphNs8 N A := fun β =>
  (eval₂ (C.comp C) (fun q : ConvexMeasureNs106 s N => Fin.cases (C (X q.2)) (fun l => X (l, q.2)) q.1) F :
    MvPolynomial (Fin s × Fin N) (CombinatoricsGraphNs8 N A)).coeff β.1

def idealMatrixDetDef (G : Fin (s + 1) → CombinatoricsGraphNs8 N A) : PolynomialRingsNs1434 s N A := (Matrix.of fun j l => rename (fun i => (l, i)) (G j)).det

def polyIdealPrimeDef (d : ℕ) (F : PolynomialRingsNs1434 s N A) : Ideal (CombinatoricsGraphNs8 N A) := IsAbsExistsPred10 (gen (mvpoly_poly_log_height_le_lem_8 d F))

def sumDef_518 {d : ℕ} (x : IsMatrixSumEqPred s N d → A) : PolynomialRingsNs1434 s N A := ∑ α : IsMatrixSumEqPred s N d, monomial α.1 (x α)

variable {K L : Type} [Field K] [Field L]

structure ComplexAnalyticNs74 (n d a b : ℕ) (F : PolynomialRingsNs1434 s N L) : Prop where
  pos : 0 < d
  ne : F ≠ 0
  matrix_linear_eq_zero_lem_420 : IsSuppSubsetPred d F
  alt : ∀ π : Equiv.Perm (Fin (s + 1)), rename (Prod.map π id) F = Equiv.Perm.sign π • F
  rank : Module.finrank L (Submodule.span L (Set.range (mvpoly_poly_log_height_le_lem_8 d F))) ≤ s + 1
  nice : IsSubmoduleMemPred2 n d a b (mvpoly_poly_log_height_le_lem_8 d F)
  trans : ∃ I, (matrixDerivCoeffDef_2 I F).det ≠ 0

def ArtinGaloisNs3078 (c d : ℕ) (O : ValuationSubring L) (F : PolynomialRingsNs1434 s N L) : Prop :=
  ∃ F₀ : PolynomialRingsNs1434 s N O, map O.subtype F₀ = F ∧ ConvexMeasureNs60 c (mvpoly_poly_log_height_le_lem_8 d F₀) ∧ ∃ I, IsUnit (matrixDerivCoeffDef_2 I F₀).det

def IsMvpolyPolyMvpolyExistsPred2 (c d : ℕ) (O : ValuationSubring K) (F : PolynomialRingsNs1434 s N K) : Prop :=
  ∃ (F' : PolynomialRingsNs1434 s N K) (g : GL (Fin N) (AlgebraicClosure K)), ArtinGaloisNs3078 c d O F' ∧
    map (algebraMap K (AlgebraicClosure K)) F' = matrixSumMatrixDef_20 g.val (map (algebraMap K (AlgebraicClosure K)) F)

def IsMvpolyPolyPropPred (k : Type) [Field k] [Algebra k L] (O : ValuationSubring L) (F : PolynomialRingsNs1434 s N L) (g : GL (Fin N) L)
    (I : Fin N × Fin N → ConvexMeasureNs106 s N →₀ ℕ) : Prop := (∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O) ∧
  (∀ q, (matrixSumMatrixDef_20 g.val F).coeff (I q) ∈ (algebraMap k L).range) ∧ O.valuation (matrixDerivCoeffDef_2 I (matrixSumMatrixDef_20 g.val F)).det = 1

def IsComplexAnalyticPropPred {k : Type} [Field k] [Algebra k ℂ] [Algebra k A] (δ : Fin p → Derivation k A A) (W : (A →ₐ[k] ℂ) → ℝ) :
    Prop := (∀ φ, 0 < W φ) ∧ ∀ (U : Set (Fin p → ℂ)) (Φ : (Fin p → ℂ) → A →ₐ[k] ℂ)
  (V : (Fin p → ℂ) → Matrix (Fin p) (Fin p) ℂ), IsOpen U → (∀ a, AnalyticOnNhd ℂ (fun y => Φ y a) U) →
  (∀ y ∈ U, (V y).det ≠ 0 ∧ ∀ a j, fderiv ℂ (fun y' => Φ y' a) y (Pi.single j 1) = ∑ i, V y j i * Φ y (δ i a)) →
    ContinuousOn (fun y => W (Φ y)) U ∧ ∀ y ∈ U, ∃ c > (0 : ℝ), ∀ᶠ y' in 𝓝 y, ∀ v,
      IsEuclidExpNormEventuallyPred (fun t => W (Φ (y' + t • v))) 0 (c * ‖v‖ ^ 2)

def complexAnalyticDef_88 {k : Type} [Field k] [Algebra k ℂ] [Algebra k A] (d : ℕ) (θ : ConvexMeasureNs86 N (CoreArithmeticNs30 s N d)) (F : PolynomialRingsNs1434 s N A)
    (φ : A →ₐ[k] ℂ) (D : Derivation k A A) : ComplexAnalyticStruct16 :=
  θ (complexAnalyticDef_134 (φ : A →+* ℂ) (mvpoly_poly_log_height_le_lem_8 d F)) (complexAnalyticDef_134 (φ : A →+* ℂ) (mvpoly_poly_log_height_le_lem_8 d (mvpolyPolySuppDef_76 D F)))

def IsSuppAbsLePred {k : Type} [Field k] [Algebra k ℂ] [Algebra k A] (d : ℕ) (θ : ConvexMeasureNs86 N (CoreArithmeticNs30 s N d))
    (δ : Fin p → Derivation k A A) (F : PolynomialRingsNs1434 s N A) (φ : A →ₐ[k] ℂ) : ℝ := matrixDetDef_84 fun i => complexAnalyticDef_88 d θ F φ (δ i)

def MvpolyPolyPrimeSpectrumStruct14 (c M : ℕ) [NumberField K] (F : PolynomialRingsNs1434 s N K) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (g : GL (Fin N) L), Module.finrank ℚ L ≤ c ∧
    ∀ α, PolynomialRingsNs10 (c * ((M : ℝ) * |(discr K : ℝ)|) ^ c) ((matrixSumMatrixDef_20 g.val (map (algebraMap K L) F)).coeff α)

end Defs

structure PolynomialRingsNs1714 (s N c d : ℕ) where
  t : ℕ
  φ : Fin t → MvPolynomial (ConvexMeasureNs106 s N →₀ ℕ) ℤ
  good : ∀ (L : Type) [Field L] (O : ValuationSubring L) (F : PolynomialRingsNs1434 s N L), IsSuppSubsetPred d F →
    (ArtinGaloisNs3078 c d O F ↔ (∀ α, F.coeff α ∈ O) ∧ ∃ l, O.valuation (mvpolyPolyMatrixDef_16 F (φ l)) = 1)
  arch : ∃ (B : ℝ) (e : ℕ), 0 < B ∧ ∀ (l) (F : PolynomialRingsNs1434 s N ℂ) (R : ℝ), IsSuppSubsetPred d F → 1 ≤ R → (∀ α, ‖F.coeff α‖ ≤ R) →
    ∀ x ∈ cone_2 (mvpoly_poly_log_height_le_lem_8 d F), ‖x‖ = 1 → ∃ (ι : Fin c → CoreArithmeticNs30 s N d) (κ : Fin c → Fin N),
      ‖mvpolyPolyMatrixDef_16 F (φ l)‖ ≤ B * R ^ e * ‖eval x (mvpolyPolyMvpolyDef (mvpoly_poly_log_height_le_lem_8 d F) ι κ)‖

def IsPolynomialRingsEqPred1062 : Prop := ∀ s N c d, Nonempty (PolynomialRingsNs1714 s N c d)

def IsCoeffEqPred10 : Prop := ∀ (s N : ℕ) (A : Type) [CommRing A] (F : PolynomialRingsNs1434 s N A), matrixSumMatrixDef_20 1 F = F ∧
  (∀ g h, matrixSumMatrixDef_20 h (matrixSumMatrixDef_20 g F) = matrixSumMatrixDef_20 (g * h) F) ∧ (∀ (a : A) g, matrixSumMatrixDef_20 g (C a * F) = C a * matrixSumMatrixDef_20 g F) ∧
  (∀ d, IsSuppSubsetPred d F → (∀ g, IsSuppSubsetPred d (matrixSumMatrixDef_20 g F)) ∧ (∀ (a : A) g, matrixSumMatrixDef_20 (a • g) F = C (a ^ ((s + 1) * d)) * matrixSumMatrixDef_20 g F) ∧
    derivSumMatrixDef 1 F = C (((s + 1) * d : ℕ) : A) * F ∧ sumDef_518 (fun α : IsMatrixSumEqPred s N d => F.coeff α.1) = F) ∧
  (∀ d (x : IsMatrixSumEqPred s N d → A), IsSuppSubsetPred d (sumDef_518 x) ∧ ∀ α, (sumDef_518 x).coeff α.1 = x α) ∧
  (∀ (B : Type) [CommRing B] (f : A →+* B), (∀ g, map f (matrixSumMatrixDef_20 g F) = matrixSumMatrixDef_20 (g.map f) (map f F)) ∧
    (∀ Y, map f (derivSumMatrixDef Y F) = derivSumMatrixDef (Y.map f) (map f F)) ∧ (∀ I, matrixDerivCoeffDef_2 I (map f F) = (matrixDerivCoeffDef_2 I F).map f) ∧
    (∀ φ, mvpolyPolyMatrixDef_16 (map f F) φ = f (mvpolyPolyMatrixDef_16 F φ)) ∧ ∀ d, IsSuppSubsetPred d F → IsSuppSubsetPred d (map f F)) ∧
  (∀ Y I q, (derivSumMatrixDef Y F).coeff (I q) = ∑ r, matrixDerivCoeffDef_2 I F q r * Y r.1 r.2) ∧
  (∀ (g : GL (Fin N) A) Y, derivSumMatrixDef Y (matrixSumMatrixDef_20 g.val F) = matrixSumMatrixDef_20 g.val (derivSumMatrixDef (g.val * Y * (g⁻¹).val) F)) ∧
  (∀ (S : Subring A) (g : Matrix (Fin N) (Fin N) A), (∀ α, F.coeff α ∈ S) → (∀ i j, g i j ∈ S) →
    ∀ α, (matrixSumMatrixDef_20 g F).coeff α ∈ S) ∧
  ∀ (k : Type) [CommRing k] [Algebra k A] (D : Derivation k A A), (∀ α, (mvpolyPolySuppDef_76 D F).coeff α = D (F.coeff α)) ∧
    (∀ d, IsSuppSubsetPred d F → IsSuppSubsetPred d (mvpolyPolySuppDef_76 D F)) ∧ (∀ g : Matrix (Fin N) (Fin N) A, mvpolyPolySuppDef_76 D (matrixSumMatrixDef_20 g F) =
      matrixSumMatrixDef_20 g (mvpolyPolySuppDef_76 D F) + ∑ l, ∑ i, ∑ j, C (D (g i j)) * (X (l, j) * matrixSumMatrixDef_20 g (pderiv (l, i) F))) ∧
    ∀ g : GL (Fin N) A, mvpolyPolySuppDef_76 D (matrixSumMatrixDef_20 g.val F) = matrixSumMatrixDef_20 g.val (mvpolyPolySuppDef_76 D F) + derivSumMatrixDef ((g⁻¹).val * g.val.map D) (matrixSumMatrixDef_20 g.val F)

def IsSubmoduleCoeffExistsPred : Prop := ∀ (s N d : ℕ), (∃ e : CoreArithmeticNs30 s N d → (Fin N →₀ ℕ) → ConvexMeasureNs106 s N →₀ ℕ,
    (∀ γ ∈ IsMatrixSumEqPred s N d, ∃ β α, e β α = γ) ∧
    ∀ (A : Type) [CommRing A] (F : PolynomialRingsNs1434 s N A) β α, (mvpoly_poly_log_height_le_lem_8 d F β).coeff α = F.coeff (e β α)) ∧
  ∀ (A : Type) [CommRing A] (F : PolynomialRingsNs1434 s N A), IsSuppSubsetPred d F → (∀ β, (mvpoly_poly_log_height_le_lem_8 d F β).IsHomogeneous d) ∧
    (∀ g : GL (Fin N) A, Submodule.span A (Set.range (mvpoly_poly_log_height_le_lem_8 d (matrixSumMatrixDef_20 g.val F))) =
      Submodule.span A (Set.range fun β => subst g.val (mvpoly_poly_log_height_le_lem_8 d F β))) ∧
    ∀ Y β, mvpoly_poly_log_height_le_lem_8 d (derivSumMatrixDef Y F) β - arithmeticAction Y (mvpoly_poly_log_height_le_lem_8 d F β) ∈ Submodule.span A (Set.range (mvpoly_poly_log_height_le_lem_8 d F))

def IsSubmoduleMatrixDetExistsPred6 : Prop := ∀ (s N d : ℕ) (A : Type) [CommRing A] (G : Fin (s + 1) → CombinatoricsGraphNs8 N A), (∀ j, (G j).IsHomogeneous d) →
  IsSuppSubsetPred d (idealMatrixDetDef G) ∧ (∀ π : Equiv.Perm (Fin (s + 1)), rename (Prod.map π id) (idealMatrixDetDef G) = Equiv.Perm.sign π • idealMatrixDetDef G) ∧
  (∀ β, mvpoly_poly_log_height_le_lem_8 d (idealMatrixDetDef G) β ∈ Submodule.span A (Set.range G)) ∧
  (∀ α j, (idealMatrixDetDef G).coeff α • G j ∈ Submodule.span A (Set.range (mvpoly_poly_log_height_le_lem_8 d (idealMatrixDetDef G)))) ∧
  (∀ α : Fin (s + 1) → Fin N →₀ ℕ, ∃ γ, (idealMatrixDetDef G).coeff γ = (Matrix.of fun j l => (G j).coeff (α l)).det) ∧
  (∀ M : Matrix (Fin (s + 1)) (Fin (s + 1)) A, idealMatrixDetDef (fun j => ∑ i, M j i • G i) = C M.det * idealMatrixDetDef G) ∧
  (∀ (B : Type) [CommRing B] (f : A →+* B), map f (idealMatrixDetDef G) = idealMatrixDetDef (complexAnalyticDef_134 f G)) ∧
  (∀ Y, derivSumMatrixDef Y (idealMatrixDetDef G) = ∑ j, idealMatrixDetDef (Function.update G j (arithmeticAction Y (G j)))) ∧
  ∀ (k : Type) [CommRing k] [Algebra k A] (D : Derivation k A A),
    mvpolyPolySuppDef_76 D (idealMatrixDetDef G) = ∑ j, idealMatrixDetDef (Function.update G j (coeff_abs_eq_lem_2 D (G j)))

def IsTensorLiouvilleExistsPred8 : Prop := ∀ (s N n d a b : ℕ) (L : Type) [Field L] [CharZero L] (F : PolynomialRingsNs1434 s N L), ComplexAnalyticNs74 n d a b F →
  ∃ G : Fin (s + 1) → CombinatoricsGraphNs8 N L, F = idealMatrixDetDef G ∧ ∀ f, f ∈ Submodule.span L (Set.range G) ↔ f ∈ polyIdealPrimeDef d F ∧ f.IsHomogeneous d

def IsComplexAnalyticIffPred2 : Prop := ∀ (s N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (F : PolynomialRingsNs1434 s N K),
  (ComplexAnalyticNs74 n d a b F → (∀ g : GL (Fin N) K, ComplexAnalyticNs74 n d a b (matrixSumMatrixDef_20 g.val F) ∧ polyIdealPrimeDef d (matrixSumMatrixDef_20 g.val F) = move g (polyIdealPrimeDef d F)) ∧
    (∀ u : Kˣ, ComplexAnalyticNs74 n d a b (C (u : K) * F) ∧ polyIdealPrimeDef d (C (u : K) * F) = polyIdealPrimeDef d F) ∧ ArtinGaloisNs3078 (N - (n + 1)) d ⊤ F) ∧
  ∀ (L : Type) [Field L] (φ : K →+* L), ComplexAnalyticNs74 n d a b (map φ F) ↔ ComplexAnalyticNs74 n d a b F

def IsComplexAnalyticEqPred92 : Prop := ∀ (s N n d a b : ℕ) (A E : Type) [CommRing A] [IsDomain A] [CharZero A] [Field E] [Algebra A E]
  [IsFractionRing A E] (F : PolynomialRingsNs1434 s N A), IsSuppSubsetPred d F →
    IsIdealExistsPred84 A fun _ _ φ => ComplexAnalyticNs74 n d a b (map φ F) → ComplexAnalyticNs74 n d a b (map (algebraMap A E) F)

def IsComplexAnalyticMemPred10 : Prop := ∀ (s N c d : ℕ) (L : Type) [Field L] (O : ValuationSubring L) (F : PolynomialRingsNs1434 s N L) (g : GL (Fin N) L),
  IsSuppSubsetPred d F → (∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O) → ArtinGaloisNs3078 c d O F → ArtinGaloisNs3078 c d O (matrixSumMatrixDef_20 g.val F)

def Tangent2 : Prop := ∀ (s N n d a b : ℕ) (k E : Type) [Field k] [Field E] [CharZero E] [Algebra k E] (F : PolynomialRingsNs1434 s N E)
  (D : Derivation k E E), ComplexAnalyticNs74 n d a b F → ConvexMeasureNs16 (mvpoly_poly_log_height_le_lem_8 d F) (mvpoly_poly_log_height_le_lem_8 d (mvpolyPolySuppDef_76 D F)) → ∃ Y, mvpolyPolySuppDef_76 D F = derivSumMatrixDef Y F

def IsMvpolyPolyExistsPred90 : Prop := ∀ (s N c d : ℕ) (k L : Type) [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L]
  (O : ValuationSubring L) (F : PolynomialRingsNs1434 s N L), Over k O → ArtinGaloisNs3078 c d O F → ∃ g I, IsMvpolyPolyPropPred k O F g I

def IsMvpolyPolyMatrixExistsPred160 : Prop := ∀ (s N : ℕ) (k L : Type) [Field k] [Field L] [Algebra k L] (O : ValuationSubring L)
  (F : PolynomialRingsNs1434 s N L) (g : GL (Fin N) L) (I : Fin N × Fin N → ConvexMeasureNs106 s N →₀ ℕ), IsMvpolyPolyPropPred k O F g I →
  (∀ α, F.coeff α ∈ O) → (∀ α, ∃ c : (ConvexMeasureNs106 s N →₀ ℕ) → L, (∀ β, c β ∈ O) ∧ ∀ D : Derivation k L L,
      D ((matrixSumMatrixDef_20 g.val F).coeff α) = ∑ β ∈ F.support, c β * D (F.coeff β)) ∧
    (∀ D : Derivation k L L, mvpolyPolySuppDef_76 D F = 0 → ∀ i j, D (g.val i j) = 0) ∧
    ∀ (D : Derivation k L L) Y, mvpolyPolySuppDef_76 D (matrixSumMatrixDef_20 g.val F) = derivSumMatrixDef Y (matrixSumMatrixDef_20 g.val F) → mvpolyPolySuppDef_76 D (matrixSumMatrixDef_20 g.val F) = 0

def Base : Prop := ∀ (s N c d : ℕ) (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (F : PolynomialRingsNs1434 s N K),
  ArtinGaloisNs3078 c d ⊤ (map (algebraMap K (AlgebraicClosure K)) F) →
  ∃ (p : ℕ) (τ : Fin p → K) (g : GL (Fin N) (AlgebraicClosure K)) (I : Fin N × Fin N → ConvexMeasureNs106 s N →₀ ℕ),
    AlgebraicIndependent k τ ∧ IsMvpolyPolyPropPred k ⊤ (map (algebraMap K (AlgebraicClosure K)) F) g I ∧
      ∀ D : Derivation k (AlgebraicClosure K) (AlgebraicClosure K), (∀ a, D (algebraMap K _ (τ a)) = 0) ↔
        mvpolyPolySuppDef_76 D (matrixSumMatrixDef_20 g.val (map (algebraMap K (AlgebraicClosure K)) F)) = 0

def IsComplexAnalyticExistsPred26 : Prop := ∀ (s N c d : ℕ) (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (F : PolynomialRingsNs1434 s N K)
  (𝒯 : Set (Set K)), IsSuppSubsetPred d F → 𝒯.Finite →
  (∀ T ∈ 𝒯, ∀ O : ValuationSubring K, Over k O → T ⊆ O → IsMvpolyPolyMvpolyExistsPred2 c d O F) →
    ∃ (q : ℕ) (g : Fin q → GL (Fin N) (AlgebraicClosure K)),
      (∀ j, ∃ I, IsMvpolyPolyPropPred k ⊤ (map (algebraMap K (AlgebraicClosure K)) F) (g j) I) ∧
      ∀ O : ValuationSubring (AlgebraicClosure K), Over k O → (∃ T ∈ 𝒯, T ⊆ O.comap (algebraMap K _)) → ∃ j,
        ArtinGaloisNs3078 c d O (matrixSumMatrixDef_20 (g j).val (map (algebraMap K (AlgebraicClosure K)) F)) ∧
        ∃ (q' : ℕ) (z : Fin q' → K), (∀ i, (O.comap (algebraMap K _)).valuation (z i) = 1) ∧
          ∀ α, ∃ c : Fin q' → AlgebraicClosure K, (∀ i, c i ∈ O) ∧
            ∀ D : Derivation k (AlgebraicClosure K) (AlgebraicClosure K),
              D ((matrixSumMatrixDef_20 (g j).val (map (algebraMap K (AlgebraicClosure K)) F)).coeff α) =
                ∑ i, c i * (D (algebraMap K _ (z i)) / algebraMap K _ (z i))

end ProjectiveVarieties
