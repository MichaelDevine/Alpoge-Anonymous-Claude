import Proofs.PolynomialRings.HyperbolicChain2
import Proofs.SchemesCurves.SchemeSettingBombieriLang
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

noncomputable section

open MvPolynomial Arithmetic2.V.SchemeSetting Filter CategoryTheory AlgebraicGeometry

namespace Arithmetic2.Hyperbolic

def HyperbolicFinite : Prop := ∀ (k : Type) [Field k] [NumberField k] [Algebra k ℂ] (N : ℕ)
  (G : Set (MvPolynomial (Fin N) k)), (∀ g ∈ G, ∃ e, g.IsHomogeneous e) →
  (∀ f : ℂ → Fin N → ℂ, Differentiable ℂ f → (∀ z, f z ≠ 0 ∧ ∀ g ∈ G, aeval (f z) g = 0) →
    ∀ z w i j, f z i * f w j = f z j * f w i) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F],
    {x : Projectivization F (Fin N → F) | ∀ g ∈ G, aeval x.rep g = 0}.Finite

def AbsStruct28 : Prop := ∀ (k : Type) [Field k] [Algebra k ℂ] (V : PolynomialRingsNs1224 k) (n : ℕ), 0 < n →
  HasTrdeg k V.SchemesCurvesStruct8 n → NoEntireCurve {y : Space2 (V.M + 1) | V.IsWittSubspacePropPred52 y} →
    IsSchemesCurvesExistsPred108 k V.SchemesCurvesStruct8 n

def MvpolyPolyAbsStruct4 : Prop := ∀ (k : Type) [Field k] [Algebra k ℂ] (V : PolynomialRingsNs1224 k) (n e : ℕ)
  (G : MvPolynomial (Fin (V.M + 1)) k), 0 < n → HasTrdeg k V.SchemesCurvesStruct8 n → G.IsHomogeneous e → G ∉ V.ideal →
    IsPolynomialRingsExistsPred476 {y : Space2 (V.M + 1) | V.IsWittSubspacePropPred52 y} {y | aeval y G = 0} →
      IsSchemesCurvesExistsPred108 k V.SchemesCurvesStruct8 n

def MvpolyPolyAbsStruct2 : Prop := ∀ (F : Type) [Field F] (M : ℕ) (P : Set (Projectivization F (Fin (M + 1) → F))), P.Infinite →
  ∃ (V : PolynomialRingsNs1224 F) (h : V.M = M) (n : ℕ) (Q : Set (Projectivization F (Fin (M + 1) → F))), 0 < n ∧
    HasTrdeg F V.SchemesCurvesStruct8 n ∧ Q ⊆ P ∧ ∀ (g : MvPolynomial (Fin (M + 1)) F) (e : ℕ), g.IsHomogeneous e →
      ((∀ x ∈ Q, aeval x.rep g = 0) ↔ rename (Fin.cast (congrArg (· + 1) h.symm)) g ∈ V.ideal) ∧
        ({x ∈ Q | aeval x.rep g = 0}.Infinite → ∀ x ∈ Q, aeval x.rep g = 0) ∧ Q.Infinite

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

def ArtinGaloisNs766 (Y : ArtinGaloisNs80 k K) {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  ∃ (ι : ∀ b, Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 b)) ⟶ X) (η : Spec (CommRingCat.of K) ⟶ X),
    (∀ b, IsOpenImmersion (ι b) ∧ ι b ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Y.artin_galois_eq_lem_7100 b))) ∧
      Spec.map (CommRingCat.ofHom (Y.artin_galois_eq_lem_7100 b).val.toRingHom) ≫ ι b = η) ∧
    (∀ x : X, ∃ b q, (ι b).base q = x) ∧
    ∀ b c (q : PrimeSpectrum (Y.artin_galois_eq_lem_7100 b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
      (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.artin_galois_eq_lem_7100 b) ∉ q.asIdeal

def SchemeStruct42 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : ArtinGaloisNs80 k K),
  ∃ (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of k)), ArtinGaloisNs766 Y f

def IdealStruct44 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : ArtinGaloisNs80 k K)
  (J : ∀ b, Ideal (Y.artin_galois_eq_lem_7100 b)), (∀ b c (a : Y.artin_galois_eq_lem_7100 b), a ∈ J b → ∃ (e : ℕ) (a' : Y.artin_galois_eq_lem_7100 c), a' ∈ J c ∧
    (a' : K) = a * (Y.x b / Y.x c) ^ e) → ∃ (R e : ℕ) (g : Fin R → K) (a : ∀ b, Fin R → Y.artin_galois_eq_lem_7100 b),
      ∀ b, (∀ l, (a b l : K) = g l / Y.x b ^ e) ∧ J b = Ideal.span (Set.range (a b))

def IdealSchemeStruct10 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : ArtinGaloisNs80 k K) (X X' : Scheme.{0})
  (f : X ⟶ Spec (CommRingCat.of k)) (π : X' ⟶ X) (J : X.IdealSheafData), ArtinGaloisNs766 Y f → SchemesCurvesNs936.SchemesCurvesNs742 π J →
    Nonempty X' → ∃ Y' : ArtinGaloisNs80 k K, ArtinGaloisNs766 Y' (π ≫ f)

def SchemesCurvesNs618 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], Nonempty (ArtinGaloisNs80 k K) →
  ∃ Y : ArtinGaloisNs80 k K, ∀ b, Algebra.Smooth k (Y.artin_galois_eq_lem_7100 b)

def IsMvpolyPolyIffPred36 [Algebra k ℂ] {N : ℕ} (x : Fin N → K) (S : Set (Space2 N)) : Prop := ∀ y, y ∈ S ↔ y ≠ 0 ∧
  ∀ (G : MvPolynomial (Fin N) k) (e : ℕ), G.IsHomogeneous e → aeval x G = 0 → aeval y G = 0

def SchemesCurvesStruct32 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : ArtinGaloisNs80 k K),
  HasTrdeg k K n → (∀ b, Algebra.Smooth k (Y.artin_galois_eq_lem_7100 b)) → ∃ C : Cone (Y.M + 1) n, IsMvpolyPolyIffPred36 (k := k) Y.x C.matrix_linear_nonempty_lem_12

def Birational : Prop := ∀ (k : Type) [Field k] [Algebra k ℂ] (V : PolynomialRingsNs1224 k) (Y : ArtinGaloisNs80 k V.SchemesCurvesStruct8)
  (S : Set (Space2 (Y.M + 1))) (G : MvPolynomial (Fin (V.M + 1)) k) (g : ℕ), IsMvpolyPolyIffPred36 (k := k) Y.x S →
  G.IsHomogeneous g → G ∉ V.ideal → IsClosedNeZeroPred {y : Space2 (V.M + 1) | V.IsWittSubspacePropPred52 y} ∧
  ∃ (e e' : ℕ) (a : Fin (V.M + 1) → MvPolynomial (Fin (Y.M + 1)) k) (b : Fin (Y.M + 1) → MvPolynomial (Fin (V.M + 1)) k)
    (h : MvPolynomial (Fin (Y.M + 1)) k), 0 < e ∧ (∀ i, (b i).IsHomogeneous e) ∧ (∀ i, (a i).IsHomogeneous e') ∧
      aeval Y.x (h * aeval a G) ≠ 0 ∧ ∀ y ∈ S,
      (fun i => aeval y (a i)) ∈ insert 0 {y : Space2 (V.M + 1) | V.IsWittSubspacePropPred52 y} ∧
        ∀ l, aeval (fun i => aeval y (a i)) (b l) = aeval y h * y l

variable (k) in
def Dominates {κ : Type} (g : κ → K) (f : K) : Prop :=
  ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → ∃ j, O.valuation f ≤ O.valuation (g j)

variable (k) in
def AbelianHeightsNs520 {N : ℕ} (x : Fin N → K) (ξ : Fin n → K) (E j : ℕ) (s : K) : Prop :=
  ∀ b, Dominates k (fun i => (Fin.cons 1 ξ : Fin (n + 1) → K) i ^ j) (s * x b ^ E)

def schemesCurvesDef_514 {N : ℕ} (x : Fin N → K) (D : Fin n → Derivation k K K) : Fin (n + 1) → Fin N → K :=
  Fin.cons x fun j i => D j (x i)

def IsSchemesCurvesPropPred110 {N : ℕ} (x : Fin N → K) (ξ : Fin n → K) (D : Fin n → Derivation k K K)
    (l : Fin (n + 1) → Fin N → (Fin (n + 1) → Fin N) → k) (ζ : K) : Prop :=
  IsTranscendenceBasis k ξ ∧ (∀ i j, D j (ξ i) = if i = j then 1 else 0) ∧ ζ ≠ 0 ∧
    (∀ i, derivDef_2 (fun a α => algebraMap k K (l i a α)) x (schemesCurvesDef_514 x D) = (Fin.cons 1 ξ : Fin (n + 1) → K) i * ζ) ∧
      ∀ a α, Dominates k (fun i => (Fin.cons 1 ξ : Fin (n + 1) → K) i * ζ) (x a * mvpolyPolyMvpolyDef (schemesCurvesDef_514 x D) α)

def PolynomialRingsShiftNs : Prop := ∀ (k K ι : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype ι] (n : ℕ)
  (z : ι → K) (a : ι), HasTrdeg k K n → z a ≠ 0 → IntermediateField.adjoin k (Set.range fun i => z i / z a) = ⊤ →
  ∃ ζ : Fin (n + 1) → K, (∀ i, ζ i ∈ Submodule.span k (Set.range z)) ∧ ζ 0 ≠ 0 ∧
    IsTranscendenceBasis k (fun i : Fin n => ζ i.succ / ζ 0) ∧ ∀ i, Dominates k ζ (z i)

def SchemesCurvesStruct198 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (Y : ArtinGaloisNs80 k K),
  HasTrdeg k K n → ∃ (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K), IsSchemesCurvesPropPred110 Y.x ξ D l ζ

def SchemesCurvesStruct42 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ)
  (Y : ArtinGaloisNs80 k K) (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K), IsSchemesCurvesPropPred110 Y.x ξ D l ζ →
    ∀ (m j : ℕ) (s : K), j < m → s ≠ 0 → AbelianHeightsNs520 k Y.x ξ ((n + 2) * m) j s → IsSchemesCurvesExistsPred108 k K n

def MvpolyPolyLinIndepStruct2 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (Y : ArtinGaloisNs80 k K)
  (ξ : Fin n → K), 0 < n → IsTranscendenceBasis k ξ → (∀ E, ∃ j s, s ≠ 0 ∧ AbelianHeightsNs520 k Y.x ξ E j s) ∧
    ∃ C : ℕ, ∀ (E j i r : ℕ) (s : Fin r → K), (∀ t, AbelianHeightsNs520 k Y.x ξ E j t → t = 0) → LinearIndependent k s →
      (∀ a, AbelianHeightsNs520 k Y.x ξ E (j + i) (s a)) → r ≤ C * i * (j + i + 1) ^ (n - 1)

def mvpolyPolyDef_778 (ξ : Fin n → K) (t : K) (S : Polynomial (MvPolynomial (Fin n) k)) : K :=
  S.eval₂ (aeval ξ : MvPolynomial (Fin n) k →ₐ[k] K).toRingHom t

def MvpolyPolyIrredStruct2 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n j : ℕ) (ξ : Fin n → K) (w : K),
  AlgebraicIndependent k ξ → (Dominates k (fun i => (Fin.cons 1 ξ : Fin (n + 1) → K) i ^ j) w ↔
    ∃ Q : Polynomial (MvPolynomial (Fin n) k), Q.Monic ∧ Irreducible Q ∧ mvpolyPolyDef_778 ξ w Q = 0 ∧
      ∀ r, (Q.coeff r).totalDegree ≤ j * (Q.natDegree - r))

def mvpolyPolyMvpolyDef_172 [Algebra k ℂ] (S : Polynomial (MvPolynomial (Fin n) k)) : Polynomial (MvPolynomial (Fin n) ℂ) :=
  S.map (MvPolynomial.map (algebraMap k ℂ))

def PolynomialRingsNs1774 [Algebra k ℂ] (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : CombinatoricsGraphNs30 n) : Prop :=
  Z.matrix_linear_eq_lem_10600 = map (algebraMap k ℂ) Δ ∧ (∃ P : Polynomial (MvPolynomial (Fin n) k), Z.eqn = mvpolyPolyMvpolyDef_172 P ∧
    (∃ a b, a * P + b * P.derivative = Polynomial.C Δ) ∧ ∀ S, mvpolyPolyDef_778 ξ t S = 0 ↔ P ∣ S) ∧
      ∀ s : K, ∃ (S : Polynomial (MvPolynomial (Fin n) k)) (h : MvPolynomial (Fin n) k), h ≠ 0 ∧
        s * aeval ξ h = mvpolyPolyDef_778 ξ t S

def IsTensorLiouvilleExistsPred : Prop := ∀ (k K ι : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] [Finite ι] (n : ℕ)
  (ξ : Fin n → K) (u : ι → K), Nonempty (ArtinGaloisNs80 k K) → IsTranscendenceBasis k ξ →
    ∃ (t : K) (Δ : MvPolynomial (Fin n) k) (Z : CombinatoricsGraphNs30 n), PolynomialRingsNs1774 ξ t Δ Z ∧
      ∀ i, ∃ S : Polynomial (MvPolynomial (Fin n) k), mvpolyPolyDef_778 ξ t S = aeval ξ Δ * u i

def MvpolyPolyDerivStruct42 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (ξ : Fin n → K)
  (t : K) (Δ : MvPolynomial (Fin n) k) (Z : CombinatoricsGraphNs30 n) (D : Derivation k K K) (j : Fin n) (s : K)
  (S S' : Polynomial (MvPolynomial (Fin n) k)), PolynomialRingsNs1774 ξ t Δ Z → (∀ i, D (ξ i) = if i = j then 1 else 0) →
    mvpolyPolyDef_778 ξ t S = aeval ξ Δ * s → mvpolyPolyDef_778 ξ t S' = aeval ξ Δ * D s → ∀ U τ, Z.IsDiffOnDiffMemPred U τ → ∀ y ∈ U,
      fderiv ℂ (fun z => abelianHeightsDef_36 (mvpolyPolyMvpolyDef_172 S) (z, τ z) / eval z Z.matrix_linear_eq_lem_10600) y (convexMeasureDef_898 j) =
        abelianHeightsDef_36 (mvpolyPolyMvpolyDef_172 S') (y, τ y) / eval y Z.matrix_linear_eq_lem_10600

def MvpolyPolyNormStruct : Prop := ∀ (k K κ : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] [Fintype κ] (n : ℕ)
  (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : CombinatoricsGraphNs30 n) (F : Polynomial (MvPolynomial (Fin n) k))
  (G : κ → Polynomial (MvPolynomial (Fin n) k)), PolynomialRingsNs1774 ξ t Δ Z →
    Dominates k (fun j => mvpolyPolyDef_778 ξ t (G j)) (mvpolyPolyDef_778 ξ t F) →
      ∃ B : ℝ, ∀ p ∈ Z.matrix_linear_nonempty_lem_12, ‖abelianHeightsDef_36 (mvpolyPolyMvpolyDef_172 F) p‖ ^ 2 ≤ B * matrixNormSumDef fun j => abelianHeightsDef_36 (mvpolyPolyMvpolyDef_172 (G j)) p

def NormStruct2 : Prop := ∀ (k A ι : Type) [Field k] [Algebra k ℂ] [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] [Finite ι] (h : A) (a : ι → A) (z : A →ₐ[k] ℂ), h ≠ 0 → ∀ ε > (0 : ℝ),
    ∃ z' : A →ₐ[k] ℂ, z' h ≠ 0 ∧ ∀ i, ‖z' (a i) - z (a i)‖ < ε

def IsMvpolyPolyLinIndepLePred : Prop := ∀ (k K κ ι : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] [Fintype κ]
  [Nonempty κ] [Fintype ι] (n : ℕ) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : CombinatoricsGraphNs30 n) (c : ι → ℂ)
  (F : ι → Polynomial (MvPolynomial (Fin n) k)) (G : κ → Polynomial (MvPolynomial (Fin n) k)) (B : ℝ),
  PolynomialRingsNs1774 ξ t Δ Z → LinearIndependent k c → (∀ p ∈ Z.matrix_linear_nonempty_lem_12, ‖∑ a, c a * abelianHeightsDef_36 (mvpolyPolyMvpolyDef_172 (F a)) p‖ ^ 2 ≤
    B * matrixNormSumDef fun j => abelianHeightsDef_36 (mvpolyPolyMvpolyDef_172 (G j)) p) → ∀ a, Dominates k (fun j => mvpolyPolyDef_778 ξ t (G j)) (mvpolyPolyDef_778 ξ t (F a))

def IsMvpolyPolyPropPred78 [Algebra k ℂ] {M : ℕ} (x : Fin (M + 1) → K) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k)
    {C : Cone (M + 1) n} {Z : CombinatoricsGraphNs30 n} (u : ComplexAnalyticNs16 C Z) : Prop := PolynomialRingsNs1774 ξ t Δ Z ∧ u.e = 1 ∧
  ∀ i, ∃ S : Polynomial (MvPolynomial (Fin n) k), u.num 0 i = mvpolyPolyMvpolyDef_172 S ∧ mvpolyPolyDef_778 ξ t S = aeval ξ Δ * x i

def MvpolyPolyStruct334 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : ArtinGaloisNs80 k K)
  (C : Cone (Y.M + 1) n) (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K)
  (h : MvPolynomial (Fin (Y.M + 1)) k), IsMvpolyPolyIffPred36 (k := k) Y.x C.matrix_linear_nonempty_lem_12 → IsSchemesCurvesPropPred110 Y.x ξ D l ζ → aeval Y.x h ≠ 0 →
    ∃ (t : K) (Δ : MvPolynomial (Fin n) k) (Z : CombinatoricsGraphNs30 n) (u : ComplexAnalyticNs16 C Z), IsMvpolyPolyPropPred78 Y.x ξ t Δ u ∧
      ∀ p ∈ Z.matrix_linear_nonempty_lem_12, aeval (u.core_arithmetic_nonempty_lem p) h ≠ 0

def MvpolyPolyStruct18 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : ArtinGaloisNs80 k K)
  (C : Cone (Y.M + 1) n) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : CombinatoricsGraphNs30 n) (u : ComplexAnalyticNs16 C Z)
  (m j : ℕ) (s : K) (δ : ℝ), IsMvpolyPolyIffPred36 (k := k) Y.x C.matrix_linear_nonempty_lem_12 → IsMvpolyPolyPropPred78 Y.x ξ t Δ u → 0 < m → (j : ℝ) ≤ (1 + δ) * m →
    s ≠ 0 → AbelianHeightsNs520 k Y.x ξ ((n + 2) * m) j s →
      ∃ h : MvPolynomial (Fin n) ℂ, h ≠ 0 ∧ ∀ p ∈ Z.matrix_linear_nonempty_lem_12, eval p.1 h ≠ 0 → C.CoreArithmeticNs166 δ (u.core_arithmetic_nonempty_lem p)

def PolynomialRingsNs70 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n M : ℕ) (x : Fin (M + 1) → K)
  (C : Cone (M + 1) n) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : CombinatoricsGraphNs30 n) (u : ComplexAnalyticNs16 C Z)
  (E j r : ℕ) (S : Fin r → Polynomial (MvPolynomial (Fin n) ℂ)), IsMvpolyPolyPropPred78 x ξ t Δ u → LinearIndependent ℂ S →
  (∀ i, (S i).natDegree < Z.eqn.natDegree ∧ ∃ B : ℝ, ∀ p ∈ Z.matrix_linear_nonempty_lem_12,
    ‖abelianHeightsDef_36 (S i) p‖ ^ 2 * matrixNormSumDef (u.core_arithmetic_nonempty_lem p) ^ E ≤ B * (1 + matrixNormSumDef p.1) ^ j) →
  ∃ s : Fin r → K, LinearIndependent k s ∧ ∀ a, AbelianHeightsNs520 k x ξ E j (s a)

def MvpolyPolyStruct270 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : ArtinGaloisNs80 k K)
  (C : Cone (Y.M + 1) n) (h : MvPolynomial (Fin (Y.M + 1)) k), 0 < n → HasTrdeg k K n → IsMvpolyPolyIffPred36 (k := k) Y.x C.matrix_linear_nonempty_lem_12 →
    aeval Y.x h ≠ 0 → (∀ y ∈ C.matrix_linear_nonempty_lem_12, aeval y h ≠ 0 → ∃ D, ∀ᶠ x in nhds y, C.IsDerivLePred x D) →
      IsSchemesCurvesExistsPred108 k K n

end Arithmetic2.Hyperbolic
