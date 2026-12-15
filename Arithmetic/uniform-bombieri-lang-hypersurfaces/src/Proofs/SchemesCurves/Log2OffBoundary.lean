import Proofs.ComplexAnalytic.Log2CompactEventuallyPred2
import Proofs.ArtinGalois.HyperbolicMvpolyPolyAbs

noncomputable section

open MvPolynomial Arithmetic2.V.SchemeSetting Filter CategoryTheory AlgebraicGeometry

namespace Arithmetic2.Hyperbolic.Log2

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n N s : ℕ}

def OffBoundary (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K) (O : ValuationSubring K) : Prop :=
  ∀ b, x b ≠ 0 → (∀ i, x i / x b ∈ O) → ∃ l, 1 ≤ O.valuation (aeval x (g l) / x b ^ d)

def IsLogOn (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K) (O : ValuationSubring K) {p m : ℕ}
    (ω : PluriForm k K p m) : Prop := ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin p → K), (∀ a, c a ∈ O) ∧
  (∀ a e i, z a e i ≠ 0 ∧ (OffBoundary g d x O → O.valuation (z a e i) = 1)) ∧
    ω = ∑ a, (c a / ∏ e, ∏ i, z a e i) • (PiTensorProduct.tprod K fun e => wedgeD k p (z a e) : PluriForm k K p m)

def IsLogGeneralType (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K) (n : ℕ) : Prop := HasTrdeg k K n ∧
  ∃ (m : ℕ) (ω : Fin (n + 1) → PluriForm k K n m), IndependentRatios k n m ω ∧
    ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) → IsLogOn g d x O (ω i)

def MvpolyPolyAbsStruct4 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (Y : ArtinGaloisNs80 k K)
  (n s d e : ℕ) (g : Fin s → MvPolynomial (Fin (Y.M + 1)) k) (G : MvPolynomial (Fin (Y.M + 1)) k), 0 < n →
  HasTrdeg k K n → (∀ l, (g l).IsHomogeneous d) → (∃ l, aeval Y.x (g l) ≠ 0) → G.IsHomogeneous e → aeval Y.x G ≠ 0 →
  IsPolynomialRingsExistsPred476 {y : Space2 (Y.M + 1) | WittSubspaceNs904.IsArtinGaloisPropPred76 Y y ∧ ∃ l, aeval y (g l) ≠ 0} {y | aeval y G = 0} →
    IsLogGeneralType g d Y.x n

def LangVojtaGenerated : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y : ArtinGaloisNs80 k K)
  (n s d : ℕ) (g : Fin s → MvPolynomial (Fin (Y.M + 1)) k), 0 < n → (⊤ : IntermediateField ℚ k).FG →
  (∀ l, (g l).IsHomogeneous d) → (∃ l, aeval Y.x (g l) ≠ 0) → IsLogGeneralType g d Y.x n →
    ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e ∧ aeval Y.x G ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra k F] (T : Finset F), (⊤ : IntermediateField k F).FG →
        {y : Projectivization F (Fin (Y.M + 1) → F) | WittSubspaceNs904.IsArtinGaloisPropPred76 Y y.rep ∧ aeval y.rep G ≠ 0 ∧
          ∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → OffBoundary g d y.rep O}.Finite

def MvpolyPolyAbsStruct32 : Prop := ∀ (k : Type) [Field k] [CharZero k] [Algebra k ℂ] (N s d : ℕ)
  (G H : Set (MvPolynomial (Fin N) k)) (g : Fin s → MvPolynomial (Fin N) k), (⊤ : IntermediateField ℚ k).FG →
  (∀ f ∈ G ∪ H, ∃ e, f.IsHomogeneous e) → (∀ l, (g l).IsHomogeneous d) →
  IsPolynomialRingsExistsPred476 {y : Space2 N | y ≠ 0 ∧ (∀ f ∈ G, aeval y f = 0) ∧ ∃ l, aeval y (g l) ≠ 0} {y | ∀ h ∈ H, aeval y h = 0} →
  ∀ (F : Type) [Field F] [Algebra k F] [FiniteDimensional k F] (T : Finset F),
    {x : Projectivization F (Fin N → F) | (∀ f ∈ G, aeval x.rep f = 0) ∧ (∃ h ∈ H, aeval x.rep h ≠ 0) ∧
      ∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → OffBoundary g d x.rep O}.Finite

def IsSchemesCurvesExistsPred : Prop := ∃ R : SchemesCurvesNs936.SchemeStruct64.{0}, SchemesCurvesNs936.SchemeStruct48 R

def IdealSuppSchemeStruct : Prop := ∀ (k : Type) [Field k] [CharZero k] (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of k))
  [Smooth f] [QuasiCompact f] [IsIntegral X] (J : X.IdealSheafData), J ≠ ⊥ → ∃ t : SchemesCurvesNs936.SchemesCurvesNs174 X,
    Nonempty t.top ∧ Smooth (t.schemesCurvesDef_12 ≫ f) ∧ SchemesCurvesNs936.SchemesCurvesNs714 (J.comap t.schemesCurvesDef_12) ∧
      SchemesCurvesNs936.SchemesCurvesNs636 (SchemesCurvesNs936.idealSchemeDef_26 t.schemesCurvesDef_12 J.support)

def IsSchemePropPred18 (Y : ArtinGaloisNs80 k K) {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of k)) (η : Spec (CommRingCat.of K) ⟶ X) :
    Prop := ∃ ι : ∀ b, Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 b)) ⟶ X,
  (∀ b, IsOpenImmersion (ι b) ∧ ι b ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Y.artin_galois_eq_lem_7100 b))) ∧
    Spec.map (CommRingCat.ofHom (Y.artin_galois_eq_lem_7100 b).val.toRingHom) ≫ ι b = η) ∧ (∀ x : X, ∃ b q, (ι b).base q = x) ∧
  ∀ b c (q : PrimeSpectrum (Y.artin_galois_eq_lem_7100 b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
    (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.artin_galois_eq_lem_7100 b) ∉ q.asIdeal

def MvpolyPolySchemeStruct : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : ArtinGaloisNs80 k K) (X : Scheme.{0})
  (f : X ⟶ Spec (CommRingCat.of k)) (η : Spec (CommRingCat.of K) ⟶ X) (t : SchemesCurvesNs936.SchemesCurvesNs174 X), IsSchemePropPred18 Y f η →
    Nonempty t.top → ∃ (Y' : ArtinGaloisNs80 k K) (η' : Spec (CommRingCat.of K) ⟶ t.top), IsSchemePropPred18 Y' (t.schemesCurvesDef_12 ≫ f) η' ∧
      η' ≫ t.schemesCurvesDef_12 = η ∧ ∀ b', ∃ b, Y.artin_galois_eq_lem_7100 b ≤ Y'.artin_galois_eq_lem_7100 b'

def SchemesCurvesNs142 (Y₀ Y : ArtinGaloisNs80 k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d n : ℕ) : Prop := ∀ b,
  Algebra.Smooth k (Y.artin_galois_eq_lem_7100 b) ∧ ∃ b₀, Y₀.artin_galois_eq_lem_7100 b₀ ≤ Y.artin_galois_eq_lem_7100 b ∧ ∀ q : PrimeSpectrum (Y.artin_galois_eq_lem_7100 b), q.asIdeal.IsMaximal →
    ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin s), (∀ i, z i ∈ Y.localRing b q ∧ z i ≠ 0 ∧
        ∀ w ∈ Y.localRing b q, w * (∏ j ∈ Finset.univ.erase i, z j) / z i ∈ Y.localRing b q → w / z i ∈ Y.localRing b q) ∧
      (∀ w ∈ Y.localRing b q, ∃ c : Fin n → K, (∀ i, c i ∈ Y.localRing b q) ∧
        KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (z i)) ∧
      aeval Y₀.x (g l) ≠ 0 ∧ (∏ i, z i ^ a i) / (aeval Y₀.x (g l) / Y₀.x b₀ ^ d) ∈ Y.localRing b q ∧
        ∀ l', aeval Y₀.x (g l') / Y₀.x b₀ ^ d / ∏ i, z i ^ a i ∈ Y.localRing b q

def PolynomialRingsNs2212 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y₀ : ArtinGaloisNs80 k K) (n s d : ℕ)
  (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k), HasTrdeg k K n → (∀ l, (g l).IsHomogeneous d) →
    (∃ l, aeval Y₀.x (g l) ≠ 0) → ∃ Y, SchemesCurvesNs142 Y₀ Y g d n

def SubmoduleStruct14 : Prop := ∀ (k K W : Type) [Field k] [Field K] [Algebra k K] [AddCommGroup W] [Module K W]
  (Y : ArtinGaloisNs80 k K) (M : ∀ b, Submodule (Y.artin_galois_eq_lem_7100 b) W), (∀ b, (M b).FG) →
  (∀ b c, ∀ w ∈ M b, ∃ e : ℕ, (Y.x b / Y.x c) ^ e • w ∈ M c) → ∃ (R e : ℕ) (ν : Fin R → W),
    ∀ b, M b = Submodule.span (Y.artin_galois_eq_lem_7100 b) (Set.range fun i => (Y.x b ^ e)⁻¹ • ν i)

def MvpolyPolySubmoduleStruct8 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : ArtinGaloisNs80 k K) (s d e : ℕ)
  (g : Fin s → K) (w : K), (∀ b, w / Y.x b ^ (d + e) ∈ Submodule.span (Y.artin_galois_eq_lem_7100 b) (Set.range fun l => g l / Y.x b ^ d)) →
    ∀ᶠ t : ℕ in atTop, ∀ b, ∃ A : Fin s → MvPolynomial (Fin (Y.M + 1)) k, (∀ l, (A l).IsHomogeneous (e + t)) ∧
      Y.x b ^ t * w = ∑ l, aeval Y.x (A l) * g l

def IsSchemesCurvesPropPred58 [Algebra k ℂ] {M : ℕ} (x : Fin (M + 1) → K) (C : Pair (M + 1) n)
    (ω : Fin C.P → Derivation k K K →ₗ[K] K) (ε : Fin C.P → K) : Prop := IsMvpolyPolyIffPred36 (k := k) x C.matrix_linear_nonempty_lem_12 ∧
  ∃ (σ : Fin C.R → Fin (M + 1) → MvPolynomial (Fin (M + 1)) k) (θ : Fin C.R → Fin C.P → MvPolynomial (Fin (M + 1)) k)
    (u : Fin C.P → MvPolynomial (Fin (M + 1)) k), (∀ i l, C.field i l = map (algebraMap k ℂ) (σ i l)) ∧
    (∀ i a, C.value i a = map (algebraMap k ℂ) (θ i a)) ∧ (∀ a, C.euler a = map (algebraMap k ℂ) (u a) ∧ ε a = aeval x (u a)) ∧
      ∀ D : Derivation k K K, ∃ c : Fin C.R → K, (∀ l, ∑ i, c i * aeval x (σ i l) = D (x l)) ∧
        ∀ a, ∑ i, c i * aeval x (θ i a) = ω a D

def schemesCurvesDef_146 {P : ℕ} (ω : Fin P → Derivation k K K →ₗ[K] K) (ε : Fin P → K) (D : Fin n → Derivation k K K) :
    Fin (n + 1) → Fin P → K := Fin.cons ε fun j a => ω a (D j)

def IsMvpolyPolyPropPred116 (Y₀ Y : ArtinGaloisNs80 k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d n r : ℕ) {P : ℕ}
    (ω : Fin P → Derivation k K K →ₗ[K] K) (ε : Fin P → K) : Prop :=
  (∀ D : Fin n → Derivation k K K, LinearIndependent K D → ∃ α, mvpolyPolyMvpolyDef (schemesCurvesDef_146 ω ε D) α ≠ 0) ∧
  ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → ∀ b, (∀ i, Y.x i / Y.x b ∈ O) → ∃ z : Fin n → K,
    (∀ i, z i ≠ 0 ∧ (OffBoundary g d Y₀.x O → O.valuation (z i) = 1)) ∧ ∀ α, ∃ c ∈ O, ∀ D : Fin n → Derivation k K K,
      mvpolyPolyMvpolyDef (schemesCurvesDef_146 ω ε D) α = c * Y.x b ^ r * WittSubspaceNs904.matrixDetDerivDef D z

def MvpolyPolyStruct154 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (Y₀ Y : ArtinGaloisNs80 k K) (n s d : ℕ)
  (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k), HasTrdeg k K n → (∀ l, (g l).IsHomogeneous d) → SchemesCurvesNs142 Y₀ Y g d n →
  ∃ (C : Pair (Y.M + 1) n) (ω : _) (ε : _), IsSchemesCurvesPropPred58 Y.x C ω ε ∧ IsMvpolyPolyPropPred116 Y₀ Y g d n ((n + 1) * (C.k + 1)) ω ε ∧
    ∀ y ∈ C.tot_deg_ne_zero_lem_2, ∃ (a : Fin (Y₀.M + 1) → MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ) (c : K),
      (∀ i, (a i).IsHomogeneous e ∧ aeval Y.x (a i) = c * Y₀.x i) ∧ (fun i => aeval y (a i)) ≠ 0 ∧
        ∃ l, aeval (fun i => aeval y (a i)) (g l) ≠ 0

def IsSchemesCurvesPropPred110 {P : ℕ} (x : Fin N → K) (ω : Fin P → Derivation k K K →ₗ[K] K) (ε : Fin P → K) (ξ : Fin n → K)
    (D : Fin n → Derivation k K K) (l : Fin (n + 1) → Fin N → (Fin (n + 1) → Fin P) → k) (ζ : K) : Prop :=
  IsTranscendenceBasis k ξ ∧ (∀ i j, D j (ξ i) = if i = j then 1 else 0) ∧ ζ ≠ 0 ∧
    (∀ i, derivDef_2 (fun a α => algebraMap k K (l i a α)) x (schemesCurvesDef_146 ω ε D) = (Fin.cons 1 ξ : Fin (n + 1) → K) i * ζ) ∧
      ∀ a α, Dominates k (fun i => (Fin.cons 1 ξ : Fin (n + 1) → K) i * ζ) (x a * mvpolyPolyMvpolyDef (schemesCurvesDef_146 ω ε D) α)

def MvpolyPolyStruct400 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y₀ Y : ArtinGaloisNs80 k K)
  (n s d r P : ℕ) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (ω : Fin P → Derivation k K K →ₗ[K] K) (ε : Fin P → K),
  HasTrdeg k K n → IsMvpolyPolyPropPred116 Y₀ Y g d n r ω ε → ∃ (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K),
    IsSchemesCurvesPropPred110 Y.x ω ε ξ D l ζ ∧ ∀ (m j : ℕ) (w : K), j < m → w ≠ 0 → AbelianHeightsNs520 k Y.x ξ ((r + 1) * m) j w →
      IsLogGeneralType g d Y₀.x n

def IsMvpolyPolyPropPred78 [Algebra k ℂ] {M : ℕ} (x : Fin (M + 1) → K) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k)
    {C : Pair (M + 1) n} {Z : CombinatoricsGraphNs30 n} (u : ComplexAnalyticNs16 C Z) : Prop := PolynomialRingsNs1774 ξ t Δ Z ∧
  ∀ i, ∃ S : Polynomial (MvPolynomial (Fin n) k), u.num i = mvpolyPolyMvpolyDef_172 S ∧ mvpolyPolyDef_778 ξ t S = aeval ξ Δ * x i

def MvpolyPolyStruct334 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : ArtinGaloisNs80 k K)
  (C : Pair (Y.M + 1) n) (ω : _) (ε : _) (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K)
  (h : MvPolynomial (Fin (Y.M + 1)) k), IsSchemesCurvesPropPred58 Y.x C ω ε → IsSchemesCurvesPropPred110 Y.x ω ε ξ D l ζ → aeval Y.x h ≠ 0 →
    ∃ (t : K) (Δ : MvPolynomial (Fin n) k) (Z : CombinatoricsGraphNs30 n) (u : ComplexAnalyticNs16 C Z), IsMvpolyPolyPropPred78 Y.x ξ t Δ u ∧
      ∀ p ∈ Z.matrix_linear_nonempty_lem_12, aeval (Z.artin_galois_eq_lem_56 u.num 1 p) h ≠ 0

def MvpolyPolyStruct18 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : ArtinGaloisNs80 k K)
  (C : Pair (Y.M + 1) n) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : CombinatoricsGraphNs30 n) (u : ComplexAnalyticNs16 C Z)
  (m j : ℕ) (w : K) (δ : ℝ), IsMvpolyPolyIffPred36 (k := k) Y.x C.matrix_linear_nonempty_lem_12 → IsMvpolyPolyPropPred78 Y.x ξ t Δ u → 0 < m → (j : ℝ) ≤ (1 + δ) * m →
    w ≠ 0 → AbelianHeightsNs520 k Y.x ξ (((n + 1) * (C.k + 1) + 1) * m) j w →
      ∃ h : MvPolynomial (Fin n) ℂ, h ≠ 0 ∧ ∀ p ∈ Z.matrix_linear_nonempty_lem_12, eval p.1 h ≠ 0 → C.CoreArithmeticNs166 δ (Z.artin_galois_eq_lem_56 u.num 1 p)

def PolynomialRingsNs70 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n M : ℕ) (x : Fin (M + 1) → K)
  (C : Pair (M + 1) n) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : CombinatoricsGraphNs30 n) (u : ComplexAnalyticNs16 C Z)
  (E j r : ℕ) (S : Fin r → Polynomial (MvPolynomial (Fin n) ℂ)), IsMvpolyPolyPropPred78 x ξ t Δ u → LinearIndependent ℂ S →
  (∀ i, (S i).natDegree < Z.eqn.natDegree ∧ ∃ B : ℝ, ∀ p ∈ Z.matrix_linear_nonempty_lem_12,
    ‖abelianHeightsDef_36 (S i) p‖ ^ 2 * matrixNormSumDef (Z.artin_galois_eq_lem_56 u.num 1 p) ^ E ≤ B * (1 + matrixNormSumDef p.1) ^ j) →
  ∃ w : Fin r → K, LinearIndependent k w ∧ ∀ a, AbelianHeightsNs520 k x ξ E j (w a)

def MvpolyPolyStruct182 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : ArtinGaloisNs80 k K)
  (C : Pair (Y.M + 1) n) (ω : _) (ε : _) (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K)
  (h : MvPolynomial (Fin (Y.M + 1)) k), 0 < n → IsSchemesCurvesPropPred58 Y.x C ω ε → IsSchemesCurvesPropPred110 Y.x ω ε ξ D l ζ → aeval Y.x h ≠ 0 →
    (∀ y ∈ C.tot_deg_ne_zero_lem_2, aeval y h ≠ 0 → ∃ B, ∀ᶠ x in nhds y, C.IsDerivLePred x B) →
      ∃ (m j : ℕ) (w : K), j < m ∧ w ≠ 0 ∧ AbelianHeightsNs520 k Y.x ξ (((n + 1) * (C.k + 1) + 1) * m) j w

end Arithmetic2.Hyperbolic.Log2
