import Proofs.CoreArithmetic.PolynomialRingsNs1682SumEq32
import Proofs.ConvexMeasure.PolynomialRingsNs1682Deriv8
import Proofs.ArtinGalois.ArtinGaloisNs2112PolynomialRingsMem

noncomputable section

open MvPolynomial Arithmetic2.V.SchemeSetting Arithmetic2.ArtinGaloisNs2112

namespace Arithmetic2.PolynomialRingsNs1682

variable {L K : Type} [Field L] [Field K] [Algebra L K] {t p n : ℕ}

def sumDef_586 (D : Fin (p + 1) → Derivation L K K) (c : Fin t → K) (y : Fin t → Fin p → K) (r : K) : K :=
  ∑ a, c a * mvpolyPolyMvpolyDef D (Fin.cons r (y a))

def combinatorics_graph_lt_lem_2 (D : Fin (p + 1) → Derivation L K K) (c : Fin t → K) (y : Fin t → Fin p → K) : K :=
  ∑ a, mvpolyPolyMvpolyDef D (Fin.cons (c a) (y a))

def CoreArithmeticNs2582 (ω : ⋀[K]^p Ω[K⁄L]) : Prop := ∀ O : ValuationSubring K, (∀ a : L, algebraMap L K a ∈ O) → IsSumProdExistsPred2 O ω

def HasValue (X : ArtinGaloisNs80 L K) (r : K) (y : Fin (X.M + 1) → L) (v : L) : Prop :=
  ∃ (G H : MvPolynomial (Fin (X.M + 1)) L) (e : ℕ), G.IsHomogeneous e ∧ H.IsHomogeneous e ∧ aeval y H ≠ 0 ∧
    r = aeval X.x G / aeval X.x H ∧ v = aeval y G / aeval y H

def IdealPrimeValStruct : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (n : ℕ) (T : Finset K),
  Nonempty (ArtinGaloisNs80 L K) → HasTrdeg L K n → ∃ X : ArtinGaloisNs80 L K, IsArtinGaloisEqPred2 X ∧ ∀ b (q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)),
    q.asIdeal.IsMaximal → ∃ z : Fin n → K, (∀ i, z i ∈ X.localRing b q) ∧
      (∀ w ∈ X.localRing b q, ∃ c : Fin n → K, (∀ i, c i ∈ X.localRing b q) ∧
        KaehlerDifferential.D L K w = ∑ i, c i • KaehlerDifferential.D L K (z i)) ∧
      ∀ O : ValuationSubring K, X.localRing b q ⊆ O → (∀ i, O.valuation (z i) = 1) → ∀ a ∈ T, a ∈ O

def PolynomialRingsNs504 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : ArtinGaloisNs80 ℂ K) (n : ℕ), HasTrdeg ℂ K n → IsArtinGaloisEqPred2 X →
  ∃ (s r : ℕ) (G : Fin s → MvPolynomial (Fin (X.M + 1)) ℂ), n + 1 + r = X.M + 1 ∧ (∀ j, ∃ e, (G j).IsHomogeneous e) ∧
    (∀ y, IsArtinGaloisPropPred76 X y ↔ y ≠ 0 ∧ ∀ j, eval y (G j) = 0) ∧ ∀ y, IsArtinGaloisPropPred76 X y → ∃ μ : Fin r → Fin s,
      LinearIndependent ℂ (fun a i => eval y (pderiv i (G (μ a)))) ∧
        ∃ h, eval y h ≠ 0 ∧ ∀ j, h * G j ∈ Ideal.span (Set.range fun a => G (μ a))

def MvpolyPolyStruct206 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (p : ℕ),
  (∀ ω : ⋀[K]^p Ω[K⁄L], ∃ (t : ℕ) (c : Fin t → K) (y : _), ω = sum_eq_lem_32 L c y) ∧ ∀ (t t' : ℕ) (c : Fin t → K)
    (y : Fin t → Fin p → K) (c' : Fin t' → K) (y' : Fin t' → Fin p → K),
    (sum_eq_lem_32 L c y = sum_eq_lem_32 L c' y' → ∀ D : Fin p → Derivation L K K, ∑ a, c a * mvpolyPolyMvpolyDef D (y a) = ∑ a, c' a * mvpolyPolyMvpolyDef D (y' a)) ∧
    ∀ (n : ℕ) (D : Fin n → Derivation L K K) (z : Fin n → K), TorusFourierNs6 D z → (∀ J : Fin p → Fin n, Function.Injective J →
      ∑ a, c a * mvpolyPolyMvpolyDef (D ∘ J) (y a) = ∑ a, c' a * mvpolyPolyMvpolyDef (D ∘ J) (y' a)) → sum_eq_lem_32 L c y = sum_eq_lem_32 L c' y'

def Dual : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (n : ℕ) (z : Fin n → K),
  (IsTranscendenceBasis L z → ∃ D : Fin n → Derivation L K K, TorusFourierNs6 D z) ∧ ∀ (X : ArtinGaloisNs80 L K) b
    (q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)), HasTrdeg L K n → (∀ w ∈ X.localRing b q, ∃ c : Fin n → K,
      (∀ i, c i ∈ X.localRing b q) ∧ KaehlerDifferential.D L K w = ∑ i, c i • KaehlerDifferential.D L K (z i)) →
      ∃ D : Fin n → Derivation L K K, TorusFourierNs6 D z ∧ ∀ p ≤ q, ∀ i, ∀ w ∈ X.localRing b p, D i w ∈ X.localRing b p

def SumStruct176 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (p t : ℕ)
  (D : Fin (p + 1) → Derivation L K K) (c : Fin t → K) (y : Fin t → Fin p → K) (r : K),
  (∀ (t' : ℕ) (c' : Fin t' → K) (y' : _), sum_eq_lem_32 L c y = sum_eq_lem_32 L c' y' → sumDef_586 D c y r = sumDef_586 D c' y' r) ∧
  ∀ (D' : Fin (p + 1) → Derivation L K K) (z : Fin (p + 1) → K), TorusFourierNs6 D' z →
    sumDef_586 D' c y r = ∑ l, D' l r * sumDef_586 D' c y (z l) ∧ sumDef_586 D c y r = mvpolyPolyMvpolyDef D z * sumDef_586 D' c y r ∧
      combinatorics_graph_lt_lem_2 D c y = mvpolyPolyMvpolyDef D z * combinatorics_graph_lt_lem_2 D' c y

def SumStruct164 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (p t : ℕ) (D : Fin (p + 1) → Derivation L K K)
  (z : Fin (p + 1) → K) (c : Fin t → K) (y : Fin t → Fin p → K), TorusFourierNs6 D z →
    ∑ l, D l (sumDef_586 D c y (z l)) = combinatorics_graph_lt_lem_2 D c y

def IsMatrixLinearExistsPred6 : Prop := ∀ (L K L' K' : Type) [Field L] [Field K] [Algebra L K] [Field L'] [Field K'] [Algebra L' K']
  (φ : K →+* K') (p t t' : ℕ) (c : Fin t → K) (y : Fin t → Fin p → K) (c' : Fin t' → K) (y' : Fin t' → Fin p → K),
  (∀ a : L, φ (algebraMap L K a) ∈ Set.range (algebraMap L' K')) → sum_eq_lem_32 L c y = sum_eq_lem_32 L c' y' →
    sum_eq_lem_32 L' (φ ∘ c) (fun a => φ ∘ y a) = sum_eq_lem_32 L' (φ ∘ c') fun a => φ ∘ y' a

def CoreArithmeticNs144 : Prop := ∀ (L K L' K' : Type) [Field L] [Field K] [Algebra L K] [Field L'] [Field K'] [Algebra L' K']
  (φ : K →+* K') (n : ℕ) (D : Fin n → Derivation L K K) (z : Fin n → K) (D' : Derivation L' K' K') (w : K),
  (∀ a : L, φ (algebraMap L K a) ∈ Set.range (algebraMap L' K')) → TorusFourierNs6 D z → D' (φ w) = ∑ i, φ (D i w) * D' (φ (z i))

def WittSubspaceNs378 : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (E : IntermediateField L K),
  Nonempty (ArtinGaloisNs80 L K) → Nonempty (E →+* ℂ)

def MatrixLinearStruct176 : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (n : ℕ) (τ : Fin n → K),
  Nonempty (ArtinGaloisNs80 L K) → IsTranscendenceBasis L τ → ∃ (K' : Type) (_ : Field K') (_ : Algebra ℂ K') (φ : K →+* K'),
    (∀ a : L, φ (algebraMap L K a) = algebraMap ℂ K' (algebraMap L ℂ a)) ∧ Nonempty (ArtinGaloisNs80 ℂ K') ∧
      IsTranscendenceBasis ℂ (φ ∘ τ)

def PolynomialRingsStruct194 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (p t : ℕ) (O : ValuationSubring K)
  (D : Fin (p + 1) → Derivation L K K) (z : Fin (p + 1) → K) (c : Fin t → K) (y : Fin t → Fin p → K) (i : Fin (p + 1)),
  TorusFourierNs6 D z → (∀ a, ∀ w ∈ O, D a w ∈ O) → IsValExistsPred2 O (z i) → IsSumProdExistsPred2 O (sum_eq_lem_32 L c y) →
    sumDef_586 D c y (z i) ∈ O ∧ ∀ l, z i * sumDef_586 D c y (z l) ∈ O

def MatrixLinearNs30 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (p : ℕ) (O O' : ValuationSubring K) (π : K)
  (ω : ⋀[K]^(p + 1) Ω[K⁄L]), IsValExistsPred2 O π → IsSumProdExistsPred2 O' ω → ∃ (t t' : ℕ) (g : Fin t → K) (u : Fin t → Fin p → K)
    (g' : Fin t' → K) (u' : Fin t' → Fin (p + 1) → K), (∀ a, g a ∈ O' ∧ ∀ i, O.valuation (u a i) = 1) ∧
      (∀ a, g' a ∈ O' ∧ ∀ i, O.valuation (u' a i) = 1) ∧ ω = sum_eq_lem_32 L (fun a => g a / (π * ∏ i, u a i))
        (fun a => Fin.cons π (u a)) + sum_eq_lem_32 L (fun a => g' a / ∏ i, u' a i) u'

def SurjValStruct : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ArtinGaloisNs80 L K) (n : ℕ)
  (O : ValuationSubring K) (D : Fin (n + 1) → Derivation L K K) (z : Fin (n + 1) → O) (i : Fin (n + 1))
  (hD : ∀ a, ∀ w ∈ O, D a w ∈ O), HasTrdeg L K (n + 1) → PolynomialRingsTransportNs2 X O → TorusFourierNs6 D (fun l => (z l : K)) →
  ArtinGaloisNs2620 O (z i) → ∃ (κ : Type) (_ : Field κ) (_ : Algebra L κ) (φ : O →+* κ) (D' : Fin n → Derivation L κ κ),
    Function.Surjective φ ∧ (∀ w, φ w = 0 ↔ O.valuation (w : K) < 1) ∧
    (∀ (a : L) h, φ ⟨algebraMap L K a, h⟩ = algebraMap L κ a) ∧ Nonempty (ArtinGaloisNs80 L κ) ∧ HasTrdeg L κ n ∧
    TorusFourierNs6 D' (fun a => φ (z (i.succAbove a))) ∧ ∀ a (w : O), D' a (φ w) = φ ⟨D (i.succAbove a) w, hD _ _ w.2⟩

def PolynomialRingsStruct252 (p : ℕ) : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (t : ℕ) (c : Fin t → K) (y : Fin t → Fin p → K)
  (D : Fin (p + 1) → Derivation ℂ K K) (z : Fin (p + 1) → K), Nonempty (ArtinGaloisNs80 ℂ K) → HasTrdeg ℂ K (p + 1) →
    CoreArithmeticNs2582 (sum_eq_lem_32 ℂ c y) → TorusFourierNs6 D z → combinatorics_graph_lt_lem_2 D c y = 0

def CoreArithmeticNs2216 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : ArtinGaloisNs80 ℂ K) (p t : ℕ) (O : ValuationSubring K)
  (D : Fin (p + 2) → Derivation ℂ K K) (z : Fin (p + 2) → K) (c : Fin t → K) (y : Fin t → Fin (p + 1) → K)
  (i : Fin (p + 2)), PolynomialRingsStruct252 p → HasTrdeg ℂ K (p + 2) → PolynomialRingsTransportNs2 X O → TorusFourierNs6 D z → (∀ l, z l ∈ O) →
    (∀ a, ∀ w ∈ O, D a w ∈ O) → ArtinGaloisNs2620 O (z i) → CoreArithmeticNs2582 (sum_eq_lem_32 ℂ c y) → combinatorics_graph_lt_lem_2 D c y ∈ O

def MatrixLinearNs102 (X : ArtinGaloisNs80 L K) (c : Fin t → K) (y : Fin t → Fin p → K) : Prop :=
  ∀ b (q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)), q.asIdeal.IsMaximal → ∃ (z : Fin (p + 1) → K) (D : _), TorusFourierNs6 (L := L) D z ∧
    (∀ l, z l ∈ X.localRing b q ∧ ∀ w ∈ X.localRing b q, D l w ∈ X.localRing b q) ∧ combinatorics_graph_lt_lem_2 D c y ∈ X.localRing b q ∧
      ∀ l, sumDef_586 D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i ∈ X.localRing b q

def Bounded2 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (p t : ℕ) (c : Fin t → K) (y : Fin t → Fin p → K),
  (∀ p', p = p' + 1 → PolynomialRingsStruct252 p') → Nonempty (ArtinGaloisNs80 ℂ K) → HasTrdeg ℂ K (p + 1) → CoreArithmeticNs2582 (sum_eq_lem_32 ℂ c y) →
    ∃ X : ArtinGaloisNs80 ℂ K, IsArtinGaloisEqPred2 X ∧ MatrixLinearNs102 X c y

def SchemesCurvesNs258 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : ArtinGaloisNs80 L K) (y : Fin (X.M + 1) → L) b,
  IsArtinGaloisPropPred76 X y → y b ≠ 0 → ∃ (q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)) (ev : core_arithmetic_eq_lem_236 q →ₐ[L] L), q.asIdeal.IsMaximal ∧
    ∀ r v, HasValue X r y v ↔ ∃ h : r ∈ core_arithmetic_eq_lem_236 q, ev ⟨r, h⟩ = v

def CoreArithmeticNs3364 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : ArtinGaloisNs80 L K) (y : Fin (X.M + 1) → L) (c : L),
  c ≠ 0 → (IsArtinGaloisPropPred76 X y → IsArtinGaloisPropPred76 X (c • y)) ∧ ∀ r v, HasValue X r y v → HasValue X r (c • y) v

def MvpolyPolyStruct362 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : ArtinGaloisNs80 ℂ K),
  (∀ (G : MvPolynomial (Fin (X.M + 1)) ℂ) (e : ℕ), G.IsHomogeneous e → (∀ y, IsArtinGaloisPropPred76 X y → aeval y G = 0) →
    aeval X.x G = 0) ∧ ∀ T : Finset K, ∃ y, IsArtinGaloisPropPred76 X y ∧ ∀ r ∈ T, ∃ v, HasValue X r y v

structure IsChart [Algebra ℂ K] (X : ArtinGaloisNs80 ℂ K) (b : Fin (X.M + 1)) (D : Fin n → Derivation ℂ K K) (z : Fin n → K)
    (U : Set (Fin n → ℂ)) (W : Set (Fin (X.M + 1) → ℂ)) (ψ : (Fin n → ℂ) → Fin (X.M + 1) → ℂ) : Prop where
  dual : TorusFourierNs6 D z
  isOpen : IsOpen U ∧ IsOpen W
  smooth : ContDiffOn ℂ 1 ψ U
  point : ∀ w ∈ U, IsArtinGaloisPropPred76 X (ψ w) ∧ ψ w b = 1 ∧ ψ w ∈ W
  combinatorics_graph_eq_lem_462 : ∀ y ∈ W, IsArtinGaloisPropPred76 X y → y b = 1 → ∃ w ∈ U, ψ w = y
  compact : ∀ C ⊆ W, IsCompact C → IsCompact {w ∈ U | ψ w ∈ C}
  value : ∀ w ∈ U, ∀ i, HasValue X (z i) (ψ w) (w i)
  deriv : ∀ w ∈ U, ∀ i l, HasValue X (D i (X.x l / X.x b)) (ψ w) (fderiv ℂ ψ w (Pi.single i 1) l)

def IsArtinGaloisExistsPred468 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : ArtinGaloisNs80 ℂ K) (n : ℕ) b (y : Fin (X.M + 1) → ℂ)
  (D : Fin n → Derivation ℂ K K) (z : Fin n → K) (T : Finset K), HasTrdeg ℂ K n → IsArtinGaloisEqPred2 X → IsArtinGaloisPropPred76 X y →
  y b = 1 → TorusFourierNs6 D z → (∀ i, ∃ v, HasValue X (z i) y v) → (∀ i l, ∃ v, HasValue X (D i (X.x l / X.x b)) y v) →
  (∀ r ∈ T, ∃ v, HasValue X r y v) →
    ∃ U W ψ, IsChart X b D z U W ψ ∧ y ∈ W ∧ ∀ r ∈ T, ∀ w ∈ U, ∃ v, HasValue X r (ψ w) v

def DerivStruct12 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : ArtinGaloisNs80 ℂ K) (n : ℕ) b (D : Fin n → Derivation ℂ K K)
  (z : Fin n → K) U W ψ (S : Set (Fin n → ℂ)) (r : K) (g : (Fin n → ℂ) → ℂ), IsChart X b D z U W ψ → IsOpen S → S ⊆ U →
  (∀ w ∈ S, HasValue X r (ψ w) (g w)) →
    ContDiffOn ℂ 1 g S ∧ ∀ w ∈ S, ∀ i, HasValue X (D i r) (ψ w) (fderiv ℂ g w (Pi.single i 1))

def PolynomialRingsNs66 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : ArtinGaloisNs80 ℂ K) (n : ℕ) b b'
  (D D' : Fin n → Derivation ℂ K K) (z z' : Fin n → K) U U' W W' ψ ψ', IsChart X b D z U W ψ →
  IsChart X b' D' z' U' W' ψ' → IsOpen {w ∈ U | ψ w b' ≠ 0 ∧ (ψ w b')⁻¹ • ψ w ∈ W'} ∧
    ∃ T : (Fin n → ℂ) → Fin n → ℂ, ∀ w ∈ U, ψ w b' ≠ 0 → (ψ w b')⁻¹ • ψ w ∈ W' → T w ∈ U' ∧
      ψ' (T w) = (ψ w b')⁻¹ • ψ w ∧ DifferentiableAt ℂ T w ∧ HasValue X (mvpolyPolyMvpolyDef D z') (ψ w) (fderiv ℂ T w).det ∧
        ∀ i l, HasValue X (D i (z' l)) (ψ w) (fderiv ℂ T w (Pi.single i 1) l)

def DerivSumProdStruct : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : ArtinGaloisNs80 ℂ K) (p t : ℕ) b
  (D : Fin (p + 1) → Derivation ℂ K K) (z : Fin (p + 1) → K) U W ψ (c : Fin t → K) (y : Fin t → Fin p → K)
  (h : ℂ) (g : Fin (p + 1) → (Fin (p + 1) → ℂ) → ℂ), IsChart X b D z U W ψ →
  (∀ l, ∀ w ∈ U, HasValue X (sumDef_586 D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i) (ψ w) (g l w)) → ∀ w ∈ U,
    HasValue X (combinatorics_graph_lt_lem_2 D c y) (ψ w) h → (∀ l, w l ≠ 0) → ∑ l, fderiv ℂ (g l) w (Pi.single l 1) / IsAbsNePred l w = h

def ProdStruct : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : ArtinGaloisNs80 ℂ K) (p t : ℕ) (P : Fin (X.M + 1) → ℂ)
  (D D' : Fin (p + 1) → Derivation ℂ K K) (z z' : Fin (p + 1) → K) (c : Fin t → K) (y : Fin t → Fin p → K)
  (w w' g g' : Fin (p + 1) → ℂ) (h h' δ : ℂ) (A : Fin (p + 1) → Fin (p + 1) → ℂ), IsArtinGaloisPropPred76 X P → TorusFourierNs6 D z →
  TorusFourierNs6 D' z' → (∀ l, HasValue X (z l) P (w l) ∧ HasValue X (z' l) P (w' l) ∧
    HasValue X (sumDef_586 D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i) P (g l) ∧
    HasValue X (sumDef_586 D' c y (z' l) * ∏ i ∈ Finset.univ.erase l, z' i) P (g' l) ∧ ∀ i, HasValue X (D i (z' l)) P (A i l)) →
  HasValue X (combinatorics_graph_lt_lem_2 D c y) P h → HasValue X (combinatorics_graph_lt_lem_2 D' c y) P h' → HasValue X (mvpolyPolyMvpolyDef D z') P δ → h = δ * h' ∧
    ((∀ l, w l ≠ 0 ∧ w' l ≠ 0) → ∀ l, ∑ i, g i / IsAbsNePred i w * A i l = δ * (g' l / IsAbsNePred l w'))

def PolynomialRingsStruct456 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : ArtinGaloisNs80 ℂ K) (p t : ℕ) (c : Fin t → K)
  (y : Fin t → Fin p → K) (D : Fin (p + 1) → Derivation ℂ K K), HasTrdeg ℂ K (p + 1) → IsArtinGaloisEqPred2 X → MatrixLinearNs102 X c y →
    combinatorics_graph_lt_lem_2 D c y = 0

def Closed2 : Prop := ∀ p, PolynomialRingsStruct252 p

def ComplexAnalyticNs2 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (p m : ℕ) (O : ValuationSubring K)
  (ω : ⋀[K]^p Ω[K⁄L]) (f : K), f ≠ 0 → IsSumProdExistsPred O (poly_eq_lem_2 (m + 1) ω f) → ∃ (t : ℕ) (c : Fin t → K)
    (y : Fin t → Fin p → K), (∀ a, f * c a ^ (m + 1) ∈ O) ∧ ω = sum_eq_lem_32 L (fun a => c a / ∏ i, y a i) y

def PolynomialRingsStruct8 : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (p m t : ℕ) (c : Fin t → K)
  (y : Fin t → Fin p → K) (f s : K), Nonempty (ArtinGaloisNs80 L K) → f ≠ 0 → (∀ O : ValuationSubring K,
    (∀ a : L, algebraMap L K a ∈ O) → IsSumProdExistsPred O (poly_eq_lem_2 m (sum_eq_lem_32 L c y) f) ∧ IsSumProdExistsPred O (poly_eq_lem_2 m (sum_eq_lem_32 L c y) (s * f))) →
    sum_eq_lem_32 L c (fun a => (Fin.cons s (y a) : Fin (p + 1) → K)) = 0

def PolynomialRingsStruct276 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (p t : ℕ) (c : Fin t → K)
  (y : Fin t → Fin p → K), Nonempty (ArtinGaloisNs80 L K) → (∀ s : Fin p → K, AlgebraicIndependent L s →
    (∀ i, sum_eq_lem_32 L c (fun a => (Fin.cons (s i) (y a) : Fin (p + 1) → K)) = 0) → ∃ a : K, sum_eq_lem_32 L c y = a • wedgeD L p s) ∧
  ∀ s : Fin (p + 1) → K, AlgebraicIndependent L s →
    (∀ i, sum_eq_lem_32 L c (fun a => (Fin.cons (s i) (y a) : Fin (p + 1) → K)) = 0) → sum_eq_lem_32 L c y = 0

def MatrixLinearNs2902 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (p : ℕ) (ω : ⋀[K]^p Ω[K⁄L]) (f : K),
  (∀ O : ValuationSubring K, (∀ a : L, algebraMap L K a ∈ O) → IsSumProdExistsPred O (poly_eq_lem_2 0 ω f)) → IsAlgebraic L f

def PolynomialRingsStruct436 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (p m : ℕ) (O : ValuationSubring K)
  (η : PluriForm L K p m), (IsRegularOn L p m (O : Set K) η → IsSumProdExistsPred O η) ∧ ∀ (X : ArtinGaloisNs80 L K) (Δ : PolynomialRingsNs1372 X),
    (∀ a : L, algebraMap L K a ∈ O) → Δ.LinearRecurrenceNs O η → IsSumProdExistsPred O η

end Arithmetic2.PolynomialRingsNs1682
