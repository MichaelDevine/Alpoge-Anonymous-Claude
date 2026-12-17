import Proofs.Complex.AlgHomComplexSum
import Proofs.Measure.MeasurableMeasureIntegrable50
import Proofs.IntermediateField.IntermediateFieldValuationMvpolyMem7

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs4562

namespace aux_sym_5167.AuxNs4944

variable {L K : Type} [Field L] [Field K] [Algebra L K] {t p n : ℕ}

def derivationSumDef_15 (D : Fin (p + 1) → Derivation L K K) (c : Fin t → K) (y : Fin t → Fin p → K) (r : K) : K :=
  ∑ a, c a * aux_sym_14 D (Fin.cons r (y a))

def aux_decl_205 (D : Fin (p + 1) → Derivation L K K) (c : Fin t → K) (y : Fin t → Fin p → K) : K :=
  ∑ a, aux_sym_14 D (Fin.cons (c a) (y a))

def AuxNs4408 (ω : ⋀[K]^p Ω[K⁄L]) : Prop := ∀ O : ValuationSubring K, (∀ a : L, algebraMap L K a ∈ O) → prodDef_20 O ω

def AuxNs2277 (X : AuxNs400 L K) (r : K) (y : Fin (X.M + 1) → L) (v : L) : Prop :=
  ∃ (G H : MvPolynomial (Fin (X.M + 1)) L) (e : ℕ), G.IsHomogeneous e ∧ H.IsHomogeneous e ∧ aeval y H ≠ 0 ∧
    r = aeval X.x G / aeval X.x H ∧ v = aeval y G / aeval y H

def kaehlerFinsetSumDef : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (n : ℕ) (T : Finset K),
  Nonempty (AuxNs400 L K) → HasTrdeg2 L K n → ∃ X : AuxNs400 L K, auxDef_92 X ∧ ∀ b (q : PrimeSpectrum (X.aux_sym_7565 b)),
    q.asIdeal.IsMaximal → ∃ z : Fin n → K, (∀ i, z i ∈ X.aux_sym_5398 b q) ∧
      (∀ w ∈ X.aux_sym_5398 b q, ∃ c : Fin n → K, (∀ i, c i ∈ X.aux_sym_5398 b q) ∧
        KaehlerDifferential.D L K w = ∑ i, c i • KaehlerDifferential.D L K (z i)) ∧
      ∀ O : ValuationSubring K, X.aux_sym_5398 b q ⊆ O → (∀ i, O.valuation (z i) = 1) → ∀ a ∈ T, a ∈ O

def AuxNs1574 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : AuxNs400 ℂ K) (n : ℕ), HasTrdeg2 ℂ K n → auxDef_92 X →
  ∃ (s r : ℕ) (G : Fin s → MvPolynomial (Fin (X.M + 1)) ℂ), n + 1 + r = X.M + 1 ∧ (∀ j, ∃ e, (G j).IsHomogeneous e) ∧
    (∀ y, auxDef_6025 X y ↔ y ≠ 0 ∧ ∀ j, eval y (G j) = 0) ∧ ∀ y, auxDef_6025 X y → ∃ μ : Fin r → Fin s,
      LinearIndependent ℂ (fun a i => eval y (pderiv i (G (μ a)))) ∧
        ∃ h, eval y h ≠ 0 ∧ ∀ j, h * G j ∈ Ideal.span (Set.range fun a => G (μ a))

def derivationSumDef_9 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (p : ℕ),
  (∀ ω : ⋀[K]^p Ω[K⁄L], ∃ (t : ℕ) (c : Fin t → K) (y : _), ω = aux_sym_198 L c y) ∧ ∀ (t t' : ℕ) (c : Fin t → K)
    (y : Fin t → Fin p → K) (c' : Fin t' → K) (y' : Fin t' → Fin p → K),
    (aux_sym_198 L c y = aux_sym_198 L c' y' → ∀ D : Fin p → Derivation L K K, ∑ a, c a * aux_sym_14 D (y a) = ∑ a, c' a * aux_sym_14 D (y' a)) ∧
    ∀ (n : ℕ) (D : Fin n → Derivation L K K) (z : Fin n → K), AuxNs1177 D z → (∀ J : Fin p → Fin n, Function.Injective J →
      ∑ a, c a * aux_sym_14 (D ∘ J) (y a) = ∑ a, c' a * aux_sym_14 (D ∘ J) (y' a)) → aux_sym_198 L c y = aux_sym_198 L c' y'

def Dual : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (n : ℕ) (z : Fin n → K),
  (IsTranscendenceBasis L z → ∃ D : Fin n → Derivation L K K, AuxNs1177 D z) ∧ ∀ (X : AuxNs400 L K) b
    (q : PrimeSpectrum (X.aux_sym_7565 b)), HasTrdeg2 L K n → (∀ w ∈ X.aux_sym_5398 b q, ∃ c : Fin n → K,
      (∀ i, c i ∈ X.aux_sym_5398 b q) ∧ KaehlerDifferential.D L K w = ∑ i, c i • KaehlerDifferential.D L K (z i)) →
      ∃ D : Fin n → Derivation L K K, AuxNs1177 D z ∧ ∀ p ≤ q, ∀ i, ∀ w ∈ X.aux_sym_5398 b p, D i w ∈ X.aux_sym_5398 b p

def derivationSumDef_19 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (p t : ℕ)
  (D : Fin (p + 1) → Derivation L K K) (c : Fin t → K) (y : Fin t → Fin p → K) (r : K),
  (∀ (t' : ℕ) (c' : Fin t' → K) (y' : _), aux_sym_198 L c y = aux_sym_198 L c' y' → derivationSumDef_15 D c y r = derivationSumDef_15 D c' y' r) ∧
  ∀ (D' : Fin (p + 1) → Derivation L K K) (z : Fin (p + 1) → K), AuxNs1177 D' z →
    derivationSumDef_15 D' c y r = ∑ l, D' l r * derivationSumDef_15 D' c y (z l) ∧ derivationSumDef_15 D c y r = aux_sym_14 D z * derivationSumDef_15 D' c y r ∧
      aux_decl_205 D c y = aux_sym_14 D z * aux_decl_205 D' c y

def derivationSumDef_17 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (p t : ℕ) (D : Fin (p + 1) → Derivation L K K)
  (z : Fin (p + 1) → K) (c : Fin t → K) (y : Fin t → Fin p → K), AuxNs1177 D z →
    ∑ l, D l (derivationSumDef_15 D c y (z l)) = aux_decl_205 D c y

def auxDef_181 : Prop := ∀ (L K L' K' : Type) [Field L] [Field K] [Algebra L K] [Field L'] [Field K'] [Algebra L' K']
  (φ : K →+* K') (p t t' : ℕ) (c : Fin t → K) (y : Fin t → Fin p → K) (c' : Fin t' → K) (y' : Fin t' → Fin p → K),
  (∀ a : L, φ (algebraMap L K a) ∈ Set.range (algebraMap L' K')) → aux_sym_198 L c y = aux_sym_198 L c' y' →
    aux_sym_198 L' (φ ∘ c) (fun a => φ ∘ y a) = aux_sym_198 L' (φ ∘ c') fun a => φ ∘ y' a

def AuxNs289 : Prop := ∀ (L K L' K' : Type) [Field L] [Field K] [Algebra L K] [Field L'] [Field K'] [Algebra L' K']
  (φ : K →+* K') (n : ℕ) (D : Fin n → Derivation L K K) (z : Fin n → K) (D' : Derivation L' K' K') (w : K),
  (∀ a : L, φ (algebraMap L K a) ∈ Set.range (algebraMap L' K')) → AuxNs1177 D z → D' (φ w) = ∑ i, φ (D i w) * D' (φ (z i))

def AuxNs2275 : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (E : IntermediateField L K),
  Nonempty (AuxNs400 L K) → Nonempty (E →+* ℂ)

def ringHomAlgHomComplexDef_12 : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (n : ℕ) (τ : Fin n → K),
  Nonempty (AuxNs400 L K) → IsTranscendenceBasis L τ → ∃ (K' : Type) (_ : Field K') (_ : Algebra ℂ K') (φ : K →+* K'),
    (∀ a : L, φ (algebraMap L K a) = algebraMap ℂ K' (algebraMap L ℂ a)) ∧ Nonempty (AuxNs400 ℂ K') ∧
      IsTranscendenceBasis ℂ (φ ∘ τ)

def derivationDef_60 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (p t : ℕ) (O : ValuationSubring K)
  (D : Fin (p + 1) → Derivation L K K) (z : Fin (p + 1) → K) (c : Fin t → K) (y : Fin t → Fin p → K) (i : Fin (p + 1)),
  AuxNs1177 D z → (∀ a, ∀ w ∈ O, D a w ∈ O) → auxDef_131 O (z i) → prodDef_20 O (aux_sym_198 L c y) →
    derivationSumDef_15 D c y (z i) ∈ O ∧ ∀ l, z i * derivationSumDef_15 D c y (z l) ∈ O

def AuxStruct11 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (p : ℕ) (O O' : ValuationSubring K) (π : K)
  (ω : ⋀[K]^(p + 1) Ω[K⁄L]), auxDef_131 O π → prodDef_20 O' ω → ∃ (t t' : ℕ) (g : Fin t → K) (u : Fin t → Fin p → K)
    (g' : Fin t' → K) (u' : Fin t' → Fin (p + 1) → K), (∀ a, g a ∈ O' ∧ ∀ i, O.valuation (u a i) = 1) ∧
      (∀ a, g' a ∈ O' ∧ ∀ i, O.valuation (u' a i) = 1) ∧ ω = aux_sym_198 L (fun a => g a / (π * ∏ i, u a i))
        (fun a => Fin.cons π (u a)) + aux_sym_198 L (fun a => g' a / ∏ i, u' a i) u'

def derivationRingHomAlgHomDef : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : AuxNs400 L K) (n : ℕ)
  (O : ValuationSubring K) (D : Fin (n + 1) → Derivation L K K) (z : Fin (n + 1) → O) (i : Fin (n + 1))
  (hD : ∀ a, ∀ w ∈ O, D a w ∈ O), HasTrdeg2 L K (n + 1) → AuxNs4105 X O → AuxNs1177 D (fun l => (z l : K)) →
  AuxNs5700 O (z i) → ∃ (κ : Type) (_ : Field κ) (_ : Algebra L κ) (φ : O →+* κ) (D' : Fin n → Derivation L κ κ),
    Function.Surjective φ ∧ (∀ w, φ w = 0 ↔ O.valuation (w : K) < 1) ∧
    (∀ (a : L) h, φ ⟨algebraMap L K a, h⟩ = algebraMap L κ a) ∧ Nonempty (AuxNs400 L κ) ∧ HasTrdeg2 L κ n ∧
    AuxNs1177 D' (fun a => φ (z (i.succAbove a))) ∧ ∀ a (w : O), D' a (φ w) = φ ⟨D (i.succAbove a) w, hD _ _ w.2⟩

def derivationComplexDef_6 (p : ℕ) : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (t : ℕ) (c : Fin t → K) (y : Fin t → Fin p → K)
  (D : Fin (p + 1) → Derivation ℂ K K) (z : Fin (p + 1) → K), Nonempty (AuxNs400 ℂ K) → HasTrdeg2 ℂ K (p + 1) →
    AuxNs4408 (aux_sym_198 ℂ c y) → AuxNs1177 D z → aux_decl_205 D c y = 0

def aux_sym_5890 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : AuxNs400 ℂ K) (p t : ℕ) (O : ValuationSubring K)
  (D : Fin (p + 2) → Derivation ℂ K K) (z : Fin (p + 2) → K) (c : Fin t → K) (y : Fin t → Fin (p + 1) → K)
  (i : Fin (p + 2)), derivationComplexDef_6 p → HasTrdeg2 ℂ K (p + 2) → AuxNs4105 X O → AuxNs1177 D z → (∀ l, z l ∈ O) →
    (∀ a, ∀ w ∈ O, D a w ∈ O) → AuxNs5700 O (z i) → AuxNs4408 (aux_sym_198 ℂ c y) → aux_decl_205 D c y ∈ O

def AuxNs314 (X : AuxNs400 L K) (c : Fin t → K) (y : Fin t → Fin p → K) : Prop :=
  ∀ b (q : PrimeSpectrum (X.aux_sym_7565 b)), q.asIdeal.IsMaximal → ∃ (z : Fin (p + 1) → K) (D : _), AuxNs1177 (L := L) D z ∧
    (∀ l, z l ∈ X.aux_sym_5398 b q ∧ ∀ w ∈ X.aux_sym_5398 b q, D l w ∈ X.aux_sym_5398 b q) ∧ aux_decl_205 D c y ∈ X.aux_sym_5398 b q ∧
      ∀ l, derivationSumDef_15 D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i ∈ X.aux_sym_5398 b q

def aux_sym_388 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (p t : ℕ) (c : Fin t → K) (y : Fin t → Fin p → K),
  (∀ p', p = p' + 1 → derivationComplexDef_6 p') → Nonempty (AuxNs400 ℂ K) → HasTrdeg2 ℂ K (p + 1) → AuxNs4408 (aux_sym_198 ℂ c y) →
    ∃ X : AuxNs400 ℂ K, auxDef_92 X ∧ AuxNs314 X c y

def AuxNs1781 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : AuxNs400 L K) (y : Fin (X.M + 1) → L) b,
  auxDef_6025 X y → y b ≠ 0 → ∃ (q : PrimeSpectrum (X.aux_sym_7565 b)) (ev : aux_decl_367 q →ₐ[L] L), q.asIdeal.IsMaximal ∧
    ∀ r v, AuxNs2277 X r y v ↔ ∃ h : r ∈ aux_decl_367 q, ev ⟨r, h⟩ = v

def AuxStruct286 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : AuxNs400 L K) (y : Fin (X.M + 1) → L) (c : L),
  c ≠ 0 → (auxDef_6025 X y → auxDef_6025 X (c • y)) ∧ ∀ r v, AuxNs2277 X r y v → AuxNs2277 X r (c • y) v

def mvpolyComplexFinsetDef_20 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : AuxNs400 ℂ K),
  (∀ (G : MvPolynomial (Fin (X.M + 1)) ℂ) (e : ℕ), G.IsHomogeneous e → (∀ y, auxDef_6025 X y → aeval y G = 0) →
    aeval X.x G = 0) ∧ ∀ T : Finset K, ∃ y, auxDef_6025 X y ∧ ∀ r ∈ T, ∃ v, AuxNs2277 X r y v

structure AuxStruct170 [Algebra ℂ K] (X : AuxNs400 ℂ K) (b : Fin (X.M + 1)) (D : Fin n → Derivation ℂ K K) (z : Fin n → K)
    (U : Set (Fin n → ℂ)) (W : Set (Fin (X.M + 1) → ℂ)) (ψ : (Fin n → ℂ) → Fin (X.M + 1) → ℂ) : Prop where
  dual : AuxNs1177 D z
  isOpen : IsOpen U ∧ IsOpen W
  smooth : ContDiffOn ℂ 1 ψ U
  point : ∀ w ∈ U, auxDef_6025 X (ψ w) ∧ ψ w b = 1 ∧ ψ w ∈ W
  aux_sym_1139 : ∀ y ∈ W, auxDef_6025 X y → y b = 1 → ∃ w ∈ U, ψ w = y
  compact : ∀ C ⊆ W, IsCompact C → IsCompact {w ∈ U | ψ w ∈ C}
  value : ∀ w ∈ U, ∀ i, AuxNs2277 X (z i) (ψ w) (w i)
  deriv : ∀ w ∈ U, ∀ i l, AuxNs2277 X (D i (X.x l / X.x b)) (ψ w) (fderiv ℂ ψ w (Pi.single i 1) l)

def auxDef_11713 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : AuxNs400 ℂ K) (n : ℕ) b (y : Fin (X.M + 1) → ℂ)
  (D : Fin n → Derivation ℂ K K) (z : Fin n → K) (T : Finset K), HasTrdeg2 ℂ K n → auxDef_92 X → auxDef_6025 X y →
  y b = 1 → AuxNs1177 D z → (∀ i, ∃ v, AuxNs2277 X (z i) y v) → (∀ i l, ∃ v, AuxNs2277 X (D i (X.x l / X.x b)) y v) →
  (∀ r ∈ T, ∃ v, AuxNs2277 X r y v) →
    ∃ U W ψ, AuxStruct170 X b D z U W ψ ∧ y ∈ W ∧ ∀ r ∈ T, ∀ w ∈ U, ∃ v, AuxNs2277 X r (ψ w) v

def derivationComplexDerivDef_3 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : AuxNs400 ℂ K) (n : ℕ) b (D : Fin n → Derivation ℂ K K)
  (z : Fin n → K) U W ψ (S : Set (Fin n → ℂ)) (r : K) (g : (Fin n → ℂ) → ℂ), AuxStruct170 X b D z U W ψ → IsOpen S → S ⊆ U →
  (∀ w ∈ S, AuxNs2277 X r (ψ w) (g w)) →
    ContDiffOn ℂ 1 g S ∧ ∀ w ∈ S, ∀ i, AuxNs2277 X (D i r) (ψ w) (fderiv ℂ g w (Pi.single i 1))

def AuxNs260 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : AuxNs400 ℂ K) (n : ℕ) b b'
  (D D' : Fin n → Derivation ℂ K K) (z z' : Fin n → K) U U' W W' ψ ψ', AuxStruct170 X b D z U W ψ →
  AuxStruct170 X b' D' z' U' W' ψ' → IsOpen {w ∈ U | ψ w b' ≠ 0 ∧ (ψ w b')⁻¹ • ψ w ∈ W'} ∧
    ∃ T : (Fin n → ℂ) → Fin n → ℂ, ∀ w ∈ U, ψ w b' ≠ 0 → (ψ w b')⁻¹ • ψ w ∈ W' → T w ∈ U' ∧
      ψ' (T w) = (ψ w b')⁻¹ • ψ w ∧ DifferentiableAt ℂ T w ∧ AuxNs2277 X (aux_sym_14 D z') (ψ w) (fderiv ℂ T w).det ∧
        ∀ i l, AuxNs2277 X (D i (z' l)) (ψ w) (fderiv ℂ T w (Pi.single i 1) l)

def derivationComplexDerivDef_2 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : AuxNs400 ℂ K) (p t : ℕ) b
  (D : Fin (p + 1) → Derivation ℂ K K) (z : Fin (p + 1) → K) U W ψ (c : Fin t → K) (y : Fin t → Fin p → K)
  (h : ℂ) (g : Fin (p + 1) → (Fin (p + 1) → ℂ) → ℂ), AuxStruct170 X b D z U W ψ →
  (∀ l, ∀ w ∈ U, AuxNs2277 X (derivationSumDef_15 D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i) (ψ w) (g l w)) → ∀ w ∈ U,
    AuxNs2277 X (aux_decl_205 D c y) (ψ w) h → (∀ l, w l ≠ 0) → ∑ l, fderiv ℂ (g l) w (Pi.single l 1) / auxDef_259 l w = h

def derivationComplexFinsetDef : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : AuxNs400 ℂ K) (p t : ℕ) (P : Fin (X.M + 1) → ℂ)
  (D D' : Fin (p + 1) → Derivation ℂ K K) (z z' : Fin (p + 1) → K) (c : Fin t → K) (y : Fin t → Fin p → K)
  (w w' g g' : Fin (p + 1) → ℂ) (h h' δ : ℂ) (A : Fin (p + 1) → Fin (p + 1) → ℂ), auxDef_6025 X P → AuxNs1177 D z →
  AuxNs1177 D' z' → (∀ l, AuxNs2277 X (z l) P (w l) ∧ AuxNs2277 X (z' l) P (w' l) ∧
    AuxNs2277 X (derivationSumDef_15 D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i) P (g l) ∧
    AuxNs2277 X (derivationSumDef_15 D' c y (z' l) * ∏ i ∈ Finset.univ.erase l, z' i) P (g' l) ∧ ∀ i, AuxNs2277 X (D i (z' l)) P (A i l)) →
  AuxNs2277 X (aux_decl_205 D c y) P h → AuxNs2277 X (aux_decl_205 D' c y) P h' → AuxNs2277 X (aux_sym_14 D z') P δ → h = δ * h' ∧
    ((∀ l, w l ≠ 0 ∧ w' l ≠ 0) → ∀ l, ∑ i, g i / auxDef_259 i w * A i l = δ * (g' l / auxDef_259 l w'))

def derivationComplexDef_12 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : AuxNs400 ℂ K) (p t : ℕ) (c : Fin t → K)
  (y : Fin t → Fin p → K) (D : Fin (p + 1) → Derivation ℂ K K), HasTrdeg2 ℂ K (p + 1) → auxDef_92 X → AuxNs314 X c y →
    aux_decl_205 D c y = 0

def aux_sym_223 : Prop := ∀ p, derivationComplexDef_6 p

def AuxNs153 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (p m : ℕ) (O : ValuationSubring K)
  (ω : ⋀[K]^p Ω[K⁄L]) (f : K), f ≠ 0 → sumProdDef_2 O (aux_sym_215 (m + 1) ω f) → ∃ (t : ℕ) (c : Fin t → K)
    (y : Fin t → Fin p → K), (∀ a, f * c a ^ (m + 1) ∈ O) ∧ ω = aux_sym_198 L (fun a => c a / ∏ i, y a i) y

def auxDef_69 : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (p m t : ℕ) (c : Fin t → K)
  (y : Fin t → Fin p → K) (f s : K), Nonempty (AuxNs400 L K) → f ≠ 0 → (∀ O : ValuationSubring K,
    (∀ a : L, algebraMap L K a ∈ O) → sumProdDef_2 O (aux_sym_215 m (aux_sym_198 L c y) f) ∧ sumProdDef_2 O (aux_sym_215 m (aux_sym_198 L c y) (s * f))) →
    aux_sym_198 L c (fun a => (Fin.cons s (y a) : Fin (p + 1) → K)) = 0

def auxDef_8624 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (p t : ℕ) (c : Fin t → K)
  (y : Fin t → Fin p → K), Nonempty (AuxNs400 L K) → (∀ s : Fin p → K, AlgebraicIndependent L s →
    (∀ i, aux_sym_198 L c (fun a => (Fin.cons (s i) (y a) : Fin (p + 1) → K)) = 0) → ∃ a : K, aux_sym_198 L c y = a • wedgeD_2 L p s) ∧
  ∀ s : Fin (p + 1) → K, AlgebraicIndependent L s →
    (∀ i, aux_sym_198 L c (fun a => (Fin.cons (s i) (y a) : Fin (p + 1) → K)) = 0) → aux_sym_198 L c y = 0

def AuxNs6872 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (p : ℕ) (ω : ⋀[K]^p Ω[K⁄L]) (f : K),
  (∀ O : ValuationSubring K, (∀ a : L, algebraMap L K a ∈ O) → sumProdDef_2 O (aux_sym_215 0 ω f)) → IsAlgebraic L f

def algHomDef_260 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (p m : ℕ) (O : ValuationSubring K)
  (η : PluriFormInternal L K p m), (auxDef_11757 L p m (O : Set K) η → sumProdDef_2 O η) ∧ ∀ (X : AuxNs400 L K) (Δ : AuxNs4000 X),
    (∀ a : L, algebraMap L K a ∈ O) → Δ.AuxNs19 O η → sumProdDef_2 O η

end aux_sym_5167.AuxNs4944
