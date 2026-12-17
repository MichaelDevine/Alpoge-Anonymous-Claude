import Proofs.Measure.MeasureMvpolyPoly6
import Proofs.IntermediateField.IntermediateFieldMvpolyComplex

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_956 Filter CategoryTheory AlgebraicGeometry

namespace aux_sym_5167.AuxNs5459.AuxNs376

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n N s : ℕ}

def OffBoundary2 (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K) (O : ValuationSubring K) : Prop :=
  ∀ b, x b ≠ 0 → (∀ i, x i / x b ∈ O) → ∃ l, 1 ≤ O.valuation (aeval x (g l) / x b ^ d)

def IsLogOnInternal (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K) (O : ValuationSubring K) {p m : ℕ}
    (ω : PluriFormInternal k K p m) : Prop := ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin p → K), (∀ a, c a ∈ O) ∧
  (∀ a e i, z a e i ≠ 0 ∧ (OffBoundary2 g d x O → O.valuation (z a e i) = 1)) ∧
    ω = ∑ a, (c a / ∏ e, ∏ i, z a e i) • (PiTensorProduct.tprod K fun e => wedgeD_2 k p (z a e) : PluriFormInternal k K p m)

def IsLogGeneralTypeInternal (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K) (n : ℕ) : Prop := HasTrdeg2 k K n ∧
  ∃ (m : ℕ) (ω : Fin (n + 1) → PluriFormInternal k K n m), IndependentRatios2 k n m ω ∧
    ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) → IsLogOnInternal g d x O (ω i)

def mvpolyComplexAevalDef_3 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (Y : AuxNs400 k K)
  (n s d e : ℕ) (g : Fin s → MvPolynomial (Fin (Y.M + 1)) k) (G : MvPolynomial (Fin (Y.M + 1)) k), 0 < n →
  HasTrdeg2 k K n → (∀ l, (g l).IsHomogeneous d) → (∃ l, aeval Y.x (g l) ≠ 0) → G.IsHomogeneous e → aeval Y.x G ≠ 0 →
  HyperbolicModuloInternal {y : AuxStruct22 (Y.M + 1) | AuxNs5216.auxDef_6025 Y y ∧ ∃ l, aeval y (g l) ≠ 0} {y | aeval y G = 0} →
    IsLogGeneralTypeInternal g d Y.x n

def LangVojtaGeneratedInternal : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y : AuxNs400 k K)
  (n s d : ℕ) (g : Fin s → MvPolynomial (Fin (Y.M + 1)) k), 0 < n → (⊤ : IntermediateField ℚ k).FG →
  (∀ l, (g l).IsHomogeneous d) → (∃ l, aeval Y.x (g l) ≠ 0) → IsLogGeneralTypeInternal g d Y.x n →
    ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e ∧ aeval Y.x G ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra k F] (T : Finset F), (⊤ : IntermediateField k F).FG →
        {y : Projectivization F (Fin (Y.M + 1) → F) | AuxNs5216.auxDef_6025 Y y.rep ∧ aeval y.rep G ≠ 0 ∧
          ∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → OffBoundary2 g d y.rep O}.Finite

def intermediateFieldMvpolyComplexDef_5 : Prop := ∀ (k : Type) [Field k] [CharZero k] [Algebra k ℂ] (N s d : ℕ)
  (G H : Set (MvPolynomial (Fin N) k)) (g : Fin s → MvPolynomial (Fin N) k), (⊤ : IntermediateField ℚ k).FG →
  (∀ f ∈ G ∪ H, ∃ e, f.IsHomogeneous e) → (∀ l, (g l).IsHomogeneous d) →
  HyperbolicModuloInternal {y : AuxStruct22 N | y ≠ 0 ∧ (∀ f ∈ G, aeval y f = 0) ∧ ∃ l, aeval y (g l) ≠ 0} {y | ∀ h ∈ H, aeval y h = 0} →
  ∀ (F : Type) [Field F] [Algebra k F] [FiniteDimensional k F] (T : Finset F),
    {x : Projectivization F (Fin N → F) | (∀ f ∈ G, aeval x.rep f = 0) ∧ (∃ h ∈ H, aeval x.rep h ≠ 0) ∧
      ∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → OffBoundary2 g d x.rep O}.Finite

def auxDef_103 : Prop := ∃ R : AuxNs6572.schemeDef_214.{0}, AuxNs6572.schemeDef_160 R

def aux_sym_72 : Prop := ∀ (k : Type) [Field k] [CharZero k] (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of k))
  [Smooth f] [QuasiCompact f] [IsIntegral X] (J : X.IdealSheafData), J ≠ ⊥ → ∃ t : AuxNs6572.AuxStruct71 X,
    Nonempty t.top ∧ Smooth (t.auxDef_109 ≫ f) ∧ AuxNs6572.AuxNs5008 (J.comap t.auxDef_109) ∧
      AuxNs6572.AuxNs4531 (AuxNs6572.schemeSheafDef_13 t.auxDef_109 J.support)

def schemeAlgHomDef_14 (Y : AuxNs400 k K) {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of k)) (η : Spec (CommRingCat.of K) ⟶ X) :
    Prop := ∃ ι : ∀ b, Spec (CommRingCat.of (Y.aux_sym_7565 b)) ⟶ X,
  (∀ b, IsOpenImmersion (ι b) ∧ ι b ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Y.aux_sym_7565 b))) ∧
    Spec.map (CommRingCat.ofHom (Y.aux_sym_7565 b).val.toRingHom) ≫ ι b = η) ∧ (∀ x : X, ∃ b q, (ι b).base q = x) ∧
  ∀ b c (q : PrimeSpectrum (Y.aux_sym_7565 b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
    (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.aux_sym_7565 b) ∉ q.asIdeal

def schemeDef_163 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : AuxNs400 k K) (X : Scheme.{0})
  (f : X ⟶ Spec (CommRingCat.of k)) (η : Spec (CommRingCat.of K) ⟶ X) (t : AuxNs6572.AuxStruct71 X), schemeAlgHomDef_14 Y f η →
    Nonempty t.top → ∃ (Y' : AuxNs400 k K) (η' : Spec (CommRingCat.of K) ⟶ t.top), schemeAlgHomDef_14 Y' (t.auxDef_109 ≫ f) η' ∧
      η' ≫ t.auxDef_109 = η ∧ ∀ b', ∃ b, Y.aux_sym_7565 b ≤ Y'.aux_sym_7565 b'

def AuxNs1154 (Y₀ Y : AuxNs400 k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d n : ℕ) : Prop := ∀ b,
  Algebra.Smooth k (Y.aux_sym_7565 b) ∧ ∃ b₀, Y₀.aux_sym_7565 b₀ ≤ Y.aux_sym_7565 b ∧ ∀ q : PrimeSpectrum (Y.aux_sym_7565 b), q.asIdeal.IsMaximal →
    ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin s), (∀ i, z i ∈ Y.aux_sym_5398 b q ∧ z i ≠ 0 ∧
        ∀ w ∈ Y.aux_sym_5398 b q, w * (∏ j ∈ Finset.univ.erase i, z j) / z i ∈ Y.aux_sym_5398 b q → w / z i ∈ Y.aux_sym_5398 b q) ∧
      (∀ w ∈ Y.aux_sym_5398 b q, ∃ c : Fin n → K, (∀ i, c i ∈ Y.aux_sym_5398 b q) ∧
        KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (z i)) ∧
      aeval Y₀.x (g l) ≠ 0 ∧ (∏ i, z i ^ a i) / (aeval Y₀.x (g l) / Y₀.x b₀ ^ d) ∈ Y.aux_sym_5398 b q ∧
        ∀ l', aeval Y₀.x (g l') / Y₀.x b₀ ^ d / ∏ i, z i ^ a i ∈ Y.aux_sym_5398 b q

def AuxNs6543 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y₀ : AuxNs400 k K) (n s d : ℕ)
  (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k), HasTrdeg2 k K n → (∀ l, (g l).IsHomogeneous d) →
    (∃ l, aeval Y₀.x (g l) ≠ 0) → ∃ Y, AuxNs1154 Y₀ Y g d n

def submoduleDef_27 : Prop := ∀ (k K W : Type) [Field k] [Field K] [Algebra k K] [AddCommGroup W] [Module K W]
  (Y : AuxNs400 k K) (M : ∀ b, Submodule (Y.aux_sym_7565 b) W), (∀ b, (M b).FG) →
  (∀ b c, ∀ w ∈ M b, ∃ e : ℕ, (Y.x b / Y.x c) ^ e • w ∈ M c) → ∃ (R e : ℕ) (ν : Fin R → W),
    ∀ b, M b = Submodule.span (Y.aux_sym_7565 b) (Set.range fun i => (Y.x b ^ e)⁻¹ • ν i)

def auxDef_5159 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : AuxNs400 k K) (s d e : ℕ)
  (g : Fin s → K) (w : K), (∀ b, w / Y.x b ^ (d + e) ∈ Submodule.span (Y.aux_sym_7565 b) (Set.range fun l => g l / Y.x b ^ d)) →
    ∀ᶠ t : ℕ in atTop, ∀ b, ∃ A : Fin s → MvPolynomial (Fin (Y.M + 1)) k, (∀ l, (A l).IsHomogeneous (e + t)) ∧
      Y.x b ^ t * w = ∑ l, aeval Y.x (A l) * g l

def derivationMvpolyLinearMapDef [Algebra k ℂ] {M : ℕ} (x : Fin (M + 1) → K) (C : Pair (M + 1) n)
    (ω : Fin C.P → Derivation k K K →ₗ[K] K) (ε : Fin C.P → K) : Prop := mvpolyComplexAevalDef_18 (k := k) x C.aux_sym_8060 ∧
  ∃ (σ : Fin C.R → Fin (M + 1) → MvPolynomial (Fin (M + 1)) k) (θ : Fin C.R → Fin C.P → MvPolynomial (Fin (M + 1)) k)
    (u : Fin C.P → MvPolynomial (Fin (M + 1)) k), (∀ i l, C.field i l = map (algebraMap k ℂ) (σ i l)) ∧
    (∀ i a, C.value i a = map (algebraMap k ℂ) (θ i a)) ∧ (∀ a, C.euler a = map (algebraMap k ℂ) (u a) ∧ ε a = aeval x (u a)) ∧
      ∀ D : Derivation k K K, ∃ c : Fin C.R → K, (∀ l, ∑ i, c i * aeval x (σ i l) = D (x l)) ∧
        ∀ a, ∑ i, c i * aeval x (θ i a) = ω a D

def derivationLinearMapDef_5 {P : ℕ} (ω : Fin P → Derivation k K K →ₗ[K] K) (ε : Fin P → K) (D : Fin n → Derivation k K K) :
    Fin (n + 1) → Fin P → K := Fin.cons ε fun j a => ω a (D j)

def derivationMvpolyLinIndepDef (Y₀ Y : AuxNs400 k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d n r : ℕ) {P : ℕ}
    (ω : Fin P → Derivation k K K →ₗ[K] K) (ε : Fin P → K) : Prop :=
  (∀ D : Fin n → Derivation k K K, LinearIndependent K D → ∃ α, aux_sym_14 (derivationLinearMapDef_5 ω ε D) α ≠ 0) ∧
  ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → ∀ b, (∀ i, Y.x i / Y.x b ∈ O) → ∃ z : Fin n → K,
    (∀ i, z i ≠ 0 ∧ (OffBoundary2 g d Y₀.x O → O.valuation (z i) = 1)) ∧ ∀ α, ∃ c ∈ O, ∀ D : Fin n → Derivation k K K,
      aux_sym_14 (derivationLinearMapDef_5 ω ε D) α = c * Y.x b ^ r * AuxNs5216.aux_sym_343 D z

def mvpolyComplexAevalDef_9 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (Y₀ Y : AuxNs400 k K) (n s d : ℕ)
  (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k), HasTrdeg2 k K n → (∀ l, (g l).IsHomogeneous d) → AuxNs1154 Y₀ Y g d n →
  ∃ (C : Pair (Y.M + 1) n) (ω : _) (ε : _), derivationMvpolyLinearMapDef Y.x C ω ε ∧ derivationMvpolyLinIndepDef Y₀ Y g d n ((n + 1) * (C.k + 1)) ω ε ∧
    ∀ y ∈ C.aux_decl_300, ∃ (a : Fin (Y₀.M + 1) → MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ) (c : K),
      (∀ i, (a i).IsHomogeneous e ∧ aeval Y.x (a i) = c * Y₀.x i) ∧ (fun i => aeval y (a i)) ≠ 0 ∧
        ∃ l, aeval (fun i => aeval y (a i)) (g l) ≠ 0

def derivationAlgHomDef_32 {P : ℕ} (x : Fin N → K) (ω : Fin P → Derivation k K K →ₗ[K] K) (ε : Fin P → K) (ξ : Fin n → K)
    (D : Fin n → Derivation k K K) (l : Fin (n + 1) → Fin N → (Fin (n + 1) → Fin P) → k) (ζ : K) : Prop :=
  IsTranscendenceBasis k ξ ∧ (∀ i j, D j (ξ i) = if i = j then 1 else 0) ∧ ζ ≠ 0 ∧
    (∀ i, aux_sym_71 (fun a α => algebraMap k K (l i a α)) x (derivationLinearMapDef_5 ω ε D) = (Fin.cons 1 ξ : Fin (n + 1) → K) i * ζ) ∧
      ∀ a α, AuxNs4911 k (fun i => (Fin.cons 1 ξ : Fin (n + 1) → K) i * ζ) (x a * aux_sym_14 (derivationLinearMapDef_5 ω ε D) α)

def derivationMvpolyLinearMapDef_2 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y₀ Y : AuxNs400 k K)
  (n s d r P : ℕ) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (ω : Fin P → Derivation k K K →ₗ[K] K) (ε : Fin P → K),
  HasTrdeg2 k K n → derivationMvpolyLinIndepDef Y₀ Y g d n r ω ε → ∃ (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K),
    derivationAlgHomDef_32 Y.x ω ε ξ D l ζ ∧ ∀ (m j : ℕ) (w : K), j < m → w ≠ 0 → AuxNs6166 k Y.x ξ ((r + 1) * m) j w →
      IsLogGeneralTypeInternal g d Y₀.x n

def mvpolyPolyComplexDef_17 [Algebra k ℂ] {M : ℕ} (x : Fin (M + 1) → K) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k)
    {C : Pair (M + 1) n} {Z : aux_sym_280 n} (u : AuxNs804 C Z) : Prop := AuxNs5296 ξ t Δ Z ∧
  ∀ i, ∃ S : Polynomial (MvPolynomial (Fin n) k), u.num i = aux_sym_4501 S ∧ auxDef_7241 ξ t S = aeval ξ Δ * x i

def derivationMvpolyComplexDef : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : AuxNs400 k K)
  (C : Pair (Y.M + 1) n) (ω : _) (ε : _) (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K)
  (h : MvPolynomial (Fin (Y.M + 1)) k), derivationMvpolyLinearMapDef Y.x C ω ε → derivationAlgHomDef_32 Y.x ω ε ξ D l ζ → aeval Y.x h ≠ 0 →
    ∃ (t : K) (Δ : MvPolynomial (Fin n) k) (Z : aux_sym_280 n) (u : AuxNs804 C Z), mvpolyPolyComplexDef_17 Y.x ξ t Δ u ∧
      ∀ p ∈ Z.aux_sym_8060, aeval (Z.aux_sym_177 u.num 1 p) h ≠ 0

def mvpolyComplexEvalDef_2 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : AuxNs400 k K)
  (C : Pair (Y.M + 1) n) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : aux_sym_280 n) (u : AuxNs804 C Z)
  (m j : ℕ) (w : K) (δ : ℝ), mvpolyComplexAevalDef_18 (k := k) Y.x C.aux_sym_8060 → mvpolyPolyComplexDef_17 Y.x ξ t Δ u → 0 < m → (j : ℝ) ≤ (1 + δ) * m →
    w ≠ 0 → AuxNs6166 k Y.x ξ (((n + 1) * (C.k + 1) + 1) * m) j w →
      ∃ h : MvPolynomial (Fin n) ℂ, h ≠ 0 ∧ ∀ p ∈ Z.aux_sym_8060, eval p.1 h ≠ 0 → C.AuxNs337 δ (Z.aux_sym_177 u.num 1 p)

def AuxNs279 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n M : ℕ) (x : Fin (M + 1) → K)
  (C : Pair (M + 1) n) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : aux_sym_280 n) (u : AuxNs804 C Z)
  (E j r : ℕ) (S : Fin r → Polynomial (MvPolynomial (Fin n) ℂ)), mvpolyPolyComplexDef_17 x ξ t Δ u → LinearIndependent ℂ S →
  (∀ i, (S i).natDegree < Z.eqn.natDegree ∧ ∃ B : ℝ, ∀ p ∈ Z.aux_sym_8060,
    ‖aux_sym_636 (S i) p‖ ^ 2 * aux_sym_1914 (Z.aux_sym_177 u.num 1 p) ^ E ≤ B * (1 + aux_sym_1914 p.1) ^ j) →
  ∃ w : Fin r → K, LinearIndependent k w ∧ ∀ a, AuxNs6166 k x ξ E j (w a)

def auxDef_6821 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : AuxNs400 k K)
  (C : Pair (Y.M + 1) n) (ω : _) (ε : _) (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K)
  (h : MvPolynomial (Fin (Y.M + 1)) k), 0 < n → derivationMvpolyLinearMapDef Y.x C ω ε → derivationAlgHomDef_32 Y.x ω ε ξ D l ζ → aeval Y.x h ≠ 0 →
    (∀ y ∈ C.aux_decl_300, aeval y h ≠ 0 → ∃ B, ∀ᶠ x in nhds y, C.derivDef x B) →
      ∃ (m j : ℕ) (w : K), j < m ∧ w ≠ 0 ∧ AuxNs6166 k Y.x ξ (((n + 1) * (C.k + 1) + 1) * m) j w

end aux_sym_5167.AuxNs5459.AuxNs376
