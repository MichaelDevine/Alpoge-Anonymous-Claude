import Proofs.NumberField.NumberFieldDerivationKaehler
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace14

noncomputable section

open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_956 NumberField Module

namespace aux_sym_5167.AuxNs5216

variable {k K : Type} [Field k] [Field K] [Algebra k K]

variable (k) in
def aux_decl_196 {p : ℕ} (m : ℕ) (τ : Fin p → K) (f : K) : PluriFormInternal k K p m :=
  f • (PiTensorProduct.tprod K fun _ => wedgeD_2 k p τ : PluriFormInternal k K p m)

variable (k K) in
def algHomDef_82 : Prop := ¬ ∃ (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), 0 < p ∧
  IndependentRatios2 k p m (fun i => aux_decl_196 k m τ (f i)) ∧ ∀ i (O : ValuationSubring K),
    (∀ a : k, algebraMap k K a ∈ O) → auxDef_11757 k p m (O : Set K) (aux_decl_196 k m τ (f i))

def auxDef_6439 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : ProjVarietyInternal k) (F : Type) [Field F]
  [NumberField F] [Algebra k F], ¬ V.mvpolyAevalDef_4 F → algHomDef_82 k V.auxDef_212

structure AuxNs4000 (Y : AuxNs400 k K) where
  count : ℕ
  size : ℕ
  eqn : Fin count → Fin size → MvPolynomial (Fin (Y.M + 1)) k
  deg : Fin count → ℕ
  level : ℕ
  weight : Fin count → ℕ
  aux_sym_1705 : 0 < level
  homogeneous : ∀ j l, (eqn j l).IsHomogeneous (deg j)
  proper : ∀ j, ∃ l, aeval Y.x (eqn j l) ≠ 0

namespace AuxNs4000
variable {Y : AuxNs400 k K} (Δ : AuxNs4000 Y)

def aux_decl_540 (O : ValuationSubring K) (j : Fin Δ.count) (z : K) : Prop := ∃ b l, (∀ i, Y.x i / Y.x b ∈ O) ∧
  O.valuation z = O.valuation (aeval Y.x (Δ.eqn j l) / Y.x b ^ Δ.deg j) ∧
    ∀ l', O.valuation (aeval Y.x (Δ.eqn j l')) ≤ O.valuation (aeval Y.x (Δ.eqn j l))

def AuxNs19 {p m : ℕ} (O : ValuationSubring K) (ω : PluriFormInternal k K p m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin p → K) (aux_sym_5829 : Fin t → Fin m → Fin p → Option (Fin Δ.count)),
    (∀ a e i, (aux_sym_5829 a e i).elim (O.valuation (z a e i) = 1) fun j => Δ.aux_decl_540 O j (z a e i) ∨
      (Δ.weight j = 0 ∧ ∃ x, Δ.aux_decl_540 O j x ∧ O.valuation x < 1)) ∧
    (∀ a, O.valuation (c a) ^ Δ.level ≤ ∏ e, ∏ i, O.valuation (z a e i) ^ (aux_sym_5829 a e i).elim 0 Δ.weight) ∧
      ω = ∑ a, (c a / ∏ e, ∏ i, z a e i) • (PiTensorProduct.tprod K fun e => wedgeD_2 k p (z a e) : PluriFormInternal k K p m)

def algHomDef_213 {p : ℕ} (m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) : Prop := 0 < p ∧
  IndependentRatios2 k p m (fun i => aux_decl_196 k m τ (f i)) ∧
    ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) → Δ.AuxNs19 O (aux_decl_196 k m τ (f i))

def numberFieldPlaceIdealDef_5 {F : Type} [Field F] [NumberField F] [Algebra k F] (y : Fin (Y.M + 1) → F) (w : FinitePlace F) : Prop :=
  ∃ j, (⨆ l, w (aeval y (Δ.eqn j l))) / (⨆ b, w (y b)) ^ Δ.deg j < 1 ∧
    1 < ((⨆ l, w (aeval y (Δ.eqn j l))) / (⨆ b, w (y b)) ^ Δ.deg j) ^ Δ.weight j *
      (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ Δ.level

def auxDef_3628 {F : Type} [Field F] [NumberField F] [Algebra k F] (y : Fin (Y.M + 1) → F) : ℝ :=
  ∑ᶠ (w : FinitePlace F) (_ : Δ.numberFieldPlaceIdealDef_5 y w), Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)

end AuxNs4000

def auxDef_6025 (Y : AuxNs400 k K) {F : Type} [Field F] [Algebra k F] (y : Fin (Y.M + 1) → F) : Prop :=
  y ≠ 0 ∧ ∀ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e → aeval Y.x G = 0 → aeval y G = 0

def numberFieldMvpolyFinrankDef_21 : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] (Y : AuxNs400 k K)
  (Δ : AuxNs4000 Y) (p m e : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) (q : Fin (p + 1) → MvPolynomial (Fin (Y.M + 1)) k)
  (c : K), Δ.algHomDef_213 m τ f → (∀ i, (q i).IsHomogeneous e ∧ aeval Y.x (q i) = c * f i) → ∀ ε > (0 : ℝ),
    ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (g : ℕ), G.IsHomogeneous g ∧ aeval Y.x G ≠ 0 ∧ ∀ d, ∃ C : ℝ,
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank ℚ F = d → ∀ y : Fin (Y.M + 1) → F, auxDef_6025 Y y →
        aeval y G ≠ 0 → Height.logHeight (fun i => aeval y (q i)) ≤
          (1 + ε) * m * Δ.auxDef_3628 y + C * (1 + Real.log |(discr F : ℝ)|)

def numberFieldPlaceMvpolyDef_29 : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] (Y : AuxNs400 k K)
  (Δ : AuxNs4000 Y) (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), Δ.algHomDef_213 m τ f →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (S : Finset (FinitePlace F)),
      ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (g : ℕ), G.IsHomogeneous g ∧ aeval Y.x G ≠ 0 ∧
        ∀ y : Fin (Y.M + 1) → F, auxDef_6025 Y y → (∀ w, Δ.numberFieldPlaceIdealDef_5 y w → w ∈ S) → aeval y G = 0

variable (k) in
def aux_sym_7139 (y : K) : Ω[K⁄k] := y⁻¹ • KaehlerDifferential.D k K y

variable (k) in
def aux_decl_422 (O : ValuationSubring K) (E : Set K) : Submodule O Ω[K⁄k] := Submodule.span O (aux_sym_7139 k '' E)

variable (k) in
def submoduleDef_122 (O : ValuationSubring K) (l : K → ℚ) (E : Set K) : Submodule O (Ω[K⁄k] × K) := Submodule.span O
  ((fun y => (aux_sym_7139 k y, (l y : K))) '' (E \ {0}) ∪ (fun c => (0, c)) '' {c | O.valuation c < 1})

def auxDef_725 (O : ValuationSubring K) (l : K → ℚ) : Prop :=
  (∀ x y, x ≠ 0 → y ≠ 0 → l (x * y) = l x + l y) ∧ ∀ x, O.valuation x = 1 → l x = 0

def galoisAlgHomDef_3 : Prop := ∀ (k K E : Type) [Field k] [CharZero k] [Field K] [Field E] [Algebra k K] [Algebra k E]
  [Algebra K E] [IsScalarTower k K E] [FiniteDimensional K E] [IsGalois K E] (O : ValuationSubring E),
  (∀ a : k, algebraMap k E a ∈ O) → ∀ y : E, (∀ σ : E ≃ₐ[K] E, (∀ x, σ x ∈ O ↔ x ∈ O) → σ y = y) →
    aux_sym_7139 k y ∈ aux_decl_422 k O (Set.range (algebraMap K E))

def galoisAlgHomDef_2 : Prop := ∀ (k K E : Type) [Field k] [CharZero k] [Field K] [Field E] [Algebra k K] [Algebra k E]
  [Algebra K E] [IsScalarTower k K E] [FiniteDimensional K E] [IsGalois K E] (O : ValuationSubring E),
  (∀ a : k, algebraMap k E a ∈ O) → (∀ (σ : E ≃ₐ[K] E) x, σ x ∈ O ↔ x ∈ O) → ∀ y : E,
    aux_sym_7139 k y ∈ aux_decl_422 k O (Set.range (algebraMap K E))

def auxDef_8498 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L]
  (O : ValuationSubring L) (E : IntermediateField k L) (y : L), (∀ a : k, algebraMap k L a ∈ O) → IsAlgebraic E y →
    aux_sym_7139 k y ∈ aux_decl_422 k O E

def algHomDef_132 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L]
  (O : ValuationSubring L) (l : L → ℚ) (E : IntermediateField k L) (y : L), (∀ a : k, algebraMap k L a ∈ O) →
    auxDef_725 O l → y ≠ 0 → IsAlgebraic E y → (aux_sym_7139 k y, (l y : L)) ∈ submoduleDef_122 k O l E

variable (k) in
def linear_map_aux (O : ValuationSubring K) (l : K → ℚ) (E T : Set K) (r : (Ω[K⁄k] × K) →ₗ[K] Ω[K⁄k] × K) : Prop :=
  (∀ y ∈ E, ∀ c, r (KaehlerDifferential.D k K y, c) = (KaehlerDifferential.D k K y, c)) ∧
    ∀ z ∈ T, z ≠ 0 → r (aux_sym_7139 k z, (l z : K)) ∈ submoduleDef_122 k O l E

def intermediateFieldAlgHomFinsetDef_2 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (O : ValuationSubring L)
  (l : L → ℚ) (E : IntermediateField k L) [IsAlgClosed E] (t : L) (T : Finset L), (∀ a : k, algebraMap k L a ∈ O) →
    auxDef_725 O l → Transcendental E t → (∀ z ∈ T, z ∈ IntermediateField.adjoin E {t}) → ∃ r, linear_map_aux k O l E T r

def auxDef_1888 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L]
  (O : ValuationSubring L) (l : L → ℚ) (E : IntermediateField k L) (T : Finset L), (∀ a : k, algebraMap k L a ∈ O) →
    auxDef_725 O l → ∃ r, linear_map_aux k O l E T r

def aux_sym_343 {p : ℕ} (D : Fin p → Derivation k K K) (u : Fin p → K) : K := (Matrix.of fun a i => D a (u i) / u i).det

def derivationDef_4 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (O : ValuationSubring K)
  (E : IntermediateField k K) (p : ℕ) (τ : Fin p → E) (T : Finset K), (∀ a : k, algebraMap k K a ∈ O) →
  IsTranscendenceBasis k τ → ∃ (u : Fin p → K) (D : Fin p → Derivation k K K), (∀ i, u i ∈ E) ∧
    (∀ a i, D a (τ i) = if a = i then 1 else 0) ∧ aux_sym_343 D u ≠ 0 ∧ ∀ z : Fin p → K, (∀ i, z i ∈ T) →
      O.valuation (aux_sym_343 D z) ≤ O.valuation (aux_sym_343 D u) ∧ ((∃ i, O.valuation (u i) ≠ 1) →
        (∀ i, O.valuation (z i) = 1) → O.valuation (aux_sym_343 D z) < O.valuation (aux_sym_343 D u))

def auxDef_196 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (p : ℕ),
  (∀ τ : Fin p → K, wedgeD_2 k p τ ≠ 0 → AlgebraicIndependent k τ) ∧ ∀ (m : ℕ) (D : Fin p → Derivation k K K),
    ∃ ev : PluriFormInternal k K p m →ₗ[K] K, ∀ z : Fin m → Fin p → K,
      ev (PiTensorProduct.tprod K fun e => wedgeD_2 k p (z e)) = ∏ e, (Matrix.of fun a i => D a (z e i)).det

def finsetDef_4 : Prop := ∀ (K ι : Type) [Field K] (A B : ι → Finset K),
  (∀ O : ValuationSubring K, ∃ i, (∀ a ∈ A i, a ∈ O) ∧ ∀ b ∈ B i, O.valuation b < 1) →
    ∃ s : Finset ι, ∀ O : ValuationSubring K, ∃ i ∈ s, (∀ a ∈ A i, a ∈ O) ∧ ∀ b ∈ B i, O.valuation b < 1

def auxDef_5635 : Prop := ∀ (K F : Type) [Field K] [Field F] (z : AuxStruct13 K F) (w : AbsoluteValue F ℝ),
  IsNonarchimedean w → ∃ O : ValuationSubring K, ∀ a ∈ z.A,
    (a ∈ O ↔ w (z.val a) ≤ 1) ∧ (O.valuation a < 1 ↔ w (z.val a) < 1)

def finsetISupDef : Prop := ∀ (K B : Type) [Field K] [CharZero K] [Fintype B] (g : B → K) (f : K), (∀ β, g β ≠ 0) →
  (∀ O : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ O) → ∃ β, f / g β ∈ O) → ∃ (G : Finset K) (N C : ℕ), 0 < N ∧
    ∀ (F : Type) [Field F] [CharZero F] (z : AuxStruct13 K F), (∀ a ∈ G, a ∈ z.A) → ∀ w : AbsoluteValue F ℝ,
      w N * w (z.val f) ≤ C * ⨆ β, w (z.val (g β))

def AuxNs311 {p : ℕ} (τ : Fin p → K) (f : Fin (p + 1) → K) (P : aux_sym_4157.Pair) (ι : P.K →+* K) (h : P.n = p)
    (τ₀ : Fin P.n → P.K) (f₀ : Fin (p + 1) → P.K) : Prop := (∀ a : k, algebraMap k K a ∈ ι.range) ∧
  (∀ i, ι (τ₀ i) = τ (i.cast h)) ∧ (∀ i, ι (f₀ i) = f i) ∧ IsTranscendenceBasis ℚ τ₀ ∧
    ∀ a i, P.aux_sym_1508 a (τ₀ i) = if a = i then 1 else 0

def AuxNs122 : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] (Y : AuxNs400 k K)
  (Δ : AuxNs4000 Y) (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), Δ.algHomDef_213 m τ f →
    ∃ P ι h τ₀ f₀, AuxNs311 (k := k) τ f P ι h τ₀ f₀

def numberFieldAlgHomDef_23 : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] (Y : AuxNs400 k K)
  (Δ : AuxNs4000 Y) (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) P ι h τ₀ f₀, Δ.algHomDef_213 m τ f →
  AuxNs311 (k := k) τ f P ι h τ₀ f₀ → ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) →
    ∃ (u : Fin P.n → P.K) (y : K), P.aux_sym_10671 u ≠ 0 ∧ y ≠ 0 ∧
      (∀ i, (f i / ι (P.aux_sym_10671 u) ^ m) ^ Δ.level / y ^ m ∈ O) ∧
      (((∀ i, O.valuation (ι (u i)) = 1) ∧ y = 1) ∨ ∃ x, O.valuation x < 1 ∧
        (y = x ^ Δ.level ∨ ∃ j, Δ.aux_decl_540 O j x ∧ y = x ^ Δ.weight j))

def numberFieldFinrankAlgHomDef_21 : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] (Y : AuxNs400 k K)
  (Δ : AuxNs4000 Y) (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) P ι h τ₀ f₀, Δ.algHomDef_213 m τ f →
  AuxNs311 (k := k) τ f P ι h τ₀ f₀ → ∃ (r : ℕ) (u : Fin r → Fin P.n → P.K) (G : Finset K) (C : ℝ),
    (∀ β, P.aux_sym_10671 (u β) ≠ 0) ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : AuxStruct13 K F),
      (∀ a ∈ G, a ∈ z.A) → (∀ a : k, z.val (algebraMap k K a) = algebraMap k F a) → ∃ a b,
        Height.logHeight (fun i => z.val (f i)) ≤
          m * aux_sym_5267 (fun β => z.val (ι (P.aux_sym_10671 (u β)))) (fun β i => z.val (ι (u β i))) a b +
            m * Δ.auxDef_3628 (fun i => z.val (Y.x i)) + C * finrank ℚ F

def numberFieldFinrankAlgHomDef_9 : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] (Y : AuxNs400 k K)
  (Δ : AuxNs4000 Y) (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), Δ.algHomDef_213 m τ f → ∀ ε > (0 : ℝ),
    ∃ G : Finset K, ∀ d, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank ℚ F = d →
      ∀ z : AuxStruct13 K F, (∀ a ∈ G, a ∈ z.A) → (∀ a : k, z.val (algebraMap k K a) = algebraMap k F a) →
        Height.logHeight (fun i => z.val (f i)) ≤
          (1 + ε) * m * Δ.auxDef_3628 (fun i => z.val (Y.x i)) + C * (1 + Real.log |(discr F : ℝ)|)

def mvpolyAlgHomFinsetDef_2 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : AuxNs400 k K) (T : Finset K),
  ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (g : ℕ), G.IsHomogeneous g ∧ aeval Y.x G ≠ 0 ∧
    ∀ (F : Type) [Field F] [Algebra k F] (y : Fin (Y.M + 1) → F), auxDef_6025 Y y → aeval y G ≠ 0 → ∃ z : AuxStruct13 K F,
      (∀ a ∈ T, a ∈ z.A) ∧ (∀ a : k, z.val (algebraMap k K a) = algebraMap k F a) ∧
        ∀ i, Y.x i ∈ z.A ∧ y i = y 0 * z.val (Y.x i)

def AuxNs100 : Prop := numberFieldFinrankFinsetDef_17 Set.univ fun C L => C * (1 + L)

end aux_sym_5167.AuxNs5216
