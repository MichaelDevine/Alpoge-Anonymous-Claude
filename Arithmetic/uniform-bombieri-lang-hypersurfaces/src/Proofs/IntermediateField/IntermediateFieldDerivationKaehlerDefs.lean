import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace76
import Proofs.Convex.ConvexMeasureIntegral2
import Proofs.Scheme.SchemeSheafIntermediateField

noncomputable section

open Metric Set Topology Module aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.aux_sym_7962.aux_sym_279
open AuxNs5459 (AuxStruct22 aux_sym_1914 aux_decl_1015 AuxNs4911 aux_sym_280 AuxNs5296 auxDef_7241 aux_sym_636 aux_sym_4501)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n d : ℕ}

variable (k) in
structure KaehlerFinsetSumStruct (y : Fin d → K) (S : Set K) (z : Fin n → K) (a : Fin n → ℕ) : Prop where
  mem : ∀ i, z i ∈ S ∧ z i ≠ 0
  span : ∀ w ∈ S, ∃ c : Fin n → K, (∀ i, c i ∈ S) ∧
    KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (z i)
  coprime : ∀ i, ∀ w ∈ S, w * (∏ j ∈ Finset.univ.erase i, z j) / z i ∈ S → w / z i ∈ S
  monomial : ∃ l, y l ≠ 0 ∧ (∀ j, y j / y l ∈ S) ∧ aux_sym_10411 (fun j => y j / y l) / ∏ i, z i ^ a i ∈ S ∧
    (∏ i, z i ^ a i) / aux_sym_10411 (fun j => y j / y l) ∈ S

def AuxStruct170 (y : Fin d → K) (A : Subalgebra k K) (z : Fin n → K) (a : Fin n → ℕ) : Prop :=
  Algebra.FormallySmooth k A ∧ KaehlerFinsetSumStruct k y A z a

def aux_decl_45 (A : Subalgebra k K) (s : K) : Subalgebra k K := Algebra.adjoin k (insert s⁻¹ A)

variable (k) in
def aux_sym_6290 {M : ℕ} (w : Fin M → K) (s : K) : Subalgebra k K := Algebra.adjoin k (range fun i => w i / s)

def aux_sym_211 (D : Fin n → Derivation k K K) (z : Fin n → K) : K := (Matrix.of fun i j => D j (z i)).det

variable (k) in
structure AuxStruct20 (y : Fin d → K) (n : ℕ) where
  M : ℕ
  N : ℕ
  w : Fin M → K
  o : Fin (n + 1) → Fin M
  s : Fin N → Fin M
  z : Fin N → Fin n → K
  a : Fin N → Fin n → ℕ
  D : Basis (Fin n) K (Derivation k K K)
  one : w (o 0) = 1
  basis : IsTranscendenceBasis k fun i : Fin n => w (o i.succ)
  dual : ∀ i j, D j (w (o i.succ)) = if i = j then 1 else 0
  ne : ∀ b, w (s b) ≠ 0
  top : IntermediateField.adjoin k (range w) = ⊤
  dom : ∀ i, AuxNs4911 k (w ∘ o) (w i) ∧ AuxNs4911 k (w ∘ s) (w i)
  aux_sym_7565 : ∀ b, AuxStruct170 y (aux_sym_6290 k w (w (s b))) (z b) (a b)

namespace AuxStruct20
variable {y : Fin d → K} (A : AuxStruct20 k y n)

def auxDef_261 (i : Fin n) : K := A.w (A.o i.succ)
def σ (b : Fin A.N) : K := A.w (A.s b)
def ring (b : Fin A.N) : Subalgebra k K := aux_sym_6290 k A.w (A.σ b)
def aux_sym_10069 (b : Fin A.N) : K := aux_sym_211 A.D (A.z b)
def auxDef_8304 (b : Fin A.N) : K := A.aux_sym_10069 b / AuxNs225 (A.a b) (A.z b)

def auxDef_9412 (c : ℕ) : Prop := (∀ O : ValuationSubring K, (∀ x : k, algebraMap k K x ∈ O) → ∃ b, ∀ x ∈ A.ring b, x ∈ O) ∧
  ∀ b, A.aux_sym_10069 b ≠ 0 ∧ IsTranscendenceBasis k (A.z b) ∧ IsFractionRing (A.ring b) K ∧ ∀ b',
    (∀ i, (A.σ b / A.σ b') ^ c * A.z b i ∈ A.ring b') ∧ (A.σ b / A.σ b') ^ c * (A.aux_sym_10069 b' / A.aux_sym_10069 b) ∈ A.ring b' ∧
      (A.σ b / A.σ b') ^ c * (A.auxDef_8304 b / A.auxDef_8304 b') ∈ A.ring b'

def AuxNs1035 (R : Subalgebra k K) : Prop := (∀ i, A.w i ∈ R) ∧ (∀ i, y i ∈ R ∧ ∀ j, (y i - y j)⁻¹ ∈ R) ∧
  ∀ b, (A.σ b)⁻¹ ∈ R ∧ A.aux_sym_10069 b ∈ R ∧ (A.aux_sym_10069 b)⁻¹ ∈ R ∧ ∀ i, (A.z b i)⁻¹ ∈ R

end AuxStruct20

def derivationDef_119 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ),
  (∀ ξ : Fin n → K, IsTranscendenceBasis k ξ →
    ∃ D : Basis (Fin n) K (Derivation k K K), ∀ i j, D j (ξ i) = if i = j then 1 else 0) ∧
  ∀ D : Basis (Fin n) K (Derivation k K K),
    (∀ (d : ℕ) (y : Fin d → K), Algebra.IsAlgebraic (IntermediateField.adjoin k (range y)) K →
      ∃ b : Fin n → Fin d, IsTranscendenceBasis k (y ∘ b)) ∧
    (HasTrdeg2 k K n → ∀ z : Fin n → K, IsTranscendenceBasis k z ↔ aux_sym_211 D z ≠ 0) ∧
    ∀ D' : Basis (Fin n) K (Derivation k K K), ∃ c ≠ (0 : K), ∀ u, auxDef_13294 D' u = c * auxDef_13294 D u

def auxDef_10002 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n d : ℕ) (y : Fin (d + 2) → K),
  Nonempty (AuxNs400 k K) → HasTrdeg2 k K n → Function.Injective y → y 0 = 0 → y 1 = 1 → ∃ Y : AuxNs400 k K, ∀ b,
    Algebra.FormallySmooth k (Y.aux_sym_7565 b) ∧ ∀ q : PrimeSpectrum (Y.aux_sym_7565 b), q.asIdeal.IsMaximal →
      ∃ (z : Fin n → K) (a : Fin n → ℕ), KaehlerFinsetSumStruct k y (subalgebraDef_22 (Y.aux_sym_7565 b) q) z a

def subalgebraDef_9 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (A : Subalgebra k K), ∀ s ∈ A, s ≠ 0 →
  (∀ x, x ∈ aux_decl_45 A s ↔ ∃ e : ℕ, s ^ e * x ∈ A) ∧ (Algebra.FormallySmooth k A → Algebra.FormallySmooth k (aux_decl_45 A s)) ∧
    ∀ (n d : ℕ) (y : Fin d → K) (z : Fin n → K) (a : Fin n → ℕ), KaehlerFinsetSumStruct k y A z a → KaehlerFinsetSumStruct k y (aux_decl_45 A s) z a

def auxDef_9999 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n d : ℕ) (y : Fin d → K) (A : Subalgebra k K)
  (q : PrimeSpectrum A) (z : Fin n → K) (a : Fin n → ℕ), A.FG → KaehlerFinsetSumStruct k y (subalgebraDef_22 A q) z a →
    ∃ s : A, s ∉ q.asIdeal ∧ KaehlerFinsetSumStruct k y (aux_decl_45 A s) z a

def intermediateFieldSubalgebraDef_2 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : AuxNs400 k K) (P : Subalgebra k K → Prop),
  (∀ b (q : PrimeSpectrum (Y.aux_sym_7565 b)), q.asIdeal.IsMaximal → ∃ s : Y.aux_sym_7565 b, s ∉ q.asIdeal ∧ P (aux_decl_45 (Y.aux_sym_7565 b) s)) →
  ∃ (M N : ℕ) (w : Fin (M + 1) → K) (s : Fin N → Fin (M + 1)), w 0 = 1 ∧ IntermediateField.adjoin k (range w) = ⊤ ∧
    (∀ i, AuxNs4911 k (w ∘ s) (w i)) ∧ ∀ b, w (s b) ≠ 0 ∧ P (aux_sym_6290 k w (w (s b)))

def auxDef_8338 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n d : ℕ) (y : Fin (d + 2) → K),
  Nonempty (AuxNs400 k K) → HasTrdeg2 k K n → Function.Injective y → y 0 = 0 → y 1 = 1 → Nonempty (AuxStruct20 k y n)

def derivationSubalgebraDef : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n d : ℕ) (y : Fin d → K)
  (A : Subalgebra k K) [IsFractionRing A K] (D : Basis (Fin n) K (Derivation k K K)) (z z' : Fin n → K)
  (a a' : Fin n → ℕ), Function.Injective y → KaehlerFinsetSumStruct k y A z a → KaehlerFinsetSumStruct k y A z' a' →
    aux_sym_211 D z ≠ 0 ∧ aux_sym_211 D z' / aux_sym_211 D z ∈ A ∧ aux_sym_211 D z' / AuxNs225 a' z' / (aux_sym_211 D z / AuxNs225 a z) ∈ A

def AuxNs1830 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n d : ℕ) (y : Fin d → K)
  (A : AuxStruct20 k y n), Function.Injective y → ∃ c, A.auxDef_9412 c

def AuxNs426 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n M : ℕ) (A : Subalgebra k K)
  [IsFractionRing A K] (z : Fin n → K) (x : Fin M → K), Algebra.adjoin k (range (Sum.elim z x)) = A →
  Algebra.FormallySmooth k A → IsTranscendenceBasis k z → (∀ j, ∃ c : Fin n → K, (∀ i, c i ∈ A) ∧
    KaehlerDifferential.D k K (x j) = ∑ i, c i • KaehlerDifferential.D k K (z i)) →
  ∃ (f : Fin M → MvPolynomial (Fin n ⊕ Fin M) k) (g : MvPolynomial (Fin n ⊕ Fin M) k),
    (∀ i, MvPolynomial.aeval (Sum.elim z x) (f i) = 0 ∧ ∀ j,
      MvPolynomial.aeval (Sum.elim z x) (MvPolynomial.pderiv (Sum.inr j) (f i)) = if i = j then 1 else 0) ∧
    MvPolynomial.aeval (Sum.elim z x) g = 1 ∧
      ∀ h, MvPolynomial.aeval (Sum.elim z x) h = 0 → g * h ∈ Ideal.span (range f)

def aux_sym_6058 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (d r : ℕ) (y : Fin (d + 2) → K) (x : Fin r → K),
  y 1 = 1 → Algebra.IsAlgebraic (IntermediateField.adjoin k (range y)) K →
    ∃ (s : K) (e : ℕ), s ≠ 0 ∧ ∀ i, AuxNs4911 k (fun a => y a ^ e) (s * x i)

def AuxNs6901 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n d : ℕ) (y : Fin (d + 2) → K) (S : Set K)
  (z : Fin n → K) (a : Fin n → ℕ) (D : Fin n → Derivation k K K) (O : ValuationSubring K), y 0 = 0 → KaehlerFinsetSumStruct k y S z a →
  (∀ x ∈ S, x ∈ O) → ∃ u : Fin n → K, ((∀ i j, i ≠ j → O.valuation (y i - y j) = 1) → ∀ i, O.valuation (u i) = 1) ∧
    O.valuation (auxDef_13294 D u) = O.valuation (aux_sym_211 D z / AuxNs225 a z)

variable [Algebra k ℂ]

def aux_sym_7939 (R : Subalgebra k K) : Type := R →ₐ[k] ℂ

open Classical in
def aux_sym_7939.val {R : Subalgebra k K} (s : K) (φ : aux_sym_7939 R) : ℂ := if h : s ∈ R then (show R →ₐ[k] ℂ from φ) ⟨s, h⟩ else 0

instance (R : Subalgebra k K) : TopologicalSpace (aux_sym_7939 R) := .induced (fun φ s => φ.val s) Pi.topologicalSpace

def aux_sym_7939.aux_sym_317 {R : Subalgebra k K} {ι : Type} (s : ι → K) (φ : aux_sym_7939 R) (i : ι) : ℂ := φ.val (s i)

def mvpolySubalgebraAevalDef_3 (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) : Subalgebra k K :=
  Algebra.adjoin k (insert t (insert (MvPolynomial.aeval ξ Δ)⁻¹ (range ξ)))

def mvpolyAlgHomComplexDef_9 (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Ω : Set (aux_sym_7939 (mvpolySubalgebraAevalDef_3 ξ t Δ))) :
    aux_sym_2191 (aux_sym_7939 (mvpolySubalgebraAevalDef_3 ξ t Δ)) n := ⟨Ω, aux_sym_7939.aux_sym_317 ξ, MvPolynomial.map (algebraMap k ℂ) Δ⟩

section
variable {R : Subalgebra k K} (U : aux_sym_2191 (aux_sym_7939 R) n)

def derivationComplexDerivDef (D : Fin n → Derivation k K K) : Prop := ∀ s ∈ R, ∀ j, D j s ∈ R ∧ ∀ O τ, U.auxDef_2664 O τ → ∀ ζ ∈ O,
  fderiv ℂ (aux_sym_7939.val s ∘ τ) ζ (aux_decl_1015 j) = (τ ζ).val (D j s)

variable (R) in
def AuxNs377 : Prop := ∀ (ι : Type) [Fintype ι] (g : ι → K) (f : K), (∀ i, g i ∈ R) → f ∈ R → AuxNs4911 k g f →
  ∃ B : ℝ, ∀ φ : aux_sym_7939 R, ‖φ.val f‖ ^ 2 ≤ B * aux_sym_1914 (φ.aux_sym_317 g)

def AuxNs6438 : Prop := ∀ h, U.AuxNs3221 h → (∃ φ ∈ U.Ω, h φ ≠ 0) → ∃ f ≠ (0 : K), ∀ (ι : Type) [Fintype ι] [Nonempty ι]
  (g : ι → K) (s : K) (B : ℝ), (∀ i, g i ∈ R) → s ∈ R → (∀ φ ∈ U.Ω, ‖h φ * φ.val s‖ ^ 2 ≤ B * aux_sym_1914 (φ.aux_sym_317 g)) →
    AuxNs4911 k g (f * s)

structure DerivationStruct (ξ : Fin n → K) (D : Fin n → Derivation k K K) : Prop where
  fg : R.FG
  aux_sym_645 : U.auxDef_10289
  aux_sym_9227 : IsClopen U.Ω
  proj : U.p = aux_sym_7939.aux_sym_317 ξ
  aux_sym_11016 : ∀ s ∈ R, U.AuxNs3221 (aux_sym_7939.val s)
  aux_sym_2725 : derivationComplexDerivDef U D
  aux_sym_5639 : AuxNs377 R
  aux_sym_9318 : AuxNs6438 U

def AuxStruct20.aux_sym_257 {y : Fin d → K} (A : AuxStruct20 k y n) (c : ℕ) (φ : aux_sym_7939 R) : ℝ :=
  Real.log (aux_sym_1914 (φ.aux_sym_317 fun b => A.σ b ^ c * A.auxDef_8304 b)) - c * U.α φ

def AuxStruct20.AuxNs2932 {y : Fin d → K} (A : AuxStruct20 k y n) (b : Fin A.N) (T : AuxNs444 (aux_sym_7939 R) n) : Prop :=
  (∀ φ ∈ T.V.Ω, T.V.p φ = φ.aux_sym_317 (A.z b) ∧ T.J φ = φ.val (A.aux_sym_10069 b)) ∧ ∃ Φ : AuxStruct22 n → aux_sym_7939 (A.ring b),
    ContinuousOn Φ (closedBall T.c (2 * T.r)) ∧ (∀ ζ ∈ closedBall T.c (2 * T.r), (Φ ζ).aux_sym_317 (A.z b) = ζ) ∧
      ∀ ζ ∈ T.aux_sym_94, ∀ s ∈ A.ring b, (T.ι ζ).val s = (Φ ζ).val s

end

def complexDef_330 (P : ∀ {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n : ℕ},
    (Fin n → K) → K → MvPolynomial (Fin n) k → aux_sym_280 n → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (ξ : Fin n → K) (t : K)
    (Δ : MvPolynomial (Fin n) k) (Z : aux_sym_280 n), AuxNs5296 ξ t Δ Z → P ξ t Δ Z

def auxDef_419 : Prop := complexDef_330 fun {k _} _ _ _ _ {n} ξ t Δ Z =>
  IsEmbedding (fun φ : aux_sym_7939 (mvpolySubalgebraAevalDef_3 ξ t Δ) => (φ.aux_sym_317 ξ, φ.val t)) ∧
  range (fun φ : aux_sym_7939 (mvpolySubalgebraAevalDef_3 ξ t Δ) => (φ.aux_sym_317 ξ, φ.val t)) = Z.aux_sym_8060 ∧ MvPolynomial.aeval ξ Δ ≠ 0 ∧
  (∀ S : Polynomial (MvPolynomial (Fin n) k), auxDef_7241 ξ t S ∈ mvpolySubalgebraAevalDef_3 ξ t Δ ∧
    ∀ φ : aux_sym_7939 (mvpolySubalgebraAevalDef_3 ξ t Δ), φ.val (auxDef_7241 ξ t S) = aux_sym_636 (aux_sym_4501 S) (φ.aux_sym_317 ξ, φ.val t)) ∧
  ∀ s ∈ mvpolySubalgebraAevalDef_3 ξ t Δ, ∀ᶠ e : ℕ in Filter.atTop,
    ∃ S : Polynomial (MvPolynomial (Fin n) k), auxDef_7241 ξ t S = MvPolynomial.aeval ξ Δ ^ e * s

def auxDef_11853 : Prop := complexDef_330 fun ξ t Δ _ => (mvpolyAlgHomComplexDef_9 ξ t Δ univ).mvpolyEvalDef_9 ∧
  Nonempty (aux_sym_7939 (mvpolySubalgebraAevalDef_3 ξ t Δ)) ∧ ∀ s ∈ mvpolySubalgebraAevalDef_3 ξ t Δ, (mvpolyAlgHomComplexDef_9 ξ t Δ univ).AuxNs3221 (aux_sym_7939.val s)

def derivationDef_34 : Prop := complexDef_330 fun {k K} _ _ _ _ {n} ξ t Δ _ => ∀ D : Fin n → Derivation k K K,
  (∀ i j, D j (ξ i) = if i = j then 1 else 0) → derivationComplexDerivDef (mvpolyAlgHomComplexDef_9 ξ t Δ univ) D

def auxDef_7980 : Prop := complexDef_330 fun ξ t Δ _ => AuxNs377 (mvpolySubalgebraAevalDef_3 ξ t Δ)

def auxDef_8339 : Prop := complexDef_330 fun ξ t Δ _ => ∀ Ω, IsClopen Ω → AuxNs6438 (mvpolyAlgHomComplexDef_9 ξ t Δ Ω)

def derivationSubalgebraComplexDef_4 : Prop := ∀ (k K ι : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] [Finite ι] (n : ℕ)
  (ξ : Fin n → K) (D : Fin n → Derivation k K K) (u : ι → K), Nonempty (AuxNs400 k K) → IsTranscendenceBasis k ξ →
  (∀ i j, D j (ξ i) = if i = j then 1 else 0) →
    ∃ (R : Subalgebra k K) (U : aux_sym_2191 (aux_sym_7939 R) n), DerivationStruct U ξ D ∧ ∀ i, u i ∈ R

def mvpolySubalgebraComplexDef_3 : Prop := ∀ (k K ι : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (A : Subalgebra k K) (x : ι → K),
  Algebra.adjoin k (range x) = A → IsClosedEmbedding (aux_sym_7939.aux_sym_317 x : aux_sym_7939 A → ι → ℂ) ∧
    range (aux_sym_7939.aux_sym_317 x : aux_sym_7939 A → ι → ℂ) = {v | ∀ h : MvPolynomial ι k, MvPolynomial.aeval x h = 0 → MvPolynomial.aeval v h = 0}

def subalgebraComplexDef_2 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n d : ℕ) (y : Fin d → K)
  (A : Subalgebra k K) [IsFractionRing A K] (z : Fin n → K) (a : Fin n → ℕ), A.FG → AuxStruct170 y A z a →
    IsTranscendenceBasis k z → IsLocalHomeomorph (aux_sym_7939.aux_sym_317 z : aux_sym_7939 A → AuxStruct22 n)

def continuousCompactDistDef : Prop := ∀ (n : ℕ) (E : Type) [TopologicalSpace E] (p : E → AuxStruct22 n) (Q : Set E),
  IsLocalHomeomorph p → IsCompact Q → ∃ (N : ℕ) (c : Fin N → AuxStruct22 n) (r : Fin N → ℝ) (Φ : Fin N → AuxStruct22 n → E),
    (∀ γ, 0 < r γ ∧ ContinuousOn (Φ γ) (closedBall (c γ) (2 * r γ)) ∧ ∀ ζ ∈ closedBall (c γ) (2 * r γ), p (Φ γ ζ) = ζ) ∧
      ∀ x ∈ Q, ∃ γ, p x ∈ ball (c γ) (r γ) ∧ Φ γ (p x) = x

def mvpolySubalgebraComplexDef_5 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (A R : Subalgebra k K)
  [IsFractionRing A K] [Nonempty (aux_sym_7939 R)] (z : Fin n → K), A ≤ R → R.FG → (∀ i, z i ∈ A) → IsTranscendenceBasis k z →
  ∃ (H : MvPolynomial (Fin n) ℂ) (e : aux_sym_7939 A → aux_sym_7939 R), H ≠ 0 ∧ ContinuousOn e {φ | MvPolynomial.eval (φ.aux_sym_317 z) H ≠ 0} ∧
    ∀ φ : aux_sym_7939 A, MvPolynomial.eval (φ.aux_sym_317 z) H ≠ 0 → ∀ ψ : aux_sym_7939 R, ψ = e φ ↔ ∀ s ∈ A, ψ.val s = φ.val s

def AuxNs318 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (R : Subalgebra k K)
  (U : aux_sym_2191 (aux_sym_7939 R) n) (ξ z : Fin n → K) (D : Fin n → Derivation k K K), DerivationStruct U ξ D → (∀ i, z i ∈ R) →
  aux_sym_211 D z ≠ 0 → (aux_sym_211 D z)⁻¹ ∈ R → U.Indep (fun i => aux_sym_7939.val (z i)) 1 ∧ ∀ H : MvPolynomial (Fin n) ℂ, H ≠ 0 →
    ∃ V J, U.auxDef_8378 V J ∧ V.Ω = {φ ∈ U.Ω | MvPolynomial.eval (φ.aux_sym_317 z) V.Δ ≠ 0} ∧
      (∀ ζ, MvPolynomial.eval ζ V.Δ ≠ 0 → MvPolynomial.eval ζ H ≠ 0) ∧
        ∀ φ ∈ V.Ω, V.p φ = φ.aux_sym_317 z ∧ J φ = φ.val (aux_sym_211 D z)

def subalgebraComplexDef_6 (P : ∀ {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n d : ℕ} {y : Fin (d + 2) → K}
    {R : Subalgebra k K}, AuxStruct20 k y n → aux_sym_2191 (aux_sym_7939 R) n → ℕ → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n d c : ℕ) (y : Fin (d + 2) → K) (A : AuxStruct20 k y n)
    (R : Subalgebra k K) (U : aux_sym_2191 (aux_sym_7939 R) n), Function.Injective y → y 0 = 0 → y 1 = 1 → A.auxDef_9412 c → A.AuxNs1035 R →
      DerivationStruct U A.auxDef_261 A.D → P A U c

def auxDef_7516 : Prop := subalgebraComplexDef_6 fun A U _ => ∃ (N : ℕ) (b : Fin N → Fin A.N) (T : Fin N → AuxNs444 _ _),
  AuxNs295 U T ∧ ∀ γ, A.AuxNs2932 (b γ) (T γ)

def auxDef_13183 : Prop := subalgebraComplexDef_6 fun {_ _} _ _ _ _ {_ _ y _} A U c => U.continuousDef_25 (aux_sym_7939.aux_sym_317 y) ∧
  ∀ (N : ℕ) (b : Fin N → Fin A.N) (T : Fin N → AuxNs444 _ _), AuxNs295 U T → (∀ γ, A.AuxNs2932 (b γ) (T γ)) →
    aux_decl_856 U (aux_sym_7939.aux_sym_317 y) (A.aux_sym_257 U c) T (fun γ => aux_sym_7939.val (A.σ (b γ))) (A.a ∘ b) c

def auxDef_5159 : Prop := subalgebraComplexDef_6 fun {k K} _ _ _ _ {_ _ y _} A U c => ∀ q : ℕ, 0 < q →
  U.aux_sym_7037 (A.aux_sym_257 U c - aux_sym_18 (aux_sym_7939.aux_sym_317 y) + (q : ℝ)⁻¹ • U.α) → ∃ (e : ℕ) (f : K), 0 < e ∧ f ≠ 0 ∧
    ∀ (O : ValuationSubring K) b, (∀ x ∈ A.ring b, x ∈ O) → ∀ j, ∃ i,
      O.valuation (y j ^ (e * q) * f) ≤ O.valuation (A.auxDef_8304 b) ^ (e * q) * O.valuation (A.w (A.o i)) ^ e

end aux_sym_5167.aux_sym_7962.aux_sym_279
