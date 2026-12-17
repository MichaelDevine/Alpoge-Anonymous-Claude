import Proofs.Measure.MeasureComplexFilter2
import Proofs.Measure.MeasureMvpolyLinIndep
import Proofs.Measure.MeasurableMeasureIntegral43
import Proofs.Measure.MeasureIntegralMvpoly13
import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerDefs

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962
open AuxNs5459 (AuxStruct22 aux_sym_1914)

section
variable {X Y : Type} [TopologicalSpace X] {n : ℕ}

def aux_sym_2191.comp (U : aux_sym_2191 X n) (x : X) : aux_sym_2191 X n := ⟨connectedComponentIn U.Ω x, U.p, U.Δ⟩

def aux_sym_2191.AuxNs4283 (U : aux_sym_2191 X n) (f : X → ℂ) (x : X) (μ : ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ z in 𝓝[U.Ω] x, ‖f z‖ ≤ C * ‖U.p z - U.p x‖ ^ μ

def aux_sym_2191.AuxNs1114 (U : aux_sym_2191 X (n + 1)) (c : ℕ) (x : X) (μ : ℕ) : Prop := ∃ c' : ℕ, ∀ l : ℕ,
  ∃ F : Fin ((l * μ + n).choose (n + 1)) → X → ℂ, (∀ i, F i ∈ U.aux_decl_379 (((l * c + c' : ℕ) : ℝ) • U.α)) ∧
    ∀ a : Fin ((l * μ + n).choose (n + 1)) → ℂ, U.AuxNs4283 (∑ i, a i • F i) x (l * μ) → a = 0

def aux_sym_2191.aux_sym_363 (U : aux_sym_2191 X n) (c : ℕ) (x : X) (μ : ℕ) : Set X :=
  {z ∈ U.Ω | ∀ f ∈ U.aux_decl_379 ((c : ℝ) • U.α), U.AuxNs4283 f x μ → f z = 0}

def aux_sym_2191.AuxNs6579 (U : aux_sym_2191 X n) (c : ℕ) : Prop :=
  ∀ x₀ ∈ U.Ω, ∃ f ∈ U.aux_decl_379 ((c : ℝ) • U.α), f x₀ = 1 ∧ ∀ x ∈ U.aux_sym_124 (U.p x₀), x ≠ x₀ → f x = 0

def auxDef_8959 {W B : Type} (a : Y → B) (b : W → B) (z : {z : Y × W // a z.1 = b z.2}) : Y := z.1.1

end

namespace Core

structure AuxStruct306 : Prop where
  aux_sym_2842 : aux_sym_116.auxDef_10178
  aux_sym_4992 : aux_sym_116.complexDef_50
  aux_sym_7572 : aux_sym_116.frequentlyFilterDef
  aux_sym_1624 : aux_sym_116.tendstoNhdsDef
  aux_sym_6452 : aux_sym_116.complexDef_532
  common : aux_sym_116.AuxNs95
  aux_sym_9720 : aux_sym_116.auxDef_8902
  aux_sym_8654 : aux_sym_116.auxDef_10079
  aux_sym_10674 : aux_sym_116.auxDef_1822
  aux_sym_8082 : aux_sym_116.auxDef_4676
  evaluation : aux_sym_116.auxDef_196
  aux_sym_9675 : aux_sym_116.AuxNs2755
  aux_sym_9955 : aux_sym_116.auxDef_5919
  aux_sym_5803 : aux_sym_116.derivDef_3
  aux_sym_4093 : aux_sym_116.sumDef_152
  dual : aux_sym_116.Dual
  lowerBound : aux_sym_116.AuxNs337
  limit : aux_sym_116.AuxNs370
  aux_sym_10411 : AuxNs362.AuxNs4035
  aux_sym_1299 : AuxNs20.complexContinuousExpDef
  aux_sym_1828 : AuxNs20.complexOptionSumDef_7
  aux_sym_2615 : aux_sym_279.derivationSubalgebraComplexDef_4
  aux_sym_1170 : aux_sym_279.derivationDef_119

def mvpolyComplexDef_23 : Prop := ∀ (n : ℕ) (Δ : MvPolynomial (Fin n) ℂ), ∃ c : ℕ, ∀ (X : Type) [TopologicalSpace X]
  (U : aux_sym_2191 X n), U.mvpolyEvalDef_9 → U.Δ = Δ → U.AuxNs6579 c

def AuxNs272 : Prop := ∀ (n μ : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n), U.mvpolyEvalDef_9 → ∀ x ∈ U.Ω,
  (∀ f, U.aux_sym_8435 f → ∃ q : MvPolynomial (Fin n) ℂ, U.AuxNs4283 (fun z => f z - MvPolynomial.eval (U.p z - U.p x) q) x μ) ∧
  (∀ q : MvPolynomial (Fin n) ℂ, U.AuxNs4283 (fun z => MvPolynomial.eval (U.p z - U.p x) q) x μ ↔
    q ∈ Ideal.span (range MvPolynomial.X) ^ μ) ∧
  ∀ A : Submodule ℂ (X → ℂ), (∀ f ∈ A, U.aux_sym_8435 f) → ∃ l : A →ₗ[ℂ] (Fin ((μ + n - 1).choose n) → ℂ),
    ∀ f, l f = 0 → U.AuxNs4283 f.1 x μ

def auxDef_9808 : Prop := ∀ (n c μ : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n), U.mvpolyEvalDef_9 → U.AuxNs6579 c →
  ∀ x ∈ U.Ω, (∀ ξ, (U.aux_sym_363 c x μ ∩ U.aux_sym_124 ξ).ncard ≤ (μ + n - 1).choose n) ∧ ∃ (r : ℕ) (g : Fin r → X → ℂ),
    (∀ i, g i ∈ U.aux_decl_379 ((c : ℝ) • U.α) ∧ U.AuxNs4283 (g i) x μ) ∧ U.aux_sym_363 c x μ = {z ∈ U.Ω | ∀ i, g i z = 0}

def mvpolyIdealComplexDef_13 : Prop := ∀ (n r : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n) (g : Fin r → X → ℂ), U.mvpolyEvalDef_9 →
  (∀ i, U.AuxNs3221 (g i)) → ∃ I : Ideal (MvPolynomial (Fin n) ℂ),
    U.p '' {z ∈ U.Ω | ∀ i, g i z = 0} = {ξ | MvPolynomial.eval ξ U.Δ ≠ 0 ∧ ∀ Q ∈ I, MvPolynomial.eval ξ Q = 0} ∧
    ∀ Q ∈ I, ∃ a : Fin r → X → ℂ, (∀ i, U.aux_sym_8435 (a i)) ∧ ∀ z ∈ U.Ω, MvPolynomial.eval (U.p z) Q = ∑ i, a i z * g i z

def AuxNs3721 : Prop := ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℂ)) (Δ : MvPolynomial (Fin n) ℂ),
  {ξ : AuxStruct22 n | MvPolynomial.eval ξ Δ ≠ 0 ∧ ∀ Q ∈ I, MvPolynomial.eval ξ Q = 0}.Infinite →
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K) (u : Fin n → K) (i : Fin n), IsTranscendenceBasis ℂ ![u i] ∧
      IntermediateField.adjoin ℂ (range u) = ⊤ ∧ MvPolynomial.aeval u Δ ≠ 0 ∧ ∀ Q ∈ I, MvPolynomial.aeval u Q = 0

def mvpolyIdealComplexDef_42 : Prop := ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℂ)) (Δ : MvPolynomial (Fin n) ℂ),
  {ξ : AuxStruct22 n | MvPolynomial.eval ξ Δ ≠ 0 ∧ ∀ Q ∈ I, MvPolynomial.eval ξ Q = 0}.Infinite →
    ∃ (Y : Type) (_ : TopologicalSpace Y) (C : aux_sym_2191 Y 1) (γ : Y → AuxStruct22 n) (i : Fin n), C.auxDef_10289 ∧ Continuous γ ∧
      (∀ l, C.AuxNs3221 fun y => γ y l) ∧ ∀ y, γ y i = C.p y 0 ∧ MvPolynomial.eval (γ y) Δ ≠ 0 ∧
        ∀ Q ∈ I, MvPolynomial.eval (γ y) Q = 0

def continuousDef_4 : Prop := ∀ (k d : ℕ) (Y W B : Type) [TopologicalSpace Y] [TopologicalSpace W] [TopologicalSpace B]
  (C : aux_sym_2191 Y k) (a : Y → B) (b : W → B) (O : Set B), Continuous a → MapsTo a C.Ω O → IsCoveringMapOn b O →
    IsCoveringMapOn (auxDef_8959 a b) C.Ω ∧ ((∀ t ∈ O, (b ⁻¹' {t}).encard = d) → C.AuxNs151 (auxDef_8959 a b) d)

def eventuallyFilterContinuousDef : Prop := ∀ (n N : ℕ) (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (A : AuxStruct14 X) (U : aux_sym_2191 X n)
  (C : aux_sym_2191 Y 1) (ι : Y → X), A.continuousDef_28 U → C.auxDef_10289 → Continuous ι → MapsTo ι C.Ω U.Ω →
  (∀ i, C.AuxNs3221 fun y => U.p (ι y) i) → (¬ ∃ ξ, ∀ y ∈ C.Ω, U.p (ι y) = ξ) → ∀ᶠ j in atTop,
    ∀ z ∈ (C.pull (auxDef_8959 ι (A.proj j))).Ω, N < ((C.pull (auxDef_8959 ι (A.proj j))).comp z).aux_sym_377

def mvpolyIdealComplexDef_6 : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (A : AuxStruct14 X) (U : aux_sym_2191 X n)
  (I : Ideal (MvPolynomial (Fin n) ℂ)), U.mvpolyEvalDef_9 → A.continuousDef_28 U →
  {ξ : AuxStruct22 n | MvPolynomial.eval ξ U.Δ ≠ 0 ∧ ∀ Q ∈ I, MvPolynomial.eval ξ Q = 0}.Infinite → ∀ᶠ j in atTop,
    ∀ (r : ℕ) (g : Fin r → A.AuxNs345 j → ℂ), (∀ i, (U.pull (A.proj j)).AuxNs3221 (g i)) →
      (∀ ξ, {z ∈ (U.pull (A.proj j)).aux_sym_124 ξ | ∀ i, g i z = 0}.ncard ≤ N) → ∃ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 ∧
        (∀ Q ∈ I, MvPolynomial.eval ξ Q = 0) ∧ ∀ z ∈ (U.pull (A.proj j)).aux_sym_124 ξ, ∃ i, g i z ≠ 0

def AuxNs3282 : Prop := ∀ (n c μ : ℕ) (X : Type) [TopologicalSpace X] (A : AuxStruct14 X) (U : aux_sym_2191 X n) (z : A.Z),
  U.mvpolyEvalDef_9 → A.continuousDef_28 U → (∀ j, (U.pull (A.proj j)).AuxNs6579 c) → A.π z ∈ U.Ω →
    ∃ j, ((U.pull (A.proj j)).aux_sym_363 c (Quotient.mk'' z) μ).Finite

def mvpolyComplexEvalDef_37 : Prop := ∀ (n r : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n) (g : Fin r → X → ℂ), U.mvpolyEvalDef_9 →
  (∀ i, U.AuxNs3221 (g i)) → {z ∈ U.Ω | ∀ i, g i z = 0}.Finite → ∀ x ∈ U.Ω, ∃ (e : ℕ) (u : MvPolynomial (Fin n) ℂ),
    MvPolynomial.eval (U.p x) u ≠ 0 ∧ ∀ k, ∃ a : Fin r → X → ℂ, (∀ i, U.aux_sym_8435 (a i)) ∧
      ∀ z ∈ U.Ω, MvPolynomial.eval (U.p z) u * (U.p z k - U.p x k) ^ e = ∑ i, a i z * g i z

def mvpolySubmoduleIdealDef : Prop := ∀ (n r e l T : ℕ) (g : Fin r → MvPolynomial (Fin n) ℂ) (J : Ideal (MvPolynomial (Fin n) ℂ)),
  Ideal.span (range g) ^ l ≤ J → (∀ k, MvPolynomial.X k ^ e ∈ Ideal.span (range g) ⊔ J) → n * e ≤ T → ∀ q,
    ∃ q' ∈ Submodule.span ℂ {h | ∃ (β : Fin r → ℕ) (s : MvPolynomial (Fin n) ℂ), ∑ i, β i ≤ l ∧ s.totalDegree ≤ T ∧
      h = s * ∏ i, g i ^ β i}, q - q' ∈ J

def AuxNs1688 : Prop := ∀ (n c μ : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X (n + 1)), U.mvpolyEvalDef_9 →
  U.AuxNs6579 c → ∀ x ∈ U.Ω, (U.aux_sym_363 c x μ).Finite → U.AuxNs1114 c x μ ∧ (U.comp x).AuxNs1114 c x μ

def measureDef_2 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (A : AuxStruct14 X) (U : aux_sym_2191 X (n + 1)), U.auxDef_10289 →
  A.continuousDef_28 U → ∃ c : ℕ, ∀ μ : ℕ, ∃ (i : ℕ) (z : A.AuxNs345 i), A.proj i z ∈ U.Ω ∧ volume ((U.p ∘ A.proj i) ''
    {w ∈ ((U.pull (A.proj i)).comp z).Ω | ((U.pull (A.proj i)).comp z).AuxNs1114 c w μ}) ≠ 0

def auxDef_12178 : Prop := ∀ (n c μ t r : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X (n + 1)) (Λ : X → ℝ)
  (x : Fin r → X), U.auxDef_10289 → U.AuxNs627 Λ → 0 < t → (∀ i, x i ∈ U.Ω ∧ U.AuxNs1114 c (x i) (t * μ) ∧ ∃ k : ℕ, 0 < k ∧
    ∃ σ ∈ U.aux_decl_379 ((k : ℝ) • Λ), σ (x i) ≠ 0 ∧ ∀ j < i, U.AuxNs4283 σ (x j) (k * μ)) →
    r * μ ^ (n + 1) ≤ U.aux_sym_10069 (Λ + (c / t : ℝ) • U.α)

def auxDef_10182 : Prop := ∀ (n c μ t : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X (n + 1)) (Λ : X → ℝ), U.auxDef_10289 →
  U.AuxNs627 Λ → 0 < μ → 0 < t → volume (U.p '' {w ∈ U.Ω | U.AuxNs1114 c w (t * μ)}) ≠ 0 → ∃ (r : ℕ) (x : Fin r → X),
    Function.Injective x ∧ (∀ i, x i ∈ U.Ω) ∧ r * μ ^ (n + 1) ≤ U.aux_sym_10069 (Λ + (c / t : ℝ) • U.α) ∧
      ∀ k : ℕ, 0 < k → ∀ σ ∈ U.aux_decl_379 ((k : ℝ) • Λ), (∀ i, U.AuxNs4283 σ (x i) (k * μ)) → σ = 0

def auxDef_6385 : Prop := ∀ (n r : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X (n + 1)) (x : Fin r → X),
  U.auxDef_10289 → Function.Injective x → (∀ i, x i ∈ U.Ω) → ∃ (V : aux_sym_2191 X (n + 1)) (χ : X → ℝ),
    U.auxDef_8378 V 1 ∧ V.p = U.p ∧ V.AuxNs179 χ ∧
    (∀ (Λ : X → ℝ) (μ : ℕ), U.AuxNs627 Λ → ∀ f ∈ V.aux_decl_379 (Λ + (μ : ℝ) • χ),
      ∃ g ∈ U.aux_decl_379 Λ, EqOn g f V.Ω ∧ ∀ i, U.AuxNs4283 g (x i) μ) ∧
    ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (d μ : ℕ) (L : X → ℝ), U.AuxNs151 π d → U.AuxNs627 L →
      dim ((U.pull π).aux_decl_379 (L ∘ π)) ≤ dim ((V.pull π).aux_decl_379 ((L + (μ : ℝ) • χ) ∘ π)) + r * (d * (μ + n).choose (n + 1))

def aux_sym_348 : Prop := ∀ (n c μ t i : ℕ) (X : Type) [TopologicalSpace X] (A : AuxStruct14 X) (U : aux_sym_2191 X (n + 1)) (ψ : X → ℝ)
  (V : aux_sym_2191 (A.AuxNs345 i) (n + 1)) (L : A.AuxNs345 i → ℝ), A.AuxNs203 U ψ → V.auxDef_10289 → MapsTo (A.proj i) V.Ω U.Ω →
  V.p = U.p ∘ A.proj i → V.AuxNs627 (ψ ∘ A.proj i) → V.AuxNs179 L → 0 < μ → 0 < t →
  volume (V.p '' {w ∈ V.Ω | V.AuxNs1114 c w (t * μ)}) ≠ 0 → ∀ η > (0 : ℝ), ∀ᶠ j in atTop, ∀ h : i ≤ j,
    (dim ((V.pull (A.aux_sym_302 h)).aux_decl_379 (L ∘ A.aux_sym_302 h)) : ℝ) ≤ (A.N j).relIndex (A.N i) * ((μ + n).choose (n + 1) /
      μ ^ (n + 1) * V.aux_sym_10069 (L - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + ((c + 1) / t : ℝ) • V.α) + η)

def AuxNs4726 : Prop := ∀ (n i : ℕ) (X : Type) [TopologicalSpace X] (A : AuxStruct14 X) (U : aux_sym_2191 X (n + 1))
  (z : A.AuxNs345 i), U.auxDef_10289 → A.proj i z ∈ U.Ω → ∃ r : ℕ, r ≤ (A.N i).index ∧ ∀ φ, U.AuxNs627 φ →
    r * ((U.pull (A.proj i)).comp z).aux_sym_10069 (φ ∘ A.proj i) ≤ (U.pull (A.proj i)).aux_sym_10069 (φ ∘ A.proj i) ∧ ∀ j (h : i ≤ j),
      dim ((U.pull (A.proj j)).aux_decl_379 (φ ∘ A.proj j)) ≤
        r * dim ((((U.pull (A.proj i)).comp z).pull (A.aux_sym_302 h)).aux_decl_379 (φ ∘ A.proj j))

def aux_decl_607 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (A : AuxStruct14 X) (U : aux_sym_2191 X (n + 1)) (ψ L : X → ℝ),
  U.auxDef_10289 → A.AuxNs203 U ψ → A.continuousDef_28 U → U.AuxNs627 ψ → U.AuxNs179 L → ∀ η > (0 : ℝ), ∀ᶠ j in atTop,
    ((n + 1).factorial * dim ((U.pull (A.proj j)).aux_decl_379 (L ∘ A.proj j)) : ℝ) ≤
      (A.N j).index * (U.aux_sym_10069 (L - (1 / 2 : ℝ) • ψ) + η)

def complexEventuallyNhdsDef_11 : Prop := ∀ (X : Type) [TopologicalSpace X] (C : aux_sym_2191 X 1) (κ θ : X → ℝ) (m : ℝ), C.mvpolyEvalDef_9 →
  C.AuxNs179 κ → C.AuxNs627 θ → 0 < m → (∀ σ a, C.auxDef_9398 σ → (∀ ξ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), C.p (σ s) ≠ ξ) →
    complexEventuallyNhdsDef_13 σ θ a → a = 0 ∨ a ≤ -m) → C.aux_sym_127 (fun x => ENNReal.ofReal (Real.exp (κ x - θ x / m))) < ⊤ →
    C.aux_sym_327 κ - 2 * C.aux_sym_327 θ / m ≤ 2 * C.aux_sym_2928

def AuxNs2355 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (A : AuxStruct14 X) (U V : aux_sym_2191 X (n + 1)) (J : X → ℂ)
  (κ θ : X → ℝ), U.auxDef_10289 → U.AuxNs179 κ → U.AuxNs179 θ → A.auxDef_1181 U θ →
  (∀ ε > (0 : ℝ), U.aux_sym_127 (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) < ⊤) → U.auxDef_8378 V J → ∀ η > (0 : ℝ),
    ∀ᶠ j in atTop, ∀ᶠ L in aux_sym_51 n,
      (A.N j).index * (n * V.aux_sym_377 + (V.aux_sym_8850 κ - η)) ≤ 2 * ((V.pull (A.proj j)).aux_sym_215 L).aux_sym_2928

def AuxNs384 : Prop := ∀ (n m M : ℕ) (X : Type) [TopologicalSpace X] (A : AuxStruct14 X) (U V : aux_sym_2191 X (n + 1))
  (ψ κ θ : X → ℝ) (v : ℤ × ℤ × ℤ), A.aux_decl_860 U ψ κ θ m → U.AuxNs1162 V (U.aux_sym_4646 ((m : ℝ) • ψ) κ v) → ∀ η > (0 : ℝ),
  ∃ R : ℕ → ℝ, (∀ k : ℕ, 1 ≤ k → k * V.aux_sym_377 + (n * V.aux_sym_377 + (V.aux_sym_8850 κ - η)) / 2 ≤ (fwdDiff 1)^[n] R k) ∧
    (∀ k : ℕ, 1 ≤ k →
      (k : ℝ) ^ (n + 1) * V.aux_sym_377 - (2 * n + 4) * k ^ n * ((n + 1) * V.aux_sym_8850 U.α) ≤ (n + 1).factorial * R k) ∧
    ∀ k ≤ M, (n + 1).factorial * R k ≤ U.aux_sym_10069 (κ + (k : ℝ) • U.aux_sym_4646 ((m : ℝ) • ψ) κ v - (1 / 2 : ℝ) • ψ) + η

def auxDef_2924 : Prop := ∀ (n c l : ℕ) (X : Type) [TopologicalSpace X] (U V' : aux_sym_2191 X (n + 1)) (Λ : X → ℝ),
  U.auxDef_10289 → U.AuxNs627 Λ → U.AuxNs124 Λ c → 0 < l → U.AuxNs1162 V' ((l : ℝ) • Λ) →
    ∃ V, U.AuxNs1162 V (Λ + (c + 1 : ℝ) • U.α) ∧ V'.aux_sym_377 / l ^ (n + 1) + (c + 1) * ((n + 1) * V'.aux_sym_8850 U.α / l ^ n) ≤ V.aux_sym_377

def auxDef_4275 : Prop := AuxNs263 → AuxStruct306 → auxDef_8153 → mvpolyComplexDef_23

def auxDef_7221 : Prop := AuxNs263 → AuxNs272

def auxDef_12657 : Prop := AuxNs263 → AuxNs272 → auxDef_9808

def auxDef_4042 : Prop := AuxNs263 → mvpolyIdealComplexDef_13

def auxDef_9263 : Prop := AuxStruct306 → AuxNs3721 → mvpolyIdealComplexDef_42

def auxDef_6972 : Prop := AuxNs263 → AuxNs3762 → continuousDef_4 → eventuallyFilterContinuousDef

def auxDef_4413 : Prop := AuxNs263 → AuxNs3762 → continuousDef_12 → mvpolyIdealComplexDef_42 → continuousDef_4 → eventuallyFilterContinuousDef → mvpolyIdealComplexDef_6

def auxDef_6258 : Prop := AuxNs263 → AuxNs3762 → auxDef_9808 → mvpolyIdealComplexDef_13 → mvpolyIdealComplexDef_6 → AuxNs3282

def auxDef_6179 : Prop := mvpolyIdealComplexDef_13 → mvpolyComplexEvalDef_37

def auxDef_11881 : Prop := AuxNs263 → AuxNs272 → auxDef_9808 → mvpolyComplexEvalDef_37 → mvpolySubmoduleIdealDef → AuxNs1688

def auxDef_14241 : Prop := AuxNs263 → AuxNs3762 → mvpolyComplexDef_23 → AuxNs3282 → AuxNs1688 → measureDef_2

def auxDef_4216 : Prop := AuxNs263 → AuxStruct306 → auxDef_12178

def auxDef_13388 : Prop := AuxNs263 → AuxStruct306 → auxDef_12178 → auxDef_10182

def auxDef_4062 : Prop := AuxNs263 → AuxNs4497 → AuxNs272 → auxDef_6385

def auxDef_10808 : Prop := AuxNs263 → AuxStruct306 → AuxNs3762 → auxDef_10182 → auxDef_6385 → aux_sym_348

def AuxNs5598 : Prop := AuxNs263 → AuxStruct306 → AuxNs3762 → AuxNs4726

def auxDef_12851 : Prop := AuxNs263 → AuxStruct306 → AuxNs3762 → measureDef_2 → aux_sym_348 → AuxNs4726 → aux_decl_607

def auxDef_1426 : Prop := AuxNs263 → AuxStruct306 → complexEventuallyNhdsDef_11

def auxDef_4772 : Prop := AuxNs263 → AuxNs4497 → AuxStruct306 → AuxNs3762 → continuousDef_12 → complexEventuallyNhdsDef_11 → AuxNs2355

def auxDef_13464 : Prop := AuxNs263 → AuxNs4497 → AuxStruct306 → AuxNs3762 → aux_decl_607 → AuxNs2355 → AuxNs384

def auxDef_11977 : Prop := AuxNs263 → AuxStruct306 → auxDef_2924

def auxDef_9573 : Prop := AuxNs263 → AuxStruct306 → AuxNs384 → auxDef_2924 → auxDef_11865

structure AuxNs5867 : Prop where
  aux_sym_1227 : AuxNs3721
  fld_1870 : continuousDef_4
  fld_1111 : mvpolySubmoduleIdealDef
  aux_sym_1231 : auxDef_4275
  taylor : auxDef_7221
  aux_sym_5509 : auxDef_12657
  aux_sym_10977 : auxDef_4042
  aux_sym_4908 : auxDef_9263
  aux_sym_9330 : auxDef_6972
  uncovered : auxDef_4413
  aux_sym_426 : auxDef_6258
  primary : auxDef_6179
  aux_sym_4749 : auxDef_11881
  aux_sym_978 : auxDef_14241
  aux_sym_9632 : auxDef_4216
  aux_sym_4485 : auxDef_13388
  aux_sym_1268 : auxDef_4062
  star : auxDef_10808
  components : AuxNs5598
  deep : auxDef_12851
  aux_sym_820 : auxDef_1426
  aux_sym_1944 : auxDef_4772
  between : auxDef_13464
  aux_sym_7847 : auxDef_11977
  aux_sym_10116 : auxDef_9573

theorem AuxNs5867.top (s : AuxNs5867) (l : AuxNs263) (c : AuxNs4497) (p : auxDef_8153) (e : AuxStruct306) (v : AuxNs3762) (a : continuousDef_12) :
    auxDef_11865 := by
  have aux_sym_1231 := s.aux_sym_1231 l e p
  have taylor := s.taylor l
  have aux_sym_5509 := s.aux_sym_5509 l taylor
  have aux_sym_10977 := s.aux_sym_10977 l
  have aux_sym_4908 := s.aux_sym_4908 e s.aux_sym_1227
  have aux_sym_9330 := s.aux_sym_9330 l v s.fld_1870
  have uncovered := s.uncovered l v a aux_sym_4908 s.fld_1870 aux_sym_9330
  have aux_sym_426 := s.aux_sym_426 l v aux_sym_5509 aux_sym_10977 uncovered
  have primary := s.primary aux_sym_10977
  have aux_sym_4749 := s.aux_sym_4749 l taylor aux_sym_5509 primary s.fld_1111
  have aux_sym_978 := s.aux_sym_978 l v aux_sym_1231 aux_sym_426 aux_sym_4749
  have aux_sym_9632 := s.aux_sym_9632 l e
  have aux_sym_4485 := s.aux_sym_4485 l e aux_sym_9632
  have aux_sym_1268 := s.aux_sym_1268 l c taylor
  have star := s.star l e v aux_sym_4485 aux_sym_1268
  have components := s.components l e v
  have deep := s.deep l e v aux_sym_978 star components
  have aux_sym_820 := s.aux_sym_820 l e
  have aux_sym_1944 := s.aux_sym_1944 l c e v a aux_sym_820
  have between := s.between l c e v deep aux_sym_1944
  have aux_sym_7847 := s.aux_sym_7847 l e
  have aux_sym_10116 := s.aux_sym_10116 l e between aux_sym_7847
  exact aux_sym_10116

end Core
end aux_sym_5167.aux_sym_7962
