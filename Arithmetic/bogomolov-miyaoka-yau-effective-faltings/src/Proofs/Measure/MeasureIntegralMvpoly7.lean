import Proofs.Complex.ComplexLogFinset
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly92
import Proofs.NumberField.NumberFieldPlaceMvpoly93
import Proofs.Measure.MeasureMvpolyLinIndep

noncomputable section

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder

namespace aux_sym_5167.aux_sym_7962.aux_sym_3661
open AuxNs3968 AuxNs5282
open AuxNs5459 (AuxStruct22 aux_sym_1914)

section
variable {g : ℕ} {A : Subalgebra ℂ ℂ⸨X⸩}

abbrev aux_sym_1508 (y : ℂ⸨X⸩) : ℂ⸨X⸩ := LaurentSeries.derivative ℂ y

def aux_sym_4531 (A : Subalgebra ℂ ℂ⸨X⸩) : Set ℂ⸨X⸩ := {ω | (∀ n < 0, ω.coeff n = 0) ∧ ∀ y ∈ A, (y * ω).coeff (-1) = 0}

def aux_sym_233 (C : AuxStruct209 ℂ g) (a : Fin g) : ℕ := Nat.nth (· ∈ C.aux_sym_7455) a

def aux_sym_36 (C : AuxStruct209 ℂ g) (a : Fin g) : ℂ⸨X⸩ := HahnSeries.ofPowerSeries ℤ ℂ
  (PowerSeries.mk fun n => (if n + 1 = aux_sym_233 C a then 1 else 0) - (C.f (n + 1)).coeff (-(aux_sym_233 C a : ℤ)))

def aux_sym_14 (C C' : AuxStruct209 ℂ g) : ℂ := (Matrix.of fun a b => (aux_sym_36 C a).coeff (aux_sym_233 C' b - 1 : ℤ)).det

def AuxNs5071 (φ a : A) (D : ℂ[X]) (ω : ℂ⸨X⸩) : Prop := D ≠ 0 ∧ a.1 * aux_sym_1508 φ.1 = (aeval φ D).1 * ω

def aux_sym_1195 (φ a : A) (D : ℂ[X]) : ℝ≥0∞ := ∫⁻ T : ℂ, ∑' x : aux_sym_8060 φ T, ‖x.1 a / D.eval T‖ₑ ^ 2

def polyMatrixComplexDef_2 (C : AuxStruct209 ℂ g) (H : Matrix (Fin g) (Fin g) ℂ) : Prop := H.PosDef ∧ ∀ (c : Fin g → ℂ) (φ a : C.ring)
  (D : ℂ[X]), φ.1.order < 0 → AuxNs5071 φ a D (∑ i, c i • aux_sym_36 C i) → aux_sym_1195 φ a D = ENNReal.ofReal (star c ⬝ᵥ H.mulVec c).re

end

def aux_decl_748 : Prop := ∀ (g : ℕ) (C : AuxStruct209 ℂ g), C.AuxNs91 →
  (∀ a b, (aux_sym_36 C a).coeff (aux_sym_233 C b - 1 : ℤ) = if a = b then 1 else 0) ∧
  (∀ ω : ℂ⸨X⸩, ω ∈ aux_sym_4531 C.ring ↔ ω = ∑ a, ω.coeff (aux_sym_233 C a - 1 : ℤ) • aux_sym_36 C a) ∧
  (∑ a, aux_sym_233 C a = ∑ i ∈ C.aux_sym_7455, i ∧ StrictMono (aux_sym_233 C) ∧ range (aux_sym_233 C) = C.aux_sym_7455) ∧
  ∀ (C' : AuxStruct209 ℂ g) (μ : ℂˣ) Φ, C.AuxNs199 C' μ Φ → (∀ y, aux_sym_1508 (Φ y) = Φ (aux_sym_1508 y) * aux_sym_1508 (Φ (HahnSeries.single 1 1))) ∧
    ∀ ω ∈ aux_sym_4531 C.ring, Φ ω * aux_sym_1508 (Φ (HahnSeries.single 1 1)) ∈ aux_sym_4531 C'.ring

def polyLaurentSubalgebraDef : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k : ℕ) (φ f y : A), AuxNs923 A γ → 0 < k → AuxNs2916 k φ.1 →
  AuxNs2916 (k + 1) f.1 → ∃ Q : ℂ[X], (∀ T, (aux_sym_8060 φ T).ncard = k → ∑ᶠ x ∈ aux_sym_8060 φ T, x y = Q.eval T) ∧
    ∀ n : ℤ, (y.1 * aux_sym_1508 φ.1 * φ.1 ^ (-n - 1)).coeff (-1) = if 0 ≤ n then -Q.coeff n.toNat else 0

def AuxNs266 : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k : ℕ) (φ f : A) (ω : ℂ⸨X⸩), AuxNs923 A γ → 0 < k → AuxNs2916 k φ.1 →
  AuxNs2916 (k + 1) f.1 → ((∀ y ∈ A, (y * ω).coeff (-1) = 0) → (∀ D, AuxNs1743 k φ D → ∃ a, AuxNs5071 φ a D ω) ∧
    ∀ a D y, AuxNs5071 φ a D ω → ∃ Q : ℂ[X], Q.coeff 0 = -(y.1 * ω / φ.1).coeff (-1) ∧
      ∀ᶠ T in cofinite, ∑ᶠ x ∈ aux_sym_8060 φ T, x y * x a = D.eval T * Q.eval T) ∧
  ∀ a D, AuxNs5071 φ a D ω → (∀ y, ∃ Q : ℂ[X], ∀ᶠ T in cofinite, ∑ᶠ x ∈ aux_sym_8060 φ T, x y * x a = D.eval T * Q.eval T) →
    ∀ y ∈ A, (y * ω).coeff (-1) = 0

def AuxNs290 : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k n : ℕ) (φ a : A), AuxNs923 A γ → 0 < k → AuxNs2916 k φ.1 → a ≠ 0 →
  a.1.order = -n → ∃ c > (0 : ℝ), ∃ R, ∀ x : A →ₐ[ℂ] ℂ, R < ‖x φ‖ → c * ‖x φ‖ ^ n ≤ ‖x a‖ ^ k ∧ c * ‖x a‖ ^ k ≤ ‖x φ‖ ^ n

def polyLaurentSubalgebraDef_3 : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k : ℕ) (φ f a : A) (D : ℂ[X]) (ω : ℂ⸨X⸩), AuxNs923 A γ → 0 < k →
  AuxNs2916 k φ.1 → AuxNs2916 (k + 1) f.1 → IsIntegrallyClosed A → AuxNs5071 φ a D ω → (aux_sym_1195 φ a D < ⊤ ↔ ω ∈ aux_sym_4531 A)

def AuxNs440 : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ : ℕ) (φ a φ' a' : A) (D D' : ℂ[X]) (ω : ℂ⸨X⸩), AuxNs923 A γ →
  IsIntegrallyClosed A → φ.1.order < 0 → φ'.1.order < 0 → AuxNs5071 φ a D ω → AuxNs5071 φ' a' D' ω →
    aux_sym_1195 φ a D = aux_sym_1195 φ' a' D'

def sum_aux_7 : Prop := ∀ (g : ℕ) (C : AuxStruct209 ℂ g), C.AuxNs91 → IsIntegrallyClosed C.ring → (∃ H, polyMatrixComplexDef_2 C H) ∧
  ∀ (C' : AuxStruct209 ℂ g) (μ : ℂˣ) Φ H H', C.AuxNs124 → C'.AuxNs91 → C.AuxNs199 C' μ Φ → polyMatrixComplexDef_2 C H → polyMatrixComplexDef_2 C' H' →
    H.det.re * ‖aux_sym_14 C' C‖ ^ 2 = ‖(μ : ℂ)‖ ^ (2 * ∑ a, aux_sym_233 C a) * H'.det.re

def complexDerivDistDef_4 {g : ℕ} (C : ℂ → AuxStruct209 ℂ g) : Prop := ∃ r > (0 : ℝ),
  (∀ j w, DifferentiableOn ℂ (fun s => (C s).c j w) (ball 0 r)) ∧ ∀ s ∈ ball (0 : ℂ) r, (C s).aux_sym_7455 = (C 0).aux_sym_7455 ∧ (C s).AuxNs91

def detComplexEventuallyDef : Prop := ∀ (g : ℕ) (C : ℂ → AuxStruct209 ℂ g), 0 < g → complexDerivDistDef_4 C → ∃ c > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℂ),
  ∀ H, polyMatrixComplexDef_2 (C s) H → c ≤ H.det.re

def AuxNs1022 : Prop := ∀ (g : ℕ) (C C' : ℂ → AuxStruct209 ℂ g) (μ : ℂ → ℂˣ) (j w : ℕ), 0 < g → complexDerivDistDef_4 C' →
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), (C s).AuxNs91 ∧ (C s).AuxNs124 ∧ (C s).AuxNs285 ∧ (C s).aux_sym_7455 = (C 0).aux_sym_7455 ∧
    ∃ Φ, (C s).AuxNs199 (C' s) (μ s) Φ) → AnalyticAt ℂ (fun s => aux_sym_14 (C' s) (C 0)) 0 ∧ ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      aux_sym_14 (C' s) (C 0) ≠ 0 ∧ ‖(μ s * aux_sym_14 (C' s) (C 0)) ^ w * (C s).c j w‖ ≤ M

def sumDef_17 : Prop := ∀ (g N : ℕ) (e : ℤ) (C C' : ℂ → AuxStruct209 ℂ g), 0 < g → AuxNs6188 C N e C' →
  (∀ s, (C s).AuxNs91 ∧ (C s).AuxNs124 ∧ (C s).AuxNs285 ∧ (C s).aux_sym_7455 = (C 0).aux_sym_7455 ∧ IsIntegrallyClosed (C s).ring) →
  ∃ v ≥ (0 : ℝ), (∀ j w : ℕ, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(C s).c j w‖ * ‖s‖ ^ (w * (e / N + v)) ≤ M) ∧
    ∃ c > (0 : ℝ), ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ H, polyMatrixComplexDef_2 (C s) H →
      c * ‖s‖ ^ (2 * ((∑ a, aux_sym_233 (C 0) a : ℕ) * (e / N) - v)) ≤ H.det.re

section
variable {B Y : Type}

def mvpolyAevalDef_37 (C : aux_sym_2191 B 1) (T : aux_sym_2191 Y 2) (q : Y → B) (x : B) : aux_sym_2191 Y 1 :=
  ⟨{y ∈ T.Ω | q y = x}, fun y _ => T.p y 1, MvPolynomial.aeval ![MvPolynomial.C (C.p x 0), MvPolynomial.X 0] T.Δ⟩

def aux_decl_196 (F : aux_sym_2191 Y 1) (N : ℕ) : aux_sym_2191 (Fin N → Y) N :=
  ⟨{y | ∀ j, y j ∈ F.Ω}, fun y j => F.p (y j) 0, ∏ j, MvPolynomial.rename (fun _ => j) F.Δ⟩

def mvpolyProdDef_15 (C : aux_sym_2191 B 1) (T : aux_sym_2191 Y 2) (q : Y → B) (N : ℕ) : aux_sym_2191 (B × (Fin N → Y)) (N + 1) :=
  ⟨{z | z.1 ∈ C.Ω ∧ ∀ j, z.2 j ∈ T.Ω ∧ q (z.2 j) = z.1}, fun z => Fin.cons (C.p z.1 0) fun j => T.p (z.2 j) 1,
    MvPolynomial.rename (fun _ => 0) C.Δ * ∏ j : Fin N, MvPolynomial.rename ![0, j.succ] T.Δ⟩

def aux_sym_144 {g l : ℕ} (F : (Fin (l * g) → Y) → ℂ) (y : Fin g → Y) : ℂ := ∑ σ : Fin l → Equiv.Perm (Fin g),
  (∏ m, (Equiv.Perm.sign (σ m) : ℂ)) * F fun j => y (σ (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)

variable [TopologicalSpace B] [TopologicalSpace Y]

def matrixComplexNormDef_2 {g : ℕ} (F : aux_sym_2191 Y 1) (h : Fin g → Y → ℂ) (H : Matrix (Fin g) (Fin g) ℂ) : Prop := H.PosDef ∧
  (∀ i, F.aux_sym_8435 (h i)) ∧ (∀ f ∈ F.aux_decl_76 0, ∃ c : Fin g → ℂ, ∀ y ∈ F.Ω, f y = ∑ i, c i * h i y) ∧
    ∀ c : Fin g → ℂ, F.aux_sym_127 (fun y => ‖∑ i, c i * h i y‖ₑ ^ 2) = ENNReal.ofReal (star c ⬝ᵥ H.mulVec c).re

def AuxNs4917 (C : aux_sym_2191 B 1) (T : aux_sym_2191 Y 2) (q : Y → B) : Prop := C.mvpolyEvalDef_9 ∧ T.mvpolyEvalDef_9 ∧ ContinuousOn q T.Ω ∧
  (∀ y ∈ T.Ω, q y ∈ C.Ω ∧ T.p y 0 = C.p (q y) 0) ∧ ∀ x ∈ C.Ω, (mvpolyAevalDef_37 C T q x).Δ ≠ 0

end

def complexNormLogDef_2 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X (n + 1)) (t : ℂ), U.mvpolyEvalDef_9 →
  (U.slice (Pi.single 0 t)).Δ ≠ 0 → ∀ f ∈ (U.slice (Pi.single 0 t)).aux_decl_76 0,
    ∃ F ∈ U.aux_decl_76 fun x => 2 * Real.log (1 + ‖U.p x 0‖ ^ 2), EqOn F f (U.slice (Pi.single 0 t)).Ω

def continuousEnnrealNnrealDef_2 : Prop := ∀ (N : ℕ) (B Y : Type) [TopologicalSpace B] [TopologicalSpace Y] (C : aux_sym_2191 B 1)
  (T : aux_sym_2191 Y 2) (q : Y → B), AuxNs4917 C T q → (mvpolyProdDef_15 C T q N).mvpolyEvalDef_9 ∧
  (∀ G : B × (Fin N → Y) → ℝ≥0∞, ContinuousOn G (mvpolyProdDef_15 C T q N).Ω →
    (mvpolyProdDef_15 C T q N).aux_sym_127 G = C.aux_sym_127 fun x => (aux_decl_196 (mvpolyAevalDef_37 C T q x) N).aux_sym_127 fun y => G (x, y)) ∧
  ∀ x ∈ C.Ω, (mvpolyAevalDef_37 C T q x).mvpolyEvalDef_9 ∧ (aux_decl_196 (mvpolyAevalDef_37 C T q x) N).mvpolyEvalDef_9 ∧
    ((mvpolyProdDef_15 C T q N).slice (Pi.single 0 (C.p x 0))).Δ ≠ 0 ∧
    (∀ F, (mvpolyProdDef_15 C T q N).aux_sym_8435 F → (aux_decl_196 (mvpolyAevalDef_37 C T q x) N).aux_sym_8435 fun y => F (x, y)) ∧
    ∀ G : B × (Fin N → Y) → ℝ≥0∞, ContinuousOn G (mvpolyProdDef_15 C T q N).Ω →
      ((mvpolyProdDef_15 C T q N).slice (Pi.single 0 (C.p x 0))).aux_sym_127 G =
        ∑' x' : C.aux_sym_124 (C.p x), (aux_decl_196 (mvpolyAevalDef_37 C T q x') N).aux_sym_127 fun y => G (x', y)

def AuxNs213 : Prop := ∀ (g N : ℕ) (Y : Type) [TopologicalSpace Y] (F : aux_sym_2191 Y 1) (h : Fin g → Y → ℂ), F.mvpolyEvalDef_9 →
  matrixComplexNormDef_2 F h 1 → (∀ d : (Fin N → Fin g) → ℂ, (aux_decl_196 F N).aux_sym_127 (fun y => ‖∑ I, d I * ∏ j, h (I j) (y j)‖ₑ ^ 2) =
    ENNReal.ofReal (aux_sym_1914 d)) ∧ ∀ G, (aux_decl_196 F N).aux_sym_8435 G → (aux_decl_196 F N).aux_sym_127 (fun y => ‖G y‖ₑ ^ 2) < ⊤ →
      ∃ d : (Fin N → Fin g) → ℂ, ∀ y ∈ (aux_decl_196 F N).Ω, G y = ∑ I, d I * ∏ j, h (I j) (y j)

def matrixDetComplexDef_20 : Prop := ∀ (g l : ℕ) (Y : Type) [TopologicalSpace Y] (F : aux_sym_2191 Y 1) (h : Fin g → Y → ℂ) H, F.mvpolyEvalDef_9 →
  matrixComplexNormDef_2 F h H → (∃ y : Fin g → Y, (∀ j, y j ∈ F.Ω) ∧ (Matrix.of fun i j => h i (y j)).det ≠ 0) ∧
  (aux_decl_196 F (l * g)).aux_sym_127 (fun y => ‖∏ j, h (finProdFinEquiv.symm j).2 (y j)‖ₑ ^ 2) < ⊤ ∧
  ∀ G, (aux_decl_196 F (l * g)).aux_sym_8435 G → (aux_decl_196 F (l * g)).aux_sym_127 (fun y => ‖G y‖ₑ ^ 2) < ⊤ → ∃ ξ : ℂ,
    (∀ y : Fin g → Y, (∀ j, y j ∈ F.Ω) → aux_sym_144 G y = ξ * (Matrix.of fun i j => h i (y j)).det ^ l) ∧
      ENNReal.ofReal (‖ξ‖ ^ 2 * H.det.re ^ l) ≤ g.factorial ^ l * (aux_decl_196 F (l * g)).aux_sym_127 fun y => ‖G y‖ₑ ^ 2

def matrixDetComplexDef_74 : Prop := ∀ (g l : ℕ) (B Y : Type) [TopologicalSpace B] [TopologicalSpace Y] (C : aux_sym_2191 B 1)
  (T : aux_sym_2191 Y 2) (q : Y → B) (h : Fin g → Y → ℂ) (H : B → Matrix (Fin g) (Fin g) ℂ), AuxNs4917 C T q →
  (∀ i, T.aux_sym_8435 (h i)) → (∀ x ∈ C.Ω, matrixComplexNormDef_2 (mvpolyAevalDef_37 C T q x) h (H x)) → ∀ t, ∃ ξ, C.aux_sym_8435 ξ ∧ (∀ x ∈ C.aux_sym_124 t, ξ x = 1) ∧
    C.aux_sym_127 (fun x => ENNReal.ofReal (‖ξ x‖ ^ 2 * (H x).det.re ^ l / (1 + aux_sym_1914 (C.p x)) ^ 2)) < ⊤

def aux_sym_368 : Prop := ∀ (B : Type) [TopologicalSpace B] (C : aux_sym_2191 B 1) (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ)
  (σ : Fin k → ℂ → B) (r : ℝ) (G : B → ℝ) (a : Fin k → ℝ), C.mvpolyEvalDef_9 → C.mvpolyComplexContinuousDef β e σ r →
  (∀ i, ∃ c > (0 : ℝ), ∀ᶠ s in 𝓝[≠] (0 : ℂ), c * ‖s‖ ^ (2 * a i) ≤ G (σ i s)) → (∀ (l : ℕ) t, ∃ ξ, C.aux_sym_8435 ξ ∧
    (∀ x ∈ C.aux_sym_124 t, ξ x = 1) ∧ C.aux_sym_127 (fun x => ENNReal.ofReal (‖ξ x‖ ^ 2 * G x ^ l / (1 + aux_sym_1914 (C.p x)) ^ 2)) < ⊤) →
    0 ≤ ∑ i, a i

def mvpolyPolyAlgHomDef_19 : Prop := ∀ (g k : ℕ) (C : AuxStruct209 ℂ g) (φ f : C.ring) (a : Fin g → C.ring) (D : ℂ[X]) H (Y : Type)
  [TopologicalSpace Y] (F : aux_sym_2191 Y 1) (x : Y → C.ring →ₐ[ℂ] ℂ) (h : Fin g → Y → ℂ), C.AuxNs91 →
  IsIntegrallyClosed C.ring → 0 < k → AuxNs2916 k φ.1 → AuxNs2916 (k + 1) f.1 → (∀ i, AuxNs5071 φ (a i) D (aux_sym_36 C i)) →
  polyMatrixComplexDef_2 C H → F.mvpolyEvalDef_9 → (∀ T, MvPolynomial.eval T F.Δ ≠ 0 → BijOn x (F.aux_sym_124 T) (aux_sym_8060 φ (T 0))) →
  F.AuxNs3221 (fun y => x y f) → (∀ i, F.aux_sym_8435 (h i) ∧ ∀ y ∈ F.Ω, h i y = x y (a i) / D.eval (F.p y 0)) → matrixComplexNormDef_2 F h H

def complexFinsetDef_3 : Prop := ∀ (g : ℕ) (B : Type) [TopologicalSpace B] (U : aux_sym_2191 B 1) (C : B → AuxStruct209 ℂ g) (G : Finset ℕ),
  0 < g → U.mvpolyEvalDef_9 → (∀ x, (C x).AuxNs91 ∧ (C x).AuxNs285 ∧ (C x).aux_sym_7455 = G ∧ IsIntegrallyClosed (C x).ring) →
  (∀ j w, U.AuxNs3221 fun x => (C x).c j w) → ∃ (T : aux_sym_2191 (B × ℂ × ℂ) 2) (h : Fin g → B × ℂ × ℂ → ℂ),
    AuxNs4917 U T Prod.fst ∧ (∀ i, T.aux_sym_8435 (h i)) ∧ ∀ x ∈ U.Ω, ∀ H, polyMatrixComplexDef_2 (C x) H → matrixComplexNormDef_2 (mvpolyAevalDef_37 U T Prod.fst x) h H

def mvpolyComplexEvalDef_16 : Prop := ∀ (k d m : ℕ) (B : Type) [TopologicalSpace B] (U : aux_sym_2191 B 1) (u : B → AuxNs1909 k d)
  (E : Fin (m + 1) → B → ℂ), 0 < k → U.mvpolyEvalDef_9 → (∀ i, U.AuxNs3221 fun x => (u x).1 i) → (∀ i, U.AuxNs3221 (E i)) →
  (∀ x ∈ U.Ω, (∃ i, E i x ≠ 0) ∧ ∀ T : ℂ, ∑ i, E i x * T ^ (i : ℕ) ≠ 0 → ((u x).F T).Separable) →
  ∃ T : aux_sym_2191 (B × ℂ × ℂ) 2, AuxNs4917 U T Prod.fst ∧ (∀ z, T.p z = ![U.p z.1 0, z.2.1]) ∧ (T.AuxNs3221 fun z => z.2.2) ∧
    (∀ f, U.aux_sym_8435 f → T.aux_sym_8435 fun z => f z.1) ∧ (∀ z ∈ T.Ω, ∑ i, E i z.1 * z.2.1 ^ (i : ℕ) ≠ 0) ∧
    T.Ω = {z | z.1 ∈ U.Ω ∧ MvPolynomial.eval (T.p z) T.Δ ≠ 0 ∧ ((u z.1).F z.2.1).IsRoot z.2.2}

def AuxNs6362 : Prop := ∀ (g : ℕ) (B : Type) [TopologicalSpace B] (U : aux_sym_2191 B 1) (C : B → AuxStruct209 ℂ g) (G : Finset ℕ)
  (ψ : B → ℝ) (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → B) (r : ℝ), U.mvpolyEvalDef_9 →
  U.mvpolyComplexContinuousDef β e σ r → ComplexFinsetStruct U C G ψ → ∃ b v : Fin k → ℝ, ∑ i, v i ≤ (∑ i ∈ G, i : ℕ) * ∑ i, b i ∧ ∀ i, 0 ≤ v i ∧
    complexEventuallyNhdsDef_13 (σ i) ψ (-b i) ∧ ∀ j w : ℕ, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(C (σ i s)).c j w‖ * ‖s‖ ^ (w * (b i + v i)) ≤ M

structure AuxStruct306 : Prop where
  fld_1119 : AuxNs5282.AuxNs2638
  aux_sym_4016 : AuxNs5282.laurentSubalgebraComplexDef_3
  fld_1465 : AuxNs5282.polyLaurentSubalgebraDef_2
  aux_sym_7593 : AuxNs5282.AuxNs782
  lattice : AuxNs5282.AuxNs460
  aux_sym_9313 : AuxNs5282.polyLaurentRingHomDef
  family : AuxNs5282.AuxNs409
  aux_sym_6335 : AuxNs5282.AuxNs3069
  aux_sym_10183 : AuxNs5282.auxDef_42
  aux_sym_1088 : AuxNs5282.eventuallyDef_17
  aux_sym_7914 : AuxNs3968.auxDef_12298
  root : AuxNs3968.AuxNs153
  aux_sym_9134 : AuxNs3968.AuxNs4260
  normalForm : AuxNs3968.AuxNs40
  aux_sym_8896 : AuxNs3968.laurentAlgHomDef_4
  aux_sym_614 : AuxNs20.mvpolyComplexEventuallyDef_15
  aux_sym_1299 : AuxNs20.complexContinuousExpDef
  aux_sym_8654 : aux_sym_116.auxDef_10079
  dual : aux_sym_116.Dual
  aux_sym_5318 : continuousDef_12

def auxDef_11177 : Prop := AuxStruct306 → aux_decl_748

def auxDef_9315 : Prop := AuxStruct306 → polyLaurentSubalgebraDef

def auxDef_9316 : Prop := AuxStruct306 → polyLaurentSubalgebraDef → AuxNs266

def auxDef_6111 : Prop := AuxStruct306 → AuxNs290

def auxDef_6831 : Prop := AuxNs263 → AuxStruct306 → AuxNs266 → AuxNs290 → polyLaurentSubalgebraDef_3

def auxDef_6161 : Prop := AuxNs263 → AuxStruct306 → AuxNs440

def auxDef_8444 : Prop := AuxNs263 → AuxStruct306 → aux_decl_748 → AuxNs266 → polyLaurentSubalgebraDef_3 → AuxNs440 → sum_aux_7

def auxDef_11399 : Prop := AuxNs263 → AuxStruct306 → aux_decl_748 → AuxNs266 → detComplexEventuallyDef

def auxDef_5559 : Prop := AuxStruct306 → aux_decl_748 → AuxNs1022

def auxDef_3788 : Prop := sum_aux_7 → detComplexEventuallyDef → AuxNs1022 → sumDef_17

def auxDef_2513 : Prop := AuxNs263 → AuxNs447 → complexNormLogDef_2

def auxDef_410 : Prop := AuxNs263 → continuousEnnrealNnrealDef_2

def auxDef_10995 : Prop := AuxNs263 → AuxNs213

def auxDef_7466 : Prop := AuxNs263 → AuxNs213 → matrixDetComplexDef_20

def auxDef_11473 : Prop := AuxNs263 → complexNormLogDef_2 → continuousEnnrealNnrealDef_2 → matrixDetComplexDef_20 → matrixDetComplexDef_74

def auxDef_3252 : Prop := AuxNs263 → aux_sym_368

def auxDef_2942 : Prop := AuxNs263 → AuxStruct306 → aux_decl_748 → polyLaurentSubalgebraDef_3 → mvpolyPolyAlgHomDef_19

def auxDef_8060 : Prop := AuxNs263 → mvpolyComplexEvalDef_16

def auxDef_7213 : Prop := AuxNs263 → AuxStruct306 → aux_decl_748 → AuxNs266 → continuousEnnrealNnrealDef_2 → mvpolyPolyAlgHomDef_19 → mvpolyComplexEvalDef_16 → complexFinsetDef_3

def auxDef_13666 : Prop := AuxNs263 → aux_decl_748 → sum_aux_7 → sumDef_17 → matrixDetComplexDef_74 → aux_sym_368 → complexFinsetDef_3 → AuxNs6362

def auxDef_8800 : Prop := AuxNs263 → AuxStruct306 → AuxNs6362 → complexFinsetSumDef_10

def auxDef_2112 : Prop := AuxNs263 → AuxNs6362 → complexFinsetDef_13

structure AuxNs5867 : Prop where
  aux_sym_6879 : auxDef_11177
  aux_sym_6808 : auxDef_9315
  aux_sym_982 : auxDef_9316
  aux_sym_1741 : auxDef_6111
  aux_sym_5925 : auxDef_6831
  aux_sym_1397 : auxDef_6161
  aux_sym_3381 : auxDef_8444
  aux_sym_9698 : auxDef_11399
  aux_sym_10641 : auxDef_5559
  aux_sym_7799 : auxDef_3788
  aux_sym_4178 : auxDef_2513
  aux_sym_4524 : auxDef_410
  tensor : auxDef_10995
  aux_sym_9644 : auxDef_7466
  aux_sym_1575 : auxDef_11473
  positive : auxDef_3252
  aux_sym_975 : auxDef_2942
  aux_sym_3534 : auxDef_8060
  aux_sym_9999 : auxDef_7213
  aux_sym_5624 : auxDef_13666
  aux_sym_592 : auxDef_8800
  aux_sym_5699 : auxDef_2112

theorem AuxNs5867.top (s : AuxNs5867) (l : AuxNs263) (e : AuxStruct306) (x : AuxNs447) :
    complexFinsetSumDef_10 ∧ complexFinsetDef_13 := by
  have aux_sym_6879 := s.aux_sym_6879 e
  have aux_sym_6808 := s.aux_sym_6808 e
  have aux_sym_982 := s.aux_sym_982 e aux_sym_6808
  have aux_sym_1741 := s.aux_sym_1741 e
  have aux_sym_5925 := s.aux_sym_5925 l e aux_sym_982 aux_sym_1741
  have aux_sym_1397 := s.aux_sym_1397 l e
  have aux_sym_3381 := s.aux_sym_3381 l e aux_sym_6879 aux_sym_982 aux_sym_5925 aux_sym_1397
  have aux_sym_9698 := s.aux_sym_9698 l e aux_sym_6879 aux_sym_982
  have aux_sym_10641 := s.aux_sym_10641 e aux_sym_6879
  have aux_sym_7799 := s.aux_sym_7799 aux_sym_3381 aux_sym_9698 aux_sym_10641
  have aux_sym_4178 := s.aux_sym_4178 l x
  have aux_sym_4524 := s.aux_sym_4524 l
  have tensor := s.tensor l
  have aux_sym_9644 := s.aux_sym_9644 l tensor
  have aux_sym_1575 := s.aux_sym_1575 l aux_sym_4178 aux_sym_4524 aux_sym_9644
  have positive := s.positive l
  have aux_sym_975 := s.aux_sym_975 l e aux_sym_6879 aux_sym_5925
  have aux_sym_3534 := s.aux_sym_3534 l
  have aux_sym_9999 := s.aux_sym_9999 l e aux_sym_6879 aux_sym_982 aux_sym_4524 aux_sym_975 aux_sym_3534
  have aux_sym_5624 := s.aux_sym_5624 l aux_sym_6879 aux_sym_3381 aux_sym_7799 aux_sym_1575 positive aux_sym_9999
  have aux_sym_592 := s.aux_sym_592 l e aux_sym_5624
  have aux_sym_5699 := s.aux_sym_5699 l aux_sym_5624
  exact ⟨aux_sym_592, aux_sym_5699⟩

end aux_sym_5167.aux_sym_7962.aux_sym_3661
