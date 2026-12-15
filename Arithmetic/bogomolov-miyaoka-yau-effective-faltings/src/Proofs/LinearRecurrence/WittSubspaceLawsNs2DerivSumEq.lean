import Proofs.CoreArithmetic.GenusContSum12
import Proofs.ArtinGalois.LinearRecurrenceNs130CoeffTotDeg
import Proofs.WittSubspace.GenusPolynomialRingsEq
import Proofs.MatrixLinear.MilnorWoodAbsEventuallyPred14

noncomputable section

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder

namespace Arithmetic2.MilnorWood.WittSubspaceLawsNs2
open Genus LinearRecurrenceNs130
open Hyperbolic (Space2 matrixNormSumDef)

section
variable {g : ℕ} {A : Subalgebra ℂ ℂ⸨X⸩}

abbrev deriv_sum_eq_of_coeff_lem (y : ℂ⸨X⸩) : ℂ⸨X⸩ := LaurentSeries.derivative ℂ y

def forms (A : Subalgebra ℂ ℂ⸨X⸩) : Set ℂ⸨X⸩ := {ω | (∀ n < 0, ω.coeff n = 0) ∧ ∀ y ∈ A, (y * ω).coeff (-1) = 0}

def nat_deg_exists_lem_2 (C : CoreArithmeticNs2430 ℂ g) (a : Fin g) : ℕ := Nat.nth (· ∈ C.card_le_of_prime_lem_16) a

def IsConvexMeasureLePred (C : CoreArithmeticNs2430 ℂ g) (a : Fin g) : ℂ⸨X⸩ := HahnSeries.ofPowerSeries ℤ ℂ
  (PowerSeries.mk fun n => (if n + 1 = nat_deg_exists_lem_2 C a then 1 else 0) - (C.f (n + 1)).coeff (-(nat_deg_exists_lem_2 C a : ℤ)))

def mvpolyPolyMvpolyDef (C C' : CoreArithmeticNs2430 ℂ g) : ℂ := (Matrix.of fun a b => (IsConvexMeasureLePred C a).coeff (nat_deg_exists_lem_2 C' b - 1 : ℤ)).det

def MatrixLinearCommNs (φ a : A) (D : ℂ[X]) (ω : ℂ⸨X⸩) : Prop := D ≠ 0 ∧ a.1 * deriv_sum_eq_of_coeff_lem φ.1 = (aeval φ D).1 * ω

def derivIntegralDef (φ a : A) (D : ℂ[X]) : ℝ≥0∞ := ∫⁻ T : ℂ, ∑' x : matrix_linear_nonempty_lem_12 φ T, ‖x.1 a / D.eval T‖ₑ ^ 2

def IsSumMatrixLtPred (C : CoreArithmeticNs2430 ℂ g) (H : Matrix (Fin g) (Fin g) ℂ) : Prop := H.PosDef ∧ ∀ (c : Fin g → ℂ) (φ a : C.ring)
  (D : ℂ[X]), φ.1.order < 0 → MatrixLinearCommNs φ a D (∑ i, c i • IsConvexMeasureLePred C i) → derivIntegralDef φ a D = ENNReal.ofReal (star c ⬝ᵥ H.mulVec c).re

end

def IsContMatrixAbsExistsPred2 : Prop := ∀ (g : ℕ) (C : CoreArithmeticNs2430 ℂ g), C.CoreArithmeticModelNs →
  (∀ a b, (IsConvexMeasureLePred C a).coeff (nat_deg_exists_lem_2 C b - 1 : ℤ) = if a = b then 1 else 0) ∧
  (∀ ω : ℂ⸨X⸩, ω ∈ forms C.ring ↔ ω = ∑ a, ω.coeff (nat_deg_exists_lem_2 C a - 1 : ℤ) • IsConvexMeasureLePred C a) ∧
  (∑ a, nat_deg_exists_lem_2 C a = ∑ i ∈ C.card_le_of_prime_lem_16, i ∧ StrictMono (nat_deg_exists_lem_2 C) ∧ range (nat_deg_exists_lem_2 C) = C.card_le_of_prime_lem_16) ∧
  ∀ (C' : CoreArithmeticNs2430 ℂ g) (μ : ℂˣ) Φ, C.MatrixLinearNs62 C' μ Φ → (∀ y, deriv_sum_eq_of_coeff_lem (Φ y) = Φ (deriv_sum_eq_of_coeff_lem y) * deriv_sum_eq_of_coeff_lem (Φ (HahnSeries.single 1 1))) ∧
    ∀ ω ∈ forms C.ring, Φ ω * deriv_sum_eq_of_coeff_lem (Φ (HahnSeries.single 1 1)) ∈ forms C'.ring

def IsNcardCoeffSumExistsPred : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k : ℕ) (φ f y : A), CoreArithmeticEchelonNs A γ → 0 < k → CoreArithmeticEchelonNs2 k φ.1 →
  CoreArithmeticEchelonNs2 (k + 1) f.1 → ∃ Q : ℂ[X], (∀ T, (matrix_linear_nonempty_lem_12 φ T).ncard = k → ∑ᶠ x ∈ matrix_linear_nonempty_lem_12 φ T, x y = Q.eval T) ∧
    ∀ n : ℤ, (y.1 * deriv_sum_eq_of_coeff_lem φ.1 * φ.1 ^ (-n - 1)).coeff (-1) = if 0 ≤ n then -Q.coeff n.toNat else 0

def ArtinGaloisNs52 : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k : ℕ) (φ f : A) (ω : ℂ⸨X⸩), CoreArithmeticEchelonNs A γ → 0 < k → CoreArithmeticEchelonNs2 k φ.1 →
  CoreArithmeticEchelonNs2 (k + 1) f.1 → ((∀ y ∈ A, (y * ω).coeff (-1) = 0) → (∀ D, CoreArithmeticNs946 k φ D → ∃ a, MatrixLinearCommNs φ a D ω) ∧
    ∀ a D y, MatrixLinearCommNs φ a D ω → ∃ Q : ℂ[X], Q.coeff 0 = -(y.1 * ω / φ.1).coeff (-1) ∧
      ∀ᶠ T in cofinite, ∑ᶠ x ∈ matrix_linear_nonempty_lem_12 φ T, x y * x a = D.eval T * Q.eval T) ∧
  ∀ a D, MatrixLinearCommNs φ a D ω → (∀ y, ∃ Q : ℂ[X], ∀ᶠ T in cofinite, ∑ᶠ x ∈ matrix_linear_nonempty_lem_12 φ T, x y * x a = D.eval T * Q.eval T) →
    ∀ y ∈ A, (y * ω).coeff (-1) = 0

def CombinatoricsGraphNs20 : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k n : ℕ) (φ a : A), CoreArithmeticEchelonNs A γ → 0 < k → CoreArithmeticEchelonNs2 k φ.1 → a ≠ 0 →
  a.1.order = -n → ∃ c > (0 : ℝ), ∃ R, ∀ x : A →ₐ[ℂ] ℂ, R < ‖x φ‖ → c * ‖x φ‖ ^ n ≤ ‖x a‖ ^ k ∧ c * ‖x a‖ ^ k ≤ ‖x φ‖ ^ n

def IsLinearRecurrenceIffPred10 : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k : ℕ) (φ f a : A) (D : ℂ[X]) (ω : ℂ⸨X⸩), CoreArithmeticEchelonNs A γ → 0 < k →
  CoreArithmeticEchelonNs2 k φ.1 → CoreArithmeticEchelonNs2 (k + 1) f.1 → IsIntegrallyClosed A → MatrixLinearCommNs φ a D ω → (derivIntegralDef φ a D < ⊤ ↔ ω ∈ forms A)

def PolynomialRingsNs112 : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ : ℕ) (φ a φ' a' : A) (D D' : ℂ[X]) (ω : ℂ⸨X⸩), CoreArithmeticEchelonNs A γ →
  IsIntegrallyClosed A → φ.1.order < 0 → φ'.1.order < 0 → MatrixLinearCommNs φ a D ω → MatrixLinearCommNs φ' a' D' ω →
    derivIntegralDef φ a D = derivIntegralDef φ' a' D'

def CoreArithmeticStruct482 : Prop := ∀ (g : ℕ) (C : CoreArithmeticNs2430 ℂ g), C.CoreArithmeticModelNs → IsIntegrallyClosed C.ring → (∃ H, IsSumMatrixLtPred C H) ∧
  ∀ (C' : CoreArithmeticNs2430 ℂ g) (μ : ℂˣ) Φ H H', C.PolynomialRingsNs34 → C'.CoreArithmeticModelNs → C.MatrixLinearNs62 C' μ Φ → IsSumMatrixLtPred C H → IsSumMatrixLtPred C' H' →
    H.det.re * ‖mvpolyPolyMvpolyDef C' C‖ ^ 2 = ‖(μ : ℂ)‖ ^ (2 * ∑ a, nat_deg_exists_lem_2 C a) * H'.det.re

def IsDiffOnDiffExistsPred {g : ℕ} (C : ℂ → CoreArithmeticNs2430 ℂ g) : Prop := ∃ r > (0 : ℝ),
  (∀ j w, DifferentiableOn ℂ (fun s => (C s).c j w) (ball 0 r)) ∧ ∀ s ∈ ball (0 : ℂ) r, (C s).card_le_of_prime_lem_16 = (C 0).card_le_of_prime_lem_16 ∧ (C s).CoreArithmeticModelNs

def IsDetEventuallyPred2 : Prop := ∀ (g : ℕ) (C : ℂ → CoreArithmeticNs2430 ℂ g), 0 < g → IsDiffOnDiffExistsPred C → ∃ c > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℂ),
  ∀ H, IsSumMatrixLtPred (C s) H → c ≤ H.det.re

def AbelianHeightsNs86 : Prop := ∀ (g : ℕ) (C C' : ℂ → CoreArithmeticNs2430 ℂ g) (μ : ℂ → ℂˣ) (j w : ℕ), 0 < g → IsDiffOnDiffExistsPred C' →
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), (C s).CoreArithmeticModelNs ∧ (C s).PolynomialRingsNs34 ∧ (C s).PolynomialRingsNs74 ∧ (C s).card_le_of_prime_lem_16 = (C 0).card_le_of_prime_lem_16 ∧
    ∃ Φ, (C s).MatrixLinearNs62 (C' s) (μ s) Φ) → AnalyticAt ℂ (fun s => mvpolyPolyMvpolyDef (C' s) (C 0)) 0 ∧ ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      mvpolyPolyMvpolyDef (C' s) (C 0) ≠ 0 ∧ ‖(μ s * mvpolyPolyMvpolyDef (C' s) (C 0)) ^ w * (C s).c j w‖ ≤ M

def IsDetNormSumEventuallyPred : Prop := ∀ (g N : ℕ) (e : ℤ) (C C' : ℂ → CoreArithmeticNs2430 ℂ g), 0 < g → IsModel C N e C' →
  (∀ s, (C s).CoreArithmeticModelNs ∧ (C s).PolynomialRingsNs34 ∧ (C s).PolynomialRingsNs74 ∧ (C s).card_le_of_prime_lem_16 = (C 0).card_le_of_prime_lem_16 ∧ IsIntegrallyClosed (C s).ring) →
  ∃ v ≥ (0 : ℝ), (∀ j w : ℕ, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(C s).c j w‖ * ‖s‖ ^ (w * (e / N + v)) ≤ M) ∧
    ∃ c > (0 : ℝ), ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ H, IsSumMatrixLtPred (C s) H →
      c * ‖s‖ ^ (2 * ((∑ a, nat_deg_exists_lem_2 (C 0) a : ℕ) * (e / N) - v)) ≤ H.det.re

section
variable {B Y : Type}

def mvpolyPolyAbsDef_26 (C : MatrixLinearNs626 B 1) (T : MatrixLinearNs626 Y 2) (q : Y → B) (x : B) : MatrixLinearNs626 Y 1 :=
  ⟨{y ∈ T.Ω | q y = x}, fun y _ => T.p y 1, MvPolynomial.aeval ![MvPolynomial.C (C.p x 0), MvPolynomial.X 0] T.Δ⟩

def power_2 (F : MatrixLinearNs626 Y 1) (N : ℕ) : MatrixLinearNs626 (Fin N → Y) N :=
  ⟨{y | ∀ j, y j ∈ F.Ω}, fun y j => F.p (y j) 0, ∏ j, MvPolynomial.rename (fun _ => j) F.Δ⟩

def IsMvpolyPolyAbsMemPred (C : MatrixLinearNs626 B 1) (T : MatrixLinearNs626 Y 2) (q : Y → B) (N : ℕ) : MatrixLinearNs626 (B × (Fin N → Y)) (N + 1) :=
  ⟨{z | z.1 ∈ C.Ω ∧ ∀ j, z.2 j ∈ T.Ω ∧ q (z.2 j) = z.1}, fun z => Fin.cons (C.p z.1 0) fun j => T.p (z.2 j) 1,
    MvPolynomial.rename (fun _ => 0) C.Δ * ∏ j : Fin N, MvPolynomial.rename ![0, j.succ] T.Δ⟩

def det_sum_eq_of_matrix_lem {g l : ℕ} (F : (Fin (l * g) → Y) → ℂ) (y : Fin g → Y) : ℂ := ∑ σ : Fin l → Equiv.Perm (Fin g),
  (∏ m, (Equiv.Perm.sign (σ m) : ℂ)) * F fun j => y (σ (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)

variable [TopologicalSpace B] [TopologicalSpace Y]

def IsNormSumMatrixExistsPred {g : ℕ} (F : MatrixLinearNs626 Y 1) (h : Fin g → Y → ℂ) (H : Matrix (Fin g) (Fin g) ℂ) : Prop := H.PosDef ∧
  (∀ i, F.ComplexAnalyticNs154 (h i)) ∧ (∀ f ∈ F.matrix_linear_eventually_lem_2 0, ∃ c : Fin g → ℂ, ∀ y ∈ F.Ω, f y = ∑ i, c i * h i y) ∧
    ∀ c : Fin g → ℂ, F.mass_2 (fun y => ‖∑ i, c i * h i y‖ₑ ^ 2) = ENNReal.ofReal (star c ⬝ᵥ H.mulVec c).re

def PolynomialRingsNs1672 (C : MatrixLinearNs626 B 1) (T : MatrixLinearNs626 Y 2) (q : Y → B) : Prop := C.IsMvpolyPolyAbsNeZeroPred2 ∧ T.IsMvpolyPolyAbsNeZeroPred2 ∧ ContinuousOn q T.Ω ∧
  (∀ y ∈ T.Ω, q y ∈ C.Ω ∧ T.p y 0 = C.p (q y) 0) ∧ ∀ x ∈ C.Ω, (mvpolyPolyAbsDef_26 C T q x).Δ ≠ 0

end

def IsLogNormExistsPred : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X (n + 1)) (t : ℂ), U.IsMvpolyPolyAbsNeZeroPred2 →
  (U.slice (Pi.single 0 t)).Δ ≠ 0 → ∀ f ∈ (U.slice (Pi.single 0 t)).matrix_linear_eventually_lem_2 0,
    ∃ F ∈ U.matrix_linear_eventually_lem_2 fun x => 2 * Real.log (1 + ‖U.p x 0‖ ^ 2), EqOn F f (U.slice (Pi.single 0 t)).Ω

def IsContNeZeroPred : Prop := ∀ (N : ℕ) (B Y : Type) [TopologicalSpace B] [TopologicalSpace Y] (C : MatrixLinearNs626 B 1)
  (T : MatrixLinearNs626 Y 2) (q : Y → B), PolynomialRingsNs1672 C T q → (IsMvpolyPolyAbsMemPred C T q N).IsMvpolyPolyAbsNeZeroPred2 ∧
  (∀ G : B × (Fin N → Y) → ℝ≥0∞, ContinuousOn G (IsMvpolyPolyAbsMemPred C T q N).Ω →
    (IsMvpolyPolyAbsMemPred C T q N).mass_2 G = C.mass_2 fun x => (power_2 (mvpolyPolyAbsDef_26 C T q x) N).mass_2 fun y => G (x, y)) ∧
  ∀ x ∈ C.Ω, (mvpolyPolyAbsDef_26 C T q x).IsMvpolyPolyAbsNeZeroPred2 ∧ (power_2 (mvpolyPolyAbsDef_26 C T q x) N).IsMvpolyPolyAbsNeZeroPred2 ∧
    ((IsMvpolyPolyAbsMemPred C T q N).slice (Pi.single 0 (C.p x 0))).Δ ≠ 0 ∧
    (∀ F, (IsMvpolyPolyAbsMemPred C T q N).ComplexAnalyticNs154 F → (power_2 (mvpolyPolyAbsDef_26 C T q x) N).ComplexAnalyticNs154 fun y => F (x, y)) ∧
    ∀ G : B × (Fin N → Y) → ℝ≥0∞, ContinuousOn G (IsMvpolyPolyAbsMemPred C T q N).Ω →
      ((IsMvpolyPolyAbsMemPred C T q N).slice (Pi.single 0 (C.p x 0))).mass_2 G =
        ∑' x' : C.abs_le_lem_6 (C.p x), (power_2 (mvpolyPolyAbsDef_26 C T q x') N).mass_2 fun y => G (x', y)

def WittSubspaceNs34 : Prop := ∀ (g N : ℕ) (Y : Type) [TopologicalSpace Y] (F : MatrixLinearNs626 Y 1) (h : Fin g → Y → ℂ), F.IsMvpolyPolyAbsNeZeroPred2 →
  IsNormSumMatrixExistsPred F h 1 → (∀ d : (Fin N → Fin g) → ℂ, (power_2 F N).mass_2 (fun y => ‖∑ I, d I * ∏ j, h (I j) (y j)‖ₑ ^ 2) =
    ENNReal.ofReal (matrixNormSumDef d)) ∧ ∀ G, (power_2 F N).ComplexAnalyticNs154 G → (power_2 F N).mass_2 (fun y => ‖G y‖ₑ ^ 2) < ⊤ →
      ∃ d : (Fin N → Fin g) → ℂ, ∀ y ∈ (power_2 F N).Ω, G y = ∑ I, d I * ∏ j, h (I j) (y j)

def IsMatrixDetNormExistsPred : Prop := ∀ (g l : ℕ) (Y : Type) [TopologicalSpace Y] (F : MatrixLinearNs626 Y 1) (h : Fin g → Y → ℂ) H, F.IsMvpolyPolyAbsNeZeroPred2 →
  IsNormSumMatrixExistsPred F h H → (∃ y : Fin g → Y, (∀ j, y j ∈ F.Ω) ∧ (Matrix.of fun i j => h i (y j)).det ≠ 0) ∧
  (power_2 F (l * g)).mass_2 (fun y => ‖∏ j, h (finProdFinEquiv.symm j).2 (y j)‖ₑ ^ 2) < ⊤ ∧
  ∀ G, (power_2 F (l * g)).ComplexAnalyticNs154 G → (power_2 F (l * g)).mass_2 (fun y => ‖G y‖ₑ ^ 2) < ⊤ → ∃ ξ : ℂ,
    (∀ y : Fin g → Y, (∀ j, y j ∈ F.Ω) → det_sum_eq_of_matrix_lem G y = ξ * (Matrix.of fun i j => h i (y j)).det ^ l) ∧
      ENNReal.ofReal (‖ξ‖ ^ 2 * H.det.re ^ l) ≤ g.factorial ^ l * (power_2 F (l * g)).mass_2 fun y => ‖G y‖ₑ ^ 2

def IsMatrixDetNormExistsPred14 : Prop := ∀ (g l : ℕ) (B Y : Type) [TopologicalSpace B] [TopologicalSpace Y] (C : MatrixLinearNs626 B 1)
  (T : MatrixLinearNs626 Y 2) (q : Y → B) (h : Fin g → Y → ℂ) (H : B → Matrix (Fin g) (Fin g) ℂ), PolynomialRingsNs1672 C T q →
  (∀ i, T.ComplexAnalyticNs154 (h i)) → (∀ x ∈ C.Ω, IsNormSumMatrixExistsPred (mvpolyPolyAbsDef_26 C T q x) h (H x)) → ∀ t, ∃ ξ, C.ComplexAnalyticNs154 ξ ∧ (∀ x ∈ C.abs_le_lem_6 t, ξ x = 1) ∧
    C.mass_2 (fun x => ENNReal.ofReal (‖ξ x‖ ^ 2 * (H x).det.re ^ l / (1 + matrixNormSumDef (C.p x)) ^ 2)) < ⊤

def IsMvpolyPolySumNeZeroPred : Prop := ∀ (B : Type) [TopologicalSpace B] (C : MatrixLinearNs626 B 1) (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ)
  (σ : Fin k → ℂ → B) (r : ℝ) (G : B → ℝ) (a : Fin k → ℝ), C.IsMvpolyPolyAbsNeZeroPred2 → C.IsConvexMeasurePropPred2 β e σ r →
  (∀ i, ∃ c > (0 : ℝ), ∀ᶠ s in 𝓝[≠] (0 : ℂ), c * ‖s‖ ^ (2 * a i) ≤ G (σ i s)) → (∀ (l : ℕ) t, ∃ ξ, C.ComplexAnalyticNs154 ξ ∧
    (∀ x ∈ C.abs_le_lem_6 t, ξ x = 1) ∧ C.mass_2 (fun x => ENNReal.ofReal (‖ξ x‖ ^ 2 * G x ^ l / (1 + matrixNormSumDef (C.p x)) ^ 2)) < ⊤) →
    0 ≤ ∑ i, a i

def IsMvpolyPolyNeZeroPred30 : Prop := ∀ (g k : ℕ) (C : CoreArithmeticNs2430 ℂ g) (φ f : C.ring) (a : Fin g → C.ring) (D : ℂ[X]) H (Y : Type)
  [TopologicalSpace Y] (F : MatrixLinearNs626 Y 1) (x : Y → C.ring →ₐ[ℂ] ℂ) (h : Fin g → Y → ℂ), C.CoreArithmeticModelNs →
  IsIntegrallyClosed C.ring → 0 < k → CoreArithmeticEchelonNs2 k φ.1 → CoreArithmeticEchelonNs2 (k + 1) f.1 → (∀ i, MatrixLinearCommNs φ (a i) D (IsConvexMeasureLePred C i)) →
  IsSumMatrixLtPred C H → F.IsMvpolyPolyAbsNeZeroPred2 → (∀ T, MvPolynomial.eval T F.Δ ≠ 0 → BijOn x (F.abs_le_lem_6 T) (matrix_linear_nonempty_lem_12 φ (T 0))) →
  F.MatrixLinearNs1264 (fun y => x y f) → (∀ i, F.ComplexAnalyticNs154 (h i) ∧ ∀ y ∈ F.Ω, h i y = x y (a i) / D.eval (F.p y 0)) → IsNormSumMatrixExistsPred F h H

def IsLinearRecurrenceExistsPred22 : Prop := ∀ (g : ℕ) (B : Type) [TopologicalSpace B] (U : MatrixLinearNs626 B 1) (C : B → CoreArithmeticNs2430 ℂ g) (G : Finset ℕ),
  0 < g → U.IsMvpolyPolyAbsNeZeroPred2 → (∀ x, (C x).CoreArithmeticModelNs ∧ (C x).PolynomialRingsNs74 ∧ (C x).card_le_of_prime_lem_16 = G ∧ IsIntegrallyClosed (C x).ring) →
  (∀ j w, U.MatrixLinearNs1264 fun x => (C x).c j w) → ∃ (T : MatrixLinearNs626 (B × ℂ × ℂ) 2) (h : Fin g → B × ℂ × ℂ → ℂ),
    PolynomialRingsNs1672 U T Prod.fst ∧ (∀ i, T.ComplexAnalyticNs154 (h i)) ∧ ∀ x ∈ U.Ω, ∀ H, IsSumMatrixLtPred (C x) H → IsNormSumMatrixExistsPred (mvpolyPolyAbsDef_26 U T Prod.fst x) h H

def IsSeparableSumExistsPred : Prop := ∀ (k d m : ℕ) (B : Type) [TopologicalSpace B] (U : MatrixLinearNs626 B 1) (u : B → Plane k d)
  (E : Fin (m + 1) → B → ℂ), 0 < k → U.IsMvpolyPolyAbsNeZeroPred2 → (∀ i, U.MatrixLinearNs1264 fun x => (u x).1 i) → (∀ i, U.MatrixLinearNs1264 (E i)) →
  (∀ x ∈ U.Ω, (∃ i, E i x ≠ 0) ∧ ∀ T : ℂ, ∑ i, E i x * T ^ (i : ℕ) ≠ 0 → ((u x).F T).Separable) →
  ∃ T : MatrixLinearNs626 (B × ℂ × ℂ) 2, PolynomialRingsNs1672 U T Prod.fst ∧ (∀ z, T.p z = ![U.p z.1 0, z.2.1]) ∧ (T.MatrixLinearNs1264 fun z => z.2.2) ∧
    (∀ f, U.ComplexAnalyticNs154 f → T.ComplexAnalyticNs154 fun z => f z.1) ∧ (∀ z ∈ T.Ω, ∑ i, E i z.1 * z.2.1 ^ (i : ℕ) ≠ 0) ∧
    T.Ω = {z | z.1 ∈ U.Ω ∧ MvPolynomial.eval (T.p z) T.Δ ≠ 0 ∧ ((u z.1).F z.2.1).IsRoot z.2.2}

def MatrixLinearNs2712 : Prop := ∀ (g : ℕ) (B : Type) [TopologicalSpace B] (U : MatrixLinearNs626 B 1) (C : B → CoreArithmeticNs2430 ℂ g) (G : Finset ℕ)
  (ψ : B → ℝ) (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → B) (r : ℝ), U.IsMvpolyPolyAbsNeZeroPred2 →
  U.IsConvexMeasurePropPred2 β e σ r → CoreArithmeticStruct34 U C G ψ → ∃ b v : Fin k → ℝ, ∑ i, v i ≤ (∑ i ∈ G, i : ℕ) * ∑ i, b i ∧ ∀ i, 0 ≤ v i ∧
    IsLogNormAbsEventuallyPred (σ i) ψ (-b i) ∧ ∀ j w : ℕ, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(C (σ i s)).c j w‖ * ‖s‖ ^ (w * (b i + v i)) ≤ M

structure IsMvpolyPolyDegLtPred4 : Prop where
  val_fld_2524 : LinearRecurrenceNs130.LinearRecurrenceNs64
  val_fld_2382 : LinearRecurrenceNs130.IsSubmoduleCoeffIffPred2
  val_fld_3280 : LinearRecurrenceNs130.IsSeparableNatDegEventuallyPred
  val_fld_4598 : LinearRecurrenceNs130.CoreArithmeticNs412
  lattice : LinearRecurrenceNs130.CombinatoricsGraphNs40
  val_fld_5672 : LinearRecurrenceNs130.IsSeparableExistsPred8
  family : LinearRecurrenceNs130.AbelianHeightsStateNs
  val_fld_3800 : LinearRecurrenceNs130.LinearRecurrenceNs78
  wittSubspaceDef_970 : LinearRecurrenceNs130.IsCoeffNeZeroPred
  val_fld_442 : LinearRecurrenceNs130.IsNcardEventuallyPred
  val_fld_4804 : Genus.IdealCoeffStruct
  root : Genus.ComplexAnalyticNs2
  val_fld_5560 : Genus.MatrixLinearNs1716
  normalForm : Genus.DyadicSignedPlaquetteExpansion
  val_fld_5428 : Genus.WittSubspaceStruct18
  val_fld_138 : Count2.MvpolyPolySumStruct14
  val_fld_614 : Count2.ContExpStruct
  val_fld_5310 : CoreArithmeticNs56.FinrankSubmoduleStruct22
  dual : CoreArithmeticNs56.Dual
  core_arithmetic_prop_of_finrank_compact_lem : IsContExistsPred10

def IsCoreArithmeticEqPred2368 : Prop := IsMvpolyPolyDegLtPred4 → IsContMatrixAbsExistsPred2

def IsLinearRecurrenceEqPred162 : Prop := IsMvpolyPolyDegLtPred4 → IsNcardCoeffSumExistsPred

def IsCoreArithmeticEqPred1968 : Prop := IsMvpolyPolyDegLtPred4 → IsNcardCoeffSumExistsPred → ArtinGaloisNs52

def IsLinearRecurrenceEqPred96 : Prop := IsMvpolyPolyDegLtPred4 → CombinatoricsGraphNs20

def IsLinearRecurrenceEqPred108 : Prop := CoreArithmeticNs134 → IsMvpolyPolyDegLtPred4 → ArtinGaloisNs52 → CombinatoricsGraphNs20 → IsLinearRecurrenceIffPred10

def IsCoreArithmeticEqPred1314 : Prop := CoreArithmeticNs134 → IsMvpolyPolyDegLtPred4 → PolynomialRingsNs112

def IsCoreArithmeticEqPred1814 : Prop := CoreArithmeticNs134 → IsMvpolyPolyDegLtPred4 → IsContMatrixAbsExistsPred2 → ArtinGaloisNs52 → IsLinearRecurrenceIffPred10 → PolynomialRingsNs112 → CoreArithmeticStruct482

def IsLinearRecurrenceEqPred190 : Prop := CoreArithmeticNs134 → IsMvpolyPolyDegLtPred4 → IsContMatrixAbsExistsPred2 → ArtinGaloisNs52 → IsDetEventuallyPred2

def IsWittSubspaceExistsPred120 : Prop := IsMvpolyPolyDegLtPred4 → IsContMatrixAbsExistsPred2 → AbelianHeightsNs86

def IsLinearRecurrenceEqPred56 : Prop := CoreArithmeticStruct482 → IsDetEventuallyPred2 → AbelianHeightsNs86 → IsDetNormSumEventuallyPred

def IsLinearRecurrenceEqPred36 : Prop := CoreArithmeticNs134 → ArtinGaloisDefsNs → IsLogNormExistsPred

def IsLinearRecurrenceEqPred2 : Prop := CoreArithmeticNs134 → IsContNeZeroPred

def IsLinearRecurrenceEqPred184 : Prop := CoreArithmeticNs134 → WittSubspaceNs34

def IsLinearRecurrenceEqPred128 : Prop := CoreArithmeticNs134 → WittSubspaceNs34 → IsMatrixDetNormExistsPred

def IsLinearRecurrenceEqPred192 : Prop := CoreArithmeticNs134 → IsLogNormExistsPred → IsContNeZeroPred → IsMatrixDetNormExistsPred → IsMatrixDetNormExistsPred14

def IsLinearRecurrenceEqPred50 : Prop := CoreArithmeticNs134 → IsMvpolyPolySumNeZeroPred

def IsLinearRecurrenceEqPred42 : Prop := CoreArithmeticNs134 → IsMvpolyPolyDegLtPred4 → IsContMatrixAbsExistsPred2 → IsLinearRecurrenceIffPred10 → IsMvpolyPolyNeZeroPred30

def IsLinearRecurrenceEqPred136 : Prop := CoreArithmeticNs134 → IsSeparableSumExistsPred

def IsLinearRecurrenceEqPred118 : Prop := CoreArithmeticNs134 → IsMvpolyPolyDegLtPred4 → IsContMatrixAbsExistsPred2 → ArtinGaloisNs52 → IsContNeZeroPred → IsMvpolyPolyNeZeroPred30 → IsSeparableSumExistsPred → IsLinearRecurrenceExistsPred22

def IsLinearRecurrenceEqPred232 : Prop := CoreArithmeticNs134 → IsContMatrixAbsExistsPred2 → CoreArithmeticStruct482 → IsDetNormSumEventuallyPred → IsMatrixDetNormExistsPred14 → IsMvpolyPolySumNeZeroPred → IsLinearRecurrenceExistsPred22 → MatrixLinearNs2712

def IsLinearRecurrenceEqPred150 : Prop := CoreArithmeticNs134 → IsMvpolyPolyDegLtPred4 → MatrixLinearNs2712 → IsSumMemPred14

def IsLinearRecurrenceEqPred32 : Prop := CoreArithmeticNs134 → MatrixLinearNs2712 → IsCoreArithmeticMemPred46

structure WittSubspaceNs1034 : Prop where
  val_fld_4122 : IsCoreArithmeticEqPred2368
  val_fld_4076 : IsLinearRecurrenceEqPred162
  core_arithmetic_eq_lem_1738 : IsCoreArithmeticEqPred1968
  abelian_heights_le_lem_190 : IsLinearRecurrenceEqPred96
  val_fld_3514 : IsLinearRecurrenceEqPred108
  core_arithmetic_eq_lem_2864 : IsCoreArithmeticEqPred1314
  val_fld_1956 : IsCoreArithmeticEqPred1814
  val_fld_5924 : IsLinearRecurrenceEqPred190
  val_fld_6536 : IsWittSubspaceExistsPred120
  IsPolyCoeffNatDegLePred4 : IsLinearRecurrenceEqPred56
  val_fld_2472 : IsLinearRecurrenceEqPred36
  val_fld_2684 : IsLinearRecurrenceEqPred2
  tensor : IsLinearRecurrenceEqPred184
  val_fld_5870 : IsLinearRecurrenceEqPred128
  val_fld_766 : IsLinearRecurrenceEqPred192
  positive : IsLinearRecurrenceEqPred50
  matrixDef_80 : IsLinearRecurrenceEqPred42
  val_fld_2052 : IsLinearRecurrenceEqPred136
  IdealSurjStruct2 : IsLinearRecurrenceEqPred118
  matrixLinearDef_792 : IsLinearRecurrenceEqPred232
  val_fld_122 : IsLinearRecurrenceEqPred150
  val_fld_3372 : IsLinearRecurrenceEqPred32

theorem WittSubspaceNs1034.top (s : WittSubspaceNs1034) (l : CoreArithmeticNs134) (e : IsMvpolyPolyDegLtPred4) (x : ArtinGaloisDefsNs) :
    IsSumMemPred14 ∧ IsCoreArithmeticMemPred46 := by
  have val_fld_4122 := s.val_fld_4122 e
  have val_fld_4076 := s.val_fld_4076 e
  have core_arithmetic_eq_lem_1738 := s.core_arithmetic_eq_lem_1738 e val_fld_4076
  have abelian_heights_le_lem_190 := s.abelian_heights_le_lem_190 e
  have val_fld_3514 := s.val_fld_3514 l e core_arithmetic_eq_lem_1738 abelian_heights_le_lem_190
  have core_arithmetic_eq_lem_2864 := s.core_arithmetic_eq_lem_2864 l e
  have val_fld_1956 := s.val_fld_1956 l e val_fld_4122 core_arithmetic_eq_lem_1738 val_fld_3514 core_arithmetic_eq_lem_2864
  have val_fld_5924 := s.val_fld_5924 l e val_fld_4122 core_arithmetic_eq_lem_1738
  have val_fld_6536 := s.val_fld_6536 e val_fld_4122
  have IsPolyCoeffNatDegLePred4 := s.IsPolyCoeffNatDegLePred4 val_fld_1956 val_fld_5924 val_fld_6536
  have val_fld_2472 := s.val_fld_2472 l x
  have val_fld_2684 := s.val_fld_2684 l
  have tensor := s.tensor l
  have val_fld_5870 := s.val_fld_5870 l tensor
  have val_fld_766 := s.val_fld_766 l val_fld_2472 val_fld_2684 val_fld_5870
  have positive := s.positive l
  have matrixDef_80 := s.matrixDef_80 l e val_fld_4122 val_fld_3514
  have val_fld_2052 := s.val_fld_2052 l
  have IdealSurjStruct2 := s.IdealSurjStruct2 l e val_fld_4122 core_arithmetic_eq_lem_1738 val_fld_2684 matrixDef_80 val_fld_2052
  have matrixLinearDef_792 := s.matrixLinearDef_792 l val_fld_4122 val_fld_1956 IsPolyCoeffNatDegLePred4 val_fld_766 positive IdealSurjStruct2
  have val_fld_122 := s.val_fld_122 l e matrixLinearDef_792
  have val_fld_3372 := s.val_fld_3372 l matrixLinearDef_792
  exact ⟨val_fld_122, val_fld_3372⟩

end Arithmetic2.MilnorWood.WittSubspaceLawsNs2
