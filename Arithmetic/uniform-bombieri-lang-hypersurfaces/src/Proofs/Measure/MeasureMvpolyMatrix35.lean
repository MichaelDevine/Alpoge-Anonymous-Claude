import Proofs.NumberField.NumberFieldMvpolyFinrank101
import Proofs.Measure.MeasureMvpolyPoly19
import Proofs.Measure.MeasureMvpolyPoly6

noncomputable section

open MeasureTheory Metric Set Filter Topology MvPolynomial

namespace aux_sym_5167.AuxNs3700
open AuxNs5459 AuxNs5459.AuxNs376 V.aux_sym_7037

def linearMapComplexDerivDef_2 : Prop := ∀ (N n : ℕ) (C : AuxNs376.aux_sym_1527 N n) (φ : AuxStruct22 N → ℝ) (x : AuxStruct22 N) (D : ℝ)
  (g : AuxStruct22 N ≃ₗ[ℂ] AuxStruct22 N) (c : Fin n → AuxStruct22 C.R), C.auxDef_8313 0 φ → x ∈ C.aux_decl_300 → C.toPair.AuxNs337 0 x →
  (∀ X, C.toPair.AuxNs2932 X → X 0 = x → aux_decl_566 (g x) (g (deriv X 0)) ≤ D) → C.AuxNs146 x c →
    aux_decl_156 (Fin.cons (g x) fun j => g (aux_decl_119 C.field x (c j)) : Fin (n + 1) → AuxStruct22 N) ≤
      aux_sym_1914 (g x) ^ (n + 1) * Real.exp (D + C.aux_sym_1459 0 φ x c)

def matrixDetComplexDef_60 : Prop := ∀ (N n : ℕ) (C : AuxNs376.aux_sym_1527 N n) (φ : AuxStruct22 N → ℝ) (x : AuxStruct22 N) (L : ℝ)
  (P : AuxStruct22 N →L[ℂ] AuxStruct22 n) (c : Fin n → AuxStruct22 C.R), C.auxDef_8313 0 φ → x ∈ C.aux_decl_300 → C.toPair.AuxNs337 0 x →
  0 < L → P x = 0 → (∀ X, C.toPair.AuxNs2932 X → X 0 = x → aux_sym_1914 (P (deriv X 0)) ≤ L) → C.AuxNs146 x c →
    ‖(Matrix.of fun j => P (aux_decl_119 C.field x (c j))).det‖ ^ 2 ≤ 3 * L ^ n * Real.exp (C.aux_sym_1459 0 φ x c)

def complexDerivEventuallyDef : Prop := ∀ (N n : ℕ) (C : AuxNs376.aux_sym_1527 N n) (U : Set (AuxStruct22 n)) (χ : AuxStruct22 n → AuxStruct22 N)
  (c : AuxStruct22 n → Fin n → AuxStruct22 C.R) (g : AuxStruct22 n → ℂ) (w : AuxStruct22 n → ℝ), 0 < n → IsOpen U → AnalyticOnNhd ℂ χ U →
  AnalyticOnNhd ℂ c U → AnalyticOnNhd ℂ g U → (∀ t ∈ U, C.AuxNs564 (χ t) (complexDerivDef_41 χ t) ∧ C.AuxNs146 (χ t) (c t) ∧
    (∀ j, aux_decl_119 C.field (χ t) (c t j) = fderiv ℂ χ t (aux_decl_1015 j)) ∧ g t ≠ 0 ∧
    w t = C.aux_sym_1459 0 (C.auxDef_780 0) (χ t) (c t) - (1 + 0) * Real.log (‖g t‖ ^ 2) ∧
    ∃ D, ∀ᶠ s in 𝓝 t, ∀ φ, C.auxDef_8313 0 φ → -D ≤ φ (χ s)) →
  ∀ t ∈ U, auxDef_12876 (Real.exp (C.aux_sym_1459 0 (C.auxDef_780 0) (χ t) (c t))) w t

def complexAnalyticDerivDef_2 {N n : ℕ} (C : Pair N n) (η : AuxStruct22 N → AuxStruct22 n) (L : ℝ) (x : AuxStruct22 N) : Prop := AnalyticAt ℂ η x ∧
  fderiv ℂ η x x = 0 ∧ ∀ X, C.AuxNs2932 X → X 0 = x → aux_sym_1914 (fderiv ℂ η x (deriv X 0)) ≤ L

def mvpolyComplexEventuallyDef_4 : Prop := ∀ (M n : ℕ) (C : Pair (M + 1) n) (Z : aux_sym_280 n) (u : AuxNs376.AuxNs804 C Z),
  0 < n → (∀ p ∈ Z.aux_sym_8060, ∃ D, ∀ᶠ x in 𝓝 (Z.aux_sym_177 u.num 1 p), C.derivDef x D) →
  (∃ h : MvPolynomial (Fin n) ℂ, h ≠ 0 ∧ ∀ p ∈ Z.aux_sym_8060, eval p.1 h ≠ 0 → C.AuxNs337 0 (Z.aux_sym_177 u.num 1 p)) →
  ∃ (w : AuxStruct22 n × ℂ → ℝ) (A : ℝ), Z.complexDef_258 w ∧ (∀ p ∈ Z.aux_sym_8060, w p ≤ A + 1 * Real.log (1 + aux_sym_1914 p.1) -
      ((n + 1) * (C.k + 1) + 1 : ℕ) * Real.log (aux_sym_1914 (Z.aux_sym_177 u.num 1 p))) ∧
    ∀ (η : AuxStruct22 (M + 1) → AuxStruct22 n) (L : ℝ) U t, 0 < L → Z.auxDef_2664 U t →
      (∀ ξ ∈ U, complexAnalyticDerivDef_2 C η L (Z.aux_sym_177 u.num 1 (ξ, t ξ))) → ∀ ξ ∈ U,
        auxDef_12876 ((3 * L ^ n)⁻¹ * matrixDetComplexDef_40 (fun ζ => η (Z.aux_sym_177 u.num 1 (ζ, t ζ))) ξ) (fun ζ => w (ζ, t ζ)) ξ

def mvpolyComplexEvalDef_14 : Prop := ∀ (N n M e : ℕ) (C : Pair N n) (S : Set (AuxStruct22 (M + 1)))
  (a₀ : Fin (M + 1) → MvPolynomial (Fin N) ℂ) (T : Fin n → Fin (M + 1)) (c R : ℝ), 0 ∉ S →
  (∀ y ∈ S, ∀ a : ℂ, a ≠ 0 → a • y ∈ S) → AuxNs296 S c → (∀ i, (a₀ i).IsHomogeneous e) → Function.Injective T →
  (∀ y ∈ C.aux_decl_300, ∃ a : Fin (M + 1) → MvPolynomial (Fin N) ℂ, (fun i => eval y (a i)) ∈ S ∧
    ∀ z ∈ C.aux_sym_8060, ∀ i j, eval z (a i * a₀ j) = eval z (a j * a₀ i)) →
  ∀ x ∈ C.aux_decl_300, eval x (a₀ 0) ≠ 0 → aux_sym_1914 (fun i => eval x (a₀ i) / eval x (a₀ 0)) ≤ R →
    complexAnalyticDerivDef_2 C (fun y j => eval y (a₀ (T j)) / eval y (a₀ 0)) (c * R ^ 2) x

def AuxNs447 : Prop := ∀ (k K ι : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] [Finite ι] (n : ℕ)
  (τ : Fin n → K) (u : ι → K), IsTranscendenceBasis k τ → ∃ f : MvPolynomial (Fin n) k, f ≠ 0 ∧
    ∀ η : AuxStruct22 n, aeval η f ≠ 0 → ∃ z : ι → ℂ, ∀ H : MvPolynomial (Fin n ⊕ ι) k,
      aeval (Sum.elim τ u) H = 0 → aeval (Sum.elim η z) H = 0

def mvpolyComplexDistDef_4 (G : ℕ → ℕ) : Prop := ∀ (g n N : ℕ) (H : Fin N → MvPolynomial (Option (Fin n)) ℤ), n + N ≤ g →
  (∀ b, H b ≠ 0 ∧ aux_sym_388 g (H b)) → ∃ h_step_565 : AuxStruct22 n, ∀ η ∈ ball h_step_565 (G g : ℝ)⁻¹, ∀ b (x : ℂ),
    aeval (fun o : Option (Fin n) => o.elim x η) (H b) = 0 → ‖x‖ ≤ G g

def auxDef_6888 : Prop := matrixComplexAnalyticDef_2 → sum_aux_7 → complexDef_582 → auxDef_3803 → AuxNs376.aux_decl_748 → AuxNs376.auxDef_9870 → linearMapComplexDerivDef_2
def auxDef_1992 : Prop := sum_aux_7 → complexDef_582 → auxDef_3803 → linearMapComplexDerivDef_2 → matrixDetComplexDef_60
def auxDef_13934 : Prop := matrixComplexAnalyticDef_2 → sum_aux_7 → complexDef_582 → AuxNs289 → AuxNs376.aux_decl_748 → AuxNs376.complexEventuallyNhdsDef_28 → AuxNs376.eventuallyNhdsDef_2 →
  complexDerivEventuallyDef
def auxDef_8429 : Prop := AuxNs2591 → sum_aux_7 → auxDef_13229 → auxDef_3803 → AuxNs376.AuxNs4333 → AuxNs376.complexEventuallyNhdsDef_28 →
  AuxNs376.auxDef_9870 → AuxNs376.complexEventuallyNhdsDef_23 → matrixDetComplexDef_60 → complexDerivEventuallyDef → mvpolyComplexEventuallyDef_4
def auxDef_11062 : Prop := sum_aux_7 → mvpolyComplexEvalDef_14
def auxDef_14056 : Prop := ∀ G G', Lift G G' → mvpolyComplexDistDef_4 G'

end aux_sym_5167.AuxNs3700
