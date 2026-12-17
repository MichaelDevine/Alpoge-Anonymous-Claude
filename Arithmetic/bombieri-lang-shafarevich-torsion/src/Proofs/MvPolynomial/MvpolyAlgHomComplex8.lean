import Proofs.General.AuxDefs4
import Proofs.Derivation.DerivationMvpolyMatrix23

noncomputable section

open MvPolynomial Metric Filter Topology aux_sym_5167 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs5459

namespace aux_sym_7646

def expDef_46 : Prop := ∀ (p : ℕ) (w ψ : AuxStruct22 p → ℝ) (y v : AuxStruct22 p) (κ : ℝ), ContDiffAt ℝ 2 ψ y → IsLocalMax (w - ψ) y →
  aux_sym_4033.complexAnalyticEventuallyDef_2 (fun t => Real.exp (w (y + t • v))) 0 κ → κ ≤ aux_sym_3547 ψ y v

def aux_sym_308 {n : ℕ} (l : ℝ) (y : AuxStruct22 n) (q : AuxStruct22 n × ℂ) : ℝ := l * Real.log (1 + aux_sym_1914 (q.1 - y))

open Classical in
def complexDistNormDef_3 : Prop := ∀ (n : ℕ) (Z : aux_sym_280 n), ∃ a : ℕ, ∀ (U : Set (AuxStruct22 n)) (t : AuxStruct22 n → ℂ) (y : AuxStruct22 n) (r : ℝ),
  Z.auxDef_2664 U t → closedBall y r ⊆ U → ∃ C : NNReal, ∀ (w : AuxStruct22 n × ℂ → ℝ) (l : ℝ) (g : AuxStruct22 n → ℂ),
    Z.complexDef_258 w → 1 ≤ l → auxDef_8083 (ball y r) g → ∃ h, Z.complexDerivDef_10 h ∧ ∀ U' t', Z.auxDef_2664 U' t' →
      aux_sym_127 U' (fun ξ => Z.aux_sym_10411 a ξ * ‖(if t' ξ = t ξ then g ξ else 0) - h (ξ, t' ξ)‖ ^ 2)
          (fun ξ => w (ξ, t' ξ) + aux_sym_308 l y (ξ, t' ξ)) ≤
        C * aux_sym_127 (ball y r) (fun ξ => aux_sym_1914 fun j => aux_sym_1609 g ξ (aux_decl_1015 j)) fun ξ => w (ξ, t ξ) + aux_sym_308 l y (ξ, t ξ)

def aux_sym_7570 {n : ℕ} (Z : aux_sym_280 n) (W : AuxStruct22 n × ℂ → ℝ) : Prop := (∀ q ∈ Z.aux_sym_8060, 0 ≤ W q) ∧ (∃ q ∈ Z.aux_sym_8060, 0 < W q) ∧
  (∀ U t, Z.auxDef_2664 U t → ContinuousOn (fun ξ => W (ξ, t ξ)) U) ∧ ∀ ε > 0, Z.complexDef_258 fun q => Real.log (max (W q) ε)

def complexTendstoNhdsDef_11 : Prop := ∀ (n : ℕ) (Z : aux_sym_280 n) (h : ℕ → AuxStruct22 n × ℂ → ℂ), (∀ i, Z.complexDerivDef_10 (h i)) →
  (∀ U t, Z.auxDef_2664 U t → ∀ y ∈ U, ∃ r > 0, ∃ B : NNReal, ∀ i, aux_sym_127 (ball y r) (fun ξ => ‖h i (ξ, t ξ)‖ ^ 2) 0 ≤ B) →
    ∃ (f : AuxStruct22 n × ℂ → ℂ) (σ : ℕ → ℕ), StrictMono σ ∧ Z.complexDerivDef_10 f ∧
      ∀ q ∈ Z.aux_sym_8060, Tendsto (fun i => h (σ i) q) atTop (𝓝 (f q))

def complexNormLogDef_6 : Prop := ∀ (n m : ℕ) (Z : aux_sym_280 n) (W : AuxStruct22 n × ℂ → ℝ), aux_sym_7570 Z W → ∃ (a l : ℕ) (h : AuxStruct22 n × ℂ → ℂ)
  (B : NNReal), Z.complexDerivDef_10 h ∧ (∃ q ∈ Z.aux_sym_8060, h q ≠ 0) ∧ ∀ ε > 0, ∀ U t, Z.auxDef_2664 U t →
    aux_sym_127 U (fun ξ => Z.aux_sym_10411 a ξ * ‖h (ξ, t ξ)‖ ^ 2)
      (fun ξ => m * Real.log (max (W (ξ, t ξ)) ε) + l * Real.log (1 + aux_sym_1914 ξ)) ≤ B

def complexEventuallyNhdsDef_18 : Prop := ∀ (n c : ℕ) (Z : aux_sym_280 n) (W : AuxStruct22 n × ℂ → ℝ) (π : AuxStruct22 n × ℂ → ℂ) (B : ℝ), aux_sym_7570 Z W →
  (∀ U t, Z.auxDef_2664 U t → ∀ y ∈ U, W (y, t y) = 0 → ∃ C : ℝ, ∀ᶠ ξ in 𝓝 y, W (ξ, t ξ) ≤ C * ‖ξ - y‖) →
  (∀ q ∈ Z.aux_sym_8060, (1 + ‖π q‖ ^ 2) * W q * ‖eval q.1 Z.aux_sym_8326‖ ^ c ≤ B * (1 + aux_sym_1914 q.1) ^ c) →
    ∃ S, (∃ q ∈ Z.aux_sym_8060, aux_sym_636 S q ≠ 0) ∧ (∀ q ∈ Z.aux_sym_8060, W q = 0 → aux_sym_636 S q = 0) ∧
      (Z.complexDerivDef_10 π → (∀ q ∈ Z.aux_sym_8060, 0 < W q) → ∃ S', ∀ q ∈ Z.aux_sym_8060, aux_sym_636 S' q = aux_sym_636 S q * π q)

def auxDef_419 : Prop := derivationSubalgebraComplexDef fun _ _ _ p _ A τ _ _ y => ∀ g₀ : A, g₀ ≠ 0 → ∃ (Z : aux_sym_280 p)
  (ev : AuxStruct22 p × ℂ → A →ₐ[ℂ] ℂ) (g₁ : A) (B : ℝ) (c : ℕ), g₁ ≠ 0 ∧
    (∀ q ∈ Z.aux_sym_8060, ev q g₀ ≠ 0 ∧ ∀ i, ‖ev q (y i)‖ * ‖eval q.1 Z.aux_sym_8326‖ ≤ B * (1 + aux_sym_1914 q.1) ^ c) ∧
    (∀ U t, Z.auxDef_2664 U t → auxDef_2664 τ U fun w => ev (w, t w)) ∧ (∀ φ : A →ₐ[ℂ] ℂ, φ g₁ ≠ 0 → ∃ q ∈ Z.aux_sym_8060, ev q = φ) ∧
    ∀ S, ∃ f g : A, g ≠ 0 ∧ (∀ q ∈ Z.aux_sym_8060, ev q f = ev q g * aux_sym_636 S q) ∧ (f = 0 → ∀ q ∈ Z.aux_sym_8060, aux_sym_636 S q = 0)

structure aux_decl_844 : Prop extends aux_sym_4033.aux_sym_4781 where
  aux_sym_10536 : auxDef_10703
  aux_sym_7564 : AuxNs1764
  aux_sym_2904 : complexDerivNormDef_11
  aux_sym_456 : complexDef_281
  pointwise : mvpolyEvalDef_2
  aux_sym_4562 : mvpolyPolyComplexDef_7
  aux_sym_1781 : aux_sym_4033.derivationSumDef_9

structure AuxStruct307 : Prop where
  resolve : aux_decl_844 → intermediateFieldDef_32
  fld_2293 : aux_decl_844 → aux_sym_4033.intermediateFieldDerivationAlgHomDef_6 → AuxNs2660
  fld_1949 : aux_decl_844 → expDef_46
  fld_2392 : aux_decl_844 → AuxNs3220 → expDef_46 → integralMvpolyComplexDef_2
  fld_353 : aux_decl_844 → complexDistNormDef_3
  fld_2389 : aux_decl_844 → complexTendstoNhdsDef_11
  aux_sym_6131 : aux_decl_844 → complexDistNormDef_3 → complexTendstoNhdsDef_11 → complexNormLogDef_6
  fld_241 : aux_decl_844 → complexNormLogDef_6 → complexEventuallyNhdsDef_18
  fld_1898 : aux_decl_844 → auxDef_419
  fld_2488 : auxDef_8798 → algHomComplexFrequentlyDef → expDef_46 → complexEventuallyNhdsDef_18 → auxDef_419 → algHomComplexAnalyticDef

theorem aux_lem_1076 (o : AuxStruct3) (u : AuxStruct32) (q : AuxStruct251) (aux_sym_6589 : aux_sym_10866) (z : aux_decl_844) (y : AuxStruct307) : intermediateFieldAlgHomCoeffDef ∧ intermediateFieldMvpolyIdealDef_10 :=
  aux_lem_30206 o u q aux_sym_6589 (y.resolve z) (y.fld_2392 z (q.null o) (y.fld_1949 z)) (y.fld_2488 (q.fld_2842 o) (q.fld_1663 o)
    (y.fld_1949 z) (y.fld_241 z (y.aux_sym_6131 z (y.fld_353 z) (y.fld_2389 z))) (y.fld_1898 z))
    (y.fld_2293 z o.aux_sym_7306)

end aux_sym_7646
