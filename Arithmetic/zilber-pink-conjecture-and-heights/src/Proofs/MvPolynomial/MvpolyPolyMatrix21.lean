import Mathlib
import Proofs.MvPolynomial.MvpolyPolyMatrix59
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_5475
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def aux_sym_4540 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (E : Type) [NormedAddCommGroup E] [NormedSpace 𝕜 E] (s : Set E),
  (∀ (l m n : Type) [Fintype m] (f : E → Matrix l m 𝕜) (f' : E → Matrix m n 𝕜), matrixDef_329 𝕜 f s → matrixDef_329 𝕜 f' s →
    matrixDef_329 𝕜 (fun x => f x * f' x) s ∧
      ∀ x ∈ s, ∀ v, aux_sym_1133 𝕜 (fun y => f y * f' y) x v = aux_sym_1133 𝕜 f x v * f' x + f x * aux_sym_1133 𝕜 f' x v) ∧
  (∀ (m n : Type) (f : E → Matrix m n 𝕜), matrixDef_329 𝕜 f s → ∀ v, matrixDef_329 𝕜 (fun x => aux_sym_1133 𝕜 f x v) s ∧
    ∀ x ∈ s, ∀ v', aux_sym_1133 𝕜 (fun y => aux_sym_1133 𝕜 f y v) x v' = aux_sym_1133 𝕜 (fun y => aux_sym_1133 𝕜 f y v') x v) ∧
  ∀ (n : Type) [Fintype n] [DecidableEq n] (f : E → Matrix n n 𝕜), matrixDef_329 𝕜 f s →
    AnalyticOnNhd 𝕜 (fun x => (f x).det) s ∧ matrixDef_329 𝕜 (fun x => (f x).adjugate) s ∧
      ((∀ x ∈ s, (f x).det ≠ 0) → matrixDef_329 𝕜 (fun x => (f x)⁻¹) s)
def aux_sym_9513 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (E : Type) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  (n : Type) [Fintype n] [DecidableEq n] (f : E → Matrix n n 𝕜) (x v : E), matrixDef_329 𝕜 f {x} → (f x).det ≠ 0 →
    aux_sym_1133 𝕜 (fun y => (f y)⁻¹) x v = -((f x)⁻¹ * aux_sym_1133 𝕜 f x v * (f x)⁻¹) ∧
    fderiv 𝕜 (fun y => (f y).det) x v = (f x).det * ((f x)⁻¹ * aux_sym_1133 𝕜 f x v).trace
def auxDef_2339 : Prop := aux_sym_4540 → aux_sym_9513

def aux_sym_6704 : Prop := ∀ (g : ℕ), ∀ τ ∈ aux_sym_5808 g, auxDef_6068 τ (aux_sym_5531 τ) ∧ matrixDef_79 (aux_sym_5531 τ) ∧
  ∀ a : AuxNs196 g ℝ, a.map ofReal * fromRows τ (1 : aux_sym_3628 g) = 0 → a = 0
def aux_sym_2033 : Prop := ∀ (g : ℕ), (∀ τ ∈ aux_sym_5808 g, sym (aux_sym_1184 τ) = τ) ∧ (∀ v : complexDef_360 g, aux_sym_1184 (sym v) = v ∧ (sym v).IsSymm) ∧
  (∀ v ∈ aux_sym_7103 g, auxDef_2809 1 v = v) ∧ ∀ (γ : aux_sym_5458 g), ∀ v ∈ aux_sym_7103 g, (den γ.1 (sym v)).det ≠ 0 ∧ auxDef_2809 γ v ∈ aux_sym_7103 g ∧
    aux_sym_2041 ℂ γ * fromRows (sym v) (1 : aux_sym_3628 g) = fromRows (sym (auxDef_2809 γ v)) (1 : aux_sym_3628 g) * den γ.1 (sym v) ∧
    ∀ γ' : aux_sym_5458 g, auxDef_2809 (γ' * γ) v = auxDef_2809 γ' (auxDef_2809 γ v)
def complexAnalyticDef_5 : Prop := ∀ (g : ℕ) (v : complexDef_360 g), auxDef_2809 1 v = v ∧ ∀ γ : aux_sym_5458 g, (den γ.1 (sym v)).det ≠ 0 →
  AnalyticAt ℂ (auxDef_2809 γ) v ∧ sym (auxDef_2809 γ v) = aux_sym_47 γ.1 (sym v) ∧
    aux_sym_2041 ℂ γ * fromRows (sym v) (1 : aux_sym_3628 g) = fromRows (sym (auxDef_2809 γ v)) (1 : aux_sym_3628 g) * den γ.1 (sym v) ∧
    ∀ γ' : aux_sym_5458 g, den (γ' * γ).1 (sym v) = den γ'.1 (sym (auxDef_2809 γ v)) * den γ.1 (sym v) ∧
      auxDef_2809 (γ' * γ) v = auxDef_2809 γ' (auxDef_2809 γ v)
def auxDef_9380 : Prop := aux_sym_4540 → complexAnalyticDef_5
def aux_sym_8014 : Prop := ∀ (g : ℕ), IsOpen (aux_sym_7103 g) ∧ matrixDef_329 ℝ (aux_sym_10930 (g := g)) (aux_sym_7103 g) ∧
  ∀ γ : aux_sym_5458 g, AnalyticOnNhd ℂ (auxDef_2809 γ) (aux_sym_7103 g) ∧ ∀ v ∈ aux_sym_7103 g, aux_sym_10930 (auxDef_2809 γ v) = auxDef_13176 ℝ γ (aux_sym_10930 v)
def aux_decl_689 : Prop := aux_sym_4540 → aux_sym_6704 → aux_sym_2033 → aux_sym_8014
def aux_sym_5891 : Prop := ∀ (g : ℕ), ∀ v ∈ aux_sym_7103 g, ∀ w : complexDef_360 g,
  aux_sym_1133 ℝ aux_sym_10930 v (I • w) = -(aux_sym_10930 v * aux_sym_1133 ℝ aux_sym_10930 v w) ∧ aux_sym_1133 ℝ aux_sym_10930 v w ∈ pp (aux_sym_10930 v)
def auxDef_2198 : Prop := aux_sym_4540 → aux_sym_6704 → aux_sym_8014 → aux_sym_5891
def auxDef_7665 : Prop := ∀ (g : ℕ), ∃ R : MvpolyMatrixLinearMapStruct g (aux_sym_8611 g × aux_sym_8611 g),
  (∀ γ (b : AuxNs196 g ℤ), R.ρ γ *ᵥ (fun e => b e.1 e.2) = fun e => (γ.1 * b * (γ⁻¹).1) e.1 e.2) ∧
  ∀ a b : AuxNs196 g ℝ, R.aux_sym_9310 a *ᵥ (fun e => b e.1 e.2) = fun e => (a * b - b * a) e.1 e.2
def auxDef_14005 : Prop := aux_sym_4540 → aux_sym_6704 → aux_sym_2033 → aux_sym_8014 → aux_sym_5891 → auxDef_7665
def matrixDef_11 : Prop := ∀ (g : ℕ) (p q : Type) [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
  (R : MvpolyMatrixLinearMapStruct g p), ∃ R' : MvpolyMatrixLinearMapStruct g (p × q), (∀ γ, R'.ρ γ = blockDiagonal fun _ => R.ρ γ) ∧
    ∀ a, R'.aux_sym_9310 a = blockDiagonal fun _ => R.aux_sym_9310 a

def aux_sym_3763 {p r : Type} [Fintype p] [Fintype r] [DecidableEq r] (H : Matrix p p ℝ) (B : Matrix p r ℝ) :
    Matrix p p ℝ := B * (Bᵀ * H * B)⁻¹ * Bᵀ * H
def matrixDetLogDef_2 {p r : Type} [Fintype p] [Fintype r] [DecidableEq r] (H : Matrix p p ℝ) (B : Matrix p r ℝ) : ℝ :=
  Real.log (Bᵀ * H * B).det
def matrixTraceDef_5 : Prop := ∀ (p r : Type) [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r]
  (H A : Matrix p p ℝ) (B : Matrix p r ℝ), H.PosDef → (H * A).IsSymm → Function.Injective B.mulVec →
    0 ≤ (aux_sym_3763 H B * A * (1 - aux_sym_3763 H B) * A).trace ∧
    ((aux_sym_3763 H B * A * (1 - aux_sym_3763 H B) * A).trace = 0 → ∃ C : Matrix r r ℝ, A * B = B * C)
def AuxNs249 : Prop := ∀ (p r : Type) [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r]
  (H K : ℂ → Matrix p p ℝ) (B : Matrix p r ℝ) (u0 : ℂ), matrixDef_329 ℝ H {u0} → matrixDef_329 ℝ K {u0} →
    (∀ᶠ u in 𝓝 u0, (H u).PosDef ∧ ∀ w : ℂ, aux_sym_1133 ℝ H u w = H u * aux_sym_1133 ℝ K u (I * w)) →
    Function.Injective B.mulVec → 0 ≤ aux_sym_2369 (fun u => matrixDetLogDef_2 (H u) B) u0 ∧
    (aux_sym_2369 (fun u => matrixDetLogDef_2 (H u) B) u0 = 0 → ∃ C : Matrix r r ℝ, aux_sym_1133 ℝ K u0 1 * B = B * C)
def aux_decl_687 : Prop := aux_sym_4540 → aux_sym_9513 → matrixTraceDef_5 → AuxNs249
def normDef_35 : Prop := (∀ (f : ℂ → ℝ) (u : ℂ), AnalyticAt ℝ f u → IsLocalMax f u → aux_sym_2369 f u ≤ 0) ∧
  (∀ (f f' : ℂ → ℝ) (c : ℝ) (u : ℂ), AnalyticAt ℝ f u → AnalyticAt ℝ f' u →
    aux_sym_2369 (fun z => f z + c * f' z) u = aux_sym_2369 f u + c * aux_sym_2369 f' u) ∧
  ∀ a u : ℂ, u ≠ a → AnalyticAt ℝ (fun t => Real.log ‖t - a‖) u ∧ aux_sym_2369 (fun t => Real.log ‖t - a‖) u = 0 ∧
    AnalyticAt ℝ (fun t => (‖t - a‖ ^ 2)⁻¹) u ∧ 0 < aux_sym_2369 (fun t => (‖t - a‖ ^ 2)⁻¹) u
def AuxNs452 : Prop := ∀ (S : Finset ℂ) (ψ : ℂ → ℝ),
  (∀ t0, t0 ∉ S → ∃ r > 0, ∃ 𝓕 : Set (ℂ → ℝ), 𝓕.Finite ∧
    (∀ f ∈ 𝓕, ∀ t ∈ ball t0 r, AnalyticAt ℝ f t ∧ 0 ≤ aux_sym_2369 f t ∧ f t ≤ ψ t) ∧
    ∀ t ∈ ball t0 r, ∃ f ∈ 𝓕, f t = ψ t) →
  (∀ a ∈ S, ∀ ε > 0, ∀ᶠ t in 𝓝[≠] a, ψ t ≤ ε * -Real.log ‖t - a‖) →
  (∀ ε > 0, ∀ᶠ t in Bornology.cobounded ℂ, ψ t ≤ ε * Real.log ‖t‖) →
  ∀ t, t ∉ S → ∀ t', t' ∉ S → ψ t = ψ t'
def auxDef_4345 : Prop := normDef_35 → AuxNs452
def complexDerivNormDef_19 : Prop := ∀ f : ℂ → ℂ, DifferentiableOn ℂ f AuxNs14 → Set.MapsTo f AuxNs14 AuxNs14 → ∀ u ∈ AuxNs14,
  (f I).im / aux_sym_10288 u ≤ (f u).im ∧ ‖f u - (starRingEnd ℂ) (f I)‖ ≤ aux_sym_10288 u * (f I).im
def aux_sym_5953 : Prop := ∀ (g : ℕ), ∀ v0 ∈ aux_sym_7103 g, ∃ C : ℝ, ∀ β : ℂ → complexDef_360 g, AnalyticOnNhd ℂ β AuxNs14 →
  Set.MapsTo β AuxNs14 (aux_sym_7103 g) → β I = v0 → ∀ u ∈ AuxNs14, ∀ i j, |aux_sym_10930 (β u) i j| ≤ C * aux_sym_10288 u ^ 3
def aux_decl_1002 : Prop := complexDerivNormDef_19 → aux_sym_5953

def AuxNs195 : Prop := ∀ (d : Type) [Fintype d] (P : Polynomial (MvPolynomial d ℂ)) (aux_sym_6643 : d → ℂ) (aux_sym_3129 : ℂ),
  aux_sym_7206 P aux_sym_6643 aux_sym_3129 = 0 → aux_sym_7206 (Polynomial.derivative P) aux_sym_6643 aux_sym_3129 ≠ 0 → ∃ y : (d → ℂ) → ℂ, AnalyticAt ℂ y aux_sym_6643 ∧
    y aux_sym_6643 = aux_sym_3129 ∧ (∀ᶠ w in 𝓝 aux_sym_6643, aux_sym_7206 P w (y w) = 0) ∧ ∀ᶠ q in 𝓝 (aux_sym_6643, aux_sym_3129), aux_sym_7206 P q.1 q.2 = 0 → q.2 = y q.1
def complexAnalyticDerivDef_5 : Prop := ∀ (κ : Type) [Fintype κ] (φ : (κ → ℂ) → κ → ℂ) (v : κ → ℂ), AnalyticAt ℂ φ v →
  Function.Injective (fderiv ℂ φ v) → ∃ ψ : (κ → ℂ) → κ → ℂ, AnalyticAt ℂ ψ (φ v) ∧
    (∀ᶠ y in 𝓝 v, ψ (φ y) = y) ∧ ∀ᶠ z in 𝓝 (φ v), φ (ψ z) = z
def auxDef_13623 : Prop := ∀ (g : ℕ) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : AuxNs2909 g m)
  (Q : AuxNs2290 d (m ⊕ e)) (aux_sym_6643 : d → ℂ) (q0 : AuxNs473 g e), aux_sym_9970 U Q aux_sym_6643 q0 → ∃ σ : (d → ℂ) → AuxNs473 g e,
    AnalyticAt ℂ σ aux_sym_6643 ∧ σ aux_sym_6643 = q0 ∧ ∀ᶠ p in 𝓝 (aux_sym_6643, q0), aux_sym_9970 U Q p.1 p.2 → p.2 = σ p.1
def auxDef_3502 : Prop := AuxNs195 → complexAnalyticDerivDef_5 → auxDef_13623
def mvpolyComplexEventuallyDef_6 : Prop := ∀ (g : ℕ) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : AuxNs2909 g m)
  (Q : AuxNs2290 d (m ⊕ e)) (aux_sym_6643 : d → ℂ), MvPolynomial.eval aux_sym_6643 Q.h ≠ 0 → ∃ K : Set (AuxNs473 g e), IsCompact K ∧
    (∀ q ∈ K, q.1 ∈ U.Ω) ∧ ∀ᶠ w in 𝓝 aux_sym_6643, ∀ q, aux_sym_9970 U Q w q → ∃ γ ∈ U.Γ, aux_sym_5466 γ q ∈ K
def mvpolyComplexDistDef_2 : Prop := ∀ (g : ℕ) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : AuxNs2909 g m)
  (Q : AuxNs2290 d (m ⊕ e)) (aux_sym_6643 : d → ℂ), MvPolynomial.eval aux_sym_6643 Q.h ≠ 0 → ∃ r > 0,
    ∃ 𝓑 : Set (((d → ℂ) → AuxNs473 g e) × Set (AuxNs473 g e)), 𝓑.Finite ∧
      (∀ w ∈ ball aux_sym_6643 r, MvPolynomial.eval w Q.h ≠ 0) ∧
      (∀ b ∈ 𝓑, AnalyticOnNhd ℂ b.1 (ball aux_sym_6643 r) ∧ IsOpen b.2 ∧
        ∀ w ∈ ball aux_sym_6643 r, (b.1 w).1 ∈ U.Ω ∧ ∀ q ∈ b.2, aux_sym_9970 U Q w q → q = b.1 w) ∧
      ∀ w ∈ ball aux_sym_6643 r, ∀ q, aux_sym_9970 U Q w q → ∃ γ ∈ U.Γ, ∃ b ∈ 𝓑, aux_sym_5466 γ q ∈ b.2
def auxDef_527 : Prop := auxDef_13623 → mvpolyComplexEventuallyDef_6 → mvpolyComplexDistDef_2
def AuxNs335 : Prop := ∀ (g : ℕ) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : AuxNs2909 g m)
  (Q : AuxNs2290 d (m ⊕ e)), MvpolySubgroupComplexStruct6 Q.h (aux_sym_4316 U Q) U.Γ
def auxDef_442 : Prop := complexAnalyticDef_5 → auxDef_13623 → mvpolyComplexDistDef_2 → AuxNs335
def mvpolyComplexEvalDef_10 : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial d ℂ), h ≠ 0 →
  IsConnected {w : d → ℂ | MvPolynomial.eval w h ≠ 0}
def auxDef_11752 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (aux_sym_953 g d e)) (Γ : Subgroup (aux_sym_5458 g)), MvpolySubgroupComplexStruct6 h S Γ → ∀ p ∈ S,
    ∃ h_step_30661 ≤ Γ, MvpolySubgroupComplexStruct6 h (connectedComponentIn S p) h_step_30661
def aux_decl_742 : Prop := complexAnalyticDef_5 → auxDef_11752
def auxDef_1825 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (aux_sym_953 g d e)) (Γ : Subgroup (aux_sym_5458 g)), MvpolySubgroupComplexStruct6 h S Γ → S.Nonempty →
    ∀ w, MvPolynomial.eval w h ≠ 0 → ∃ q, (w, q) ∈ S
def aux_decl_746 : Prop := mvpolyComplexEvalDef_10 → auxDef_1825
def auxDef_14008 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (aux_sym_953 g d e)) (Γ : Subgroup (aux_sym_5458 g)), MvpolySubgroupComplexStruct6 h S Γ → IsPreconnected S → ∀ F : aux_sym_953 g d e → ℂ,
    (∀ p ∈ S, AnalyticAt ℝ F p) →
    (∃ aux_sym_6643 σ, ContinuousAt σ aux_sym_6643 ∧ ∀ᶠ w in 𝓝 aux_sym_6643, (w, σ w) ∈ S ∧ F (w, σ w) = 0) → ∀ p ∈ S, F p = 0
def auxDef_9425 : Prop := complexAnalyticDef_5 → auxDef_14008
def mvpolySubgroupComplexDef_12 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (aux_sym_953 g d e)) (Γ : Subgroup (aux_sym_5458 g)), MvpolySubgroupComplexStruct6 h S Γ →
    IsCoveringMapOn (fun p : S => p.1.1) {w | MvPolynomial.eval w h ≠ 0}
def auxDef_10046 : Prop := complexAnalyticDef_5 → mvpolySubgroupComplexDef_12
def mvpolySubgroupComplexDef_14 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (aux_sym_953 g d e)) (Γ : Subgroup (aux_sym_5458 g)), MvpolySubgroupComplexStruct6 h S Γ → ∀ f : ℂ → d → ℂ, AnalyticOnNhd ℂ f AuxNs14 →
    (∀ u ∈ AuxNs14, MvPolynomial.eval (f u) h ≠ 0) → ∀ u0 ∈ AuxNs14, ∀ q, (f u0, q) ∈ S →
      ∃ β : ℂ → AuxNs473 g e, AnalyticOnNhd ℂ β AuxNs14 ∧ β u0 = q ∧ ∀ u ∈ AuxNs14, (f u, β u) ∈ S
def auxDef_9765 : Prop := complexAnalyticDef_5 → mvpolySubgroupComplexDef_12 → mvpolySubgroupComplexDef_14
end aux_sym_9078.aux_sym_5475
