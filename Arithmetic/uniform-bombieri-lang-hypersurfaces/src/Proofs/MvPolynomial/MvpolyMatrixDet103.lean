import Proofs.NumberField.NumberFieldMvpolyMatrix58

noncomputable section

open MvPolynomial Filter Topology
open scoped InnerProductSpace

namespace aux_sym_4033

abbrev aux_sym_7951 (n : ℕ) : Type := MvPolynomial (Fin n) ℂ

variable {n : ℕ}

def AuxNs2025 (d : ℕ) (F : aux_sym_7951 n) : Prop := F.IsHomogeneous d ∧ mvpolyDef_82 F

def aux_decl_207 (F : aux_sym_7951 n) : Submodule ℂ (aux_sym_7951 n) :=
  Submodule.span ℂ (Set.range fun q : Fin n × Fin n => X q.1 * pderiv q.2 F)

def aux_decl_578 (d : ℕ) (Φ : ℂ → aux_sym_7951 n) (t₀ : ℂ) : Prop :=
  (∀ α, AnalyticAt ℂ (fun t => (Φ t).coeff α) t₀) ∧ ∀ᶠ t in 𝓝 t₀, (Φ t).IsHomogeneous d

def complexDerivCoeffDef (Φ : ℂ → aux_sym_7951 n) (ξ : aux_sym_7951 n) (t₀ : ℂ) : Prop :=
  ∀ α, HasDerivAt (fun t => (Φ t).coeff α) (ξ.coeff α) t₀

def eventuallyDef_16 {T : Type} (d : ℕ) (l : Filter T) (Φ : T → aux_sym_7951 n) (F : aux_sym_7951 n) : Prop :=
  F.IsHomogeneous d ∧ (∀ᶠ t in l, (Φ t).IsHomogeneous d) ∧ ∀ α, Tendsto (fun t => (Φ t).coeff α) l (𝓝 (F.coeff α))

def matrixDetComplexDef_69 {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {p : ℕ} (v : Fin p → V) : ℝ :=
  (Matrix.gram ℂ v).det.re

def complexAnalyticEventuallyDef_2 (Ψ : ℂ → ℝ) (t₀ : ℂ) (κ : ℝ) : Prop := ∃ (g : ℂ → ℂ) (C : ℝ), AnalyticAt ℂ g t₀ ∧
  Real.exp (g t₀).re = Ψ t₀ ∧ ∀ᶠ t in 𝓝 t₀, Real.exp ((g t).re + κ * ‖t - t₀‖ ^ 2 - C * ‖t - t₀‖ ^ 3) ≤ Ψ t

structure ComplexNormStruct3 (d r : ℕ) (c : ℝ) (θ : aux_sym_7951 n → aux_sym_7951 n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)) : Prop where
  pos : 0 < c
  ker : ∀ F ξ, AuxNs2025 d F → ξ.IsHomogeneous d → (θ F ξ = 0 ↔ ξ ∈ aux_decl_207 F)
  cont : ∀ (T : Type) (l : Filter T) (Φ ξ aux_sym_444 : T → aux_sym_7951 n) (F η η' : aux_sym_7951 n), mvpolyDef_82 F → eventuallyDef_16 d l Φ F →
    eventuallyDef_16 d l ξ η → eventuallyDef_16 d l aux_sym_444 η' → Tendsto (fun t => ⟪θ (Φ t) (ξ t), θ (Φ t) (aux_sym_444 t)⟫_ℂ) l (𝓝 ⟪θ F η, θ F η'⟫_ℂ)
  support : ∀ (p : ℕ) (Φ : ℂ → aux_sym_7951 n) (ξ : Fin p → ℂ → aux_sym_7951 n) (η : aux_sym_7951 n) (t₀ : ℂ), aux_decl_578 d Φ t₀ →
    mvpolyDef_82 (Φ t₀) → (∀ a, aux_decl_578 d (ξ a) t₀) → complexDerivCoeffDef Φ η t₀ →
    0 < matrixDetComplexDef_69 (fun a => θ (Φ t₀) (ξ a t₀)) →
      complexAnalyticEventuallyDef_2 (fun t => matrixDetComplexDef_69 fun a => θ (Φ t) (ξ a t)) t₀ 0 ∧
      (θ (Φ t₀) η ∈ Submodule.span ℂ (Set.range fun a => θ (Φ t₀) (ξ a t₀)) →
        complexAnalyticEventuallyDef_2 (fun t => matrixDetComplexDef_69 fun a => θ (Φ t) (ξ a t)) t₀ (c * ‖θ (Φ t₀) η‖ ^ 2))

structure LinearMapComplexEuclideanStruct (d r : ℕ) (c : ℝ) (θ : aux_sym_7951 n → aux_sym_7951 n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)) : Prop
    extends ComplexNormStruct3 d r c θ where
  aux_sym_3636 : ∀ (Φ : ℂ → aux_sym_7951 n) (η : aux_sym_7951 n) (t₀ t : ℂ) (R : ℝ),
    (∀ α, DifferentiableOn ℂ (fun s => (Φ s).coeff α) (Metric.ball t₀ R)) → (∀ s ∈ Metric.ball t₀ R, AuxNs2025 d (Φ s)) →
    t ∈ Metric.ball t₀ R → complexDerivCoeffDef Φ η t → c * ‖θ (Φ t) η‖ ^ 2 ≤ 2 * R ^ 2 / (R ^ 2 - ‖t - t₀‖ ^ 2) ^ 2
  invariant : ∀ (F ξ aux_sym_444 : aux_sym_7951 n) (g : GL (Fin n) ℂ), AuxNs2025 d F → ξ.IsHomogeneous d → aux_sym_444.IsHomogeneous d →
    ⟪θ (subst g.val F) (subst g.val ξ), θ (subst g.val F) (subst g.val aux_sym_444)⟫_ℂ = ⟪θ F ξ, θ F aux_sym_444⟫_ℂ

def AuxNs643 : Prop := ∀ n d : ℕ, 2 ≤ d → ∃ (r : ℕ) (c : ℝ) (θ : aux_sym_7951 n → aux_sym_7951 n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)),
  LinearMapComplexEuclideanStruct d r c θ

end aux_sym_4033
