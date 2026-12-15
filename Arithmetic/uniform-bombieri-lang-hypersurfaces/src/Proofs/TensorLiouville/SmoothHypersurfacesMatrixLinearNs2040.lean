import Proofs.AbelianHeights.SmoothHypersurfacesSmoothForm

noncomputable section

open MvPolynomial Filter Topology
open scoped InnerProductSpace

namespace SmoothHypersurfaces

abbrev MatrixLinearNs2040 (n : ℕ) : Type := MvPolynomial (Fin n) ℂ

variable {n : ℕ}

def IsForm (d : ℕ) (F : MatrixLinearNs2040 n) : Prop := F.IsHomogeneous d ∧ IsSmoothForm F

def tangent_2 (F : MatrixLinearNs2040 n) : Submodule ℂ (MatrixLinearNs2040 n) :=
  Submodule.span ℂ (Set.range fun q : Fin n × Fin n => X q.1 * pderiv q.2 F)

def MatrixLinearStruct96 (d : ℕ) (Φ : ℂ → MatrixLinearNs2040 n) (t₀ : ℂ) : Prop :=
  (∀ α, AnalyticAt ℂ (fun t => (Φ t).coeff α) t₀) ∧ ∀ᶠ t in 𝓝 t₀, (Φ t).IsHomogeneous d

def IsHasDerivCoeffEqPred (Φ : ℂ → MatrixLinearNs2040 n) (ξ : MatrixLinearNs2040 n) (t₀ : ℂ) : Prop :=
  ∀ α, HasDerivAt (fun t => (Φ t).coeff α) (ξ.coeff α) t₀

def IsTendstoCoeffEventuallyPred {T : Type} (d : ℕ) (l : Filter T) (Φ : T → MatrixLinearNs2040 n) (F : MatrixLinearNs2040 n) : Prop :=
  F.IsHomogeneous d ∧ (∀ᶠ t in l, (Φ t).IsHomogeneous d) ∧ ∀ α, Tendsto (fun t => (Φ t).coeff α) l (𝓝 (F.coeff α))

def matrixDetDef_84 {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {p : ℕ} (v : Fin p → V) : ℝ :=
  (Matrix.gram ℂ v).det.re

def IsEuclidExpNormEventuallyPred (Ψ : ℂ → ℝ) (t₀ : ℂ) (κ : ℝ) : Prop := ∃ (g : ℂ → ℂ) (C : ℝ), AnalyticAt ℂ g t₀ ∧
  Real.exp (g t₀).re = Ψ t₀ ∧ ∀ᶠ t in 𝓝 t₀, Real.exp ((g t).re + κ * ‖t - t₀‖ ^ 2 - C * ‖t - t₀‖ ^ 3) ≤ Ψ t

structure ContSuppStruct (d r : ℕ) (c : ℝ) (θ : MatrixLinearNs2040 n → MatrixLinearNs2040 n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)) : Prop where
  pos : 0 < c
  ker : ∀ F ξ, IsForm d F → ξ.IsHomogeneous d → (θ F ξ = 0 ↔ ξ ∈ tangent_2 F)
  cont : ∀ (T : Type) (l : Filter T) (Φ ξ val_fld_48 : T → MatrixLinearNs2040 n) (F η η' : MatrixLinearNs2040 n), IsSmoothForm F → IsTendstoCoeffEventuallyPred d l Φ F →
    IsTendstoCoeffEventuallyPred d l ξ η → IsTendstoCoeffEventuallyPred d l val_fld_48 η' → Tendsto (fun t => ⟪θ (Φ t) (ξ t), θ (Φ t) (val_fld_48 t)⟫_ℂ) l (𝓝 ⟪θ F η, θ F η'⟫_ℂ)
  support : ∀ (p : ℕ) (Φ : ℂ → MatrixLinearNs2040 n) (ξ : Fin p → ℂ → MatrixLinearNs2040 n) (η : MatrixLinearNs2040 n) (t₀ : ℂ), MatrixLinearStruct96 d Φ t₀ →
    IsSmoothForm (Φ t₀) → (∀ a, MatrixLinearStruct96 d (ξ a) t₀) → IsHasDerivCoeffEqPred Φ η t₀ →
    0 < matrixDetDef_84 (fun a => θ (Φ t₀) (ξ a t₀)) →
      IsEuclidExpNormEventuallyPred (fun t => matrixDetDef_84 fun a => θ (Φ t) (ξ a t)) t₀ 0 ∧
      (θ (Φ t₀) η ∈ Submodule.span ℂ (Set.range fun a => θ (Φ t₀) (ξ a t₀)) →
        IsEuclidExpNormEventuallyPred (fun t => matrixDetDef_84 fun a => θ (Φ t) (ξ a t)) t₀ (c * ‖θ (Φ t₀) η‖ ^ 2))

structure EuclidStruct (d r : ℕ) (c : ℝ) (θ : MatrixLinearNs2040 n → MatrixLinearNs2040 n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)) : Prop
    extends ContSuppStruct d r c θ where
  norm_le_of_diff_on_diff_lem_2 : ∀ (Φ : ℂ → MatrixLinearNs2040 n) (η : MatrixLinearNs2040 n) (t₀ t : ℂ) (R : ℝ),
    (∀ α, DifferentiableOn ℂ (fun s => (Φ s).coeff α) (Metric.ball t₀ R)) → (∀ s ∈ Metric.ball t₀ R, IsForm d (Φ s)) →
    t ∈ Metric.ball t₀ R → IsHasDerivCoeffEqPred Φ η t → c * ‖θ (Φ t) η‖ ^ 2 ≤ 2 * R ^ 2 / (R ^ 2 - ‖t - t₀‖ ^ 2) ^ 2
  invariant : ∀ (F ξ val_fld_48 : MatrixLinearNs2040 n) (g : GL (Fin n) ℂ), IsForm d F → ξ.IsHomogeneous d → val_fld_48.IsHomogeneous d →
    ⟪θ (subst g.val F) (subst g.val ξ), θ (subst g.val F) (subst g.val val_fld_48)⟫_ℂ = ⟪θ F ξ, θ F val_fld_48⟫_ℂ

def MatrixLinearNs206 : Prop := ∀ n d : ℕ, 2 ≤ d → ∃ (r : ℕ) (c : ℝ) (θ : MatrixLinearNs2040 n → MatrixLinearNs2040 n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)),
  EuclidStruct d r c θ

end SmoothHypersurfaces
