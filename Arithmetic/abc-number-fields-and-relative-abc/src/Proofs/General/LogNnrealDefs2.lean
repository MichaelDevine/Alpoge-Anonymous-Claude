import Proofs.Metric.ZmodDistNnreal8
import Proofs.Matrix.MatrixAlgHomZmodLe
import Proofs.Matrix.MatrixTendstoEventuallyLe7

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs430
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

variable {A : aux_sym_279} {σ : Type} [Fintype σ] [DecidableEq σ]

structure aux_sym_2482 (Z : σ → auxDef_263) (α γ : σ) (y : A.M.F) (ρ k : ℕ) (N : Fin k → ℤ) (H : ℕ)
    (π' : ℝ) where
  g : Fin k → aux_sym_4202
  one : ∀ v, N v = 0 → g v = 1
  off : ∀ v, aux_sym_10349 (auxDef_1178 (g v) Z) (aux_sym_6009 Z α γ 1 (N v)) π'
  E : aux_sym_279.AuxNs3693 A k
  aux_sym_9587 : ∀ v, E.aux_sym_9587 v = AuxNs2799.aux_sym_118 (N v)
  aux_sym_5829 : ∀ v, E.z v = g v • y
  range : ∀ v, E.R v = ρ
  aux_sym_7207 : E.H = H
  inj : Function.Injective N
  le : ∀ v, |N v| ≤ H

namespace aux_sym_2482
variable {Z : σ → auxDef_263} {α γ : σ} {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ}
variable (F : aux_sym_2482 Z α γ y ρ k N H π')
def aux_sym_347 (s : ℤ × ℤ) : A.M.F := F.E.aux_sym_347 (aux_sym_154 s)
def AuxNs149 (_F : aux_sym_2482 Z α γ y ρ k N H π') (s : ℤ × ℤ) : Prop :=
  IsCoprime s.1 s.2 ∧ s.2 ≠ 0 ∧ ∀ v, s.1 ≠ N v * s.2
def aux_decl_350 (_F : aux_sym_2482 Z α γ y ρ k N H π') {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) : ℝ :=
  k * d.D y + S.c₀ * (k * ρ : ℝ) ^ 2 * Real.log (2 * H * (k * ρ))
end aux_sym_2482
end aux_sym_5167.E.AuxNs430
