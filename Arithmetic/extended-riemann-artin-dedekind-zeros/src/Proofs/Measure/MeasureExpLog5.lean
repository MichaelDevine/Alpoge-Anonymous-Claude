module

public import Proofs.Measure.MeasureZmodNnreal19

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]

def auxDef_10359 (A : ℝ≥0) (f : σ → ℤ → ℕ) : σ → aux_sym_2427 := nnrealDef_179 A fun α => aux_sym_2427.aux_decl_583 (f α)

structure AuxNs327 (sc : AuxStruct286) (h η : ℝ) (m : ℕ) (k₀ k₁ : ℤ) (e : aux_sym_6449 Pl h_step_43816 σ) (f : σ → ℤ → ℕ)
    (A : ℝ≥0) (q : σ → ℕ) (a : ℕ) {k : ℕ} (ν : Fin k → ℤ) (Hn J ϖ lam : ℝ) (t : ℝ≥0) : Prop where
  aux_sym_4140 : aux_sym_7357.auxDef_12108 sc
  fld_2681 : 0 < η
  aux_sym_10029 : 1 / 2 ≤ A
  aux_sym_4136 : A ≤ 1
  aux_sym_1246 : ∀ α j, f α j ≤ m
  aux_sym_2600 : m ≤ sc.n
  aux_sym_3472 : ∀ π j, f (e.lo π) j ≤ f (e.up π) j ∧ f (e.up π) j ≤ f (e.lo π) j + 1
  ok : ∀ α, (auxDef_10359 A f α).AuxNs149 m k₀ k₁
  fld_864 : 0 ≤ k₀
  ratio : Real.exp (k₁ * η) ≤ 1.9
  aux_sym_1605 : e.AuxNs1035 a q
  aux_sym_4335 : ∀ α, ∃ j : ℕ, q α = 2 ^ j
  aux_sym_3161 : a ≤ 2
  aux_sym_4204 : 3 ≤ k
  aux_sym_5500 : (k : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)
  inj : Function.Injective ν
  nodes : ∀ v, 1 ≤ ν v ∧ (ν v : ℝ) ≤ Hn
  log_fld_39 : Real.log Hn ≤ sc.T ^ (1 / 100 : ℝ)
  aux_sym_2130 : 0 < t
  aux_sym_2466 : lam = k * (t : ℝ)
  aux_sym_6560 : 16 * h ≤ lam
  aux_sym_3801 : (t : ℝ) ≤ h
  aux_sym_10411 : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)
  aux_sym_1946 : 4 ≤ J
  aux_sym_5265 : J ≤ sc.T
  fld_717 : 0 ≤ ϖ
  log_fld_52 : ϖ ^ 2 = 10 * Real.log J / J

def aux_decl_575 (a : ℕ) {k : ℕ} (ν : Fin k → ℤ) (Hn : ℝ) (wi : ℤ) : Prop :=
  0 ≤ wi ∧ (wi : ℝ) ≤ Hn ∧ ∀ v, (a : ℤ) * (wi - ν v) + 1 ≠ 0

def nnrealDef_75 (e : aux_sym_6449 Pl h_step_43816 σ) (h η lam : ℝ) (A : ℝ≥0) (f : σ → ℤ → ℕ) : σ → aux_sym_2427 :=
  e.nnrealDef_46 (auxDef_10359 A f) f (aux_sym_6449.aux_decl_26 h η lam)

def logSqrtNnrealDef {σ Pl h_step_43816 : Type} [Fintype σ] [Fintype Pl] (sc : AuxStruct286) (h η : ℝ) (m : ℕ) (k₀ k₁ : ℤ)
    (e : aux_sym_6449 Pl h_step_43816 σ) (f : σ → ℤ → ℕ) (A : ℝ≥0) (a k c : ℕ) (Θ lam ε ϖ : ℝ) (t : ℝ≥0) : ℝ :=
  A * h * (∑ π, ((aux_sym_2427.aux_decl_583 (f (e.up π))).wt η m k₀ k₁ - (aux_sym_2427.aux_decl_583 (f (e.lo π))).wt η m k₀ k₁)) *
      Real.log a +
    Fintype.card σ * Θ ^ c * (lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + t + Real.sqrt (k * lam * h * ϖ) +
      (lam + h) * sc.T ^ (-(1 / 300 : ℝ)))

end aux_sym_10207.aux_sym_5838
