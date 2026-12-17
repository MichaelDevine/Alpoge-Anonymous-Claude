module
public import Proofs.Measure.MeasureExpLog14
public import Proofs.Measure.MeasureExpLogEq4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829

structure AuxNs1240 (c : ℕ) (Θ : ℝ) (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (h η β : ℝ) (r : ℕ) (Φ : Type) [Fintype Φ]
    [DecidableEq Φ] (k₀ : ℤ) (z lo U h_step_38513 US zc δ δ₁ o e Λ : ℝ) : Prop where
  env : aux_sym_5838.aux_sym_6649 c Θ sc h η (Fintype.card (aux_sym_4585 Φ β r))
  fld_2346 : (aux_sym_637 β r : ℝ) ≤ Θ
  aux_sym_7790 : z ≤ Θ
  aux_sym_4968 : Real.exp (-(k₀ * η)) ≤ Θ
  fld_472 : 1 / β ≤ Θ
  r_le : r ≤ sc.n
  aux_sym_8401 : aux_sym_5838.AuxNs2680 w sc h η r k₀ (logDef_79 η) h_step_38513 US zc
  fld_746 : h_step_38513 ≤ lo
  fld_1666 : h_step_38513 ≤ sc.T ^ (1 / 2000 : ℝ)
  log_fld_14 : U + 30 * Real.log sc.T ≤ US
  fld_2164 : US ≤ sc.T ^ (1 / 1000 : ℝ)
  aux_sym_9825 : z + 20 * Real.log sc.T + sc.T ^ (1 / 2000 : ℝ) ≤ U
  aux_sym_1510 : Real.log h ≤ sc.T ^ (1 / 4000 : ℝ)
  log_fld_60 : h_step_38513 + 2 * sc.T ^ (1 / 4000 : ℝ) + 40 * Real.log sc.T ≤ US
  card_le : (Fintype.card (aux_sym_4585 Φ β r) : ℝ) ≤ sc.T ^ (1 / 100000 : ℝ)
  fld_2373 : h_step_38513 ≤ Θ ^ 2
  fld_2500 : 0 ≤ δ
  fld_2953 : 0 ≤ δ₁
  fld_2075 : 0 ≤ o
  aux_sym_3324 : 0 ≤ e
  fld_2153 : 0 ≤ Λ

theorem AuxNs1240.mono {c c' : ℕ} {Θ : ℝ} {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {z lo U h_step_38513 US zc δ δ₁ o e Λ : ℝ} (hc : c ≤ c')
    (hR : AuxNs1240 c' Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc δ δ₁ o e Λ) :
    AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc δ δ₁ o e Λ :=
  { hR with env := aux_sym_5838.aux_sym_6649.mono hc hR.env }

end aux_sym_10207.AuxNs200
