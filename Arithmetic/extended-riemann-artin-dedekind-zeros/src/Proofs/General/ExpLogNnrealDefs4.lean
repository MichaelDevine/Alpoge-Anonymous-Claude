module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs3492

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

open Classical

structure AuxNs327 (ce c : ℕ) (Θ B x : ℝ) (sc : AuxStruct286) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀]
    (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) (k₀ : ℤ) (D R o e U δ δ₁ aux_sym_10453 h_step_45206 em : ℝ) : Prop where
  aux_sym_4392 : AuxNs4777.LogStruct9 ce c B x sc h
  step : LogStruct c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1)))
  fld_2271 : 0 < β
  fld_1526 : β ≤ 1 / 500
  fld_2681 : 0 < η
  fld_1681 : η ≤ 1 / 10000
  fld_2639 : 1 ≤ r
  depth : expDef_21 η m g
  aux_sym_3054 : ∀ α k, expDef_28 η β k → r ≤ g α k
  fld_2185 : k₀ ≤ 0
  aux_sym_2600 : (m : ℝ) ≤ sc.n
  aux_sym_4968 : Real.exp (-(k₀ * η)) ≤ Θ
  fld_1934 : (q₁ : ℝ) * sc.T ^ 10 ≤ q
  fld_1625 : sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₁
  log_fld_15 : Real.log q ≤ Θ
  fld_1170 : 1 ≤ R
  aux_sym_11018 : R ≤ Θ
  nonempty : Nonempty σ₀
  r_le : (r : ℝ) ≤ sc.n
  fld_402 : aux_sym_10453 = sc.T ^ (1 / 1000 : ℝ)
  aux_sym_3481 : 0 ≤ D
  fld_2568 : D ≤ h * sc.T
  fld_2075 : 0 ≤ o
  aux_sym_3641 : o ≤ sc.T ^ (-(6 / 10 : ℝ))
  fld_2500 : 0 ≤ δ
  aux_sym_9825 : sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U
  aux_sym_2393 : U ≤ sc.T ^ (1 / 1000 : ℝ) / 2
  fld_2953 : 0 ≤ δ₁
  fld_2485 : 0 ≤ em
  fld_863 : 0 ≤ h_step_45206
  aux_sym_3324 : 0 ≤ e
  aux_sym_2272 : e ≤ 1
  fld_795 : h_step_45206 ≤ sc.T ^ (1 / 100 : ℝ)

def auxDef_4646 {w : AuxNs1686} {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} [NeZero q] (q₁ : ℕ) [NeZero q₁]
    (y : AuxStruct302 w (aux_sym_5838.Box fun _ : σ => q)) : AuxStruct302 w (aux_sym_5838.Box fun _ : σ => q) :=
  AuxStruct302.smul 10 (zmod_nnreal_aux_2 (1 / 10) (fun _ : σ => q₁) y)

end aux_sym_10207.AuxNs259.AuxNs3492
