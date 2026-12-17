module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.aux_sym_6797

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

open Classical

structure AuxNs327 (ce c : ℕ) (Θ B x : ℝ) (sc : AuxStruct286) (h η : ℝ) (σ : Type) [Fintype σ] (q q₁ q₁' q₂ q₃ : ℕ)
    (a b : σ → aux_sym_2427) (m r : ℕ) (k₀ : ℤ) (D R o e U δ δ₁ aux_sym_10453 h_step_45206 em : ℝ) : Prop where
  aux_sym_4392 : AuxNs4777.LogStruct9 ce c B x sc h
  step : LogStruct c Θ sc h η (Fintype.card σ)
  aux_sym_2600 : (m : ℝ) ≤ sc.n
  r_le : (r : ℝ) ≤ sc.n
  aux_sym_2448 : ∀ α, (a α).AuxNs149 m 0 (logDef_54 η)
  log_fld_25 : ∀ α, (b α).AuxNs149 r k₀ ⌈Real.log 2 / η⌉
  fld_2185 : k₀ ≤ 0
  aux_sym_4968 : Real.exp (-(k₀ * η)) ≤ Θ
  fld_1934 : (q₁ : ℝ) * sc.T ^ 10 ≤ q
  fld_50 : (q₂ : ℝ) * sc.T ^ 10 ≤ q
  fld_234 : (q₁' : ℝ) * sc.T ^ 10 ≤ q₁
  fld_330 : (q₁' : ℝ) * sc.T ^ 10 ≤ q₂
  fld_41 : (q₃ : ℝ) * sc.T ^ 10 ≤ q₁'
  fld_2730 : sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₃
  log_fld_15 : Real.log q ≤ Θ
  fld_1170 : 1 ≤ R
  aux_sym_11018 : R ≤ Θ
  nonempty : Nonempty σ
  aux_sym_3481 : 0 ≤ D
  fld_2568 : D ≤ h * sc.T
  fld_402 : aux_sym_10453 = sc.T ^ (1 / 1000 : ℝ)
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

end aux_sym_10207.AuxNs259.aux_sym_6797
