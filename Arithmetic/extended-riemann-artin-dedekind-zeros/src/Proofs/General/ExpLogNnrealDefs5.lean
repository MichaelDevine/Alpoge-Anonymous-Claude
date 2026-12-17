module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs819

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

structure AuxNs327 (ce c : ℕ) (Θ B x : ℝ) (sc : AuxStruct286) (h η : ℝ) (n m r : ℕ) (σ : Type) [Fintype σ] (N' eq eq₂ q₃ : ℕ)
    (k₀ : ℤ) (a b : σ → aux_sym_2427) (D R o e U δ δ₁ aux_sym_10453 h_step_45206 em : ℝ) : Prop where
  aux_sym_4392 : AuxNs4777.LogStruct9 ce c B x sc h
  n_eq : sc.n = n
  step : LogStruct c Θ sc h η (Fintype.card σ)
  aux_sym_3267 : Θ ^ 25 ≤ N'
  aux_sym_9794 : (N' : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ)
  aux_sym_10373 : N' * D ≤ h * sc.T / 2
  aux_sym_2600 : (m : ℝ) ≤ n
  fld_2681 : 0 < η
  fld_1681 : η ≤ 1 / 10000
  aux_sym_2448 : ∀ α, (a α).AuxNs149 m 0 (logDef_54 η)
  log_fld_25 : ∀ α, (b α).AuxNs149 r k₀ ⌈Real.log 2 / η⌉
  fld_2185 : k₀ ≤ 0
  log_fld_9 : c * Real.log (h * sc.T) ≤ n
  fld_1653 : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ eq₂
  log_fld_47 : η ≤ (eq * Real.log 2) ^ (-3 : ℝ)
  aux_sym_4968 : Real.exp (-(k₀ * η)) ≤ Θ
  fld_803 : ((2 : ℝ) ^ eq₂) * sc.T ^ 10 ≤ 2 ^ eq
  fld_2469 : (q₃ : ℝ) * sc.T ^ 10 ≤ 2 ^ eq₂
  fld_2730 : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q₃
  log_fld_15 : eq * Real.log 2 ≤ Θ
  fld_1170 : 1 ≤ R
  aux_sym_11018 : R ≤ Θ
  nonempty : Nonempty σ
  r_le : (r : ℝ) ≤ sc.n
  fld_402 : aux_sym_10453 = sc.T ^ (1 / 1000 : ℝ)
  aux_sym_3481 : 0 ≤ D
  fld_2568 : D ≤ h * sc.T
  aux_sym_3324 : 0 ≤ e
  aux_sym_2272 : e ≤ 1 / 2
  fld_2075 : 0 ≤ o
  aux_sym_3641 : o ≤ sc.T ^ (-(6 / 10 : ℝ))
  fld_2500 : 0 ≤ δ
  aux_sym_9825 : sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U
  aux_sym_2393 : U ≤ sc.T ^ (1 / 1000 : ℝ) / 2
  fld_2953 : 0 ≤ δ₁
  fld_2485 : 0 ≤ em
  fld_863 : 0 ≤ h_step_45206
  fld_795 : h_step_45206 ≤ sc.T ^ (1 / 100 : ℝ)

end aux_sym_10207.AuxNs259.AuxNs819
