module
public import Proofs.Topology.ZmodFilterExp
public import Proofs.Measure.MeasureZmodLog4
public import Proofs.Measure.MeasureZmodDist14
public import Proofs.General.LogNnrealDefs3

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.Filter aux_sym_10207.AuxNs77

def nnrealDef_219 (h : ℝ) : ℝ≥0 := (2 / 5 * h).toNNReal

open Classical in
def auxDef_12788 (η : ℝ) (m i : ℕ) : aux_sym_2427 := fun j k => if AuxNs259.expDef_75 η k then AuxNs259.aux_sym_165 m i j k else 0

def auxDef_3719 (η : ℝ) (m i : ℕ) : aux_sym_2427 := fun j k => auxDef_12788 η m i j k / 5

structure AuxNs3334 (ce C c : ℕ) (B x : ℝ) (sc : AuxStruct286) (h η ε Θ : ℝ) (m κ kl aux_sym_2565 N R : ℕ) : Prop where
  aux_sym_4392 : AuxNs4777.LogStruct9 ce c B x sc h
  hh : 0 < h
  hη : 0 < η
  aux_sym_600 : η ≤ 1 / 50
  wide : aux_sym_4585 c sc (expDef_50 h η hh hη aux_sym_600 kl aux_sym_2565) sc.T
  aux_sym_8111 : ((expDef_50 h η hh hη aux_sym_600 kl aux_sym_2565).β * sc.T) ^ c ≤ sc.G
  aux_sym_4140 : aux_sym_7357.auxDef_12108 sc
  fld_1356 : (expDef_50 h η hh hη aux_sym_600 kl aux_sym_2565).β⁻¹ ≤ sc.τ
  fld_220 : 2 ≤ sc.n
  ε_pos : 0 < ε
  aux_sym_4997 : ε ≤ 1 / 10
  fld_690 : κ = ⌈ε⁻¹ ^ 2⌉₊
  m_pos : 1 ≤ m
  aux_sym_2600 : m ≤ sc.n
  fld_2815 : (m : ℝ) ≤ Θ
  fld_1792 : (κ : ℝ) ≤ Θ
  fld_2933 : ε⁻¹ ≤ Θ
  log_fld_42 : Real.log sc.Y ≤ Θ
  aux_sym_1209 : 100 ≤ Θ
  fld_2450 : Θ ^ c ≤ sc.T
  fld_1783 : (C : ℝ) ≤ Θ
  log_fld_32 : sc.n * Real.log sc.Y ≤ Θ
  log_fld_11 : Real.log (h * sc.T) ≤ Θ
  fld_144 : η⁻¹ ≤ Θ
  log_fld_28 : aux_sym_2565 = ⌈Real.log 2 / η⌉₊
  aux_sym_9750 : kl = ⌈Real.log ε⁻¹ / η⌉₊
  aux_sym_3267 : ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N
  aux_sym_9794 : Real.log N ≤ Θ
  fld_1518 : (nnrealDef_219 h : ℝ) * Θ ^ C ≤ R

def AuxNs3334.aux_sym_7090 {ce C c : ℕ} {B x : ℝ} {sc : AuxStruct286} {h η ε Θ : ℝ} {m κ kl aux_sym_2565 N R : ℕ}
    (hS : AuxNs3334 ce C c B x sc h η ε Θ m κ kl aux_sym_2565 N R) : aux_sym_6503 :=
  expDef_50 h η hS.hh hS.hη hS.aux_sym_600 kl aux_sym_2565

def finsetDef_284 (C : ℕ) {κ m : ℕ} (𝓔 : Finset (AuxStruct196 κ m → ℤ)) (N : ℕ) : Prop :=
  𝓔.Nonempty ∧ Function.Injective (finsetDef_400 𝓔 N) ∧
    ∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C

def zmodFinsetDef_27 {κ m : ℕ} (𝓔 : Finset (AuxStruct196 κ m → ℤ)) (N Q : ℕ) (a : AuxStruct196 κ m → ZMod Q) (x : aux_sym_8954 𝓔 N) :
    AuxStruct196 κ m → ZMod Q :=
  fun α => a α + ((finsetDef_400 𝓔 N x α : ℤ) : ZMod Q)

abbrev auxDef_2033 (κ N n : ℕ) : Type := (Fin κ × Fin N) × Fin (n + 1)

open Classical in
def auxDef_1765 {κ N : ℕ} (η : ℝ) (n : ℕ) (α : auxDef_2033 κ N n) : aux_sym_2427 := fun j k =>
  if AuxNs259.expDef_75 η k then AuxNs259.aux_sym_165 n α.2 j k else 0

end aux_sym_10207.Base
