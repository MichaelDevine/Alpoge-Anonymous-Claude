module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.Measure.MeasureZmodFilter41
public import Proofs.Topology.FilterExpLogIff

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs6601

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.Filter aux_sym_10207.AuxNs77

open Classical

theorem log_of_exp_lem (g : aux_sym_6503) (h η ε₁ : ℝ) (r κ : ℕ) (hr : 1 ≤ r) (hη : g.η = η) (hε : 0 < ε₁)
    (aux_sym_3785 : ε₁ ≤ 1 / 10) (hβ : g.β * Real.exp ((⌈Real.log ε₁⁻¹ / η⌉₊ : ℝ) * η) = h) (k : Fin κ) (l : Fin (r + 1)) :
    (logNnrealDef_4 r η ⌊Real.log ε₁ / η⌋ l).aux_sym_3831 h η =
      nnrealFinsetIndicatorDef_8 g ⌈Real.log ε₁⁻¹ / η⌉₊ ⌈Real.log ε₁⁻¹ / η⌉₊ ⌈Real.log 2 / η⌉₊ ((k, l) : AuxStruct196 κ r) := by
  have h_step_25833 : 0 < η := hη ▸ g.fld_2681
  have h_step_21851 : η ≤ 1 / 50 := hη ▸ g.fld_1681
  have hh : 0 < h := hβ ▸ mul_pos g.fld_2271 (Real.exp_pos _)
  have hpos : 0 ≤ Real.log ε₁⁻¹ / η :=
    div_nonneg (Real.log_nonneg ((one_le_inv₀ hε).mpr (by linarith))) h_step_25833.le
  have hfl : ⌊Real.log ε₁ / η⌋ = -((⌈Real.log ε₁⁻¹ / η⌉₊ : ℕ) : ℤ) := by
    have aux_sym_5417 : Real.log ε₁ / η = -(Real.log ε₁⁻¹ / η) := by rw [Real.log_inv]; ring
    rw [aux_sym_5417, Int.floor_neg, Int.natCast_ceil_eq_ceil hpos]
  have hce : ⌈Real.log 2 / η⌉ = ((⌈Real.log 2 / η⌉₊ : ℕ) : ℤ) :=
    (Int.natCast_ceil_eq_ceil (div_nonneg (Real.log_nonneg (by norm_num)) h_step_25833.le)).symm
  generalize aux_sym_8910 : ⌈Real.log ε₁⁻¹ / η⌉₊ = kl at hβ hfl ⊢
  generalize h_step_22961 : ⌈Real.log 2 / η⌉₊ = aux_sym_2565 at hce ⊢
  have hβ' : g.β = h * Real.exp (-((kl : ℝ) * η)) := by
    rw [← hβ, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hnt : nnrealFinsetIndicatorDef_8 g kl kl aux_sym_2565 ((k, l) : AuxStruct196 κ r) =
      nnrealFinsetIndicatorDef_8 (Base.expDef_50 h η hh h_step_25833 h_step_21851 kl aux_sym_2565) kl kl aux_sym_2565 ((k, l) : AuxStruct196 κ r) := by
    unfold nnrealFinsetIndicatorDef_8 aux_sym_6503.aux_sym_2084
    rw [hβ', hη]
    rfl
  rw [hnt, Base.aux_eq_lem_8100 hh h_step_25833 h_step_21851 kl aux_sym_2565]
  congr 1
  funext j k'
  simp only [logNnrealDef_4, Base.nnrealDef_30, hfl, hce, Nat.sub_sub]

end aux_sym_10207.AuxNs259.AuxNs6601
