module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.General.ExpLogNnrealDefs3
public import Proofs.Measure.MeasureZmodLog9
public import Proofs.Measure.MeasureExpLogEq4
public import Proofs.Measure.MeasureExpLogLe8

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.aux_sym_6797.AuxNs1891

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

open Classical

theorem of_nnreal_lem_390 {P : aux_sym_2427} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.AuxNs149 m k₀ k₁) (θ : ℝ≥0) : (nnrealDef_27 P θ).AuxNs149 m k₀ k₁ := by
  obtain ⟨hanti, hle, aux_sym_6647, hsupp⟩ := hP
  refine ⟨fun k i j hij => min_le_min_right _ (hanti k hij), fun j k => (min_le_left _ _).trans (hle j k),
    fun j k hj => by simp [nnrealDef_27, aux_sym_6647 j k hj], fun j k aux_sym_8036 => hsupp j k ?_⟩
  intro h0
  apply aux_sym_8036
  simp [nnrealDef_27, h0]

theorem of_nnreal_lem_169 {P : aux_sym_2427} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.AuxNs149 m k₀ k₁) (θ : ℝ≥0) : (nnrealDef_143 P θ).AuxNs149 m k₀ k₁ := by
  obtain ⟨hanti, hle, aux_sym_6647, hsupp⟩ := hP
  refine ⟨fun k i j hij => tsub_le_tsub_right (hanti k hij) _, fun j k => tsub_le_self.trans (hle j k),
    fun j k hj => by simp [nnrealDef_143, aux_sym_6647 j k hj], fun j k aux_sym_8036 => hsupp j k ?_⟩
  intro h0
  apply aux_sym_8036
  simp [nnrealDef_143, h0]

theorem aux_sym_7372 (P : aux_sym_2427) (θ : ℝ≥0) (h η : ℝ) :
    (nnrealDef_27 P θ).aux_sym_3831 h η = fun j μ => min (P.aux_sym_3831 h η j μ) θ := by
  funext j μ
  unfold aux_sym_2427.aux_sym_3831 nnrealDef_27
  split_ifs <;> simp

theorem eq_of_nnreal_lem_312 (P : aux_sym_2427) (θ : ℝ≥0) (h η : ℝ) :
    (nnrealDef_143 P θ).aux_sym_3831 h η = fun j μ => P.aux_sym_3831 h η j μ - θ := by
  funext j μ
  unfold aux_sym_2427.aux_sym_3831 nnrealDef_143
  split_ifs <;> simp

end aux_sym_10207.AuxNs259.aux_sym_6797.AuxNs1891
