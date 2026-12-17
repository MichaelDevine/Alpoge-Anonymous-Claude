import Proofs.Metric.CoprimeDistLog2
import Proofs.Measure.MeasureMatrixDetLe2
import Proofs.Measure.MeasureIntegralMatrixEq4
import Proofs.Matrix.MatrixFilterEnnrealEq2
import Proofs.General.LogEnnrealNnreal2
import Proofs.General.EnnrealNe
import Proofs.Prime.PrimeLogEnnrealEq3

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxNs4466
open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_10020
open aux_sym_4249.AuxNs1028.AuxStruct10 (aux_decl_429)

private theorem log_sum_le_of_finset_lem_29 {A : aux_sym_279} (d : AuxNs273 A) (q : Nat.Primes)
    {U U' : A.M.Sub Unit} (hU : A.AuxNs457 U) (hU' : A.AuxNs457 U') {s : Finset Nat.Primes} (hs : q ∉ s) :
    ∑ ℓ ∈ s, Real.log ℓ * A.auxDef_9267 ℓ U U' ≤ logDef_102 A q U U' := by
  have h : ∑ ℓ ∈ insert q s, Real.log ℓ * A.auxDef_9267 ℓ U U' ≤ AuxNs4896.logSumDef_32 A U U' :=
    (AuxNs6456.log_lem_21 d hU hU').sum_le_tsum _ fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  rw [Finset.sum_insert hs] at h
  unfold logDef_102
  linarith

private theorem aux_lem_5983 {q : Nat.Primes} {m : ℕ} (h : ¬ (q : ℕ) ∣ m) : q ∉ aux_decl_429 m :=
  fun hq => h (Nat.dvd_of_mem_primeFactors (Finset.mem_subtype.1 hq))

private theorem log_sum_le_lem_55 {A : aux_sym_279} (d : AuxNs273 A) {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ)
    {U U' : A.M.Sub Unit} (hU : A.AuxNs457 U) (hU' : A.AuxNs457 U') :
    Real.log m * φ * AuxStruct315.rel U U' - AuxNs4896.aux_sym_10995 A m φ U U' ≤
      ∑ ℓ ∈ aux_decl_429 m, Real.log ℓ * A.auxDef_9267 ℓ U U' := by
  rw [sub_le_iff_le_add', AuxNs4896.log_sum_eq_lem_38]
  simp only [AuxNs4896.aux_sym_10995, ← Finset.sum_add_distrib, ← mul_add]
  exact AuxNs4896.log_sum_le_of_finset_lem_28 fun ℓ =>
    AuxNs6456.aux_le_lem_5790 ℓ d (AuxNs4896.aux_le_lem_7545 hφ ℓ) hU hU'

theorem aux_lem_3339 : auxDef_13165 := by
  intro A d q n S T hS hT
  refine ⟨by simpa using log_sum_le_of_finset_lem_29 d q hS hT (Finset.notMem_empty q), ?_⟩
  have aux_sym_8921 := d.aux_lem_171 hS hT
  have hb := mul_le_mul_of_nonneg_left (aux_sym_279.aux_le_lem_8079 q d hS hT n) (Real.log_natCast_nonneg q)
  simp only [Fintype.card_unit, Nat.cast_one] at aux_sym_8921
  unfold auxDef_9464 logDef_102 AuxNs4896.logSumDef_32
  linarith

theorem aux_lem_25002 : coprimeLogSumDef := by
  intro A d q U U' hU hU'
  refine ⟨fun m φ φ' hφ hle => ?_, fun m φ V hφ hq => ?_, fun ι _ m φ hφ hq hcop => ?_⟩
  · exact AuxNs4896.log_sum_le_of_finset_lem_28 fun ℓ =>
      have h_step_47937 := AuxNs4896.aux_le_lem_7545 hφ ℓ
      have hle' : φ * _ ≤ φ' * _ := mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
      ENNReal.toReal_mono (AuxNs6456.aux_ne_lem_121 (A.fld_288 ℓ U).1.2.1 (h_step_47937.trans hle') _)
        ((A.pl ℓ).T.aux_le_lem_9646 _ (AuxNs5431.aux_le_lem_5700 hle' _))
  · have hs := log_sum_le_of_finset_lem_29 d q hU hU' (aux_lem_5983 hq)
    have h_step_47937 := AuxNs4896.aux_le_lem_7545 (m := m) hφ
    have hsup : AuxNs4896.aux_sym_10995 A m φ (U ⊔ U') V ≤ AuxNs4896.aux_sym_10995 A m φ U V +
        AuxNs4896.aux_sym_10995 A m φ U' V +
        ∑ ℓ ∈ aux_decl_429 m, Real.log ℓ * A.auxDef_9267 ℓ U U' := by
      simp only [AuxNs4896.aux_sym_10995, ← Finset.sum_add_distrib, ← mul_add]
      exact AuxNs4896.log_sum_le_of_finset_lem_28
          fun ℓ => AuxNs6456.aux_le_lem_1218 ℓ d (h_step_47937 ℓ) hU hU' V
    have hinf : AuxNs4896.aux_sym_10995 A m φ V (U ⊓ U') ≤ AuxNs4896.aux_sym_10995 A m φ V U +
        AuxNs4896.aux_sym_10995 A m φ V U' +
        ∑ ℓ ∈ aux_decl_429 m, Real.log ℓ * A.auxDef_9267 ℓ U U' := by
      simp only [AuxNs4896.aux_sym_10995, ← Finset.sum_add_distrib, ← mul_add]
      exact AuxNs4896.log_sum_le_of_finset_lem_28
          fun ℓ => AuxNs6456.aux_le_lem_182 ℓ d (h_step_47937 ℓ) hU hU' V
    exact ⟨by linarith, by linarith⟩
  · classical
    have aux_sym_9193 : Set.PairwiseDisjoint (Finset.univ : Finset ι) fun f => aux_decl_429 (m f) :=
      fun f _ f' _ ne => Finset.disjoint_left.2 fun ℓ hℓ h_step_30142 =>
        Finset.disjoint_left.1 (hcop ne).disjoint_primeFactors (Finset.mem_subtype.1 hℓ)
          (Finset.mem_subtype.1 h_step_30142)
    have hq' : q ∉ Finset.univ.biUnion fun f => aux_decl_429 (m f) := by
      simpa using fun f => aux_lem_5983 (hq f)
    refine (Finset.sum_le_sum fun f _ => log_sum_le_lem_55 d (hφ f) hU hU').trans ?_
    rw [← Finset.sum_biUnion aux_sym_9193]
    exact log_sum_le_of_finset_lem_29 d q hU hU' hq'

end aux_sym_4781.AuxNs4466
