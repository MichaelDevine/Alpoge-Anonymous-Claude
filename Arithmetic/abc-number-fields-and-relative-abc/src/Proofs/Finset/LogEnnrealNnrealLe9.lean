import Proofs.Metric.CoprimeDistLog3
import Proofs.Prime.PrimeLogEnnrealEq4
import Proofs.Matrix.MatrixFilterEnnrealEq2
import Proofs.General.LogEnnrealNnreal2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs124
open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_10020 AuxStruct315
open aux_sym_4249.AuxNs1028.AuxStruct10 (aux_decl_429)

theorem aux_le_lem_2510 {A : aux_sym_279} (ℓ : Nat.Primes) {φ φ' : ℝ} (hφ : 0 ≤ φ) (h : φ ≤ φ')
    (U U' : A.M.Sub Unit) : AuxNs6456.auxDef_12955 ℓ φ U U' ≤ AuxNs6456.auxDef_12955 ℓ φ' U U' :=
  ENNReal.toReal_mono (AuxNs6456.aux_ne_lem_121 (A.fld_288 ℓ U).1.2.1 (hφ.trans h) _)
    ((A.pl ℓ).T.aux_le_lem_9646 _ (AuxNs5431.aux_le_lem_5700 h _))

theorem aux_lem_2949 {q : Nat.Primes} {m : ℕ} (h : ¬ (q : ℕ) ∣ m) : q ∉ aux_decl_429 m := fun hq =>
  h (Nat.dvd_of_mem_primeFactors (Finset.mem_subtype.1 hq))

theorem log_sum_le_of_finset_lem_42 {A : aux_sym_279} (d : AuxNs273 A) (q : Nat.Primes) {U U' : A.M.Sub Unit}
    (hU : A.AuxNs457 U)
    (hU' : A.AuxNs457 U') {s : Finset Nat.Primes} (hs : q ∉ s) :
    ∑ ℓ ∈ s, Real.log ℓ * A.auxDef_9267 ℓ U U' ≤ logDef_89 A q U U' := by
  have h : Real.log q * A.auxDef_9267 q U U' + ∑ ℓ ∈ s, Real.log ℓ * A.auxDef_9267 ℓ U U' ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * A.auxDef_9267 ℓ U U' := by
    have h' := (AuxNs6456.log_lem_21 d hU hU').sum_le_tsum (insert q s) fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    rw [Finset.sum_insert hs] at h'
    exact h'
  unfold logDef_89 AuxNs1675.logSumDef_10
  linarith

theorem log_sum_le_lem_55 {A : aux_sym_279} (d : AuxNs273 A) {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ)
    {U U' : A.M.Sub Unit}
    (hU : A.AuxNs457 U) (hU' : A.AuxNs457 U') :
    Real.log m * φ * rel U U' - AuxNs1675.logSumDef_29 A m φ U U' ≤ ∑ ℓ ∈ aux_decl_429 m,
        Real.log ℓ * A.auxDef_9267 ℓ U U' := by
  rw [sub_le_iff_le_add', AuxNs1675.PrimeLogNs4.log_sum_eq_lem_42]
  simp only [AuxNs1675.logSumDef_29, ← Finset.sum_add_distrib, ← mul_add]
  exact AuxNs1675.PrimeLogNs4.log_sum_le_lem_75 fun ℓ =>
    AuxNs6456.aux_le_lem_5790 ℓ d (AuxNs1675.PrimeLogNs4.aux_le_lem_1718 hφ ℓ) hU hU'

theorem aux_lem_24450 : aux_sym_9099 := by
  intro A d q U U' hU hU'
  refine ⟨fun m φ φ' hφ hle => ?_, fun m φ V hφ hq => ?_, fun ι _ m φ hφ hq hcop => ?_⟩
  · unfold AuxNs1675.logSumDef_29
    exact AuxNs1675.PrimeLogNs4.log_sum_le_lem_75 fun ℓ => aux_le_lem_2510 ℓ (AuxNs1675.PrimeLogNs4.aux_le_lem_1718 hφ ℓ)
      (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)) U U'
  · have hs := log_sum_le_of_finset_lem_42 d q hU hU' (aux_lem_2949 hq)
    have hsup : AuxNs1675.logSumDef_29 A m φ (U ⊔ U') V ≤
        AuxNs1675.logSumDef_29 A m φ U V + AuxNs1675.logSumDef_29 A m φ U' V + ∑ ℓ ∈ aux_decl_429 m,
            Real.log ℓ * A.auxDef_9267 ℓ U U' := by
      simp only [AuxNs1675.logSumDef_29, ← Finset.sum_add_distrib, ← mul_add]
      exact AuxNs1675.PrimeLogNs4.log_sum_le_lem_75 fun ℓ =>
        AuxNs6456.aux_le_lem_1218 ℓ d (AuxNs1675.PrimeLogNs4.aux_le_lem_1718 hφ ℓ) hU hU' V
    have hinf : AuxNs1675.logSumDef_29 A m φ V (U ⊓ U') ≤
        AuxNs1675.logSumDef_29 A m φ V U + AuxNs1675.logSumDef_29 A m φ V U' + ∑ ℓ ∈ aux_decl_429 m,
            Real.log ℓ * A.auxDef_9267 ℓ U U' := by
      simp only [AuxNs1675.logSumDef_29, ← Finset.sum_add_distrib, ← mul_add]
      exact AuxNs1675.PrimeLogNs4.log_sum_le_lem_75 fun ℓ =>
        AuxNs6456.aux_le_lem_182 ℓ d (AuxNs1675.PrimeLogNs4.aux_le_lem_1718 hφ ℓ) hU hU' V
    exact ⟨by linarith, by linarith⟩
  · classical
    have aux_sym_9193 : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι)) fun f => aux_decl_429 (m f) :=
        fun f _ f' _ ne =>
      Finset.disjoint_left.2 fun ℓ hℓ h_step_30142 => Finset.disjoint_left.1 (hcop ne).disjoint_primeFactors
        (Finset.mem_subtype.1 hℓ) (Finset.mem_subtype.1 h_step_30142)
    have hq' : q ∉ Finset.univ.biUnion fun f => aux_decl_429 (m f) := by
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
      exact fun f => aux_lem_2949 (hq f)
    refine (Finset.sum_le_sum fun f _ => log_sum_le_lem_55 d (hφ f) hU hU').trans ?_
    rw [← Finset.sum_biUnion aux_sym_9193]
    exact log_sum_le_of_finset_lem_42 d q hU hU' hq'

end aux_sym_5167.E.AuxNs124
