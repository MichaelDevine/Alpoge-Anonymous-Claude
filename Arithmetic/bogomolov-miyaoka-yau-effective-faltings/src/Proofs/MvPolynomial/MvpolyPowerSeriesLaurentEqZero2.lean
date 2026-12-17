import Proofs.General.AuxLemmas912
import Proofs.MvPolynomial.MvpolyPowerSeriesLaurent
import Proofs.MvPolynomial.MvpolyPolyAlgHom33
import Proofs.MvPolynomial.MvpolyPowerSeriesLaurentEq2
import Proofs.MvPolynomial.MvpolyPolyLaurentEq4
import Proofs.MvPolynomial.MvpolyLaurentFinsuppEqZero

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs41.MvpolyPowerSeriesNs5

open aux_sym_5167.aux_sym_7962.AuxNs1513 aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs41.MvpolyPowerSeriesNs

variable {D : Type} [CommRing D] [IsDomain D]

theorem coeff_eq_zero_of_laurent_lem_12 (hB : AuxNs1996) (hK : auxDef_277) {δ : ℕ} {G : AuxNs781 D} {X : Fin 3 → D⸨X⸩}
    (hP : laurentCoeffFinsuppDef δ G X) {E : ℕ → AuxNs781 D} (hE : laurentAlgHomAevalDef δ X E) :
    ∀ y ∈ aux_decl_46 X, (∀ n ≤ 0, y.coeff n = 0) → y = 0 := by
  intro y hy hy0
  obtain ⟨hG, hS, h1, h_step_54353, hX1, ρ, hρ⟩ := hP
  have hc := hρ.2.1
  have c0 : (X 0).coeff 0 = 0 := by simpa using (hc 0).1
  have c1 : (X 1).coeff 0 = 1 := by simpa using (hc 1).1
  have c2 : (X 2).coeff 0 = 0 := by simpa using (hc 2).1
  have hreg : AuxNs19 X y := (((hB δ D G hG).2 _ X ρ hρ).1 y).mp hy
  obtain ⟨⟨N, H, hH, e1⟩, ⟨N', H', h_step_47210, e2⟩⟩ :=
    (AuxNs3344.AuxNs41.MvpolyPowerSeriesNs2.aux_iff_lem_7 c0 c1 c2 y).mp hreg
  have hz : ∀ n ≤ 0, (X 2).coeff n = 0 := by
    intro n hn
    rcases hn.lt_or_eq with h | h
    · exact (hc 2).2 n h
    · rw [h]; exact c2
  obtain ⟨aux_sym_8921, hu, hw, ht⟩ := hE (N + N')
  have hδ : 0 < δ := lt_of_le_of_lt (Nat.zero_le _) aux_sym_8921
  have hyR : y ∈ (aeval X : AuxNs781 D →ₐ[D] D⸨X⸩).range := by
    refine AuxNs3344.AuxNs41.MvpolyPolyNs3.aeval_mem_of_laurent_coeff_lem h_step_54353 hX1 hz (N := N) (M := N + N' + 1) (by omega)
      ⟨E (N + N'), rfl⟩ hu hw ht (fun n hn => hy0 n hn.le) ⟨H, e1.symm⟩ ?_
    refine ⟨H' * MvPolynomial.X 2 ^ (N + 1), ?_⟩
    show aeval X (H' * MvPolynomial.X 2 ^ (N + 1)) = _
    rw [map_mul, map_pow, aeval_X, ← e2, mul_assoc, ← pow_add]
    congr 2
    omega
  obtain ⟨K, h_step_15868⟩ := hyR
  have h_step_9499 : aeval X K = y := h_step_15868
  have h_step_29070 := aux_sym_301 (F := K) (D := K.totalDegree) le_rfl
  obtain ⟨Q, K0, hK0, h_step_27708, h_step_26⟩ := AuxNs3344.AuxNs41.MvpolyPolyNs55.aux_lem_21029 hδ hG h1 h_step_29070
  obtain ⟨Q', H0, h_step_8519, h_step_45157, h_step_51771⟩ := AuxNs3344.AuxNs41.MvpolyPolyNs55.aux_lem_21029 hδ hG h1 hH
  have hGX : aeval X G = 0 := hρ.1
  have vK : aeval X K0 = y := by
    have := congrArg (aeval X) h_step_26
    rw [aeval_eq_lem_106 hX1, map_add, map_mul, hGX, zero_mul, zero_add] at this
    rw [← this, h_step_9499]
  have h_step_53618 : aeval X H0 = aeval X H := by
    have := congrArg (aeval X) h_step_51771
    rw [map_add, map_mul, hGX, zero_mul, zero_add] at this
    exact this.symm
  set aux_sym_1531 := K.totalDegree
  set F : AuxNs781 D := MvPolynomial.X 0 ^ N * K0 - MvPolynomial.X 1 ^ aux_sym_1531 * H0 with h_step_29193
  have h_step_1316 : F.IsHomogeneous (N + aux_sym_1531) := by
    refine ((isHomogeneous_X_pow 0 N).mul hK0).sub ?_
    rw [add_comm]
    exact (isHomogeneous_X_pow 1 aux_sym_1531).mul h_step_8519
  have h_step_55963 : degreeOf 2 F < δ := by
    refine lt_of_le_of_lt (degreeOf_sub_le 2 _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (degreeOf_mul_le 2 _ _) ?_
      rw [degreeOf_X_pow_of_ne _ (by decide), zero_add]
      exact h_step_27708
    · refine lt_of_le_of_lt (degreeOf_mul_le 2 _ _) ?_
      rw [degreeOf_X_pow_of_ne _ (by decide), zero_add]
      exact h_step_45157
  have hF0 : aeval X F = 0 := by
    rw [h_step_29193, map_sub, map_mul, map_mul, map_pow, map_pow, aeval_X, aeval_X, vK, h_step_53618, ← e1, hX1, one_pow,
      one_mul, mul_comm, sub_self]
  have h_step_9177 := AuxNs3344.AuxNs41.MvpolyLaurentNs7.eq_zero_of_aeval_lem hK ⟨hG, hS, h1, h_step_54353, hX1, ρ, hρ⟩ h_step_1316 h_step_55963 hF0
  have h_step_12015 : MvPolynomial.X 0 ^ N * K0 = MvPolynomial.X 1 ^ aux_sym_1531 * H0 := sub_eq_zero.mp h_step_9177
  have hsupp : ∀ m ∈ K0.support, m = Finsupp.single 1 aux_sym_1531 := by
    intro m hm
    have aux_sym_8036 : (MvPolynomial.X 0 ^ N * K0).coeff (Finsupp.single 0 N + m) ≠ 0 := by
      rw [X_pow_eq_monomial, coeff_monomial_mul, one_mul]
      exact mem_support_iff.mp hm
    rw [h_step_12015, X_pow_eq_monomial, coeff_monomial_mul'] at aux_sym_8036
    split_ifs at aux_sym_8036 with hle
    · have hdm : m 0 + m 1 + m 2 = aux_sym_1531 := by
        have := hK0 (mem_support_iff.mp hm)
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using this
      have h_step_22516 := Finsupp.le_def.mp hle 1
      simp at h_step_22516
      ext i
      fin_cases i <;> simp <;> omega
    · exact absurd rfl aux_sym_8036
  have h_step_15690 : K0 = monomial (Finsupp.single 1 aux_sym_1531) (K0.coeff (Finsupp.single 1 aux_sym_1531)) := by
    ext m
    rw [coeff_monomial]
    split_ifs with h
    · rw [h]
    · by_contra aux_sym_8036
      exact h (hsupp m (mem_support_iff.mpr aux_sym_8036)).symm
  have hyc : y = algebraMap D D⸨X⸩ (K0.coeff (Finsupp.single 1 aux_sym_1531)) := by
    rw [← vK]
    conv_lhs => rw [h_step_15690]
    rw [aeval_monomial, Finsupp.prod_single_index (by simp), hX1, one_pow, mul_one]
  have hc0 : K0.coeff (Finsupp.single 1 aux_sym_1531) = 0 := by
    have := hy0 0 le_rfl
    rw [hyc, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_apply, HahnSeries.coeff_single_same] at this
    simpa using this
  rw [hyc, hc0, map_zero]

end aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs41.MvpolyPowerSeriesNs5
