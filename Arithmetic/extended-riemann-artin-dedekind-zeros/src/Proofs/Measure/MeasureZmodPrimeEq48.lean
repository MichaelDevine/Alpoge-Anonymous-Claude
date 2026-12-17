module

public import Proofs.Measure.MeasureZmodFilter23
public import Proofs.Measure.MeasureZmodFilter41
public import Proofs.Measure.MeasurableMeasureZmod34
import Proofs.Measure.MeasureZmodPrime114
import Proofs.Measure.MeasurableMeasureZmod42
import Proofs.Measure.MeasureZmodPrime130
import Proofs.Matrix.MatrixDetFinsetMem
import Proofs.Measure.MeasurableMeasureIntegralEqZero5
import Proofs.Measure.MeasureZmodPrime102
import Proofs.Measure.MeasurableMeasureIntegrable65

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_142.MeasureZmodNs121

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.aux_sym_142

private theorem aux_eq_lem_14617 {r m k n i₀ kl aux_sym_2565 : ℕ} {g : aux_sym_6503} {f : ℕ → ℕ} (aux_sym_875 : ∀ μ, finsetSumDef_115 g f μ ≤ n)
    (h_step_30432 : ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + aux_sym_2565) (i : Fin (m + 1)) (j : ℕ) (μ : ℝ)
    (hij : (i : ℕ) + j < finsetSumDef_115 g f μ) :
    aux_sym_6869 r m k n g i₀ kl aux_sym_2565 i j μ = aux_sym_305.aux_sym_3755 r m k (finsetSumDef_115 g f) i j μ := by
  classical
  have hpos : finsetSumDef_115 g f μ ≠ 0 := by omega
  obtain ⟨t, _, aux_sym_8036⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos
  have hμt : μ ∈ g.aux_sym_2084 t := by
    by_contra hc
    exact aux_sym_8036 (if_neg hc)
  have hft : f t ≠ 0 := by
    intro hc
    exact aux_sym_8036 (by simp [hc])
  obtain ⟨aux_sym_799, aux_sym_4050⟩ := h_step_30432 t hft
  have hjn : j < n := lt_of_le_of_lt (Nat.le_add_left _ _) (lt_of_lt_of_le hij (aux_sym_875 μ))
  have hnt : AuxNs77.nnrealFinsetIndicatorDef_8 g (κ := 1) i₀ kl aux_sym_2565 ((0 : Fin 1), i) j μ = ((m - (i : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) := by
    unfold AuxNs77.nnrealFinsetIndicatorDef_8
    rw [Finset.sum_eq_single_of_mem t (Finset.mem_Ico.2 ⟨by omega, aux_sym_4050⟩)]
    · simp [if_pos aux_sym_799, Set.indicator_of_mem hμt]
    · intro t' _ ht'
      have hno : μ ∉ g.aux_sym_2084 t' := fun hc => Set.disjoint_left.1 (aux_sym_6503.aux_lem_23971 g ht') hc hμt
      simp [hno]
  simp only [aux_sym_6869, aux_sym_305.aux_sym_3755, if_pos hjn, if_pos hij, hnt]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp
  · have h5 : (5 * (m : ℝ≥0)) ≠ 0 := by positivity
    have hc : (5 * (m : ℝ≥0)) * (((m - (i : ℕ) - j : ℕ) : ℝ≥0) / (5 * m)) = ((m - (i : ℕ) - j : ℕ) : ℝ≥0) := by
      field_simp
    rw [hc, Nat.cast_add]

private theorem aux_le_lem_3766 {r m k n i₀ kl aux_sym_2565 : ℕ} {g : aux_sym_6503} {f : ℕ → ℕ} (aux_sym_875 : ∀ μ, finsetSumDef_115 g f μ ≤ n)
    (h_step_30432 : ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + aux_sym_2565) (i : Fin (m + 1)) (j : ℕ) (μ : ℝ) :
    aux_sym_305.aux_sym_3755 r m k (finsetSumDef_115 g f) i j μ ≤ aux_sym_6869 r m k n g i₀ kl aux_sym_2565 i j μ := by
  by_cases hij : (i : ℕ) + j < finsetSumDef_115 g f μ
  · exact (aux_eq_lem_14617 aux_sym_875 h_step_30432 i j μ hij).ge
  · simp only [aux_sym_305.aux_sym_3755, if_neg hij]
    positivity

private theorem of_prime_lem_47 {p : ℕ} [Fact p.Prime] {r m k n i₀ kl aux_sym_2565 : ℕ} {g : aux_sym_6503} {f : ℕ → ℕ}
    (aux_sym_875 : ∀ μ, finsetSumDef_115 g f μ ≤ n) (h_step_30432 : ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + aux_sym_2565) (i : Fin (m + 1)) :
    aux_sym_9833.Cone.aux_decl_156 p n (aux_sym_6869 r m k n g i₀ kl aux_sym_2565 i) (aux_sym_305.aux_sym_3755 r m k (finsetSumDef_115 g f) i) =
      aux_sym_9833.Cone.aux_decl_156 p n (aux_sym_305.aux_sym_3755 r m k (finsetSumDef_115 g f) i) (aux_sym_305.aux_sym_3755 r m k (finsetSumDef_115 g f) i) := by
  unfold aux_sym_9833.Cone.aux_decl_156
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [aux_sym_4249.AuxNs4096.integralPrimeNnrealDef]
  congr 1
  funext μ
  by_cases hij : (i : ℕ) + j < finsetSumDef_115 g f μ
  · rw [show aux_sym_9833.aux_sym_23 p (aux_sym_6869 r m k n g i₀ kl aux_sym_2565 i j) μ = aux_sym_9833.aux_sym_23 p (aux_sym_305.aux_sym_3755 r m k (finsetSumDef_115 g f) i j) μ by
      unfold aux_sym_9833.aux_sym_23 Set.indicator
      rw [aux_eq_lem_14617 aux_sym_875 h_step_30432 i j μ hij]]
  · have h0 : aux_sym_9833.aux_sym_23 p (aux_sym_305.aux_sym_3755 r m k (finsetSumDef_115 g f) i j) μ = 0 := by
      simp [aux_sym_9833.aux_sym_23, Set.indicator_apply, aux_sym_305.aux_sym_3755, hij]
    simp [h0]

theorem of_prime_nnreal_lem {w : aux_sym_9833.AuxNs1686} {n : ℕ} {ϖ : ℝ≥0} {g : aux_sym_6503} {f : ℕ → ℕ} {r m k i₀ kl aux_sym_2565 : ℕ}
    (aux_sym_1068 : m + k = r) (hrn : r ≤ n) {P : Nat.Primes} [Fact (P : ℕ).Prime] (h7 : 7 ≤ (P : ℕ)) (hn : 1 ≤ n)
    (hϖ : 0 < ϖ) (hB : aux_sym_305.AuxNs3906 P n ϖ (finsetSumDef_115 g f)) (h_step_30432 : ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + aux_sym_2565)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : distDef_23 δ (aux_sym_305.aux_decl_212 (w.sys P h7) n ϖ m k (finsetSumDef_115 g f))
      (aux_sym_9833.Cone.aux_decl_413 (w.sys P h7) n (aux_sym_6869 r m k n g i₀ kl aux_sym_2565))) :
    distDef_23 (√(4 * δ * √(primeSumDef P n (aux_sym_305.aux_sym_3755 r m k (finsetSumDef_115 g f)) (aux_sym_305.aux_sym_3755 r m k (finsetSumDef_115 g f)))))
      (aux_sym_9833.Cone.aux_decl_413 (w.sys P h7) n (aux_sym_305.aux_sym_3755 r m k (finsetSumDef_115 g f))) (aux_sym_305.aux_decl_212 (w.sys P h7) n ϖ m k (finsetSumDef_115 g f)) := by
  classical
  have hW : aux_sym_9833.auxDef_5356 := w.aux_sym_545
  have hmn : m ≤ n := by omega
  have aux_sym_875 : ∀ μ, finsetSumDef_115 g f μ ≤ n := hB.le
  have ha : ∀ i, aux_sym_9833.AuxNs5949 n (aux_sym_305.aux_sym_3755 r m k (finsetSumDef_115 g f) i) := aux_sym_305.aux_lem_17467 hB
  have hb : ∀ i, aux_sym_9833.AuxNs5949 n (aux_sym_6869 r m k n g i₀ kl aux_sym_2565 i) := fun i => by
    have hsplit : aux_sym_6869 r m k n g i₀ kl aux_sym_2565 i = ((5 * r - k : ℕ) : ℝ≥0) • aux_sym_9833.Cone.auxDef_5939 n 1 +
        (5 * m : ℝ≥0) • AuxNs77.nnrealFinsetIndicatorDef_8 g (κ := 1) i₀ kl aux_sym_2565 ((0 : Fin 1), i) := by
      funext j μ
      simp only [aux_sym_6869, Pi.add_apply, Pi.smul_apply, smul_eq_mul, aux_sym_9833.Cone.auxDef_5939]
      split_ifs <;> simp
    rw [hsplit]
    exact aux_sym_9833.Cone.AuxStruct209.of_nnreal_lem_191 (AuxNs4769.of_nnreal_lem_244 (AuxNs4769.aux_lem_15404 n) _)
      (AuxNs4769.of_nnreal_lem_244 (AuxNs4769.aux_lem_6177 g hmn i₀ kl aux_sym_2565 _) _)
  have he : ∀ E : aux_sym_1797 → Fin (m + 1) → ZMod ((P : ℕ) ^ n), AuxNs2909 E →
      aux_sym_6129 (aux_sym_9833.Cone.aux_decl_413 (w.sys P h7) n (aux_sym_6869 r m k n g i₀ kl aux_sym_2565) E)
               (aux_sym_9833.Cone.aux_decl_413 (w.sys P h7) n (aux_sym_305.aux_sym_3755 r m k (finsetSumDef_115 g f)) E) -
        aux_sym_6129 (aux_sym_305.aux_decl_212 (w.sys P h7) n ϖ m k (finsetSumDef_115 g f) E)
          (aux_sym_9833.Cone.aux_decl_413 (w.sys P h7) n (aux_sym_305.aux_sym_3755 r m k (finsetSumDef_115 g f)) E) ≤ 0 := by
    intro E hE
    rw [aux_sym_9833.Cone.sum_eq_lem_225 (w.sys P h7) hb ha hE]
    have h1 := aux_sym_305.le_of_zmod_lem_41 (w.sys P h7) hW h7 hn hϖ hB aux_sym_1068 hE
    have h2 : zmodDef_34 (w.sys P h7) n (aux_sym_305.aux_sym_3755 r m k (finsetSumDef_115 g f)) E 0 =
        aux_sym_9833.Cone.aux_decl_413 (w.sys P h7) n (aux_sym_305.aux_sym_3755 r m k (finsetSumDef_115 g f)) E := by
      unfold zmodDef_34
      congr 1
      funext ω
      simp [aux_sym_8814, aux_eq_lem_9915]
    rw [h2] at h1
    have h3 : ∑ α, aux_sym_9833.Cone.aux_decl_156 P n (aux_sym_6869 r m k n g i₀ kl aux_sym_2565 α) (aux_sym_305.aux_sym_3755 r m k (finsetSumDef_115 g f) α) =
        primeSumDef P n (aux_sym_305.aux_sym_3755 r m k (finsetSumDef_115 g f)) (aux_sym_305.aux_sym_3755 r m k (finsetSumDef_115 g f)) := by
      unfold primeSumDef
      exact Finset.sum_congr rfl fun α _ => of_prime_lem_47 aux_sym_875 h_step_30432 α
    rw [h3]
    linarith
  have key := aux_sym_305.sum_of_zmod_nnreal_lem (w.sys P h7) hW ha hb (fun i j μ _ => aux_le_lem_3766 aux_sym_875 h_step_30432 i j μ)
    (aux_sym_305.aux_lem_28403 (w.sys P h7) hW h7 hn hϖ hB) hδ h he
  have hfin : (2 : ℝ) * 0 + 4 * δ * √(∑ α, aux_sym_9833.Cone.aux_decl_156 P n (aux_sym_305.aux_sym_3755 r m k (finsetSumDef_115 g f) α)
      (aux_sym_305.aux_sym_3755 r m k (finsetSumDef_115 g f) α)) = 4 * δ * √(primeSumDef P n (aux_sym_305.aux_sym_3755 r m k (finsetSumDef_115 g f)) (aux_sym_305.aux_sym_3755 r m k (finsetSumDef_115 g f))) := by
    simp only [primeSumDef, mul_zero, zero_add]
  rwa [hfin] at key

end aux_sym_10207.aux_sym_142.MeasureZmodNs121
