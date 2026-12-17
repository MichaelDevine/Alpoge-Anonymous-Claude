module
public import Proofs.Measure.MeasurableMeasureNnreal8
public import Proofs.Measure.MeasureZmodPrime173
public import Proofs.Measure.MeasureIntegralZmod16
public import Proofs.Measure.MeasurePrimeNnreal9

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.AuxNs6633
open Cone

variable {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}

private theorem aux_le_lem_5330 (h : NnrealStruct4 t lam e S k i₀ n om) : i₀ + 3 ≤ n := by
  have h1 := h.fld_2754
  have h2 : 0 < 1 / (2 * e) := by have := h.aux_sym_1729; positivity
  have h3 : (i₀ : ℝ) + 3 ≤ n := by linarith
  exact_mod_cast h3

private theorem aux_le_lem_8249 {e al aux_sym_4184 : ℝ} {ω : ℕ → ℝ} {n i₀ : ℕ} (H : AuxNs4213.AuxNs327 e al aux_sym_4184 ω n i₀) (j : ℕ) :
    0 ≤ AuxNs4213.a' e al aux_sym_4184 ω n j := by
  unfold AuxNs4213.a'
  have h1 := H.fld_2652 j
  have h2 := (AuxNs4213.aux_le_lem_4025 H j).1
  linarith

private theorem aux_le_lem_371 {e al aux_sym_4184 : ℝ} {ω : ℕ → ℝ} {n i₀ : ℕ} (H : AuxNs4213.AuxNs327 e al aux_sym_4184 ω n i₀) (j : ℕ) :
    0 ≤ AuxNs4213.c' e al aux_sym_4184 ω n j := by
  unfold AuxNs4213.c'
  have h1 := H.fld_2652 j
  have h2 := (AuxNs4213.aux_le_lem_4025 H j).1
  have h3 := (AuxNs4213.aux_le_lem_4025 H j).2.1
  linarith

private theorem aux_eq_lem_3823 {x : ℝ} (hx : 1 / 2 ≤ x) : x.toNNReal = (x - 1 / 2).toNNReal + 1 / 2 := by
  apply NNReal.eq
  have h0 : 0 ≤ x - 1 / 2 := by linarith
  simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, Real.coe_toNNReal _ h0,
    Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ x)]
  ring

private theorem aux_eq_lem_15001 {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hx : 1 / 2 ≤ min A ((A + C) / 2)) :
    min A.toNNReal ((A.toNNReal + C.toNNReal) / 2) = (min A ((A + C) / 2) - 1 / 2).toNNReal + 1 / 2 := by
  apply NNReal.eq
  have h0 : 0 ≤ min A ((A + C) / 2) - 1 / 2 := by linarith
  simp only [NNReal.coe_min, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    Real.coe_toNNReal _ hA, Real.coe_toNNReal _ hC, Real.coe_toNNReal _ h0]
  ring

private theorem aux_eq_lem_14647 {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hx : 1 / 2 ≤ max C ((A + C) / 2)) :
    max C.toNNReal ((A.toNNReal + C.toNNReal) / 2) = (max C ((A + C) / 2) - 1 / 2).toNNReal + 1 / 2 := by
  apply NNReal.eq
  have h0 : 0 ≤ max C ((A + C) / 2) - 1 / 2 := by linarith
  simp only [NNReal.coe_max, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    Real.coe_toNNReal _ hA, Real.coe_toNNReal _ hC, Real.coe_toNNReal _ h0]
  ring

private theorem aux_lem_17473 {k t lam μ a b : ℝ} (ht : 0 < t) (aux_sym_6910 : lam = k * t) (h_step_41741 : 0 < lam) :
    max (k * (2 * min (t * a - t * b) μ - (t * a - t * b)) - 2 * μ) 0 =
      lam * max (2 * min (a - b) (μ / t) - (a - b) - 2 * (μ / lam)) 0 := by
  have h1 : min (t * a - t * b) μ = t * min (a - b) (μ / t) := by
    rw [mul_min_of_nonneg _ _ ht.le]
    congr 1
    · ring
    · field_simp
  have aux_sym_7550 : k * t ≠ 0 := by rw [← aux_sym_6910]; exact h_step_41741.ne'
  rw [h1, mul_max_of_nonneg _ _ h_step_41741.le, mul_zero]
  congr 1
  have aux_sym_6142 : k ≠ 0 := left_ne_zero_of_mul aux_sym_7550
  have aux_sym_9449 : t ≠ 0 := ht.ne'
  rw [aux_sym_6910]
  field_simp

theorem aux_lem_22841 (h : NnrealStruct4 t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    nnrealDef_125 (aux_sym_6180 t lam e om n) (auxDef_222 t lam e om n) i μ = nnrealDef_9 t lam e om n i μ + aux_sym_55 (n + 1) Set.univ i μ / 2 := by
  have H := aux_lem_7883 h hμ
  have hn := aux_le_lem_5330 h
  cases i with
  | zero =>
    have h1 := (AuxNs4213.aux_le_lem_7703 H 0 (by omega)).1
    simp only [nnrealDef_125, aux_sym_6180, nnrealDef_9, aux_sym_212, ite_eq_left hμ, ite_eq_left (Nat.zero_le n), ite_eq_left (show 0 < n by omega), aux_sym_55,
      ite_eq_left (show 0 < n + 1 by omega), Set.indicator_univ, Pi.one_apply]
    have e0 : AuxNs4213.auxDef_6431 e (aux_decl_274 t μ) (aux_sym_4184 lam μ) (aux_decl_232 om μ) n 0 = AuxNs4213.a' e (aux_decl_274 t μ) (aux_sym_4184 lam μ) (aux_decl_232 om μ) n 0 := rfl
    rw [e0] at h1 ⊢
    exact aux_eq_lem_3823 h1
  | succ m =>
    have e1 : AuxNs4213.auxDef_6431 e (aux_decl_274 t μ) (aux_sym_4184 lam μ) (aux_decl_232 om μ) n (m + 1) =
        min (AuxNs4213.a' e (aux_decl_274 t μ) (aux_sym_4184 lam μ) (aux_decl_232 om μ) n (m + 1))
          ((AuxNs4213.a' e (aux_decl_274 t μ) (aux_sym_4184 lam μ) (aux_decl_232 om μ) n (m + 1) + AuxNs4213.c' e (aux_decl_274 t μ) (aux_sym_4184 lam μ) (aux_decl_232 om μ) n m) / 2) :=
      rfl
    rcases lt_trichotomy (m + 1) n with hm | hm | hm
    · have h1 := (AuxNs4213.aux_le_lem_7703 H (m + 1) hm).1
      simp only [nnrealDef_125, aux_sym_6180, nnrealDef_9, auxDef_222, aux_sym_212, ite_eq_left hμ, ite_eq_left hm.le, ite_eq_left hm, ite_eq_left (show m < n by omega), aux_sym_55,
        ite_eq_left (show m + 1 < n + 1 by omega), Set.indicator_univ, Pi.one_apply]
      rw [e1] at h1 ⊢
      exact aux_eq_lem_15001 (aux_le_lem_8249 H _) (aux_le_lem_371 H _) h1
    · have h1 : AuxNs4213.auxDef_6431 e (aux_decl_274 t μ) (aux_sym_4184 lam μ) (aux_decl_232 om μ) n (m + 1) = 1 / 2 := by
        rw [hm]; exact AuxNs4213.aux_eq_lem_8896 H
      rw [e1] at h1
      simp only [nnrealDef_125, aux_sym_6180, nnrealDef_9, auxDef_222, aux_sym_212, ite_eq_left hμ, ite_eq_left hm.le, ite_eq_right (show ¬ m + 1 < n by omega),
        ite_eq_left (show m < n by omega), aux_sym_55, ite_eq_left (show m + 1 < n + 1 by omega), Set.indicator_univ,
        Pi.one_apply, Real.toNNReal_zero, zero_add]
      rw [aux_eq_lem_15001 (aux_le_lem_8249 H _) (aux_le_lem_371 H _) h1.ge, h1]
      simp
    · simp only [nnrealDef_125, aux_sym_6180, nnrealDef_9, aux_sym_212, ite_eq_left hμ, ite_eq_right (show ¬ m + 1 ≤ n by omega),
        ite_eq_right (show ¬ m + 1 < n by omega), aux_sym_55, ite_eq_right (show ¬ m + 1 < n + 1 by omega), Real.toNNReal_zero,
        Pi.zero_apply]
      simp

theorem aux_lem_16140 (h : NnrealStruct4 t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    nnrealDef_162 (aux_sym_6180 t lam e om n) (auxDef_222 t lam e om n) i μ = nnrealDef_130 t lam e om n i μ + aux_sym_55 n Set.univ i μ / 2 := by
  have H := aux_lem_7883 h hμ
  by_cases hi : i < n
  · have h1 := (AuxNs4213.aux_le_lem_7703 H i hi).2.1
    simp only [nnrealDef_162, aux_sym_6180, auxDef_222, nnrealDef_130, aux_sym_212, ite_eq_left hμ, ite_eq_left hi, ite_eq_left (show i + 1 ≤ n by omega), aux_sym_55,
      Set.indicator_univ, Pi.one_apply]
    have e1 : AuxNs4213.auxDef_6884 e (aux_decl_274 t μ) (aux_sym_4184 lam μ) (aux_decl_232 om μ) n i =
        max (AuxNs4213.c' e (aux_decl_274 t μ) (aux_sym_4184 lam μ) (aux_decl_232 om μ) n i)
          ((AuxNs4213.a' e (aux_decl_274 t μ) (aux_sym_4184 lam μ) (aux_decl_232 om μ) n (i + 1) + AuxNs4213.c' e (aux_decl_274 t μ) (aux_sym_4184 lam μ) (aux_decl_232 om μ) n i) / 2) :=
      rfl
    rw [e1] at h1 ⊢
    exact aux_eq_lem_14647 (aux_le_lem_8249 H _) (aux_le_lem_371 H _) h1
  · simp only [nnrealDef_162, aux_sym_6180, auxDef_222, nnrealDef_130, aux_sym_212, ite_eq_left hμ, ite_eq_right hi, ite_eq_right (show ¬ i + 1 ≤ n by omega), aux_sym_55,
      Real.toNNReal_zero, Pi.zero_apply]
    simp

private theorem aux_eq_lem_14332 {x e y : ℝ} (he : 0 ≤ e) (hx : 1 / 2 ≤ x) (hy : max (x - AuxNs4213.aux_sym_5344 e) 0 = y) :
    (x - 1 / 2).toNNReal - e.toNNReal = y.toNNReal := by
  apply NNReal.eq
  rw [NNReal.coe_sub_def, Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ he, ← hy,
    Real.coe_toNNReal _ (le_max_right _ _)]
  unfold AuxNs4213.aux_sym_5344
  congr 1
  ring

theorem aux_eq_lem_921 (h : NnrealStruct4 t lam e S k i₀ n om) (i : ℕ) (μ : ℝ) :
    nnrealDef_9 t lam e om n i μ - e.toNNReal = nnrealDef_223 t lam e om n i μ ∧
      nnrealDef_130 t lam e om n i μ - e.toNNReal = nnrealDef_66 t lam e om n i μ := by
  by_cases hμ : 0 < μ
  · have H := aux_lem_7883 h hμ
    by_cases hi : i < n
    · have hp := AuxNs4213.aux_eq_lem_10562 H i hi
      have h1 := AuxNs4213.aux_le_lem_7703 H i hi
      simp only [nnrealDef_9, nnrealDef_130, nnrealDef_223, nnrealDef_66, aux_sym_212, ite_eq_left hμ, ite_eq_left hi]
      exact ⟨aux_eq_lem_14332 h.aux_sym_1729.le h1.1 hp.1, aux_eq_lem_14332 h.aux_sym_1729.le h1.2.1 hp.2⟩
    · have hs := aux_lem_19954 h
      rw [congrFun (hs.2.2.1.2.2.2 i (not_lt.1 hi)) μ, congrFun (hs.2.2.2.2.2.2 i (not_lt.1 hi)) μ]
      simp [nnrealDef_9, nnrealDef_130, aux_sym_212, hμ, hi]
  · simp [nnrealDef_9, nnrealDef_130, nnrealDef_223, nnrealDef_66, aux_sym_212, hμ]

theorem aux_sym_10025 (h : NnrealStruct4 t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    (aux_sym_6561 t lam e om n i μ ≤ pS t lam e om n i μ ∧ pS t lam e om n (i + 1) μ ≤ aux_sym_6561 t lam e om n i μ) ∧
    (nnrealDef_66 t lam e om n i μ ≤ nnrealDef_223 t lam e om n i μ ∧ nnrealDef_223 t lam e om n (i + 1) μ ≤ nnrealDef_66 t lam e om n i μ) ∧
    (nnrealDef_130 t lam e om n i μ ≤ nnrealDef_9 t lam e om n i μ ∧ nnrealDef_9 t lam e om n (i + 1) μ ≤ nnrealDef_130 t lam e om n i μ) ∧
    (aux_sym_9833.auxDef_2225 e om i μ ≤ aux_sym_9833.auxDef_4841 (auxDef_8876 t lam) e om i μ ∧
      aux_sym_9833.auxDef_4841 (auxDef_8876 t lam) e om (i + 1) μ ≤ aux_sym_9833.auxDef_2225 e om i μ) := by
  have H := aux_lem_7883 h hμ
  have hu : nnrealDef_130 t lam e om n i μ ≤ nnrealDef_9 t lam e om n i μ ∧
      nnrealDef_9 t lam e om n (i + 1) μ ≤ nnrealDef_130 t lam e om n i μ := by
    have hs := aux_lem_14819 h
    by_cases hi : i < n
    · have h1 := AuxNs4213.aux_le_lem_7703 H i hi
      have c0 := (aux_le_lem_7806 h hμ i).2.2.1 hi
      refine ⟨?_, ?_⟩
      · rw [← NNReal.coe_le_coe, c0.2.2.1, c0.2.2.2.1]
        linarith [h1.2.2.1]
      · by_cases hi1 : i + 1 < n
        · have c1 := (aux_le_lem_7806 h hμ (i + 1)).2.2.1 hi1
          rw [← NNReal.coe_le_coe, c1.2.2.1, c0.2.2.2.1]
          linarith [h1.2.2.2]
        · rw [congrFun (hs.1.2.2.2 (i + 1) (not_lt.1 hi1)) μ]
          exact zero_le
    · rw [congrFun (hs.1.2.2.2 i (not_lt.1 hi)) μ, congrFun (hs.2.1.2.2.2 i (not_lt.1 hi)) μ,
        congrFun (hs.1.2.2.2 (i + 1) (by omega)) μ]
      exact ⟨le_rfl, le_rfl⟩
  have hx := aux_eq_lem_921 h i μ
  have hx1 := aux_eq_lem_921 h (i + 1) μ
  refine ⟨?_, ?_, hu, ?_⟩
  · have c0 := aux_le_lem_7806 h hμ i
    have c1 := aux_le_lem_7806 h hμ (i + 1)
    have hq := AuxNs4213.aux_le_lem_4025 H i
    refine ⟨?_, ?_⟩
    · rw [← NNReal.coe_le_coe, c0.1, c0.2.1]
      exact hq.2.1
    · rw [← NNReal.coe_le_coe, c1.1, c0.2.1]
      exact hq.2.2.2
  · rw [← hx.1, ← hx.2, ← hx1.1]
    exact ⟨tsub_le_tsub_right hu.1 _, tsub_le_tsub_right hu.2 _⟩
  · have hb := AuxNs4213.aux_le_lem_2357 H i
    have c0 := eq_of_nnreal_lem_166 t lam e om i μ
    have c1 := eq_of_nnreal_lem_166 t lam e om (i + 1) μ
    refine ⟨?_, ?_⟩
    · rw [← NNReal.coe_le_coe, c0.1, c0.2]
      exact hb.1
    · rw [← NNReal.coe_le_coe, c1.1, c0.2]
      exact hb.2

theorem of_zmod_prime_lem {p : ℕ} [Fact p.Prime] (hw : auxDef_5356) (h : NnrealStruct4 t lam e S k i₀ n om)
    (N : Finset (OnePoint (ZMod p))) (hN : N.card = k) (m : ℕ) (hm : m < n) {μ : ℝ} (hμ : μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p) :
    zmodNnrealFinsetDef_13 N (fun _ i μ => t.toNNReal * nnrealDef_223 t lam e om n i μ - t.toNNReal * nnrealDef_66 t lam e om n i μ) m μ =
      AuxNs1532.nnrealDef_141 t lam e om n m μ := by
  have hμ0 : 0 < μ := by
    rw [hw.1 p] at hμ
    exact lt_trans one_pos hμ.1
  have H := aux_lem_7883 h hμ0
  have hc := aux_le_lem_7806 h hμ0 m
  have hx := (hc.2.2.1 hm).1
  have hy := (hc.2.2.1 hm).2.1
  have hb := eq_of_nnreal_lem_166 t lam e om m μ
  have hI := aux_sym_10025 h m hμ0
  have ht := h.aux_sym_2130
  have aux_sym_6910 : 0 < lam := by
    rw [h.aux_sym_2466]
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast h.k_pos
    positivity
  have aux_sym_8854 : aux_decl_274 t μ = min 1 (μ / t) := by simp [aux_decl_274, auxDef_6450, max_eq_left hμ0.le]
  have hph : aux_sym_4184 lam μ = μ / lam := by simp [aux_sym_4184, auxDef_5522, max_eq_left hμ0.le]
  have aux_sym_3898 := AuxNs4213.aux_sym_9308 H m hm (div_nonneg hμ0.le ht.le) aux_sym_8854.symm
  unfold AuxNs4213.d at aux_sym_3898
  have hD : ((t.toNNReal * nnrealDef_223 t lam e om n m μ - t.toNNReal * nnrealDef_66 t lam e om n m μ : ℝ≥0) : ℝ) =
      t * AuxNs4213.aux_sym_3582 e (aux_decl_274 t μ) (aux_sym_4184 lam μ) (aux_decl_232 om μ) n m - t * AuxNs4213.aux_sym_9477 e (aux_decl_274 t μ) (aux_sym_4184 lam μ) (aux_decl_232 om μ) n m := by
    rw [NNReal.coe_sub (by gcongr; exact hI.2.1.1), NNReal.coe_mul, NNReal.coe_mul, Real.coe_toNNReal _ ht.le,
      hx, hy]
  have hR : ((pS t lam e om n m μ - aux_sym_6561 t lam e om n m μ + aux_sym_9833.auxDef_4841 (auxDef_8876 t lam) e om m μ -
      aux_sym_9833.auxDef_2225 e om m μ : ℝ≥0) : ℝ) = AuxNs4213.aux_sym_358 e (aux_decl_274 t μ) (aux_sym_4184 lam μ) (aux_decl_232 om μ) m +
        AuxNs4213.aux_sym_768 e (aux_decl_274 t μ) (aux_sym_4184 lam μ) (aux_decl_232 om μ) m - AuxNs4213.aux_sym_4699 e (aux_decl_232 om μ) m := by
    rw [NNReal.coe_sub (le_trans hI.2.2.2.1 le_add_self), NNReal.coe_add, NNReal.coe_sub hI.1.1, hc.1, hc.2.1,
      hb.1, hb.2]
    unfold AuxNs4213.p
    ring
  apply NNReal.eq
  simp only [zmodNnrealFinsetDef_13, AuxNs1532.nnrealDef_141, AuxNs1532.aux_sym_2121, AuxNs1532.nnrealDef_49, AuxNs1532.nnrealDef_77]
  rw [Finset.sum_const, hN, nsmul_eq_mul, Real.coe_toNNReal', NNReal.coe_mul, Real.coe_toNNReal _ aux_sym_6910.le, hR, hD,
    aux_lem_17473 ht h.aux_sym_2466 aux_sym_6910, ← hph, aux_sym_3898]

end aux_sym_9833.AuxNs6633
