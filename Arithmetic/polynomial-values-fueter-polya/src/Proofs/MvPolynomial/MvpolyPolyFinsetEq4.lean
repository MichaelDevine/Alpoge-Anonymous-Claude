module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom51

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs4518
open MvPolynomial

namespace AuxNs6442

theorem aux_eq_lem_8967 {lam : ℚ} {m m' : Fin 2 →₀ ℕ} (h : wt lam m = wt lam m') (h0 : m 0 = m' 0) :
    m = m' := by
  have h1 : (m 1 : ℚ) = m' 1 := by
    simp only [wt, h0] at h
    linarith
  have h_step_48525 : m 1 = m' 1 := by exact_mod_cast h1
  ext i
  fin_cases i
  · exact h0
  · exact h_step_48525

theorem coeff_eq_lem_152 {f : aux_sym_3199} {lam μ : ℚ} {m : Fin 2 →₀ ℕ} (hm : m ∈ f.support)
    (hw : wt lam m = μ) : (aux_decl_391 f lam μ).coeff (m 0) = f.coeff m := by
  rw [aux_decl_391, Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
  · simp
  · intro b hb aux_sym_4348
    rw [Polynomial.coeff_monomial, ite_eq_right_iff]
    intro h
    rw [Finset.mem_filter] at hb
    exfalso
    exact aux_sym_4348 (aux_eq_lem_8967 (hb.2.trans hw.symm) h)
  · intro h
    exact absurd (Finset.mem_filter.2 ⟨hm, hw⟩) h

theorem eq_of_coeff_lem_4 {f : aux_sym_3199} {lam μ : ℚ} {n : ℕ}
    (h : (aux_decl_391 f lam μ).coeff n ≠ 0) : ∃ m ∈ f.support, wt lam m = μ ∧ m 0 = n := by
  rw [aux_decl_391, Polynomial.finsetSum_coeff] at h
  obtain ⟨m, hm, aux_sym_8036⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finset.mem_filter] at hm
  refine ⟨m, hm.1, hm.2, ?_⟩
  by_contra hn
  rw [Polynomial.coeff_monomial] at aux_sym_8036
  exact aux_sym_8036 (by simp [hn])

theorem aux_le_lem_2586 {f : aux_sym_3199} {lam μ : ℚ} (h : AuxNs103 f lam μ) :
    ∃ m ∈ f.support, wt lam m = μ ∧ m 0 = (aux_decl_391 f lam μ).natTrailingDegree ∧
      ∀ m' ∈ f.support, wt lam m' = μ → m 0 ≤ m' 0 := by
  obtain ⟨m₀, hm₀, hw₀⟩ := h.2
  have hE : aux_decl_391 f lam μ ≠ 0 := by
    intro hE
    have h0 := coeff_eq_lem_152 hm₀ hw₀
    rw [hE, Polynomial.coeff_zero] at h0
    exact (mem_support_iff.1 hm₀) h0.symm
  have hc : (aux_decl_391 f lam μ).coeff (aux_decl_391 f lam μ).natTrailingDegree ≠ 0 :=
    Polynomial.trailingCoeff_nonzero_iff_nonzero.2 hE
  obtain ⟨m, hm, hw, ht⟩ := eq_of_coeff_lem_4 hc
  refine ⟨m, hm, hw, ht, fun m' hm' hw' => ?_⟩
  rw [ht]
  apply Polynomial.natTrailingDegree_le_of_ne_zero
  rw [coeff_eq_lem_152 hm' hw']
  exact mem_support_iff.1 hm'

theorem aux_lem_3010 (f : aux_sym_3199) (z : ℚ × ℚ) :
    ((ev f z : ℚ) : ℝ) =
      ∑ m ∈ f.support, (f.coeff m : ℝ) * ((z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1) := by
  rw [ev, eval_eq']
  push_cast
  simp [Fin.prod_univ_two]

theorem aux_lem_400 {u v κ : ℝ} {lam : ℚ} {i j t s : ℕ} (hu : 0 < u) (aux_sym_6589 : 1 ≤ v) (h_step_18868 : 0 ≤ κ)
    (h_step_9480 : κ ≤ 1) (h_step_42448 : u ≤ κ * v ^ (lam : ℝ)) (aux_sym_6565 : t < i)
    (hw : (i : ℚ) * lam + j ≤ t * lam + s) : u ^ i * v ^ j ≤ κ * (u ^ t * v ^ s) := by
  have aux_sym_10642 : 0 < v := by linarith
  obtain ⟨n, rfl⟩ : ∃ n, i = t + (n + 1) := ⟨i - t - 1, by omega⟩
  have h1 : u ^ (n + 1) ≤ κ ^ (n + 1) * (v ^ (lam : ℝ)) ^ (n + 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hu.le h_step_42448 _
  have h2 : κ ^ (n + 1) ≤ κ := pow_le_of_le_one h_step_18868 h_step_9480 (by omega)
  have h3 : (v ^ (lam : ℝ)) ^ (n + 1) * v ^ j ≤ v ^ s := by
    rw [← Real.rpow_mul_natCast aux_sym_10642.le, ← Real.rpow_natCast v j, ← Real.rpow_add aux_sym_10642,
      ← Real.rpow_natCast v s]
    apply Real.rpow_le_rpow_of_exponent_le aux_sym_6589
    have h4 : lam * ((n + 1 : ℕ) : ℚ) + j ≤ s := by
      push_cast at hw ⊢
      linarith
    exact_mod_cast h4
  have h_step_20349 : 0 ≤ v ^ j := pow_nonneg aux_sym_10642.le _
  have h_step_756 : 0 ≤ (v ^ (lam : ℝ)) ^ (n + 1) := pow_nonneg (Real.rpow_nonneg aux_sym_10642.le _) _
  have h5 : u ^ (n + 1) * v ^ j ≤ κ * v ^ s :=
    calc u ^ (n + 1) * v ^ j ≤ κ ^ (n + 1) * (v ^ (lam : ℝ)) ^ (n + 1) * v ^ j :=
          mul_le_mul_of_nonneg_right h1 h_step_20349
      _ = κ ^ (n + 1) * ((v ^ (lam : ℝ)) ^ (n + 1) * v ^ j) := by ring
      _ ≤ κ ^ (n + 1) * v ^ s := mul_le_mul_of_nonneg_left h3 (pow_nonneg h_step_18868 _)
      _ ≤ κ * v ^ s := mul_le_mul_of_nonneg_right h2 (pow_nonneg aux_sym_10642.le _)
  calc u ^ (t + (n + 1)) * v ^ j = u ^ t * (u ^ (n + 1) * v ^ j) := by ring
    _ ≤ u ^ t * (κ * v ^ s) := mul_le_mul_of_nonneg_left h5 (pow_nonneg hu.le _)
    _ = κ * (u ^ t * v ^ s) := by ring

theorem aux_le_lem_2399 {u v δ : ℝ} {t j s : ℕ} (hu : 0 ≤ u) (aux_sym_6589 : 1 ≤ v) (hδ : 0 ≤ δ)
    (h_step_29792 : 1 ≤ δ * v) (hjs : j < s) : u ^ t * v ^ j ≤ δ * (u ^ t * v ^ s) := by
  have h_step_20349 : 0 ≤ v ^ j := pow_nonneg (by linarith) _
  have h1 : v ^ j ≤ δ * v ^ s :=
    calc v ^ j ≤ (δ * v) * v ^ j := le_mul_of_one_le_left h_step_20349 h_step_29792
      _ = δ * v ^ (j + 1) := by ring
      _ ≤ δ * v ^ s := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_6589 hjs) hδ
  calc u ^ t * v ^ j ≤ u ^ t * (δ * v ^ s) := mul_le_mul_of_nonneg_left h1 (pow_nonneg hu _)
    _ = δ * (u ^ t * v ^ s) := by ring

theorem aux_lem_352 {u v A : ℝ} {h_step_53604 : ℚ} {i j t s : ℕ} (hu : 0 < u) (aux_sym_6589 : 1 ≤ v) (hA : 1 ≤ A)
    (h_step_33724 : A * v ^ (h_step_53604 : ℝ) ≤ u) (aux_sym_6565 : i < t) (hj : (j : ℚ) ≤ s + h_step_53604 * (t - i)) :
    A * (u ^ i * v ^ j) ≤ u ^ t * v ^ s := by
  have aux_sym_10642 : 0 < v := by linarith
  obtain ⟨n, rfl⟩ : ∃ n, t = i + (n + 1) := ⟨t - i - 1, by omega⟩
  have hw : 0 ≤ v ^ (h_step_53604 : ℝ) := Real.rpow_nonneg aux_sym_10642.le _
  have h1 : A * (v ^ (h_step_53604 : ℝ)) ^ (n + 1) ≤ u ^ (n + 1) :=
    calc A * (v ^ (h_step_53604 : ℝ)) ^ (n + 1) ≤ A ^ (n + 1) * (v ^ (h_step_53604 : ℝ)) ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ hA (by omega)) (pow_nonneg hw _)
      _ = (A * v ^ (h_step_53604 : ℝ)) ^ (n + 1) := by ring
      _ ≤ u ^ (n + 1) := pow_le_pow_left₀ (mul_nonneg (by linarith) hw) h_step_33724 _
  have h2 : v ^ j ≤ v ^ s * (v ^ (h_step_53604 : ℝ)) ^ (n + 1) := by
    rw [← Real.rpow_mul_natCast aux_sym_10642.le, ← Real.rpow_natCast v j, ← Real.rpow_natCast v s,
      ← Real.rpow_add aux_sym_10642]
    apply Real.rpow_le_rpow_of_exponent_le aux_sym_6589
    have h3 : (j : ℚ) ≤ s + h_step_53604 * ((n + 1 : ℕ) : ℚ) := by
      push_cast at hj ⊢
      linarith
    exact_mod_cast h3
  have hui : 0 ≤ u ^ i := pow_nonneg hu.le _
  have hvs : 0 ≤ v ^ s := pow_nonneg aux_sym_10642.le _
  calc A * (u ^ i * v ^ j) ≤ A * (u ^ i * (v ^ s * (v ^ (h_step_53604 : ℝ)) ^ (n + 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hui) (by linarith)
    _ = u ^ i * v ^ s * (A * (v ^ (h_step_53604 : ℝ)) ^ (n + 1)) := by ring
    _ ≤ u ^ i * v ^ s * u ^ (n + 1) := mul_le_mul_of_nonneg_left h1 (mul_nonneg hui hvs)
    _ = u ^ (i + (n + 1)) * v ^ s := by ring

def aux_sym_2265 (lam h_step_53604 : ℚ) (κ A c : ℝ) : Set (ℚ × ℚ) :=
  {z | 0 < z.1 ∧ (z.1 : ℝ) ≤ κ * (z.2 : ℝ) ^ (lam : ℝ) ∧ c < (z.2 : ℝ) ∧
    A * (z.2 : ℝ) ^ (h_step_53604 : ℝ) ≤ z.1}

theorem aux_le_lem_5510 {f : aux_sym_3199} {lam h_step_53604 : ℚ} {m₀ : Fin 2 →₀ ℕ} (hm₀ : m₀ ∈ f.support)
    (htop : ∀ m ∈ f.support, wt lam m ≤ wt lam m₀)
    (hleft : ∀ m ∈ f.support, m 0 < m₀ 0 → (m 1 : ℚ) ≤ m₀ 1 + h_step_53604 * (m₀ 0 - m 0)) :
    ∃ κ C : ℝ, 0 < κ ∧ 1 ≤ C ∧ ∀ A c : ℝ, C ≤ A → C ≤ c → auxDef_248 f (aux_sym_2265 lam h_step_53604 κ A c) := by
  have hc₀ : f.coeff m₀ ≠ 0 := mem_support_iff.1 hm₀
  set a : ℝ := |(f.coeff m₀ : ℝ)| with h_step_6211
  have ha : 0 < a := abs_pos.2 (by exact_mod_cast hc₀)
  set M : ℝ := ∑ m ∈ f.support, |(f.coeff m : ℝ)| with h_step_40996
  have haM : a ≤ M :=
    Finset.single_le_sum (f := fun m => |(f.coeff m : ℝ)|) (fun m _ => abs_nonneg _) hm₀
  have hM : 0 < M := ha.trans_le haM
  set δ : ℝ := a / (2 * M) with h_step_15496
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [h_step_15496, div_le_one (by positivity)]
    linarith
  have h_step_32222 : δ * M = a / 2 := by
    rw [h_step_15496]
    field_simp
  refine ⟨δ, δ⁻¹, hδ, (one_le_inv₀ hδ).2 hδ1, fun A c hA hc => ?_⟩
  refine ⟨|f.coeff m₀| / 2, by positivity, fun z hz m hm => ?_⟩
  obtain ⟨aux_sym_10234, h_step_54131, aux_sym_1439, h_step_19002⟩ := hz
  have aux_sym_9197 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).2 hδ1
  have hv1 : 1 ≤ (z.2 : ℝ) := by linarith
  have aux_sym_10642 : 0 < (z.2 : ℝ) := by linarith
  have hu : 0 < (z.1 : ℝ) := by exact_mod_cast aux_sym_10234
  have h_step_29792 : 1 ≤ δ * (z.2 : ℝ) := by
    have h := mul_le_mul_of_nonneg_left (hc.trans aux_sym_1439.le) hδ.le
    rwa [mul_inv_cancel₀ hδ.ne'] at h
  have h_step_39441 : 1 ≤ δ * A := by
    have h := mul_le_mul_of_nonneg_left hA hδ.le
    rwa [mul_inv_cancel₀ hδ.ne'] at h
  have hA1 : 1 ≤ A := aux_sym_9197.trans hA
  set P : ℝ := (z.1 : ℝ) ^ m₀ 0 * (z.2 : ℝ) ^ m₀ 1 with h_step_27095
  have h_step_26193 : ∀ m : Fin 2 →₀ ℕ, 0 ≤ (z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1 :=
    fun m => mul_nonneg (pow_nonneg hu.le _) (pow_nonneg aux_sym_10642.le _)
  have hP : 0 ≤ P := h_step_26193 m₀
  have h_step_41736 : ∀ m ∈ f.support, m ≠ m₀ → (z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1 ≤ δ * P := by
    intro m hm aux_sym_8036
    have hw := htop m hm
    simp only [wt] at hw
    have hmono := h_step_26193 m
    rcases lt_trichotomy (m 0) (m₀ 0) with h | h | h
    · have h1 := aux_lem_352 hu hv1 hA1 h_step_19002 h (hleft m hm h)
      calc (z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1
          ≤ (δ * A) * ((z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1) := le_mul_of_one_le_left hmono h_step_39441
        _ = δ * (A * ((z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1)) := by ring
        _ ≤ δ * P := mul_le_mul_of_nonneg_left h1 hδ.le
    · have h1 : (m 1 : ℚ) ≤ m₀ 1 := by
        rw [h] at hw
        linarith
      have h_step_48525 : m 1 ≤ m₀ 1 := by exact_mod_cast h1
      have h2 : m 1 < m₀ 1 := by
        refine lt_of_le_of_ne h_step_48525 fun h3 => aux_sym_8036 ?_
        ext i
        fin_cases i
        · exact h
        · exact h3
      rw [h]
      exact aux_le_lem_2399 hu.le hv1 hδ.le h_step_29792 h2
    · exact aux_lem_400 hu hv1 hδ.le hδ1 h_step_54131 h hw
  have aux_sym_3246 : ∀ m ∈ f.support, (z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1 ≤ P := by
    intro m hm
    by_cases aux_sym_8036 : m = m₀
    · rw [aux_sym_8036]
    · exact (h_step_41736 m hm aux_sym_8036).trans (mul_le_of_le_one_left hP hδ1)
  set R : ℝ := ∑ m ∈ f.support.erase m₀, (f.coeff m : ℝ) * ((z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1)
    with h_step_42806
  have hR : |R| ≤ δ * M * P := by
    calc |R| ≤ ∑ m ∈ f.support.erase m₀, |(f.coeff m : ℝ) * ((z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ f.support.erase m₀, |(f.coeff m : ℝ)| * (δ * P) := by
          apply Finset.sum_le_sum
          intro m hm
          obtain ⟨aux_sym_8036, hm'⟩ := Finset.mem_erase.1 hm
          rw [abs_mul, abs_of_nonneg (h_step_26193 m)]
          exact mul_le_mul_of_nonneg_left (h_step_41736 m hm' aux_sym_8036) (abs_nonneg _)
      _ = (∑ m ∈ f.support.erase m₀, |(f.coeff m : ℝ)|) * (δ * P) := by rw [Finset.sum_mul]
      _ ≤ M * (δ * P) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun _ _ _ => abs_nonneg _)
      _ = δ * M * P := by ring
  have hF : ((ev f z : ℚ) : ℝ) = (f.coeff m₀ : ℝ) * P + R := by
    rw [aux_lem_3010, ← Finset.add_sum_erase _ _ hm₀]
  have aux_sym_8976 : a / 2 * P ≤ |((ev f z : ℚ) : ℝ)| := by
    have h1 := abs_add_le ((f.coeff m₀ : ℝ) * P + R) (-R)
    rw [add_neg_cancel_right, abs_neg, abs_mul, abs_of_nonneg hP] at h1
    rw [hF]
    have h2 : a * P - δ * M * P = a / 2 * P := by rw [h_step_32222]; ring
    linarith
  have key :
      |(f.coeff m₀ : ℝ)| / 2 * (|(z.1 : ℝ)| ^ m 0 * |(z.2 : ℝ)| ^ m 1) ≤ |((ev f z : ℚ) : ℝ)| := by
    rw [abs_of_pos hu, abs_of_pos aux_sym_10642]
    calc |(f.coeff m₀ : ℝ)| / 2 * ((z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1) ≤ a / 2 * P :=
          mul_le_mul_of_nonneg_left (aux_sym_3246 m hm) (by positivity)
      _ ≤ |((ev f z : ℚ) : ℝ)| := aux_sym_8976
  exact_mod_cast key

end AuxNs6442

end aux_sym_5167.AuxNs288.AuxNs4518
