import Proofs.CoreArithmetic.WittSubspaceNs1058

open MvPolynomial
open scoped BigOperators

namespace ExplicitBounds.WittSubspaceNs330.WittSubspaceNs1058
open Arithmetic2

private lemma polynomial_rings_eq_of_coprime_lem {x y : ℕ} (h : x.Coprime y) :
    AbcStatement.naturalRadical (x * y) = AbcStatement.naturalRadical x * AbcStatement.naturalRadical y := by
  unfold AbcStatement.naturalRadical
  rw [h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors]

private lemma core_arithmetic_le_lem_4814 (x : ℕ) : 0 < AbcStatement.naturalRadical x :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma log_abs_eq_lem_2 {x : ℕ} (hx : 0 < x) : Arithmetic2.artinGaloisDef (x : ℤ) = Real.log x := by
  have : (1 : ℝ) ≤ x := by exact_mod_cast hx
  simp [Arithmetic2.artinGaloisDef, max_eq_right this]

private lemma log_le_lem_990 {x c : ℕ} (hx : 0 < x) (hxc : x ≤ c) :
    0 ≤ Real.log x ∧ Real.log x ≤ Real.log c := by
  have h1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  exact ⟨Real.log_nonneg h1, Real.log_le_log (by linarith) (by exact_mod_cast hxc)⟩

private lemma log_sum_le_of_prime_lem_58 {r x w : ℕ} {u : Fin r → ℕ} (hx : 0 < x)
    (h : x = w * ∏ e, u e ^ ((e : ℕ) + 1)) :
    ∑ e : Fin r, (((e : ℕ) : ℝ) + 1) * Real.log (u e) ≤ Real.log x := by
  have hw : 0 < w := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h; omega
  have hu : ∀ e, 0 < u e := fun e => Nat.pos_of_ne_zero fun h0 => by
    have : ∏ e, u e ^ ((e : ℕ) + 1) = 0 := Finset.prod_eq_zero (Finset.mem_univ e) (by simp [h0])
    rw [this, mul_zero] at h; omega
  have hx' : (x : ℝ) = w * ∏ e, (u e : ℝ) ^ ((e : ℕ) + 1) := by exact_mod_cast h
  have hu' : ∀ e, (u e : ℝ) ^ ((e : ℕ) + 1) ≠ 0 := fun e => pow_ne_zero _
      (by exact_mod_cast (hu e).ne')
  rw [hx', Real.log_mul (by exact_mod_cast hw.ne') (Finset.prod_ne_zero_iff.mpr fun e _ => hu' e),
    Real.log_prod fun e _ => hu' e]
  simp only [Real.log_pow]
  push_cast
  have : 0 ≤ Real.log w := Real.log_nonneg (by exact_mod_cast hw)
  linarith

theorem polynomial_rings_eq_lem_7254 : IsMatrixLinearEqPred436 := by
  intro hS j r m D N κ k a b c hj hr hDN val_fld_2332 hk ha hab hcop habc hc h_integral_hyp_2
  let x : Fin 3 → ℕ := ![a, b, c]
  have hx0 : x 0 = a := rfl
  have hx1 : x 1 = b := rfl
  have hx2 : x 2 = c := rfl
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hxpos : ∀ v, 0 < x v := by
    intro v; fin_cases v <;> simp [x] <;> omega
  have hxc : ∀ v, x v ≤ c := by
    intro v; fin_cases v <;> simp [x] <;> omega
  have hac : a.Coprime c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hbc : b.Coprime c := by rw [← habc]; exact Nat.coprime_add_self_right.mpr hcop.symm
  have h_step_hyp_7874 : Pairwise fun v v' => (x v).Coprime (x v') := by
    intro v v' hvv'
    fin_cases v <;> fin_cases v' <;> simp [x] at hvv' ⊢ <;>
      first | exact hcop | exact hcop.symm | exact hac | exact hac.symm | exact hbc | exact hbc.symm
  choose W U hWU h_step_hyp_50196 h_log_hyp_66 using fun v => hS (x v) r (hxpos v) hr
  have h_prod_mem_hyp_50 : ∀ v e, U v e ∣ x v := fun v e => by
    rw [hWU v]
    exact Dvd.dvd.mul_left ((dvd_pow_self (U v e) (Nat.succ_ne_zero _)).trans
      (Finset.dvd_prod_of_mem (fun e : Fin r => U v e ^ ((e : ℕ) + 1)) (Finset.mem_univ e))) _
  have h_dvd_hyp_252 : ∀ v, W v ∣ x v := fun v => by rw [hWU v]; exact dvd_mul_right _ _
  let sumDef_266 : MatrixLinearStruct354 r → ℕ := Sum.elim ![a, b] (Sum.elim W fun p => U p.1 p.2)
  have h_le_hyp_13008 : ∀ l, 0 < sumDef_266 l ∧ sumDef_266 l ≤ c := by
    rintro (i | v | ⟨v, e⟩)
    · fin_cases i
      · exact ⟨ha, show a ≤ c by omega⟩
      · exact ⟨hb, show b ≤ c by omega⟩
    · exact ⟨Nat.pos_of_dvd_of_pos (h_dvd_hyp_252 v) (hxpos v),
        (Nat.le_of_dvd (hxpos v) (h_dvd_hyp_252 v)).trans (hxc v)⟩
    · exact ⟨Nat.pos_of_dvd_of_pos (h_prod_mem_hyp_50 v e) (hxpos v),
        (Nat.le_of_dvd (hxpos v) (h_prod_mem_hyp_50 v e)).trans (hxc v)⟩
  have combinatorics_graph_ne_zero_lem_98 : ∀ l, Arithmetic2.artinGaloisDef (sumDef_266 l : ℤ) = Real.log (sumDef_266 l) := fun l => log_abs_eq_lem_2 (h_le_hyp_13008 l).1
  have diff_on_diff_exists_lem_8 : ∀ l, 0 ≤ Real.log (sumDef_266 l) ∧ Real.log (sumDef_266 l) ≤ Real.log c :=
    fun l => log_le_lem_990 (h_le_hyp_13008 l).1 (h_le_hyp_13008 l).2
  have h_lt_hyp_678 : ∀ v e, 0 < U v e := fun v e => (h_le_hyp_13008 (.inr (.inr (v, e)))).1
  have h_log_le_hyp_1198 : ∀ v e, 0 ≤ Real.log (U v e) ∧ Real.log (U v e) ≤ Real.log c :=
    fun v e => diff_on_diff_exists_lem_8 (.inr (.inr (v, e)))
  have h_le_hyp_4022 : 0 < Real.log c := Real.log_pos (by exact_mod_cast (by omega : 1 < c))
  have h_log_lt_hyp_56 : 0 < 4 * Real.log c := by linarith
  have h_dvd_hyp_98 : 8 ≤ (r + 2) ^ 3 * (N + 1) := calc
    8 = 2 ^ 3 := by norm_num
    _ ≤ (r + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
  have h_le_hyp_14932 : (4 : ℝ) ≤ k := by unfold submodulePrimeDef at hk; exact_mod_cast (by omega : 4 ≤ k)
  let τ : MatrixLinearStruct354 r → ℝ := Sum.elim (fun i => Real.log (sumDef_266 (.inl i)) / (4 * Real.log c))
      fun _ => 1 / 4
  have hτ : ∀ l, 0 ≤ τ l ∧ Arithmetic2.artinGaloisDef (sumDef_266 l : ℤ) ≤ τ l * (4 * Real.log c) ∧ τ l ≤ 1 / 4 := by
    intro l
    rw [combinatorics_graph_ne_zero_lem_98]
    rcases l with i | l
    · simp only [τ, Sum.elim_inl]
      refine ⟨div_nonneg (diff_on_diff_exists_lem_8 _).1 h_log_lt_hyp_56.le, (div_mul_cancel₀ _ h_log_lt_hyp_56.ne').ge, ?_⟩
      rw [div_le_iff₀ h_log_lt_hyp_56]; linarith [(diff_on_diff_exists_lem_8 (.inl i)).2]
    · simp only [τ, Sum.elim_inr]
      exact ⟨by norm_num, by linarith [(diff_on_diff_exists_lem_8 (.inr l)).2], le_rfl⟩
  have sumDef_264 : ∀ v, eval (fun l => (sumDef_266 l : ℤ)) (sum_eq_lem_32 r v) = x v := by
    intro v; fin_cases v <;> simp [sum_eq_lem_32, sumDef_266, x, ← habc]
  refine ⟨fun l => (sumDef_266 l : ℤ), τ, rfl, rfl, hτ, ?_, ?_⟩
  · intro v
    rw [mvpolyPolyAbsDef_2, map_sub, sumDef_264 v, hWU v]
    simp [sumDef_266]
  intro s hs
  obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
  ·
    have hp0 : ∀ (v : Fin 3) (e : Fin r),
        eval (fun l => (sumDef_266 l : ℤ)) (norm_iff_lem r 0 (.inl (v, e))) = (U v e : ℤ) := by
      intro v e; simp [norm_iff_lem, sumDef_266]
    have h_le_hyp_9426 : ∀ i : Fin 2, eval (fun l => (sumDef_266 l : ℤ)) (norm_iff_lem r 0 (.inr i)) = 1 := by
      intro i; rw [show norm_iff_lem r 0 (.inr i) = 1 from rfl]; simp
    have h_ne_zero_hyp_1642 : ∀ i : Fin 2, combinatoricsGraphDef_18 r m D κ 0 (.inr i) = 0 := fun _ => rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (⟨v, e⟩ | i)
      · rw [hp0, log_abs_eq_lem_2 (h_lt_hyp_678 v e)]
        refine ⟨?_, by exact_mod_cast h_lt_hyp_678 v e, (h_log_le_hyp_1198 v e).2⟩
        show (e : ℕ) * D - 4 * (m + 1) ^ 2 * ((e : ℕ) + 1) ≤ k
        have h1 : (e : ℕ) * D ≤ r * (N + 1) := Nat.mul_le_mul e.2.le (by omega)
        have h2 : r ≤ (r + 2) ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
        have h3 := Nat.mul_le_mul_right (N + 1) h2
        unfold submodulePrimeDef at hk
        omega
      · rw [h_le_hyp_9426, h_ne_zero_hyp_1642]
        exact ⟨Nat.zero_le _, one_pos, by simpa [Arithmetic2.artinGaloisDef] using h_le_hyp_4022.le⟩
    · rintro (⟨v, e⟩ | i) (⟨v', e'⟩ | i') hff'
      · rw [hp0, hp0, Nat.isCoprime_iff_coprime]
        by_cases core_arithmetic_eq_lem_15176 : v = v'
        · subst core_arithmetic_eq_lem_15176
          exact h_step_hyp_50196 v fun h => hff' (by rw [h])
        · exact Nat.Coprime.coprime_dvd_right (h_prod_mem_hyp_50 v' e')
            (Nat.Coprime.coprime_dvd_left (h_prod_mem_hyp_50 v e) (h_step_hyp_7874 core_arithmetic_eq_lem_15176))
      · rw [h_le_hyp_9426]; exact isCoprime_one_right
      · rw [h_le_hyp_9426]; exact isCoprime_one_left
      · rw [h_le_hyp_9426]; exact isCoprime_one_left
    · show 0 ≤ (τ (.inl 0) + τ (.inl 1)) * D + ((N : ℝ) - 2 * D) / 4
      have h_le_hyp_3022 : (2 * D : ℝ) ≤ N := by exact_mod_cast hDN
      exact add_nonneg (mul_nonneg (add_nonneg (hτ _).1 (hτ _).1) (Nat.cast_nonneg _))
        (div_nonneg (by linarith) (by norm_num))
    · show (Real.log (a : ℕ) / (4 * Real.log c) + Real.log (b : ℕ) / (4 * Real.log c)) * D
          + ((N : ℝ) - 2 * D) / 4 + 1 / k ≤ _
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [h_ne_zero_hyp_1642, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
      have h_abs_hyp_36 : ∀ (v : Fin 3) (e : Fin r),
          (((e : ℕ) : ℝ) * D - 4 * ((m : ℝ) + 1) ^ 2 * (((e : ℕ) : ℝ) + 1)) * Real.log (U v e) /
              (4 * Real.log c)
            ≤ (combinatoricsGraphDef_18 r m D κ 0 (.inl (v, e)) : ℝ) *
              (Arithmetic2.artinGaloisDef (eval (fun l => (sumDef_266 l : ℤ)) (norm_iff_lem r 0 (.inl (v, e)))) /
                  (4 * Real.log c)) := by
        intro v e
        rw [hp0, log_abs_eq_lem_2 (h_lt_hyp_678 v e)]
        have h' : (e : ℕ) * D ≤ ((e : ℕ) * D - 4 * (m + 1) ^ 2 * ((e : ℕ) + 1)) + 4 * (m + 1) ^ 2 *
            ((e : ℕ) + 1) :=
          le_tsub_add
        have h'' : ((e : ℕ) : ℝ) * D ≤ (((e : ℕ) * D - 4 * (m + 1) ^ 2 * ((e : ℕ) + 1) : ℕ) : ℝ)
            + 4 * ((m : ℝ) + 1) ^ 2 * (((e : ℕ) : ℝ) + 1) := by exact_mod_cast h'
        have hE : ((e : ℕ) : ℝ) * D - 4 * ((m : ℝ) + 1) ^ 2 * (((e : ℕ) : ℝ) + 1)
            ≤ (combinatoricsGraphDef_18 r m D κ 0 (.inl (v, e)) : ℝ) := by
          show _ ≤ (((e : ℕ) * D - 4 * (m + 1) ^ 2 * ((e : ℕ) + 1) : ℕ) : ℝ)
          linarith
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right hE (div_nonneg (h_log_le_hyp_1198 v e).1 h_log_lt_hyp_56.le)
      refine le_trans ?_ (Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun e _ => h_abs_hyp_36 v e)
      have hident : ∑ v, ∑ e : Fin r, (((e : ℕ) : ℝ) * D - 4 * ((m : ℝ) + 1) ^ 2 *
          (((e : ℕ) : ℝ) + 1))
            * Real.log (U v e) / (4 * Real.log c)
          = (D * ∑ v, ∑ e : Fin r, ((e : ℕ) : ℝ) * Real.log (U v e)
            - 4 * ((m : ℝ) + 1) ^ 2 * ∑ v, ∑ e : Fin r, (((e : ℕ) : ℝ) + 1) * Real.log (U v e))
            / (4 * Real.log c) := by
        simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun e _ => by ring
      rw [hident, le_div_iff₀ h_log_lt_hyp_56]
      have h_log_hyp_4 : Real.log (AbcStatement.naturalRadical (a * b * c)) = Real.log (AbcStatement.naturalRadical a) + Real.log
          (AbcStatement.naturalRadical b)
          + Real.log (AbcStatement.naturalRadical c) := by
        have h := fun y => (Nat.cast_pos.mpr (core_arithmetic_le_lem_4814 y) : (0 : ℝ) < AbcStatement.naturalRadical y)
        rw [polynomial_rings_eq_of_coprime_lem (Nat.Coprime.mul_right hac.symm hbc.symm).symm,
            polynomial_rings_eq_of_coprime_lem hcop]
        push_cast
        rw [Real.log_mul (mul_pos (h a) (h b)).ne' (h c).ne', Real.log_mul (h a).ne' (h b).ne']
      have hS1 : (1 - 2 / (r : ℝ)) * (Real.log a + Real.log b + Real.log c) - Real.log
          (AbcStatement.naturalRadical (a * b * c))
          ≤ ∑ v, ∑ e : Fin r, ((e : ℕ) : ℝ) * Real.log (U v e) := by
        have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h_log_hyp_66 v
        rw [h_log_hyp_4]
        simp only [Fin.sum_univ_three, hx0, hx1, hx2] at this ⊢
        linarith
      have hS2 : ∑ v, ∑ e : Fin r, (((e : ℕ) : ℝ) + 1) * Real.log (U v e)
          ≤ Real.log a + Real.log b + Real.log c := by
        have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => log_sum_le_of_prime_lem_58 (hxpos v) (hWU v)
        simp only [Fin.sum_univ_three, hx0, hx1, hx2] at this ⊢
        linarith
      have hla := log_le_lem_990 ha (by omega : a ≤ c)
      have hlb := log_le_lem_990 hb (by omega : b ≤ c)
      have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
      have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
      have h_le_hyp_8050 : ((N : ℝ) + 12 * ((m : ℝ) + 1) ^ 2 + 1) *
          (j * r) + 6 * j * D ≤ r * D + 2 * D * (j * r) := by
        exact_mod_cast val_fld_2332
      have e1 : ((N : ℝ) + 12 * ((m : ℝ) + 1) ^ 2 + 1 + 6 * D / r) * (j * r)
          = ((N : ℝ) + 12 * ((m : ℝ) + 1) ^ 2 + 1) * (j * r) + 6 * j * D := by
        field_simp
      have e2 : ((D : ℝ) / j + 2 * D) * (j * r) = r * D + 2 * D * (j * r) := by
        field_simp
      have hG : (N : ℝ) + 12 * ((m : ℝ) + 1) ^ 2 + 1 + 6 * D / r ≤ D / j + 2 * D :=
        le_of_mul_le_mul_right (by rw [e1, e2]; exact h_le_hyp_8050) (mul_pos hj0 hr0)
      have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
      have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by positivity
      have p1 := mul_le_mul_of_nonneg_left hS1 hD0
      have p2 := mul_le_mul_of_nonneg_left h_integral_hyp_2 hD0
      have core_arithmetic_ne_zero_lem_70 := mul_le_mul_of_nonneg_left hS2 core_arithmetic_le_lem_1142
      have matrix_linear_le_lem_512 := mul_le_mul_of_nonneg_left (add_le_add hla.2 hlb.2) core_arithmetic_le_lem_1142
      have core_arithmetic_iff_lem_736 := mul_le_mul_of_nonneg_left (add_le_add hla.2 hlb.2) (div_nonneg hD0 hr0.le)
      have matrix_linear_eq_lem_10522 := mul_le_mul_of_nonneg_left hG h_le_hyp_4022.le
      have val_fld_5902 : 4 * (Real.log c * (k : ℝ)⁻¹) ≤ Real.log c := calc
        4 * (Real.log c * (k : ℝ)⁻¹) ≤ k * (Real.log c * (k : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right h_le_hyp_14932 (mul_nonneg h_le_hyp_4022.le (inv_nonneg.mpr (Nat.cast_nonneg _)))
        _ = Real.log c := by field_simp
      have eL : ((Real.log (a : ℕ) / (4 * Real.log c) + Real.log (b : ℕ) / (4 * Real.log c)) * D
          + ((N : ℝ) - 2 * D) / 4 + 1 / k) * (4 * Real.log c)
          = (Real.log a + Real.log b) * D + ((N : ℝ) - 2 * D) * Real.log c + 4 *
              (Real.log c * (k : ℝ)⁻¹) := by
        field_simp
      rw [eL]
      simp only [div_eq_mul_inv] at p1 p2 core_arithmetic_iff_lem_736 matrix_linear_eq_lem_10522
      linarith [p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736, matrix_linear_eq_lem_10522, val_fld_5902]
  ·
    have hp1 : ∀ i : Fin 2, eval (fun l => (sumDef_266 l : ℤ)) (norm_iff_lem r 1 (.inr i)) = (x i.succ : ℤ) := by
      intro i; exact sumDef_264 _
    have h_step_hyp_40202 : ∀ p : Fin 3 × Fin r, eval (fun l => (sumDef_266 l : ℤ)) (norm_iff_lem r 1 (.inl p)) = 1 := by
      intro p; rw [show norm_iff_lem r 1 (.inl p) = 1 from rfl]; simp
    have val_fld_2826 : ∀ p : Fin 3 × Fin r, combinatoricsGraphDef_18 r m D κ 1 (.inl p) = 0 := fun _ => rfl
    have h_step_hyp_9682 : ∀ i : Fin 2, combinatoricsGraphDef_18 r m D κ 1 (.inr i) = 3 * κ + 2 := fun _ => rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (p | i)
      · rw [h_step_hyp_40202, val_fld_2826]
        exact ⟨Nat.zero_le _, one_pos, by simpa [Arithmetic2.artinGaloisDef] using h_le_hyp_4022.le⟩
      · rw [hp1, h_step_hyp_9682, log_abs_eq_lem_2 (hxpos _)]
        refine ⟨?_, by exact_mod_cast hxpos _, (log_le_lem_990 (hxpos _) (hxc _)).2⟩
        unfold submodulePrimeDef at hk; omega
    · rintro (p | i) (p' | i') hff'
      · rw [h_step_hyp_40202]; exact isCoprime_one_left
      · rw [h_step_hyp_40202]; exact isCoprime_one_left
      · rw [h_step_hyp_40202]; exact isCoprime_one_right
      · rw [hp1, hp1, Nat.isCoprime_iff_coprime]
        exact h_step_hyp_7874 fun h => hff' (by rw [Fin.succ_injective _ h])
    · show (0 : ℝ) ≤ (2 * κ + 1) / 2
      positivity
    · show ((2 : ℝ) * κ + 1) / 2 + 1 / k ≤ _
      rw [Fintype.sum_sum_type, Fin.sum_univ_two]
      simp only [val_fld_2826, h_step_hyp_9682, hp1, Nat.cast_zero, zero_mul, Finset.sum_const_zero, zero_add]
      rw [log_abs_eq_lem_2 (hxpos _), log_abs_eq_lem_2 (hxpos _)]
      simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hx1, hx2]
      have h_ne_zero_hyp_1932 : c ≤ b * b := by nlinarith
      have h_log_le_hyp_136 : Real.log c ≤ 2 * Real.log b := by
        have : Real.log c ≤ Real.log ((b : ℝ) * b) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < c)) (by exact_mod_cast h_ne_zero_hyp_1932)
        rw [Real.log_mul (by exact_mod_cast hb.ne') (by exact_mod_cast hb.ne')] at this
        linarith
      have matrix_linear_eq_lem_9940 : ((3 * κ + 2 : ℕ) : ℝ) * (Real.log b / (4 * Real.log c))
          + ((3 * κ + 2 : ℕ) : ℝ) * (Real.log c / (4 * Real.log c))
          = ((3 : ℝ) * κ + 2) * (Real.log b + Real.log c) / (4 * Real.log c) := by
        push_cast; ring
      rw [matrix_linear_eq_lem_9940, le_div_iff₀ h_log_lt_hyp_56]
      have witt_subspace_eq_lem_336 : 0 ≤ ((3 : ℝ) * κ + 2) * (2 * Real.log b - Real.log c) := mul_nonneg
          (by positivity) (by linarith)
      have core_arithmetic_exists_lem_182 : Real.log c * (1 / k) ≤ Real.log c * (1 / 4) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num) h_le_hyp_14932) h_le_hyp_4022.le
      have matrix_linear_ne_zero_lem_334 : 0 ≤ (κ : ℝ) * Real.log c := mul_nonneg (Nat.cast_nonneg _) h_le_hyp_4022.le
      nlinarith [witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334]

end ExplicitBounds.WittSubspaceNs330.WittSubspaceNs1058
