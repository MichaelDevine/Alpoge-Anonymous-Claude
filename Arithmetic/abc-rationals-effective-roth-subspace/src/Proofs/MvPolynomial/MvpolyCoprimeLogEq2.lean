import Proofs.General.AuxModule143

open MvPolynomial
open scoped BigOperators

namespace aux_sym_4781.AuxNs2032.AuxNs5978
open aux_sym_5167

private lemma eq_of_coprime_lem_9 {x y : ℕ} (h : x.Coprime y) :
    aux_sym_4157.aux_sym_9553 (x * y) = aux_sym_4157.aux_sym_9553 x * aux_sym_4157.aux_sym_9553 y := by
  unfold aux_sym_4157.aux_sym_9553
  rw [h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors]

private lemma aux_lt_lem_935 (x : ℕ) : 0 < aux_sym_4157.aux_sym_9553 x :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma log_eq_lem_24 {x : ℕ} (hx : 0 < x) : aux_sym_5167.aux_sym_17 (x : ℤ) = Real.log x := by
  have : (1 : ℝ) ≤ x := by exact_mod_cast hx
  simp [aux_sym_5167.aux_sym_17, max_eq_right this]

private lemma log_le_lem_524 {x c : ℕ} (hx : 0 < x) (hxc : x ≤ c) :
    0 ≤ Real.log x ∧ Real.log x ≤ Real.log c := by
  have h1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  exact ⟨Real.log_nonneg h1, Real.log_le_log (by linarith) (by exact_mod_cast hxc)⟩

private lemma log_sum_le_lem_75 {r x w : ℕ} {u : Fin r → ℕ} (hx : 0 < x)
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

theorem aux_lem_32516 : auxDef_3617 := by
  intro hS j r m D N κ k a b c hj hr hDN aux_sym_3898 hk ha hab hcop habc hc h_step_3470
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
  have h_step_6932 : Pairwise fun v v' => (x v).Coprime (x v') := by
    intro v v' hvv'
    fin_cases v <;> fin_cases v' <;> simp [x] at hvv' ⊢ <;>
      first | exact hcop | exact hcop.symm | exact hac | exact hac.symm | exact hbc | exact hbc.symm
  choose W U hWU h_step_44429 h_step_6681 using fun v => hS (x v) r (hxpos v) hr
  have h_step_53660 : ∀ v e, U v e ∣ x v := fun v e => by
    rw [hWU v]
    exact Dvd.dvd.mul_left ((dvd_pow_self (U v e) (Nat.succ_ne_zero _)).trans
      (Finset.dvd_prod_of_mem (fun e : Fin r => U v e ^ ((e : ℕ) + 1)) (Finset.mem_univ e))) _
  have h_step_53861 : ∀ v, W v ∣ x v := fun v => by rw [hWU v]; exact dvd_mul_right _ _
  let aux_sym_4347 : auxDef_13443 r → ℕ := Sum.elim ![a, b] (Sum.elim W fun p => U p.1 p.2)
  have h_step_46842 : ∀ l, 0 < aux_sym_4347 l ∧ aux_sym_4347 l ≤ c := by
    rintro (i | v | ⟨v, e⟩)
    · fin_cases i
      · exact ⟨ha, show a ≤ c by omega⟩
      · exact ⟨hb, show b ≤ c by omega⟩
    · exact ⟨Nat.pos_of_dvd_of_pos (h_step_53861 v) (hxpos v),
        (Nat.le_of_dvd (hxpos v) (h_step_53861 v)).trans (hxc v)⟩
    · exact ⟨Nat.pos_of_dvd_of_pos (h_step_53660 v e) (hxpos v),
        (Nat.le_of_dvd (hxpos v) (h_step_53660 v e)).trans (hxc v)⟩
  have aux_sym_2101 : ∀ l, aux_sym_5167.aux_sym_17 (aux_sym_4347 l : ℤ) = Real.log (aux_sym_4347 l) := fun l => log_eq_lem_24 (h_step_46842 l).1
  have aux_sym_5417 : ∀ l, 0 ≤ Real.log (aux_sym_4347 l) ∧ Real.log (aux_sym_4347 l) ≤ Real.log c :=
    fun l => log_le_lem_524 (h_step_46842 l).1 (h_step_46842 l).2
  have h_step_17515 : ∀ v e, 0 < U v e := fun v e => (h_step_46842 (.inr (.inr (v, e)))).1
  have h_step_54979 : ∀ v e, 0 ≤ Real.log (U v e) ∧ Real.log (U v e) ≤ Real.log c :=
    fun v e => aux_sym_5417 (.inr (.inr (v, e)))
  have h_step_14704 : 0 < Real.log c := Real.log_pos (by exact_mod_cast (by omega : 1 < c))
  have h_step_42979 : 0 < 4 * Real.log c := by linarith
  have h_step_21241 : 8 ≤ (r + 2) ^ 3 * (N + 1) := calc
    8 = 2 ^ 3 := by norm_num
    _ ≤ (r + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
  have h_step_54209 : (4 : ℝ) ≤ k := by unfold auxDef_5837 at hk; exact_mod_cast (by omega : 4 ≤ k)
  let τ : auxDef_13443 r → ℝ := Sum.elim (fun i => Real.log (aux_sym_4347 (.inl i)) / (4 * Real.log c))
      fun _ => 1 / 4
  have hτ : ∀ l, 0 ≤ τ l ∧ aux_sym_5167.aux_sym_17 (aux_sym_4347 l : ℤ) ≤ τ l * (4 * Real.log c) ∧ τ l ≤ 1 / 4 := by
    intro l
    rw [aux_sym_2101]
    rcases l with i | l
    · simp only [τ, Sum.elim_inl]
      refine ⟨div_nonneg (aux_sym_5417 _).1 h_step_42979.le, (div_mul_cancel₀ _ h_step_42979.ne').ge, ?_⟩
      rw [div_le_iff₀ h_step_42979]; linarith [(aux_sym_5417 (.inl i)).2]
    · simp only [τ, Sum.elim_inr]
      exact ⟨by norm_num, by linarith [(aux_sym_5417 (.inr l)).2], le_rfl⟩
  have aux_sym_4336 : ∀ v, eval (fun l => (aux_sym_4347 l : ℤ)) (aux_sym_198 r v) = x v := by
    intro v; fin_cases v <;> simp [aux_sym_198, aux_sym_4347, x, ← habc]
  refine ⟨fun l => (aux_sym_4347 l : ℤ), τ, rfl, rfl, hτ, ?_, ?_⟩
  · intro v
    rw [aux_sym_282, map_sub, aux_sym_4336 v, hWU v]
    simp [aux_sym_4347]
  intro s hs
  obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
  ·
    have hp0 : ∀ (v : Fin 3) (e : Fin r),
        eval (fun l => (aux_sym_4347 l : ℤ)) (aux_sym_195 r 0 (.inl (v, e))) = (U v e : ℤ) := by
      intro v e; simp [aux_sym_195, aux_sym_4347]
    have h_step_33565 : ∀ i : Fin 2, eval (fun l => (aux_sym_4347 l : ℤ)) (aux_sym_195 r 0 (.inr i)) = 1 := by
      intro i; rw [show aux_sym_195 r 0 (.inr i) = 1 from rfl]; simp
    have h_step_44856 : ∀ i : Fin 2, aux_sym_203 r m D κ 0 (.inr i) = 0 := fun _ => rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (⟨v, e⟩ | i)
      · rw [hp0, log_eq_lem_24 (h_step_17515 v e)]
        refine ⟨?_, by exact_mod_cast h_step_17515 v e, (h_step_54979 v e).2⟩
        show (e : ℕ) * D - 4 * (m + 1) ^ 2 * ((e : ℕ) + 1) ≤ k
        have h1 : (e : ℕ) * D ≤ r * (N + 1) := Nat.mul_le_mul e.2.le (by omega)
        have h2 : r ≤ (r + 2) ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
        have h3 := Nat.mul_le_mul_right (N + 1) h2
        unfold auxDef_5837 at hk
        omega
      · rw [h_step_33565, h_step_44856]
        exact ⟨Nat.zero_le _, one_pos, by simpa [aux_sym_5167.aux_sym_17] using h_step_14704.le⟩
    · rintro (⟨v, e⟩ | i) (⟨v', e'⟩ | i') hff'
      · rw [hp0, hp0, Nat.isCoprime_iff_coprime]
        by_cases aux_sym_6589 : v = v'
        · subst aux_sym_6589
          exact h_step_44429 v fun h => hff' (by rw [h])
        · exact Nat.Coprime.coprime_dvd_right (h_step_53660 v' e')
            (Nat.Coprime.coprime_dvd_left (h_step_53660 v e) (h_step_6932 aux_sym_6589))
      · rw [h_step_33565]; exact isCoprime_one_right
      · rw [h_step_33565]; exact isCoprime_one_left
      · rw [h_step_33565]; exact isCoprime_one_left
    · show 0 ≤ (τ (.inl 0) + τ (.inl 1)) * D + ((N : ℝ) - 2 * D) / 4
      have h_step_11161 : (2 * D : ℝ) ≤ N := by exact_mod_cast hDN
      exact add_nonneg (mul_nonneg (add_nonneg (hτ _).1 (hτ _).1) (Nat.cast_nonneg _))
        (div_nonneg (by linarith) (by norm_num))
    · show (Real.log (a : ℕ) / (4 * Real.log c) + Real.log (b : ℕ) / (4 * Real.log c)) * D
          + ((N : ℝ) - 2 * D) / 4 + 1 / k ≤ _
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [h_step_44856, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
      have h_step_12338 : ∀ (v : Fin 3) (e : Fin r),
          (((e : ℕ) : ℝ) * D - 4 * ((m : ℝ) + 1) ^ 2 * (((e : ℕ) : ℝ) + 1)) * Real.log (U v e) /
              (4 * Real.log c)
            ≤ (aux_sym_203 r m D κ 0 (.inl (v, e)) : ℝ) *
              (aux_sym_5167.aux_sym_17 (eval (fun l => (aux_sym_4347 l : ℤ)) (aux_sym_195 r 0 (.inl (v, e)))) /
                  (4 * Real.log c)) := by
        intro v e
        rw [hp0, log_eq_lem_24 (h_step_17515 v e)]
        have h' : (e : ℕ) * D ≤ ((e : ℕ) * D - 4 * (m + 1) ^ 2 * ((e : ℕ) + 1)) + 4 * (m + 1) ^ 2 *
            ((e : ℕ) + 1) :=
          le_tsub_add
        have h'' : ((e : ℕ) : ℝ) * D ≤ (((e : ℕ) * D - 4 * (m + 1) ^ 2 * ((e : ℕ) + 1) : ℕ) : ℝ)
            + 4 * ((m : ℝ) + 1) ^ 2 * (((e : ℕ) : ℝ) + 1) := by exact_mod_cast h'
        have hE : ((e : ℕ) : ℝ) * D - 4 * ((m : ℝ) + 1) ^ 2 * (((e : ℕ) : ℝ) + 1)
            ≤ (aux_sym_203 r m D κ 0 (.inl (v, e)) : ℝ) := by
          show _ ≤ (((e : ℕ) * D - 4 * (m + 1) ^ 2 * ((e : ℕ) + 1) : ℕ) : ℝ)
          linarith
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right hE (div_nonneg (h_step_54979 v e).1 h_step_42979.le)
      refine le_trans ?_ (Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun e _ => h_step_12338 v e)
      have hident : ∑ v, ∑ e : Fin r, (((e : ℕ) : ℝ) * D - 4 * ((m : ℝ) + 1) ^ 2 *
          (((e : ℕ) : ℝ) + 1))
            * Real.log (U v e) / (4 * Real.log c)
          = (D * ∑ v, ∑ e : Fin r, ((e : ℕ) : ℝ) * Real.log (U v e)
            - 4 * ((m : ℝ) + 1) ^ 2 * ∑ v, ∑ e : Fin r, (((e : ℕ) : ℝ) + 1) * Real.log (U v e))
            / (4 * Real.log c) := by
        simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun e _ => by ring
      rw [hident, le_div_iff₀ h_step_42979]
      have h_step_378 : Real.log (aux_sym_4157.aux_sym_9553 (a * b * c)) = Real.log (aux_sym_4157.aux_sym_9553 a) + Real.log
          (aux_sym_4157.aux_sym_9553 b)
          + Real.log (aux_sym_4157.aux_sym_9553 c) := by
        have h := fun y => (Nat.cast_pos.mpr (aux_lt_lem_935 y) : (0 : ℝ) < aux_sym_4157.aux_sym_9553 y)
        rw [eq_of_coprime_lem_9 (Nat.Coprime.mul_right hac.symm hbc.symm).symm,
            eq_of_coprime_lem_9 hcop]
        push_cast
        rw [Real.log_mul (mul_pos (h a) (h b)).ne' (h c).ne', Real.log_mul (h a).ne' (h b).ne']
      have hS1 : (1 - 2 / (r : ℝ)) * (Real.log a + Real.log b + Real.log c) - Real.log
          (aux_sym_4157.aux_sym_9553 (a * b * c))
          ≤ ∑ v, ∑ e : Fin r, ((e : ℕ) : ℝ) * Real.log (U v e) := by
        have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h_step_6681 v
        rw [h_step_378]
        simp only [Fin.sum_univ_three, hx0, hx1, hx2] at this ⊢
        linarith
      have hS2 : ∑ v, ∑ e : Fin r, (((e : ℕ) : ℝ) + 1) * Real.log (U v e)
          ≤ Real.log a + Real.log b + Real.log c := by
        have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => log_sum_le_lem_75 (hxpos v) (hWU v)
        simp only [Fin.sum_univ_three, hx0, hx1, hx2] at this ⊢
        linarith
      have hla := log_le_lem_524 ha (by omega : a ≤ c)
      have hlb := log_le_lem_524 hb (by omega : b ≤ c)
      have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
      have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
      have h_step_28881 : ((N : ℝ) + 12 * ((m : ℝ) + 1) ^ 2 + 1) *
          (j * r) + 6 * j * D ≤ r * D + 2 * D * (j * r) := by
        exact_mod_cast aux_sym_3898
      have e1 : ((N : ℝ) + 12 * ((m : ℝ) + 1) ^ 2 + 1 + 6 * D / r) * (j * r)
          = ((N : ℝ) + 12 * ((m : ℝ) + 1) ^ 2 + 1) * (j * r) + 6 * j * D := by
        field_simp
      have e2 : ((D : ℝ) / j + 2 * D) * (j * r) = r * D + 2 * D * (j * r) := by
        field_simp
      have hG : (N : ℝ) + 12 * ((m : ℝ) + 1) ^ 2 + 1 + 6 * D / r ≤ D / j + 2 * D :=
        le_of_mul_le_mul_right (by rw [e1, e2]; exact h_step_28881) (mul_pos hj0 hr0)
      have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
      have aux_sym_1930 : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by positivity
      have p1 := mul_le_mul_of_nonneg_left hS1 hD0
      have p2 := mul_le_mul_of_nonneg_left h_step_3470 hD0
      have aux_sym_838 := mul_le_mul_of_nonneg_left hS2 aux_sym_1930
      have aux_sym_2364 := mul_le_mul_of_nonneg_left (add_le_add hla.2 hlb.2) aux_sym_1930
      have aux_sym_7726 := mul_le_mul_of_nonneg_left (add_le_add hla.2 hlb.2) (div_nonneg hD0 hr0.le)
      have aux_sym_8279 := mul_le_mul_of_nonneg_left hG h_step_14704.le
      have aux_sym_9678 : 4 * (Real.log c * (k : ℝ)⁻¹) ≤ Real.log c := calc
        4 * (Real.log c * (k : ℝ)⁻¹) ≤ k * (Real.log c * (k : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right h_step_54209 (mul_nonneg h_step_14704.le (inv_nonneg.mpr (Nat.cast_nonneg _)))
        _ = Real.log c := by field_simp
      have eL : ((Real.log (a : ℕ) / (4 * Real.log c) + Real.log (b : ℕ) / (4 * Real.log c)) * D
          + ((N : ℝ) - 2 * D) / 4 + 1 / k) * (4 * Real.log c)
          = (Real.log a + Real.log b) * D + ((N : ℝ) - 2 * D) * Real.log c + 4 *
              (Real.log c * (k : ℝ)⁻¹) := by
        field_simp
      rw [eL]
      simp only [div_eq_mul_inv] at p1 p2 aux_sym_7726 aux_sym_8279
      linarith [p1, p2, aux_sym_838, aux_sym_2364, aux_sym_7726, aux_sym_8279, aux_sym_9678]
  ·
    have hp1 : ∀ i : Fin 2, eval (fun l => (aux_sym_4347 l : ℤ)) (aux_sym_195 r 1 (.inr i)) = (x i.succ : ℤ) := by
      intro i; exact aux_sym_4336 _
    have h_step_35488 : ∀ p : Fin 3 × Fin r, eval (fun l => (aux_sym_4347 l : ℤ)) (aux_sym_195 r 1 (.inl p)) = 1 := by
      intro p; rw [show aux_sym_195 r 1 (.inl p) = 1 from rfl]; simp
    have aux_sym_4735 : ∀ p : Fin 3 × Fin r, aux_sym_203 r m D κ 1 (.inl p) = 0 := fun _ => rfl
    have h_step_8508 : ∀ i : Fin 2, aux_sym_203 r m D κ 1 (.inr i) = 3 * κ + 2 := fun _ => rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (p | i)
      · rw [h_step_35488, aux_sym_4735]
        exact ⟨Nat.zero_le _, one_pos, by simpa [aux_sym_5167.aux_sym_17] using h_step_14704.le⟩
      · rw [hp1, h_step_8508, log_eq_lem_24 (hxpos _)]
        refine ⟨?_, by exact_mod_cast hxpos _, (log_le_lem_524 (hxpos _) (hxc _)).2⟩
        unfold auxDef_5837 at hk; omega
    · rintro (p | i) (p' | i') hff'
      · rw [h_step_35488]; exact isCoprime_one_left
      · rw [h_step_35488]; exact isCoprime_one_left
      · rw [h_step_35488]; exact isCoprime_one_right
      · rw [hp1, hp1, Nat.isCoprime_iff_coprime]
        exact h_step_6932 fun h => hff' (by rw [Fin.succ_injective _ h])
    · show (0 : ℝ) ≤ (2 * κ + 1) / 2
      positivity
    · show ((2 : ℝ) * κ + 1) / 2 + 1 / k ≤ _
      rw [Fintype.sum_sum_type, Fin.sum_univ_two]
      simp only [aux_sym_4735, h_step_8508, hp1, Nat.cast_zero, zero_mul, Finset.sum_const_zero, zero_add]
      rw [log_eq_lem_24 (hxpos _), log_eq_lem_24 (hxpos _)]
      simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hx1, hx2]
      have h_step_51704 : c ≤ b * b := by nlinarith
      have h_step_6296 : Real.log c ≤ 2 * Real.log b := by
        have : Real.log c ≤ Real.log ((b : ℝ) * b) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < c)) (by exact_mod_cast h_step_51704)
        rw [Real.log_mul (by exact_mod_cast hb.ne') (by exact_mod_cast hb.ne')] at this
        linarith
      have aux_sym_7858 : ((3 * κ + 2 : ℕ) : ℝ) * (Real.log b / (4 * Real.log c))
          + ((3 * κ + 2 : ℕ) : ℝ) * (Real.log c / (4 * Real.log c))
          = ((3 : ℝ) * κ + 2) * (Real.log b + Real.log c) / (4 * Real.log c) := by
        push_cast; ring
      rw [aux_sym_7858, le_div_iff₀ h_step_42979]
      have aux_sym_1323 : 0 ≤ ((3 : ℝ) * κ + 2) * (2 * Real.log b - Real.log c) := mul_nonneg
          (by positivity) (by linarith)
      have aux_sym_1492 : Real.log c * (1 / k) ≤ Real.log c * (1 / 4) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num) h_step_54209) h_step_14704.le
      have aux_sym_4257 : 0 ≤ (κ : ℝ) * Real.log c := mul_nonneg (Nat.cast_nonneg _) h_step_14704.le
      nlinarith [aux_sym_1323, aux_sym_1492, aux_sym_4257]

end aux_sym_4781.AuxNs2032.AuxNs5978
