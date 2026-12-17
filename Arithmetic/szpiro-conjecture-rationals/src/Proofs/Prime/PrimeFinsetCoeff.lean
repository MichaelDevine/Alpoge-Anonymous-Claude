module

public import Proofs.Prime.PrimeFinsetCard4

@[expose] public section

namespace AuxNs3019.AuxNs531

open AuxNs3019.AuxNs2509 MonoidAlgebra

private theorem aux_lem_7095 {p : ℕ} {A B : ℤ}
    (h : ¬ aux_sym_5260 p A B) : (p : ℤ) ^ 2 ∣ aux_sym_2112 A B := by
  obtain ⟨hA, hB⟩ : (p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B := by simpa [aux_sym_5260] using h
  have hA' : (p : ℤ) ^ 2 ∣ A ^ 3 :=
    ((pow_dvd_pow _ (by norm_num)).trans hA).trans (dvd_pow_self A three_ne_zero)
  have hB' : (p : ℤ) ^ 2 ∣ B ^ 2 :=
    ((pow_dvd_pow _ (by norm_num)).trans hB).trans (dvd_pow_self B two_ne_zero)
  exact dvd_add (dvd_mul_of_dvd_right hA' 4) (dvd_mul_of_dvd_right hB' 27)

private theorem aux_sym_1664 {p : ℕ} {A B : ℤ} (h : ¬ aux_sym_5260 p A B) :
    auxDef_9249 p A B := by
  obtain ⟨-, hB⟩ : (p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B := by simpa [aux_sym_5260] using h
  exact Or.inr ⟨aux_lem_7095 h,
    fun _ ↦ (pow_dvd_pow _ (by norm_num)).trans hB⟩

private noncomputable def auxDef_6813 (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ) (p e : ℕ) : MonoidAlgebra ℝ ℝ :=
  single (aux_sym_1667 f p e A B) (aux_sym_10987 p e A B : ℝ)

private theorem aux_eq_lem_3037 (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ) (p : ℕ) : auxDef_6813 f A B p 0 = 1 := by
  simp [auxDef_6813, aux_sym_1667, aux_sym_10987, one_def]

private theorem prod_eq_lem_94 (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ) (n : ℕ) :
    n.factorization.prod (auxDef_6813 f A B) = single (prodDef_65 f n A B) (aux_sym_9229 n A B : ℝ) := by
  change (n.factorization.prod fun p e ↦ single (aux_sym_1667 f p e A B) (aux_sym_10987 p e A B : ℝ)) = _
  rw [finsuppProd_single]
  simp [prodDef_65, aux_sym_9229, Finsupp.prod]

private noncomputable def auxDef_8776 (φ : ℝ → ℝ) (x : MonoidAlgebra ℝ ℝ) : ℝ :=
  Finsupp.linearCombination ℝ φ x.coeff

private theorem aux_eq_lem_10235 (φ : ℝ → ℝ) (v a : ℝ) :
    auxDef_8776 φ (single v a) = a * φ v := by
  simp [auxDef_8776, coeff_single, Finsupp.linearCombination_single]

private theorem sum_eq_of_finset_lem_106 {ι : Type*} (φ : ℝ → ℝ) (s : Finset ι)
    (x : ι → MonoidAlgebra ℝ ℝ) : auxDef_8776 φ (∑ i ∈ s, x i) = ∑ i ∈ s, auxDef_8776 φ (x i) := by
  simp [auxDef_8776, coeff_sum, map_sum]

private theorem of_prime_lem_9 (hI : primeDef_159) {A B : ℤ}
    (hD : aux_sym_2112 A B ≠ 0) {p : ℕ} (hp : p.Prime) (hs : auxDef_9249 p A B) :
    p ^ (auxDef_9711 p A B + 2) ∣ 36 * (aux_sym_2112 A B).natAbs ^ 3 := by
  obtain ⟨aux_sym_5952, hloc⟩ := hI A B hD
  obtain ⟨hfac, -, -, h_step_5316⟩ := hloc p hp
  have hpi : p ^ auxDef_9711 p A B ∣ (aux_sym_2112 A B).natAbs :=
    (hfac ▸ Nat.ordProj_dvd (auxDef_5920 A B) p).trans (Dvd.intro_left _ aux_sym_5952)
  rw [pow_add]
  by_cases h5 : p < 5
  · have h_step_48463 : p ^ 2 ∣ 36 := by
      have := hp.two_le
      interval_cases p <;> first | decide | exact absurd hp (by norm_num)
    rw [mul_comm]
    exact mul_dvd_mul h_step_48463 (hpi.trans (dvd_pow_self _ three_ne_zero))
  · have h1 : auxDef_9711 p A B ≠ 0 := by have := (h_step_5316 (by omega)).mp hs; omega
    have h_step_5827 : p ∣ (aux_sym_2112 A B).natAbs := (dvd_pow_self p h1).trans hpi
    rw [show (aux_sym_2112 A B).natAbs ^ 3 = (aux_sym_2112 A B).natAbs * (aux_sym_2112 A B).natAbs ^ 2 by
      ring]
    exact Dvd.dvd.mul_left (mul_dvd_mul hpi (pow_dvd_pow_of_dvd h_step_5827 2)) 36

private theorem aux_sym_841 (hI : primeDef_159) (f : ℕ → ℤ → ℤ → ℕ) {A B : ℤ}
    (hD : aux_sym_2112 A B ≠ 0) {p : ℕ} (hp : p ∈ (36 * (aux_sym_2112 A B).natAbs ^ 3).primeFactors) :
    ∑ e ∈ Finset.range ((36 * (aux_sym_2112 A B).natAbs ^ 3).factorization p + 1),
        auxDef_6813 f A B p e =
      single ((p : ℝ) ^ auxDef_9711 p A B / (p : ℝ) ^ (if p < 5 then f p A B else 0))
        (aux_sym_9688 (aux_sym_5260 p A B)) := by
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hM : 36 * (aux_sym_2112 A B).natAbs ^ 3 ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
  obtain ⟨v, aux_sym_6589⟩ := Nat.exists_eq_add_of_le'
    ((hp'.dvd_iff_one_le_factorization hM).mp (Nat.dvd_of_mem_primeFactors hp))
  rw [aux_sym_6589, Finset.sum_range_succ', Finset.sum_range_succ']
  by_cases hs : auxDef_9249 p A B
  · have hlt : auxDef_9711 p A B < v := by
      have := (hp'.pow_dvd_iff_le_factorization hM).mp (of_prime_lem_9 hI hD hp' hs)
      omega
    rw [Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr hlt) fun e _ he ↦ by
      simp [auxDef_6813, aux_sym_10987, Ne.symm he]]
    have h1 : aux_sym_10987 p 1 A B = -1 := by simp [aux_sym_10987, hs]
    have h2 :
        (aux_sym_10987 p (auxDef_9711 p A B + 2) A B : ℝ) = aux_sym_9688 (aux_sym_5260 p A B) := by
      unfold aux_sym_10987 aux_sym_9688
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      by_cases hr : aux_sym_5260 p A B
      · rw [ite_eq_left ⟨hD, hs, hr, rfl⟩, ite_eq_left hr, Int.cast_one]
      · rw [ite_eq_right fun h ↦ hr h.2.2.1, ite_eq_right hr, Int.cast_zero]
    have h3 : aux_sym_1667 f p (auxDef_9711 p A B + 1 + 1) A B =
        (p : ℝ) ^ auxDef_9711 p A B / (p : ℝ) ^ (if p < 5 then f p A B else 0) := by
      simp [aux_sym_1667]
    have h4 : aux_sym_1667 f p 1 A B = 1 ∧ aux_sym_1667 f p 0 A B = 1 ∧ aux_sym_10987 p 0 A B = 1 := by
      simp [aux_sym_1667, aux_sym_10987]
    simp only [auxDef_6813, zero_add, h1, h2, h3, h4]
    rw [add_assoc, ← single_add]
    simp
  · have h5 : ¬ p < 5 := fun h ↦ hs (Or.inl h)
    have h0 : auxDef_9711 p A B = 0 := by
      have := mt (((hI A B hD).2 p hp').2.2.2 (by omega)).mpr hs
      omega
    have hr : aux_sym_5260 p A B := fun h ↦ hs (aux_sym_1664 (not_not.mpr h))
    simp [auxDef_6813, aux_sym_10987, aux_sym_1667, hs, h5, h0, hr, aux_sym_9688]

private theorem prod_mem_lem_18 {A B : ℤ} (hD : aux_sym_2112 A B ≠ 0) :
    ∏ p ∈ (36 * (aux_sym_2112 A B).natAbs ^ 3).primeFactors, aux_sym_9688 (aux_sym_5260 p A B) =
      aux_sym_9688 (aux_sym_1463 A B) := by
  have hM : 36 * (aux_sym_2112 A B).natAbs ^ 3 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hD))
  by_cases h : aux_sym_1463 A B
  · rw [aux_sym_9688, ite_eq_left h]
    exact Finset.prod_eq_one fun p hp ↦ by
      rw [aux_sym_9688,
        ite_eq_left (show aux_sym_5260 p A B from h p (Nat.prime_of_mem_primeFactors hp))]
  · rw [aux_sym_9688, ite_eq_right h]
    obtain ⟨p, hp, hnr⟩ : ∃ p, p.Prime ∧ ¬ aux_sym_5260 p A B := by
      simpa [aux_sym_1463, aux_sym_5260] using h
    have h_step_5827 : p ∣ (aux_sym_2112 A B).natAbs := Int.natCast_dvd.mp
      ((dvd_pow_self (p : ℤ) two_ne_zero).trans (aux_lem_7095 hnr))
    refine Finset.prod_eq_zero (i := p) (Nat.mem_primeFactors.mpr ⟨hp, ?_, hM⟩) ?_
    · exact (h_step_5827.trans (dvd_pow_self _ three_ne_zero)).mul_left 36
    · rw [aux_sym_9688, ite_eq_right hnr]

private theorem prod_lt_lem_9 (hI : primeDef_159) (f : ℕ → ℤ → ℤ → ℕ) {A B : ℤ}
    (hD : aux_sym_2112 A B ≠ 0) :
    ∏ p ∈ (36 * (aux_sym_2112 A B).natAbs ^ 3).primeFactors,
        ((p : ℕ) : ℝ) ^ auxDef_9711 p A B / (p : ℝ) ^ (if p < 5 then f p A B else 0) =
      ((|aux_sym_2112 A B| : ℤ) : ℝ) / auxDef_7081 f A B := by
  set M := 36 * (aux_sym_2112 A B).natAbs ^ 3
  have hM : M ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hD))
  obtain ⟨aux_sym_5952, hloc⟩ := hI A B hD
  have h_step_35628 : auxDef_5920 A B ≠ 0 := right_ne_zero_of_mul (aux_sym_5952.trans_ne (Int.natAbs_ne_zero.mpr hD))
  have aux_sym_6804 : aux_sym_9248 A B ≠ 0 :=
    left_ne_zero_of_mul (aux_sym_5952.trans_ne (Int.natAbs_ne_zero.mpr hD))
  have h_step_6228 : auxDef_5920 A B ∣ M :=
    ((Dvd.intro_left _ aux_sym_5952).trans (dvd_pow_self _ three_ne_zero)).mul_left 36
  have h_step_12289 : ∏ p ∈ M.primeFactors, p ^ auxDef_9711 p A B = auxDef_5920 A B := by
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self h_step_35628]
    rw [Finsupp.prod_of_support_subset _ (by simpa using Nat.primeFactors_mono h_step_6228 hM) _
      fun _ _ ↦ pow_zero _]
    exact Finset.prod_congr rfl fun p hp ↦ by rw [(hloc p (Nat.prime_of_mem_primeFactors hp)).1]
  have h_step_22428 : ∏ p ∈ M.primeFactors, (p : ℝ) ^ (if p < 5 then f p A B else 0) =
      2 ^ f 2 A B * 3 ^ f 3 A B := by
    have hsub : ({2, 3} : Finset ℕ) ⊆ M.primeFactors := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Nat.mem_primeFactors]
      exact ⟨⟨Nat.prime_two, dvd_mul_of_dvd_left (by norm_num) _, hM⟩,
        ⟨Nat.prime_three, dvd_mul_of_dvd_left (by norm_num) _, hM⟩⟩
    rw [← Finset.prod_subset hsub fun p hp hn ↦ ?_, Finset.prod_pair (by norm_num)]
    · norm_num
    · have hp' := Nat.prime_of_mem_primeFactors hp
      have h5 : ¬ p < 5 := by
        intro h
        have := hp'.two_le
        interval_cases p <;> simp_all
        norm_num at hp'
      rw [ite_eq_right h5, pow_zero]
  have h_step_29433 : ∏ p ∈ M.primeFactors, ((p : ℕ) : ℝ) ^ auxDef_9711 p A B = auxDef_5920 A B := by
    exact_mod_cast h_step_12289
  rw [Finset.prod_div_distrib, h_step_22428, h_step_29433, ← Int.natCast_natAbs, ← aux_sym_5952, auxDef_7081]
  push_cast
  field_simp

theorem aux_lem_11352 : auxDef_4874 := by
  intro hI hP f A B hD φ
  have hM : 36 * (aux_sym_2112 A B).natAbs ^ 3 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hD))
  have key := hP (MonoidAlgebra ℝ ℝ) (auxDef_6813 f A B) (aux_eq_lem_3037 f A B) _ hM
  rw [Finset.prod_congr rfl fun p hp ↦ aux_sym_841 hI f hD hp, prod_single] at key
  calc ∑ n ∈ (36 * (aux_sym_2112 A B).natAbs ^ 3).divisors,
        (aux_sym_9229 n A B : ℝ) * φ (prodDef_65 f n A B)
      = auxDef_8776 φ (∑ n ∈ (36 * (aux_sym_2112 A B).natAbs ^ 3).divisors,
          n.factorization.prod (auxDef_6813 f A B)) := by
        simp only [sum_eq_of_finset_lem_106, prod_eq_lem_94, aux_eq_lem_10235]
    _ = _ := by
        rw [key, aux_eq_lem_10235, prod_mem_lem_18 hD, prod_lt_lem_9 hI f hD]

end AuxNs3019.AuxNs531
