import Proofs.MvPolynomial.MvpolyMatrixLinIndep5

section

noncomputable section
namespace aux_sym_4781.aux_sym_2335.AuxStruct14.aux_sym_9120
open aux_sym_5167 aux_sym_5167.V MvPolynomial aux_sym_5167.V.aux_sym_7037

variable {ι : Type}

theorem mvpoly_coeff_lem_13 (j : ι) (P : MvPolynomial ι ℤ) (n : ℕ) (m : ι →₀ ℕ) :
    ((⇑(pderiv j))^[n] P).coeff m = P.coeff (m + Finsupp.single j n) *
        ((m j + n).descFactorial n : ℕ) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', coeff_pderiv, ih]
    have h1 : m + Finsupp.single j 1 + Finsupp.single j n = m + Finsupp.single j (n + 1) := by
      rw [add_assoc, ← Finsupp.single_add, add_comm 1 n]
    have h2 : (m + Finsupp.single j 1 : ι →₀ ℕ) j = m j + 1 := by simp
    rw [h1, h2, Nat.descFactorial_succ, show m j + (n + 1) - n = m j + 1 by omega,
      show m j + 1 + n = m j + (n + 1) by omega]
    push_cast
    ring

theorem finsupp_mem_of_mvpoly_lem_4 {j : ι} {P : MvPolynomial ι ℤ} {n : ℕ} {m : ι →₀ ℕ}
    (hm : m ∈ ((⇑(pderiv j))^[n] P).support) : m + Finsupp.single j n ∈ P.support := by
  rw [mem_support_iff, mvpoly_coeff_lem_13] at hm
  exact mem_support_iff.2 (left_ne_zero_of_mul hm)

theorem mvpoly_le_lem_273 (j : ι) (P : MvPolynomial ι ℤ) (n : ℕ) :
    ((⇑(pderiv j))^[n] P).totalDegree ≤ P.totalDegree := by
  refine Finset.sup_le fun m hm => ?_
  have h := le_totalDegree (finsupp_mem_of_mvpoly_lem_4 hm)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at h
  exact le_trans (Nat.le_add_right _ _) h

theorem mvpoly_subset_lem_4 (j : ι) (P : MvPolynomial ι ℤ) (n : ℕ) :
    ((⇑(pderiv j))^[n] P).vars ⊆ P.vars := by
  classical
  intro i hi
  obtain ⟨d, hd, aux_sym_8526⟩ := (mem_vars_iff_mem_support i).1 hi
  refine (mem_vars_iff_mem_support i).2 ⟨d + Finsupp.single j n, finsupp_mem_of_mvpoly_lem_4 hd, ?_⟩
  rw [Finsupp.mem_support_iff] at aux_sym_8526 ⊢
  rw [Finsupp.add_apply]
  omega

theorem coeff_sum_le_of_mvpoly_lem_11 (P : MvPolynomial ι ℤ) (c : ι →₀ ℕ) (s : Finset (ι →₀ ℕ))
    (hs : ∀ m ∈ s, m + c ∈ P.support) : ∑ m ∈ s, (P.coeff (m + c)).natAbs ≤ mvpolyCoeffSumDef_18 P := by
  have h : ∑ m ∈ s, (P.coeff (m + c)).natAbs = ∑ a ∈ s.map (addRightEmbedding c),
      (P.coeff a).natAbs := by
    rw [Finset.sum_map]
    rfl
  rw [h, mvpolyCoeffSumDef_18]
  refine Finset.sum_le_sum_of_subset fun a ha => ?_
  obtain ⟨m, hm, rfl⟩ := Finset.mem_map.1 ha
  exact hs m hm

theorem mvpoly_le_lem_152 (j : ι) (P : MvPolynomial ι ℤ) (n : ℕ) :
    mvpolyCoeffSumDef_18 ((⇑(pderiv j))^[n] P) ≤ P.totalDegree ^ n * mvpolyCoeffSumDef_18 P := by
  calc mvpolyCoeffSumDef_18 ((⇑(pderiv j))^[n] P)
      = ∑ m ∈ ((⇑(pderiv j))^[n] P).support,
          (P.coeff (m + Finsupp.single j n)).natAbs * (m j + n).descFactorial n := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [mvpoly_coeff_lem_13, Int.natAbs_mul, Int.natAbs_natCast]
    _ ≤ ∑ m ∈ ((⇑(pderiv j))^[n] P).support,
        (P.coeff (m + Finsupp.single j n)).natAbs * P.totalDegree ^ n := by
        refine Finset.sum_le_sum fun m hm => Nat.mul_le_mul_left _ ?_
        have h1 := monomial_le_degreeOf j (finsupp_mem_of_mvpoly_lem_4 hm)
        have h2 := degreeOf_le_totalDegree P j
        have h3 : (m + Finsupp.single j n : ι →₀ ℕ) j = m j + n := by simp
        rw [h3] at h1
        exact (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) n)
    _ = P.totalDegree ^ n * ∑ m ∈ ((⇑(pderiv j))^[n] P).support,
        (P.coeff (m + Finsupp.single j n)).natAbs := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ P.totalDegree ^ n * mvpolyCoeffSumDef_18 P :=
        Nat.mul_le_mul_left _ (coeff_sum_le_of_mvpoly_lem_11 P _ _ fun _ hm => finsupp_mem_of_mvpoly_lem_4 hm)

theorem mvpoly_aeval_ne_zero_lem_4 [DecidableEq ι] (j : ι) (P : MvPolynomial ι ℤ) (hP : P ≠ 0) (y : ι → ℚ)
    (hy : aeval y ((⇑(pderiv j))^[P.degreeOf j] P) = 0) :
    ∃ Q : MvPolynomial ι ℤ, Q ≠ 0 ∧ Q.vars ⊆ P.vars.erase j ∧ Q.totalDegree ≤ P.totalDegree ∧
      mvpolyCoeffSumDef_18 Q ≤ mvpolyCoeffSumDef_18 P ∧ aeval y Q = 0 := by
  set K := P.degreeOf j with hK
  set D := (⇑(pderiv j))^[K] P with hD
  have h_step_33768 : ∀ m ∈ D.support, m + Finsupp.single j K ∈ P.support :=
      fun m hm => finsupp_mem_of_mvpoly_lem_4 hm
  have aux_sym_6647 : ∀ m ∈ D.support, m j = 0 := by
    intro m hm
    have h := monomial_le_degreeOf j (h_step_33768 m hm)
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at h
    omega
  let Q : MvPolynomial ι ℤ := ∑ m ∈ D.support, monomial m (P.coeff (m + Finsupp.single j K))
  have hcoeff : ∀ m, Q.coeff m = if m ∈ D.support then P.coeff (m + Finsupp.single j K) else 0 := by
    intro m
    simp only [Q, coeff_sum, coeff_monomial]
    simp
  have h_step_1917 : Q.support ⊆ D.support := by
    intro m hm
    rw [mem_support_iff, hcoeff] at hm
    by_contra h
    exact hm (by simp [h])
  have h_step_36950 : D = C ((K.factorial : ℕ) : ℤ) * Q := by
    ext m
    rw [coeff_C_mul, hcoeff]
    split_ifs with hm
    · rw [hD, mvpoly_coeff_lem_13, aux_sym_6647 m hm, zero_add, Nat.descFactorial_self, mul_comm]
    · rw [notMem_support_iff.1 hm, mul_zero]
  refine ⟨Q, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, ha, haK⟩ := Finset.exists_mem_eq_sup P.support (support_nonempty.2 hP) fun m => m j
    have haj : a j = K := by rw [hK, degreeOf_eq_sup, haK]
    obtain ⟨m, aux_sym_10627⟩ : ∃ m, m + Finsupp.single j K = a :=
      ⟨a - Finsupp.single j K, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 haj.ge)⟩
    have h_step_23288 : m ∈ D.support := by
      rw [mem_support_iff, hD, mvpoly_coeff_lem_13, aux_sym_10627]
      refine mul_ne_zero (mem_support_iff.1 ha) ?_
      exact_mod_cast (Nat.descFactorial_pos.2 (Nat.le_add_left K (m j))).ne'
    intro hQ
    have h := hcoeff m
    simp only [h_step_23288, ↓reduceIte, aux_sym_10627, hQ] at h
    exact mem_support_iff.1 ha (by simpa using h.symm)
  · intro i hi
    obtain ⟨d, hd, aux_sym_8526⟩ := (mem_vars_iff_mem_support i).1 hi
    have h_step_45764 := h_step_1917 hd
    refine Finset.mem_erase.2 ⟨?_, mvpoly_subset_lem_4 j P K
        ((mem_vars_iff_mem_support i).2 ⟨d, h_step_45764, aux_sym_8526⟩)⟩
    rintro rfl
    exact Finsupp.mem_support_iff.1 aux_sym_8526 (aux_sym_6647 d h_step_45764)
  · refine le_trans ?_ (mvpoly_le_lem_273 j P K)
    exact Finset.sup_le fun d hd => le_totalDegree (h_step_1917 hd)
  · calc mvpolyCoeffSumDef_18 Q = ∑ m ∈ Q.support, (P.coeff (m + Finsupp.single j K)).natAbs :=
          Finset.sum_congr rfl fun m hm => by simp [hcoeff, h_step_1917 hm]
      _ ≤ mvpolyCoeffSumDef_18 P := coeff_sum_le_of_mvpoly_lem_11 P _ _ fun m hm => h_step_33768 m (h_step_1917 hm)
  · have h := hy
    rw [h_step_36950, map_mul, aeval_C] at h
    refine (mul_eq_zero.1 h).resolve_left ?_
    simp [Nat.factorial_ne_zero]

theorem of_mvpoly_aeval_lem_30 (X b k : ℕ) (y : ι → ℚ) (t : Fin k ↪ ι) (P : MvPolynomial ι ℤ)
    (hP : P ≠ 0)
    (hd : P.totalDegree ≤ b) (hl : mvpolyCoeffSumDef_18 P ≤ X ^ b) (hy : aeval y P = 0)
    (aux_sym_6589 : ∀ i ∈ P.vars, i ∈ Set.range t) :
    aux_sym_8528.mvpolyDef_257 X b (y ∘ t) := by
  classical
  obtain ⟨q, rfl⟩ := exists_rename_eq_of_vars_subset_range P t t.injective fun i hi => aux_sym_6589 i hi
  refine ⟨q, fun h => hP (by rw [h, map_zero]), ⟨?_, ?_⟩, ?_⟩
  · refine le_trans (Finset.sup_le fun d hd' => ?_) hd
    have hmem : d.mapDomain t ∈ (rename t q).support := by
      rw [mem_support_iff, coeff_rename_mapDomain t t.injective]
      exact mem_support_iff.1 hd'
    have h := le_totalDegree hmem
    rwa [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)] at h
  · refine le_trans (le_of_eq ?_) hl
    unfold mvpolyCoeffSumDef_18
    rw [support_rename_of_injective t.injective,
      Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective t.injective h]
    exact Finset.sum_congr rfl fun d _ => by rw [coeff_rename_mapDomain t t.injective]
  · rwa [aeval_rename] at hy

open Classical in
theorem aux_sym_8682 (X b k : ℕ) (hX : 2 ≤ X) (y : ι → ℚ) (t : Fin k ↪ ι) (n : ℕ) :
    ∀ P : MvPolynomial ι ℤ, (P.vars.filter (· ∉ Set.range t)).card ≤ n → P ≠ 0 → P.totalDegree ≤ b →
      mvpolyCoeffSumDef_18 P ≤ X ^ b → aeval y P = 0 → aux_sym_8528.mvpolyDef_257 X b (y ∘ t) ∨ ∃ j ∈ P.vars,
        j ∉ Set.range t ∧ ∃ R : MvPolynomial ι ℤ, aux_sym_8528.aux_sym_270 X ((b + 1) ^ 2) R ∧ R.vars ⊆
            P.vars ∧
          aeval y R = 0 ∧ aeval y (pderiv j R) ≠ 0 := by
  induction n with
  | zero =>
    intro P hc hP hd hl hy
    refine Or.inl (of_mvpoly_aeval_lem_30 X b k y t P hP hd hl hy fun i hi => ?_)
    by_contra aux_sym_6565
    have hmem : i ∈ P.vars.filter (· ∉ Set.range t) := Finset.mem_filter.2 ⟨hi, aux_sym_6565⟩
    have h := Finset.card_pos.2 ⟨i, hmem⟩
    omega
  | succ n ih =>
    intro P hc hP hd hl hy
    by_cases aux_sym_3246 : ∀ i ∈ P.vars, i ∈ Set.range t
    · exact Or.inl (of_mvpoly_aeval_lem_30 X b k y t P hP hd hl hy aux_sym_3246)
    push Not at aux_sym_3246
    obtain ⟨j, h_step_9721, h_step_15035⟩ := aux_sym_3246
    have h_step_13652 : P.degreeOf j ≤ b := (degreeOf_le_totalDegree P j).trans hd
    by_cases aux_sym_6589 : ∃ i, i ≤ P.degreeOf j ∧ aeval y ((⇑(pderiv j))^[i] P) ≠ 0
    · refine Or.inr ⟨j, h_step_9721, h_step_15035, ?_⟩
      have aux_sym_8999 := Nat.find_spec aux_sym_6589
      have aux_sym_2099 := fun i (hi : i < Nat.find aux_sym_6589) => Nat.find_min aux_sym_6589 hi
      have hpos : Nat.find aux_sym_6589 ≠ 0 := by
        intro h0
        rw [h0] at aux_sym_8999
        exact aux_sym_8999.2 (by simpa using hy)
      have hi : Nat.find aux_sym_6589 - 1 ≤ b := by omega
      have h_step_46079 : b ≤ X ^ b := b.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hX b)
      refine ⟨(⇑(pderiv j))^[Nat.find aux_sym_6589 - 1] P, ⟨?_, ?_⟩, mvpoly_subset_lem_4 j P _, ?_, ?_⟩
      · exact (mvpoly_le_lem_273 j P _).trans (hd.trans (by nlinarith))
      · calc mvpolyCoeffSumDef_18 ((⇑(pderiv j))^[Nat.find aux_sym_6589 - 1] P)
            ≤ P.totalDegree ^ (Nat.find aux_sym_6589 - 1) * mvpolyCoeffSumDef_18 P := mvpoly_le_lem_152 j P _
          _ ≤ (X ^ b) ^ (Nat.find aux_sym_6589 - 1) * X ^ b :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (hd.trans h_step_46079) _) hl
          _ ≤ (X ^ b) ^ b * X ^ b :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (pow_pos (by omega) b) hi)
          _ = X ^ (b * b + b) := by rw [← pow_mul, ← pow_add]
          _ ≤ X ^ ((b + 1) ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)
      · have h := aux_sym_2099 (Nat.find aux_sym_6589 - 1) (by omega)
        push Not at h
        exact h (by omega)
      · rw [← Function.iterate_succ_apply' (⇑(pderiv j)), Nat.succ_eq_add_one,
            Nat.sub_add_cancel (by omega)]
        exact aux_sym_8999.2
    · push Not at aux_sym_6589
      obtain ⟨Q, h_step_17208, h_step_40344, h_step_17269, hQl, h_step_34435⟩ := mvpoly_aeval_ne_zero_lem_4 j P hP y (aux_sym_6589 _ le_rfl)
      have hc' : (Q.vars.filter (· ∉ Set.range t)).card ≤ n := by
        have hsub : Q.vars.filter (· ∉ Set.range t) ⊆
            (P.vars.filter (· ∉ Set.range t)).erase j := by
          intro i hi
          rw [Finset.mem_filter] at hi
          have h := h_step_40344 hi.1
          exact Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase h,
            Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase h, hi.2⟩⟩
        have aux_sym_4852 : j ∈ P.vars.filter (· ∉ Set.range t) := Finset.mem_filter.2 ⟨h_step_9721, h_step_15035⟩
        have h := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem aux_sym_4852] at h
        omega
      have hQP : Q.vars ⊆ P.vars := fun i hi => Finset.mem_of_mem_erase (h_step_40344 hi)
      rcases ih Q hc' h_step_17208 (h_step_17269.trans hd)
          (hQl.trans hl) h_step_34435 with h | ⟨j', hj', h_step_27053, R, hR, h_step_37551, h_step_12408, hR1⟩
      · exact Or.inl h
      · exact Or.inr ⟨j', hQP hj', h_step_27053, R, hR, h_step_37551.trans hQP, h_step_12408, hR1⟩

theorem of_mvpoly_finset_lem_24 [Fintype ι] [DecidableEq ι] {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ}
    {y : ι → ℚ}
    (h : mvpolyFinsetAevalDef_14 T ρ y) {j : ι} (hj : j ∈ T) {R : MvPolynomial ι ℤ} (hR : R.vars ⊆ T)
    (h0 : aeval y R = 0)
    (h1 : aeval y (pderiv j R) ≠ 0) : mvpolyFinsetAevalDef_14 (T.erase j) (Function.update ρ j R) y := by
  have aux_sym_8036 : ∀ i ∉ T, i ≠ j := fun i hi hij => hi (hij ▸ hj)
  refine ⟨fun i hi => ?_, fun v aux_sym_6589 ht => ?_⟩
  · by_cases hij : i = j
    · subst hij
      simpa using h0
    · rw [Function.update_of_ne hij]
      exact h.1 i fun h_step_53039 => hi (Finset.mem_erase.2 ⟨hij, h_step_53039⟩)
  · have h_step_20349 : v j = 0 := by
      have hs := ht j (by simp)
      rw [Function.update_self, Finset.sum_eq_single j] at hs
      · exact (mul_eq_zero.1 hs).resolve_right h1
      · intro l _ hlj
        by_cases hl : l ∈ T
        · rw [aux_sym_6589 l (Finset.mem_erase.2 ⟨hlj, hl⟩), zero_mul]
        · rw [pderiv_eq_zero_of_notMem_vars fun hm => hl (hR hm), map_zero, mul_zero]
      · simp
    refine h.2 v (fun l hl => ?_) fun i hi => ?_
    · by_cases hlj : l = j
      · rw [hlj]
        exact h_step_20349
      · exact aux_sym_6589 l (Finset.mem_erase.2 ⟨hlj, hl⟩)
    · have h' := ht i fun h' => hi (Finset.mem_of_mem_erase h')
      rwa [Function.update_of_ne (aux_sym_8036 i hi)] at h'

end aux_sym_4781.aux_sym_2335.AuxStruct14.aux_sym_9120

namespace aux_sym_4781.aux_sym_2335.AuxStruct14
open aux_sym_5167 aux_sym_5167.V

theorem aux_lem_22751 : aux_sym_9120 := by
  intro X b k ι _ _ T ρ y t H hX hE hH hHT hS hy
  rcases aux_sym_2335.AuxStruct14.aux_sym_9120.aux_sym_8682 X b k hX y t _ H le_rfl hH hS.1 hS.2 hy with
    h | ⟨j, hj, h_step_15035, R, hR, h_step_37551, h_step_12408, hR1⟩
  · exact Or.inl h
  · exact Or.inr ⟨j, hHT hj, h_step_15035, R, hR,
      aux_sym_2335.AuxStruct14.aux_sym_9120.of_mvpoly_finset_lem_24 hE (hHT hj) (h_step_37551.trans hHT) h_step_12408 hR1⟩

end aux_sym_4781.aux_sym_2335.AuxStruct14
