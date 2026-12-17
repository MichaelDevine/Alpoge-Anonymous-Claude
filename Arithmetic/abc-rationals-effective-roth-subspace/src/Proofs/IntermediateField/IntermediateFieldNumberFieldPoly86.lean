import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly93
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly96

noncomputable section
namespace aux_sym_4781.AuxNs4211
open aux_sym_5167 aux_sym_5167.AuxNs5932
open NumberField Polynomial IntermediateField Module WithZero aux_sym_5167.D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ}

private def AuxNs1322 (P : (𝓞 K)[X][X]) (d : ℕ) : Prop := ∀ i, (P.coeff i).natDegree ≤ d

omit [NumberField K] in
private lemma AuxNs1322.mono {P : (𝓞 K)[X][X]} {a b : ℕ} (h : AuxNs1322 P a) (hab : a ≤ b) :
    AuxNs1322 P b :=
  fun i => (h i).trans hab

omit [NumberField K] in
private lemma AuxNs1322.mul {P Q : (𝓞 K)[X][X]} {a b : ℕ} (hP : AuxNs1322 P a) (hQ : AuxNs1322 Q b) :
    AuxNs1322 (P * Q) (a + b) := fun j => by
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun x _ =>
    (natDegree_mul_le).trans (Nat.add_le_add (hP _) (hQ _))

omit [NumberField K] in
private lemma AuxNs1322.aux_sym_60 {P Q : (𝓞 K)[X][X]} {d : ℕ} (hP : AuxNs1322 P d) (hQ : AuxNs1322 Q d) :
    AuxNs1322 (P - Q) d := fun i => by
  rw [coeff_sub]
  exact (natDegree_sub_le _ _).trans (max_le (hP i) (hQ i))

omit [NumberField K] in
private lemma AuxNs1322.add {P Q : (𝓞 K)[X][X]} {d : ℕ} (hP : AuxNs1322 P d) (hQ : AuxNs1322 Q d) :
    AuxNs1322 (P + Q) d := fun i => by
  rw [coeff_add]
  exact (natDegree_add_le _ _).trans (max_le (hP i) (hQ i))

omit [NumberField K] in
private lemma of_poly_lem_178 {p : (𝓞 K)[X]} {d : ℕ} (h : p.natDegree ≤ d) : AuxNs1322 (C p) d :=
    fun i => by
  rw [coeff_C]
  split_ifs
  · exact h
  · simp

omit [NumberField K] in
private lemma aux_lem_6466 (m : ℕ) : AuxNs1322 (m : (𝓞 K)[X][X]) 0 := by
  rw [← map_natCast C m]
  exact of_poly_lem_178 (natDegree_natCast m).le

omit [NumberField K] in
private lemma coeff_lem_12 (P : (𝓞 K)[X][X]) (i : ℕ) : (aux_decl_803 P).coeff i =
    derivative (P.coeff i) := by
  rw [aux_decl_803, Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

omit [NumberField K] in
private lemma poly_le_lem_102 (P : (𝓞 K)[X][X]) : (aux_decl_803 P).natDegree ≤ P.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
    rw [coeff_lem_12, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hi), derivative_zero]

omit [NumberField K] in
private lemma AuxNs1322.aux_decl_803 {P : (𝓞 K)[X][X]} {d : ℕ} (h : AuxNs1322 P d) : AuxNs1322 (aux_decl_803 P) d :=
    fun i => by
  rw [coeff_lem_12]
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (h i))

omit [NumberField K] in
private lemma AuxNs1322.aux_lem_224 {P : (𝓞 K)[X][X]} {d : ℕ} (h : AuxNs1322 P d) :
    AuxNs1322 (derivative P) d := fun i => by
  rw [coeff_derivative, ← C_eq_natCast, ← C_1, ← map_add, mul_comm]
  exact (natDegree_C_mul_le _ _).trans (h _)

omit [NumberField K] in
private lemma aux_eq_lem_3880 (p : (𝓞 K)[X]) : aux_decl_803 (C p) = C (derivative p) := by
  rw [aux_decl_803, ← monomial_zero_left, sum_monomial_index _ _ (by simp)]
  simp

theorem poly_coeff_le_lem_13 (M : AuxNs400 K δ Λ) (e c k n : ℕ) (A : (𝓞 K)[X][X])
    (hA : A.natDegree ≤ n)
    (hA' : ∀ j, (A.coeff j).natDegree ≤ n) :
    (auxDef_3067 M e c k A).natDegree ≤ n + 6 * δ ^ 3 ∧
      ∀ j, ((auxDef_3067 M e c k A).coeff j).natDegree ≤ n + 6 * δ ^ 3 := by
  obtain ⟨hg, hB, hΔ, hR⟩ := M.sized
  have h_step_36501 : M.Δ.natDegree ≤ 2 * δ ^ 3 := by simpa using (hΔ.2 0).1
  have h_step_12408 : M.R.natDegree ≤ 2 * δ ^ 3 := by simpa using (hR.2 0).1
  have hδ : δ ≤ δ ^ 3 := by
    rcases Nat.eq_zero_or_pos δ with h | h
    · simp [h]
    · exact Nat.le_self_pow (by norm_num) δ
  generalize δ ^ 3 = D at hg hB hΔ hR h_step_36501 h_step_12408 hδ ⊢
  refine ⟨?_, fun j => ?_⟩
  · have t1 : (C M.Δ * aux_decl_803 A).natDegree ≤ n + 6 * D :=
      (natDegree_mul_le_of_le (natDegree_C _).le ((poly_le_lem_102 A).trans hA)).trans
          (by omega)
    have t2 : (aux_decl_803 M.g * M.B * derivative A).natDegree ≤ n + 6 * D :=
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le
          ((poly_le_lem_102 M.g).trans M.degree) hB.1)
        ((natDegree_derivative_le A).trans ((Nat.sub_le _ _).trans hA))).trans (by omega)
    have aux_sym_9222 : (((k + 1 : ℕ) : (𝓞 K)[X][X]) * C (derivative M.Δ) * A).natDegree ≤ n + 6 * D :=
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_natCast _).le (natDegree_C _).le)
        hA).trans (by omega)
    have aux_sym_8421 : (C M.Δ * aux_decl_803 A - aux_decl_803 M.g * M.B * derivative A -
        ((k + 1 : ℕ) : (𝓞 K)[X][X]) * C (derivative M.Δ) * A).natDegree ≤ n + 6 * D :=
      (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le t1 t2)) aux_sym_9222)
    unfold auxDef_3067
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_natCast _).le
          (natDegree_C _).le) aux_sym_8421).trans (by omega)
    · exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_mul_le_of_le
          (natDegree_natCast _).le (natDegree_C _).le) (natDegree_C _).le) hA).trans (by omega)
  · have h_step_49142 : AuxNs1322 A n := hA'
    have hgi : AuxNs1322 (aux_decl_803 M.g) (2 * D) := AuxNs1322.aux_decl_803 fun i => (hg.2 i).1
    have hBi : AuxNs1322 M.B (2 * D) := fun i => (hB.2 i).1
    have h_step_21673 : AuxNs1322 (C M.R) (2 * D) := of_poly_lem_178 h_step_12408
    have h_step_43902 : AuxNs1322 (C M.Δ) (2 * D) := of_poly_lem_178 h_step_36501
    have h_step_36068 : AuxNs1322 (C (derivative M.R)) (2 * D) :=
      of_poly_lem_178 ((natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans h_step_12408))
    have h_step_8886 : AuxNs1322 (C (derivative M.Δ)) (2 * D) :=
      of_poly_lem_178 ((natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans h_step_36501))
    have hX : AuxNs1322 (C M.Δ * aux_decl_803 A - aux_decl_803 M.g * M.B * derivative A -
        ((k + 1 : ℕ) : (𝓞 K)[X][X]) * C (derivative M.Δ) * A) (n + 4 * D) :=
      (((h_step_43902.mul h_step_49142.aux_decl_803).mono (by omega)).aux_sym_60
          (((hgi.mul hBi).mul h_step_49142.aux_lem_224).mono (by omega))).aux_sym_60
        ((((aux_lem_6466 _).mul h_step_8886).mul h_step_49142).mono (by omega))
    have hK : AuxNs1322 (auxDef_3067 M e c k A) (n + 6 * D) :=
      ((((aux_lem_6466 e).mul h_step_21673).mul hX).mono (by omega)).add
        (((((aux_lem_6466 c).mul h_step_36068).mul h_step_43902).mul h_step_49142).mono (by omega))
    exact hK j

private lemma aux_le_lem_5595 (m : ℕ) : coeffSumDef_2 (m : (𝓞 K)[X][X]) ≤ m := by
  induction m with
  | zero => simp [coeffSumDef_2]
  | succ m ih =>
    have h1 : coeffSumDef_2 (1 : (𝓞 K)[X][X]) ≤ 1 := by simpa using aux_le_lem_3822 (0 : (𝓞 K)[X][X]) 0
    push_cast
    exact (aux_le_lem_2549 _ _).trans (add_le_add ih h1)

private lemma aux_eq_lem_4217 (P : (𝓞 K)[X][X]) : coeffSumDef_2 (-P) = coeffSumDef_2 P := by
  simp [coeffSumDef_2, house]

private lemma aux_le_lem_5797 (P Q : (𝓞 K)[X][X]) : coeffSumDef_2 (P - Q) ≤ coeffSumDef_2 P + coeffSumDef_2 Q := by
  rw [sub_eq_add_neg, ← aux_eq_lem_4217 Q]
  exact aux_le_lem_2549 _ _

private lemma exp_le_lem_55 {p : (𝓞 K)[X]} {m : ℕ} (h : AuxNs302 (C p) m Λ) :
    coeffSumDef_2 (C (derivative p)) ≤ m * ((m + 1) ^ 2 * Real.exp Λ) := by
  rw [← aux_eq_lem_3880]
  exact (sum_le_of_poly_coeff_lem_2 (C p) m fun i => (h.2 i).1).trans
    (mul_le_mul_of_nonneg_left (exp_le_lem_158 h) (Nat.cast_nonneg _))

theorem exp_le_of_poly_coeff_lem (M : AuxNs400 K δ Λ) (hδ : 1 ≤ δ) (e c k n : ℕ) (he : e ≤ δ)
    (hc : c ≤ 2 * δ ^ 4)
    (hk : k ≤ 2 * δ ^ 5) (hn : n ≤ 14 * δ ^ 8) (A : (𝓞 K)[X][X]) (hA : A.natDegree ≤ n)
    (hA' : ∀ j, (A.coeff j).natDegree ≤ n) :
    coeffSumDef_2 (auxDef_3067 M e c k A) ≤ Real.exp (3 * Λ + 100 * δ) * coeffSumDef_2 A := by
  obtain ⟨hg, hB, hΔ, hR⟩ := M.sized
  have hΛ : 0 ≤ Λ := (Real.log_nonneg (le_max_left _ _)).trans ((hR.2 0).2 0)
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = δ := ⟨_, rfl⟩
  have aux_sym_1538 : 1 ≤ d := by rw [hd]; exact_mod_cast hδ
  have aux_sym_6653 : 0 ≤ d := zero_le_one.trans aux_sym_1538
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (2 * d ^ 3 + 1) ^ 2 * Real.exp Λ := ⟨_, rfl⟩
  have h_step_8187 : 1 ≤ Q := by
    rw [hQ]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by nlinarith [one_le_pow₀ (n := 3) aux_sym_1538]))
      (Real.one_le_exp hΛ)
  have aux_sym_2965 : ∀ {P : (𝓞 K)[X][X]}, AuxNs302 P (2 * δ ^ 3) Λ → coeffSumDef_2 P ≤ Q := fun h => by
    have := exp_le_lem_158 h
    push_cast at this
    rwa [← hd, ← hQ] at this
  have h_step_44452 : ∀ {p : (𝓞 K)[X]}, AuxNs302 (C p) (2 * δ ^ 3) Λ → coeffSumDef_2 (C (derivative p)) ≤
      2 * d ^ 3 * Q :=
    fun h => by
      have := exp_le_lem_55 h
      push_cast at this
      rwa [← hd, ← hQ] at this
  have ha := aux_le_lem_2046 A
  have h_step_33566 := aux_sym_2965 hR
  have h_step_34023 := aux_sym_2965 hΔ
  have aux_sym_5718 := aux_sym_2965 hB
  have h_step_52956 := h_step_44452 hR
  have h_step_1477 := h_step_44452 hΔ
  have h_step_31719 : coeffSumDef_2 (aux_decl_803 M.g) ≤ 2 * d ^ 3 * Q := by
    have := (sum_le_of_poly_coeff_lem_2 M.g _ fun i => (hg.2 i).1).trans
      (mul_le_mul_of_nonneg_left (aux_sym_2965 hg) (Nat.cast_nonneg _))
    push_cast at this
    rwa [← hd] at this
  have aux_sym_7820 : coeffSumDef_2 (aux_decl_803 A) ≤ n * coeffSumDef_2 A := sum_le_of_poly_coeff_lem_2 A n hA'
  have h_step_7654 : coeffSumDef_2 (derivative A) ≤ n * coeffSumDef_2 A :=
    (poly_le_lem_151 A).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hA) ha)
  have be : coeffSumDef_2 (e : (𝓞 K)[X][X]) ≤ d :=
    (aux_le_lem_5595 e).trans (by rw [hd]; exact_mod_cast he)
  have aux_sym_10091 : coeffSumDef_2 (c : (𝓞 K)[X][X]) ≤ 2 * d ^ 4 :=
    (aux_le_lem_5595 c).trans (by rw [hd]; exact_mod_cast hc)
  have aux_sym_6869 : coeffSumDef_2 ((k + 1 : ℕ) : (𝓞 K)[X][X]) ≤ 2 * d ^ 5 + 1 :=
    (aux_le_lem_5595 _).trans (by rw [hd]; push_cast; exact_mod_cast Nat.add_le_add_right hk 1)
  have aux_sym_8874 : (n : ℝ) ≤ 14 * d ^ 8 := by rw [hd]; exact_mod_cast hn
  have hs := aux_le_lem_2046 (K := K)
  have step : coeffSumDef_2 (auxDef_3067 M e c k A) ≤ coeffSumDef_2 (e : (𝓞 K)[X][X]) * coeffSumDef_2 (C M.R) *
      (coeffSumDef_2 (C M.Δ) * coeffSumDef_2 (aux_decl_803 A) + coeffSumDef_2 (aux_decl_803 M.g) * coeffSumDef_2 M.B * coeffSumDef_2
          (derivative A) +
        coeffSumDef_2 ((k + 1 : ℕ) : (𝓞 K)[X][X]) * coeffSumDef_2 (C (derivative M.Δ)) * coeffSumDef_2 A) +
      coeffSumDef_2 (c : (𝓞 K)[X][X]) * coeffSumDef_2 (C (derivative M.R)) * coeffSumDef_2
          (C M.Δ) * coeffSumDef_2 A := by
    unfold auxDef_3067
    refine (aux_le_lem_2549 _ _).trans (add_le_add ?_ ?_)
    · refine (aux_le_lem_5221 _ _).trans (mul_le_mul (aux_le_lem_5221 _ _) ?_ (hs _)
        (mul_nonneg (hs _) (hs _)))
      refine (aux_le_lem_5797 _ _).trans (add_le_add ((aux_le_lem_5797 _ _).trans (add_le_add
        (aux_le_lem_5221 _ _) ((aux_le_lem_5221 _ _).trans
            (mul_le_mul_of_nonneg_right (aux_le_lem_5221 _ _)
        (hs _))))) ((aux_le_lem_5221 _ _).trans
            (mul_le_mul_of_nonneg_right (aux_le_lem_5221 _ _) (hs _))))
    · exact (aux_le_lem_5221 _ _).trans (mul_le_mul_of_nonneg_right ((aux_le_lem_5221 _ _).trans
        (mul_le_mul_of_nonneg_right (aux_le_lem_5221 _ _) (hs _))) (hs _))
  have aux_sym_7381 : coeffSumDef_2 (auxDef_3067 M e c k A) ≤ (d * Q * (Q * n + 2 * d ^ 3 * Q * Q * n +
      (2 * d ^ 5 + 1) * (2 * d ^ 3 * Q)) + 2 * d ^ 4 * (2 * d ^ 3 * Q) * Q) * coeffSumDef_2 A := by
    have h_step_17208 : 0 ≤ Q := zero_le_one.trans h_step_8187
    have h_step_6700 := mul_le_mul be h_step_33566 (hs _) aux_sym_6653
    have hX1 := mul_le_mul h_step_34023 aux_sym_7820 (hs _) h_step_17208
    have hX2 := mul_le_mul (mul_le_mul h_step_31719 aux_sym_5718 (hs _) (by positivity)) h_step_7654 (hs _) (by positivity)
    have h_step_31342 := mul_le_mul_of_nonneg_right (mul_le_mul aux_sym_6869 h_step_1477 (hs _) (by positivity)) ha
    have hY := mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul aux_sym_10091 h_step_52956 (hs _) (by positivity)) h_step_34023 (hs _)
      (by positivity)) ha
    refine step.trans (le_of_le_of_eq (add_le_add
        (mul_le_mul h_step_6700 (add_le_add (add_le_add hX1 hX2) h_step_31342)
      (add_nonneg (add_nonneg (mul_nonneg (hs _) (hs _))
          (mul_nonneg (mul_nonneg (hs _) (hs _)) (hs _)))
        (mul_nonneg (mul_nonneg (hs _) (hs _)) ha)) (by positivity)) hY) (by ring))
  have key : d * Q * (Q * n + 2 * d ^ 3 * Q * Q * n + (2 * d ^ 5 + 1) * (2 * d ^ 3 * Q)) +
      2 * d ^ 4 * (2 * d ^ 3 * Q) * Q ≤ 52 * d ^ 12 * Q ^ 3 := by
    have h_step_17208 : 0 ≤ Q := zero_le_one.trans h_step_8187
    have f1 : d ^ 9 * Q ^ 2 ≤ d ^ 12 * Q ^ 3 := mul_le_mul (pow_le_pow_right₀ aux_sym_1538 (by norm_num))
      (pow_le_pow_right₀ h_step_8187 (by norm_num)) (by positivity) (by positivity)
    have f2 : d ^ 4 * Q ^ 2 ≤ d ^ 12 * Q ^ 3 := mul_le_mul (pow_le_pow_right₀ aux_sym_1538 (by norm_num))
      (pow_le_pow_right₀ h_step_8187 (by norm_num)) (by positivity) (by positivity)
    have aux_sym_2616 : d ^ 7 * Q ^ 2 ≤ d ^ 12 * Q ^ 3 := mul_le_mul (pow_le_pow_right₀ aux_sym_1538 (by norm_num))
      (pow_le_pow_right₀ h_step_8187 (by norm_num)) (by positivity) (by positivity)
    have aux_sym_9157 := mul_le_mul_of_nonneg_left aux_sym_8874 (by positivity : (0 : ℝ) ≤ d * Q ^ 2)
    have aux_sym_3991 := mul_le_mul_of_nonneg_left aux_sym_8874 (by positivity : (0 : ℝ) ≤ d ^ 4 * Q ^ 3)
    nlinarith [f1, f2, aux_sym_2616, aux_sym_9157, aux_sym_3991]
  have aux_sym_4295 : 52 * d ^ 12 * Q ^ 3 ≤ Real.exp (3 * Λ + 100 * δ) := by
    have h3 : 2 * d ^ 3 + 1 ≤ 3 * d ^ 3 := by nlinarith [one_le_pow₀ (n := 3) aux_sym_1538]
    have hE : Real.exp (3 * Λ + 100 * d) = Real.exp Λ ^ 3 * Real.exp d ^ 100 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
    have aux_sym_4200 : d + 1 ≤ Real.exp d := by linarith [Real.add_one_le_exp d]
    have aux_sym_5406 : 37908 * d ^ 30 ≤ Real.exp d ^ 100 := by
      calc 37908 * d ^ 30 ≤ 2 ^ 70 * d ^ 30 := by gcongr; norm_num
        _ ≤ (d + 1) ^ 70 * (d + 1) ^ 30 := by gcongr <;> linarith
        _ = (d + 1) ^ 100 := by ring
        _ ≤ Real.exp d ^ 100 := by gcongr
    calc 52 * d ^ 12 * Q ^ 3 = 52 * d ^ 12 * (2 * d ^ 3 + 1) ^ 6 * Real.exp Λ ^ 3 := by
          rw [hQ]; ring
      _ ≤ 52 * d ^ 12 * (3 * d ^ 3) ^ 6 * Real.exp Λ ^ 3 := by gcongr
      _ = 37908 * d ^ 30 * Real.exp Λ ^ 3 := by ring
      _ ≤ Real.exp d ^ 100 * Real.exp Λ ^ 3 := by gcongr
      _ = Real.exp (3 * Λ + 100 * δ) := by rw [← hd, hE]; ring
  exact aux_sym_7381.trans (mul_le_mul_of_nonneg_right (key.trans aux_sym_4295) ha)

end aux_sym_4781.AuxNs4211
