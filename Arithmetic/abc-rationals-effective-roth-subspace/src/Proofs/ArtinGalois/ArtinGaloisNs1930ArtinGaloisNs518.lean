import Proofs.ArtinGalois.ArtinGaloisNs1930Deriv80
import Proofs.ArtinGalois.ArtinGaloisNs1930MvpolyPolySuppPart2

noncomputable section
namespace ExplicitBounds.ArtinGaloisNs1930
open Arithmetic2 Arithmetic2.PlaneModel
open NumberField Polynomial IntermediateField Module WithZero Arithmetic2.D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ}

private def ArtinGaloisNs518 (P : (𝓞 K)[X][X]) (d : ℕ) : Prop := ∀ i, (P.coeff i).natDegree ≤ d

omit [NumberField K] in
private lemma ArtinGaloisNs518.mono {P : (𝓞 K)[X][X]} {a b : ℕ} (h : ArtinGaloisNs518 P a) (hab : a ≤ b) :
    ArtinGaloisNs518 P b :=
  fun i => (h i).trans hab

omit [NumberField K] in
private lemma ArtinGaloisNs518.mul {P Q : (𝓞 K)[X][X]} {a b : ℕ} (hP : ArtinGaloisNs518 P a) (hQ : ArtinGaloisNs518 Q b) :
    ArtinGaloisNs518 (P * Q) (a + b) := fun j => by
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun x _ =>
    (natDegree_mul_le).trans (Nat.add_le_add (hP _) (hQ _))

omit [NumberField K] in
private lemma ArtinGaloisNs518.core_arithmetic_prop_lem_12 {P Q : (𝓞 K)[X][X]} {d : ℕ} (hP : ArtinGaloisNs518 P d) (hQ : ArtinGaloisNs518 Q d) :
    ArtinGaloisNs518 (P - Q) d := fun i => by
  rw [coeff_sub]
  exact (natDegree_sub_le _ _).trans (max_le (hP i) (hQ i))

omit [NumberField K] in
private lemma ArtinGaloisNs518.add {P Q : (𝓞 K)[X][X]} {d : ℕ} (hP : ArtinGaloisNs518 P d) (hQ : ArtinGaloisNs518 Q d) :
    ArtinGaloisNs518 (P + Q) d := fun i => by
  rw [coeff_add]
  exact (natDegree_add_le _ _).trans (max_le (hP i) (hQ i))

omit [NumberField K] in
private lemma coeff_eq_of_nat_deg_lem_42 {p : (𝓞 K)[X]} {d : ℕ} (h : p.natDegree ≤ d) : ArtinGaloisNs518 (C p) d :=
    fun i => by
  rw [coeff_C]
  split_ifs
  · exact h
  · simp

omit [NumberField K] in
private lemma deriv_coeff_nat_deg_eq_lem_2 (m : ℕ) : ArtinGaloisNs518 (m : (𝓞 K)[X][X]) 0 := by
  rw [← map_natCast C m]
  exact coeff_eq_of_nat_deg_lem_42 (natDegree_natCast m).le

omit [NumberField K] in
private lemma poly_deriv_supp_le_lem (P : (𝓞 K)[X][X]) (i : ℕ) : (derivDef_80 P).coeff i =
    derivative (P.coeff i) := by
  rw [derivDef_80, Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

omit [NumberField K] in
private lemma deriv_coeff_nat_deg_le_lem_8 (P : (𝓞 K)[X][X]) : (derivDef_80 P).natDegree ≤ P.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
    rw [poly_deriv_supp_le_lem, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hi), derivative_zero]

omit [NumberField K] in
private lemma ArtinGaloisNs518.derivDef_80 {P : (𝓞 K)[X][X]} {d : ℕ} (h : ArtinGaloisNs518 P d) : ArtinGaloisNs518 (derivDef_80 P) d :=
    fun i => by
  rw [poly_deriv_supp_le_lem]
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (h i))

omit [NumberField K] in
private lemma ArtinGaloisNs518.mvpoly_poly_deriv_mem_lem {P : (𝓞 K)[X][X]} {d : ℕ} (h : ArtinGaloisNs518 P d) :
    ArtinGaloisNs518 (derivative P) d := fun i => by
  rw [coeff_derivative, ← C_eq_natCast, ← C_1, ← map_add, mul_comm]
  exact (natDegree_C_mul_le _ _).trans (h _)

omit [NumberField K] in
private lemma deriv_coeff_nat_deg_le_lem (p : (𝓞 K)[X]) : derivDef_80 (C p) = C (derivative p) := by
  rw [derivDef_80, ← monomial_zero_left, sum_monomial_index _ _ (by simp)]
  simp

theorem coeff_nat_deg_le_lem_24 (M : ArtinGaloisNs80 K δ Λ) (e c k n : ℕ) (A : (𝓞 K)[X][X])
    (hA : A.natDegree ≤ n)
    (hA' : ∀ j, (A.coeff j).natDegree ≤ n) :
    (derivDef_42 M e c k A).natDegree ≤ n + 6 * δ ^ 3 ∧
      ∀ j, ((derivDef_42 M e c k A).coeff j).natDegree ≤ n + 6 * δ ^ 3 := by
  obtain ⟨hg, hB, hΔ, hR⟩ := M.sized
  have h_le_hyp_10234 : M.Δ.natDegree ≤ 2 * δ ^ 3 := by simpa using (hΔ.2 0).1
  have h_step_hyp_14068 : M.R.natDegree ≤ 2 * δ ^ 3 := by simpa using (hR.2 0).1
  have hδ : δ ≤ δ ^ 3 := by
    rcases Nat.eq_zero_or_pos δ with h | h
    · simp [h]
    · exact Nat.le_self_pow (by norm_num) δ
  generalize δ ^ 3 = D at hg hB hΔ hR h_le_hyp_10234 h_step_hyp_14068 hδ ⊢
  refine ⟨?_, fun j => ?_⟩
  · have t1 : (C M.Δ * derivDef_80 A).natDegree ≤ n + 6 * D :=
      (natDegree_mul_le_of_le (natDegree_C _).le ((deriv_coeff_nat_deg_le_lem_8 A).trans hA)).trans
          (by omega)
    have t2 : (derivDef_80 M.g * M.B * derivative A).natDegree ≤ n + 6 * D :=
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le
          ((deriv_coeff_nat_deg_le_lem_8 M.g).trans M.degree) hB.1)
        ((natDegree_derivative_le A).trans ((Nat.sub_le _ _).trans hA))).trans (by omega)
    have matrix_linear_le_lem_2088 : (((k + 1 : ℕ) : (𝓞 K)[X][X]) * C (derivative M.Δ) * A).natDegree ≤ n + 6 * D :=
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_natCast _).le (natDegree_C _).le)
        hA).trans (by omega)
    have matrix_linear_lt_lem_352 : (C M.Δ * derivDef_80 A - derivDef_80 M.g * M.B * derivative A -
        ((k + 1 : ℕ) : (𝓞 K)[X][X]) * C (derivative M.Δ) * A).natDegree ≤ n + 6 * D :=
      (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le t1 t2)) matrix_linear_le_lem_2088)
    unfold derivDef_42
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_natCast _).le
          (natDegree_C _).le) matrix_linear_lt_lem_352).trans (by omega)
    · exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_mul_le_of_le
          (natDegree_natCast _).le (natDegree_C _).le) (natDegree_C _).le) hA).trans (by omega)
  · have h_step_hyp_55504 : ArtinGaloisNs518 A n := hA'
    have hgi : ArtinGaloisNs518 (derivDef_80 M.g) (2 * D) := ArtinGaloisNs518.derivDef_80 fun i => (hg.2 i).1
    have hBi : ArtinGaloisNs518 M.B (2 * D) := fun i => (hB.2 i).1
    have h_integrable_hyp_56 : ArtinGaloisNs518 (C M.R) (2 * D) := coeff_eq_of_nat_deg_lem_42 h_step_hyp_14068
    have h_step_hyp_49594 : ArtinGaloisNs518 (C M.Δ) (2 * D) := coeff_eq_of_nat_deg_lem_42 h_le_hyp_10234
    have h_step_hyp_40836 : ArtinGaloisNs518 (C (derivative M.R)) (2 * D) :=
      coeff_eq_of_nat_deg_lem_42 ((natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans h_step_hyp_14068))
    have h_step_hyp_10094 : ArtinGaloisNs518 (C (derivative M.Δ)) (2 * D) :=
      coeff_eq_of_nat_deg_lem_42 ((natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans h_le_hyp_10234))
    have hX : ArtinGaloisNs518 (C M.Δ * derivDef_80 A - derivDef_80 M.g * M.B * derivative A -
        ((k + 1 : ℕ) : (𝓞 K)[X][X]) * C (derivative M.Δ) * A) (n + 4 * D) :=
      (((h_step_hyp_49594.mul h_step_hyp_55504.derivDef_80).mono (by omega)).core_arithmetic_prop_lem_12
          (((hgi.mul hBi).mul h_step_hyp_55504.mvpoly_poly_deriv_mem_lem).mono (by omega))).core_arithmetic_prop_lem_12
        ((((deriv_coeff_nat_deg_eq_lem_2 _).mul h_step_hyp_10094).mul h_step_hyp_55504).mono (by omega))
    have hK : ArtinGaloisNs518 (derivDef_42 M e c k A) (n + 6 * D) :=
      ((((deriv_coeff_nat_deg_eq_lem_2 e).mul h_integrable_hyp_56).mul hX).mono (by omega)).add
        (((((deriv_coeff_nat_deg_eq_lem_2 c).mul h_step_hyp_40836).mul h_step_hyp_49594).mul h_step_hyp_55504).mono (by omega))
    exact hK j

private lemma abs_le_lem_1272 (m : ℕ) : IsMvpolyPolySuppLePred4 (m : (𝓞 K)[X][X]) ≤ m := by
  induction m with
  | zero => simp [IsMvpolyPolySuppLePred4]
  | succ m ih =>
    have h1 : IsMvpolyPolySuppLePred4 (1 : (𝓞 K)[X][X]) ≤ 1 := by simpa using polynomial_rings_le_of_mvpoly_poly_lem_54 (0 : (𝓞 K)[X][X]) 0
    push_cast
    exact (polynomial_rings_le_of_mvpoly_poly_lem_38 _ _).trans (add_le_add ih h1)

private lemma mvpoly_poly_supp_le_lem_56 (P : (𝓞 K)[X][X]) : IsMvpolyPolySuppLePred4 (-P) = IsMvpolyPolySuppLePred4 P := by
  simp [IsMvpolyPolySuppLePred4, house]

private lemma deriv_exp_le_lem_2 (P Q : (𝓞 K)[X][X]) : IsMvpolyPolySuppLePred4 (P - Q) ≤ IsMvpolyPolySuppLePred4 P + IsMvpolyPolySuppLePred4 Q := by
  rw [sub_eq_add_neg, ← mvpoly_poly_supp_le_lem_56 Q]
  exact polynomial_rings_le_of_mvpoly_poly_lem_38 _ _

private lemma deriv_exp_le_lem {p : (𝓞 K)[X]} {m : ℕ} (h : Sized2 (C p) m Λ) :
    IsMvpolyPolySuppLePred4 (C (derivative p)) ≤ m * ((m + 1) ^ 2 * Real.exp Λ) := by
  rw [← deriv_coeff_nat_deg_le_lem]
  exact (deriv_le_of_coeff_nat_deg_lem_4 (C p) m fun i => (h.2 i).1).trans
    (mul_le_mul_of_nonneg_left (exp_le_lem_288 h) (Nat.cast_nonneg _))

theorem exp_le_of_coeff_nat_deg_lem (M : ArtinGaloisNs80 K δ Λ) (hδ : 1 ≤ δ) (e c k n : ℕ) (he : e ≤ δ)
    (hc : c ≤ 2 * δ ^ 4)
    (hk : k ≤ 2 * δ ^ 5) (hn : n ≤ 14 * δ ^ 8) (A : (𝓞 K)[X][X]) (hA : A.natDegree ≤ n)
    (hA' : ∀ j, (A.coeff j).natDegree ≤ n) :
    IsMvpolyPolySuppLePred4 (derivDef_42 M e c k A) ≤ Real.exp (3 * Λ + 100 * δ) * IsMvpolyPolySuppLePred4 A := by
  obtain ⟨hg, hB, hΔ, hR⟩ := M.sized
  have hΛ : 0 ≤ Λ := (Real.log_nonneg (le_max_left _ _)).trans ((hR.2 0).2 0)
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = δ := ⟨_, rfl⟩
  have core_arithmetic_eq_lem_3242 : 1 ≤ d := by rw [hd]; exact_mod_cast hδ
  have core_arithmetic_exists_lem_828 : 0 ≤ d := zero_le_one.trans core_arithmetic_eq_lem_3242
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (2 * d ^ 3 + 1) ^ 2 * Real.exp Λ := ⟨_, rfl⟩
  have h_step_hyp_9322 : 1 ≤ Q := by
    rw [hQ]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by nlinarith [one_le_pow₀ (n := 3) core_arithmetic_eq_lem_3242]))
      (Real.one_le_exp hΛ)
  have log_height_finrank_log_le_lem_8 : ∀ {P : (𝓞 K)[X][X]}, Sized2 P (2 * δ ^ 3) Λ → IsMvpolyPolySuppLePred4 P ≤ Q := fun h => by
    have := exp_le_lem_288 h
    push_cast at this
    rwa [← hd, ← hQ] at this
  have h_step_hyp_50222 : ∀ {p : (𝓞 K)[X]}, Sized2 (C p) (2 * δ ^ 3) Λ → IsMvpolyPolySuppLePred4 (C (derivative p)) ≤
      2 * d ^ 3 * Q :=
    fun h => by
      have := deriv_exp_le_lem h
      push_cast at this
      rwa [← hd, ← hQ] at this
  have ha := mvpoly_poly_supp_le_lem_44 A
  have h_le_hyp_9428 := log_height_finrank_log_le_lem_8 hR
  have h_step_hyp_38536 := log_height_finrank_log_le_lem_8 hΔ
  have core_arithmetic_le_lem_3520 := log_height_finrank_log_le_lem_8 hB
  have h_eq_hyp_9248 := h_step_hyp_50222 hR
  have h_eq_hyp_236 := h_step_hyp_50222 hΔ
  have h_step_hyp_35950 : IsMvpolyPolySuppLePred4 (derivDef_80 M.g) ≤ 2 * d ^ 3 * Q := by
    have := (deriv_le_of_coeff_nat_deg_lem_4 M.g _ fun i => (hg.2 i).1).trans
      (mul_le_mul_of_nonneg_left (log_height_finrank_log_le_lem_8 hg) (Nat.cast_nonneg _))
    push_cast at this
    rwa [← hd] at this
  have primePrimeDef_26 : IsMvpolyPolySuppLePred4 (derivDef_80 A) ≤ n * IsMvpolyPolySuppLePred4 A := deriv_le_of_coeff_nat_deg_lem_4 A n hA'
  have h_step_hyp_8712 : IsMvpolyPolySuppLePred4 (derivative A) ≤ n * IsMvpolyPolySuppLePred4 A :=
    (deriv_nat_deg_le_lem_4 A).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hA) ha)
  have be : IsMvpolyPolySuppLePred4 (e : (𝓞 K)[X][X]) ≤ d :=
    (abs_le_lem_1272 e).trans (by rw [hd]; exact_mod_cast he)
  have complexAnalyticDef_134 : IsMvpolyPolySuppLePred4 (c : (𝓞 K)[X][X]) ≤ 2 * d ^ 4 :=
    (abs_le_lem_1272 c).trans (by rw [hd]; exact_mod_cast hc)
  have matrixLinearDef_962 : IsMvpolyPolySuppLePred4 ((k + 1 : ℕ) : (𝓞 K)[X][X]) ≤ 2 * d ^ 5 + 1 :=
    (abs_le_lem_1272 _).trans (by rw [hd]; push_cast; exact_mod_cast Nat.add_le_add_right hk 1)
  have norm_iff_lem_82 : (n : ℝ) ≤ 14 * d ^ 8 := by rw [hd]; exact_mod_cast hn
  have hs := mvpoly_poly_supp_le_lem_44 (K := K)
  have step : IsMvpolyPolySuppLePred4 (derivDef_42 M e c k A) ≤ IsMvpolyPolySuppLePred4 (e : (𝓞 K)[X][X]) * IsMvpolyPolySuppLePred4 (C M.R) *
      (IsMvpolyPolySuppLePred4 (C M.Δ) * IsMvpolyPolySuppLePred4 (derivDef_80 A) + IsMvpolyPolySuppLePred4 (derivDef_80 M.g) * IsMvpolyPolySuppLePred4 M.B * IsMvpolyPolySuppLePred4
          (derivative A) +
        IsMvpolyPolySuppLePred4 ((k + 1 : ℕ) : (𝓞 K)[X][X]) * IsMvpolyPolySuppLePred4 (C (derivative M.Δ)) * IsMvpolyPolySuppLePred4 A) +
      IsMvpolyPolySuppLePred4 (c : (𝓞 K)[X][X]) * IsMvpolyPolySuppLePred4 (C (derivative M.R)) * IsMvpolyPolySuppLePred4
          (C M.Δ) * IsMvpolyPolySuppLePred4 A := by
    unfold derivDef_42
    refine (polynomial_rings_le_of_mvpoly_poly_lem_38 _ _).trans (add_le_add ?_ ?_)
    · refine (polynomial_rings_le_of_mvpoly_poly_lem_82 _ _).trans (mul_le_mul (polynomial_rings_le_of_mvpoly_poly_lem_82 _ _) ?_ (hs _)
        (mul_nonneg (hs _) (hs _)))
      refine (deriv_exp_le_lem_2 _ _).trans (add_le_add ((deriv_exp_le_lem_2 _ _).trans (add_le_add
        (polynomial_rings_le_of_mvpoly_poly_lem_82 _ _) ((polynomial_rings_le_of_mvpoly_poly_lem_82 _ _).trans
            (mul_le_mul_of_nonneg_right (polynomial_rings_le_of_mvpoly_poly_lem_82 _ _)
        (hs _))))) ((polynomial_rings_le_of_mvpoly_poly_lem_82 _ _).trans
            (mul_le_mul_of_nonneg_right (polynomial_rings_le_of_mvpoly_poly_lem_82 _ _) (hs _))))
    · exact (polynomial_rings_le_of_mvpoly_poly_lem_82 _ _).trans (mul_le_mul_of_nonneg_right ((polynomial_rings_le_of_mvpoly_poly_lem_82 _ _).trans
        (mul_le_mul_of_nonneg_right (polynomial_rings_le_of_mvpoly_poly_lem_82 _ _) (hs _))) (hs _))
  have core_arithmetic_prop_lem_2588 : IsMvpolyPolySuppLePred4 (derivDef_42 M e c k A) ≤ (d * Q * (Q * n + 2 * d ^ 3 * Q * Q * n +
      (2 * d ^ 5 + 1) * (2 * d ^ 3 * Q)) + 2 * d ^ 4 * (2 * d ^ 3 * Q) * Q) * IsMvpolyPolySuppLePred4 A := by
    have h_ne_zero_hyp_604 : 0 ≤ Q := zero_le_one.trans h_step_hyp_9322
    have h_le_hyp_1800 := mul_le_mul be h_le_hyp_9428 (hs _) core_arithmetic_exists_lem_828
    have hX1 := mul_le_mul h_step_hyp_38536 primePrimeDef_26 (hs _) h_ne_zero_hyp_604
    have hX2 := mul_le_mul (mul_le_mul h_step_hyp_35950 core_arithmetic_le_lem_3520 (hs _) (by positivity)) h_step_hyp_8712 (hs _) (by positivity)
    have h_le_hyp_8760 := mul_le_mul_of_nonneg_right (mul_le_mul matrixLinearDef_962 h_eq_hyp_236 (hs _) (by positivity)) ha
    have hY := mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul complexAnalyticDef_134 h_eq_hyp_9248 (hs _) (by positivity)) h_step_hyp_38536 (hs _)
      (by positivity)) ha
    refine step.trans (le_of_le_of_eq (add_le_add
        (mul_le_mul h_le_hyp_1800 (add_le_add (add_le_add hX1 hX2) h_le_hyp_8760)
      (add_nonneg (add_nonneg (mul_nonneg (hs _) (hs _))
          (mul_nonneg (mul_nonneg (hs _) (hs _)) (hs _)))
        (mul_nonneg (mul_nonneg (hs _) (hs _)) ha)) (by positivity)) hY) (by ring))
  have key : d * Q * (Q * n + 2 * d ^ 3 * Q * Q * n + (2 * d ^ 5 + 1) * (2 * d ^ 3 * Q)) +
      2 * d ^ 4 * (2 * d ^ 3 * Q) * Q ≤ 52 * d ^ 12 * Q ^ 3 := by
    have h_ne_zero_hyp_604 : 0 ≤ Q := zero_le_one.trans h_step_hyp_9322
    have f1 : d ^ 9 * Q ^ 2 ≤ d ^ 12 * Q ^ 3 := mul_le_mul (pow_le_pow_right₀ core_arithmetic_eq_lem_3242 (by norm_num))
      (pow_le_pow_right₀ h_step_hyp_9322 (by norm_num)) (by positivity) (by positivity)
    have f2 : d ^ 4 * Q ^ 2 ≤ d ^ 12 * Q ^ 3 := mul_le_mul (pow_le_pow_right₀ core_arithmetic_eq_lem_3242 (by norm_num))
      (pow_le_pow_right₀ h_step_hyp_9322 (by norm_num)) (by positivity) (by positivity)
    have linear_recurrence_eq_lem_228 : d ^ 7 * Q ^ 2 ≤ d ^ 12 * Q ^ 3 := mul_le_mul (pow_le_pow_right₀ core_arithmetic_eq_lem_3242 (by norm_num))
      (pow_le_pow_right₀ h_step_hyp_9322 (by norm_num)) (by positivity) (by positivity)
    have linear_recurrence_eq_lem_836 := mul_le_mul_of_nonneg_left norm_iff_lem_82 (by positivity : (0 : ℝ) ≤ d * Q ^ 2)
    have linear_recurrence_eq_lem_360 := mul_le_mul_of_nonneg_left norm_iff_lem_82 (by positivity : (0 : ℝ) ≤ d ^ 4 * Q ^ 3)
    nlinarith [f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360]
  have core_arithmetic_eq_of_matrix_lem_356 : 52 * d ^ 12 * Q ^ 3 ≤ Real.exp (3 * Λ + 100 * δ) := by
    have h3 : 2 * d ^ 3 + 1 ≤ 3 * d ^ 3 := by nlinarith [one_le_pow₀ (n := 3) core_arithmetic_eq_lem_3242]
    have hE : Real.exp (3 * Λ + 100 * d) = Real.exp Λ ^ 3 * Real.exp d ^ 100 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
    have matrix_linear_eq_lem_5150 : d + 1 ≤ Real.exp d := by linarith [Real.add_one_le_exp d]
    have deriv_coeff_nat_deg_le_lem_6 : 37908 * d ^ 30 ≤ Real.exp d ^ 100 := by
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
  exact core_arithmetic_prop_lem_2588.trans (mul_le_mul_of_nonneg_right (key.trans core_arithmetic_eq_of_matrix_lem_356) ha)

end ExplicitBounds.ArtinGaloisNs1930
