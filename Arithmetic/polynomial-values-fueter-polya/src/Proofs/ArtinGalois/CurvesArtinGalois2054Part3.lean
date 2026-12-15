module
public import Proofs.CombinatoricsGraph.CurvesArithCardNcardSum

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField AbcStatement Finset
open CombinatoricsGraphArithNs
namespace CombinatoricsGraphArithNs

section IsPolynomialRingsEqPred136
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

theorem artin_galois_prop_lem_2054 {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : CoreArithmeticNs42 F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : CoreArithmeticNs42 F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_step_hyp_16512, h_step_hyp_20170, h_mvpoly_poly_ne_zero_hyp, coreArithmeticDef_2274⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_step_hyp_16512.trans hg,
    fun i j => (h_step_hyp_20170 i j).trans hH, fun j => (h_mvpoly_poly_ne_zero_hyp j).trans hH, coreArithmeticDef_2274⟩

theorem coeff_lt_lem_8 (t y : K) (c : F) : CoreArithmeticNs42 F t y 0 (ht c) (algebraMap F K c) := by
  refine ⟨C (C c), 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_,
    by simp⟩
  · rw [coeff_C]
    split_ifs <;> simp
  · rw [coeff_C]
    split_ifs
    · rw [coeff_C]
      split_ifs
      · exact le_rfl
      · simp [log_height_le_lem_88]
    · simp [log_height_le_lem_88]
  · rw [coeff_one]
    split_ifs <;> simp [log_height_le_lem_88]

theorem artin_galois_exists_lem_984 (t y : K) : CoreArithmeticNs42 F t y 1 0 t := by
  refine ⟨C X, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_, by simp⟩
  · rw [coeff_C]
    split_ifs <;> simp
  · rw [coeff_C]
    split_ifs
    · rw [coeff_X]
      split_ifs <;> simp
    · simp
  · rw [coeff_one]
    split_ifs <;> simp

theorem artin_galois_le_of_coeff_lem_8 {F : Type} [Field F] [NumberField F] (n : ℕ) {p : F[X]}
    {CoreArithmeticNs2000 : ℝ} (h : ∀ j, ht (p.coeff j) ≤ CoreArithmeticNs2000) : IsCoeffNatDegLePred16 n p ≤ (n + 1) * CoreArithmeticNs2000 := by
  refine (coeff_prop_of_sum_lem n p).trans ?_
  calc ∑ i : Fin (n + 1), ht (p.coeff i) ≤ ∑ _i : Fin (n + 1), CoreArithmeticNs2000 :=
        Finset.sum_le_sum fun i _ => h i
    _ = (n + 1) * CoreArithmeticNs2000 := by simp

theorem log_le_lem_922 {a b L : ℕ} (ha : a ≤ L) (hb : b ≤ L) :
    Real.log ((a * b : ℕ)) ≤ 2 * Real.log (L : ℕ) := by
  rcases Nat.eq_zero_or_pos (a * b) with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    have := Real.log_natCast_nonneg L
    linarith
  · have h2 : a * b ≤ L ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul ha hb
    have h3 : Real.log ((L : ℝ) ^ 2) = 2 * Real.log (L : ℝ) := by
      rw [Real.log_pow]; norm_num
    rw [← h3]
    apply Real.log_le_log (by exact_mod_cast h)
    exact_mod_cast h2

theorem artin_galois_le_lem_3736 {c g H Hc MatrixLinearNs1324 : ℝ} (hc : 0 ≤ c) (hg : 1 ≤ g) (hH : 0 ≤ H)
    (h_ne_zero_hyp_124 : 0 ≤ Hc) (hL : 0 ≤ MatrixLinearNs1324) :
    2 * Hc + (c * ((g + 1) * H) + c * (2 * MatrixLinearNs1324)) + 2 * MatrixLinearNs1324 ≤
        (c + 1) * ((g + 1) * (Hc + (c + 1) * H) + 2 * (c + 2) * MatrixLinearNs1324) ∧
      c * ((g + 1) * Hc + c * ((g + 1) * H) + (g + 1) * H + (c + 2) * (2 * MatrixLinearNs1324)) + c * (2 * MatrixLinearNs1324) ≤
        (c + 1) * ((g + 1) * (Hc + (c + 1) * H) + 2 * (c + 2) * MatrixLinearNs1324) := by
  have hcg : 0 ≤ c * g := mul_nonneg hc (by linarith)
  have h_le_hyp_6738 : 0 ≤ (g + 1) * H := mul_nonneg (by linarith) hH
  constructor
  · have e : (c + 1) * ((g + 1) * (Hc + (c + 1) * H) + 2 * (c + 2) * MatrixLinearNs1324) -
        (2 * Hc + (c * ((g + 1) * H) + c * (2 * MatrixLinearNs1324)) + 2 * MatrixLinearNs1324) =
        Hc * (c * g + c + (g - 1)) + (g + 1) * H * (c ^ 2 + c + 1) + 2 * (c + 1) ^ 2 * MatrixLinearNs1324 := by
      ring
    have t1 : 0 ≤ Hc * (c * g + c + (g - 1)) := mul_nonneg h_ne_zero_hyp_124 (by linarith)
    have t2 : 0 ≤ (g + 1) * H * (c ^ 2 + c + 1) :=
      mul_nonneg h_le_hyp_6738 (add_nonneg (add_nonneg (sq_nonneg c) hc) zero_le_one)
    have matrix_linear_le_lem_2088 : 0 ≤ 2 * (c + 1) ^ 2 * MatrixLinearNs1324 := mul_nonneg (by positivity) hL
    linarith
  · have e : (c + 1) * ((g + 1) * (Hc + (c + 1) * H) + 2 * (c + 2) * MatrixLinearNs1324) -
        (c * ((g + 1) * Hc + c * ((g + 1) * H) + (g + 1) * H + (c + 2) * (2 * MatrixLinearNs1324)) + c * (2 * MatrixLinearNs1324)) =
        (g + 1) * Hc + (c + 1) * ((g + 1) * H) + 4 * MatrixLinearNs1324 := by
      ring
    have t1 : 0 ≤ (g + 1) * Hc := mul_nonneg (by linarith) h_ne_zero_hyp_124
    have t2 : 0 ≤ (c + 1) * ((g + 1) * H) := mul_nonneg (by linarith) h_le_hyp_6738
    linarith

theorem card_prop_of_coeff_nat_deg_lem {ι : Type} [Fintype ι] {t y : K}
    (matrix_linear_mem_lem_1702 : Transcendental F t) {g : ℕ} (hg : 1 ≤ g) {H Hc : ℝ} (hH : 0 ≤ H) (h_ne_zero_hyp_124 : 0 ≤ Hc)
    (f : ι → K) (hf : ∀ l, CoreArithmeticNs42 F t y g H (f l)) (P : ι → F[X]) (hP : ∀ l, (P l).natDegree ≤ g)
    (h_step_hyp_40060 : ∀ l j, ht ((P l).coeff j) ≤ Hc) (E : F[X]) (h_step_hyp_4904 : E ≠ 0) (hE : E.natDegree ≤ 1)
    (h_ideal_hyp_78 : ∀ j, ht (E.coeff j) ≤ Hc) :
    CoreArithmeticNs42 F t y ((Fintype.card ι + 2) * g + 1)
      ((Fintype.card ι + 1) * ((g + 1) * (Hc + (Fintype.card ι + 1) * H) +
        2 * (Fintype.card ι + 2) * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ))))
      ((∑ l, aeval t (P l) * f l) / aeval t E) := by
  classical
  choose A B hB hA h_step_hyp_16512 h_step_hyp_20170 h_mvpoly_poly_ne_zero_hyp coreArithmeticDef_2274 using hf
  obtain ⟨Q, hQ⟩ : ∃ Q : ι → F[X], Q = fun l => ∏ l', if l' = l then (1 : F[X]) else B l' :=
    ⟨_, rfl⟩
  have h_step_hyp_35400 : aeval t E ≠ 0 := fun h => matrix_linear_mem_lem_1702 ⟨E, h_step_hyp_4904, h⟩
  have hcard : (Finset.univ : Finset ι).card = Fintype.card ι := Finset.card_univ
  have h_step_hyp_18422 : ∀ l, Q l * B l = ∏ l', B l' := by
    intro l
    have h1 : B l = ∏ l', if l' = l then B l' else 1 := by simp
    rw [hQ, h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l' _ => ?_
    split_ifs with h <;> simp [h]
  have h_step_hyp_19510 : ∀ l, (Q l).natDegree ≤ Fintype.card ι * g := by
    intro l
    rw [hQ]
    exact (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ g fun l' _ => by
      split_ifs <;> simp [h_step_hyp_16512]).trans (by simp))
  have h_card_nat_deg_le_hyp : (∏ l', B l').natDegree ≤ Fintype.card ι * g :=
    (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ g fun l' _ => h_step_hyp_16512 l').trans
      (by simp))
  have h_step_hyp_40776 : ∀ i, (∑ l, C (P l * Q l) * A l).coeff i = ∑ l, P l * Q l * (A l).coeff i := by
    intro i
    rw [finsetSum_coeff]
    simp only [coeff_C_mul]
  have h_step_hyp_61428 : ∀ i l, (P l * Q l * (A l).coeff i).natDegree ≤ g + Fintype.card ι * g + g :=
    fun i l => natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans
      (add_le_add (hP l) (h_step_hyp_19510 l))) ((hA l).2 i))
  have hpQ : ∀ l, IsCoeffNatDegLePred16 (Fintype.card ι * g) (Q l) ≤ Fintype.card ι * ((g + 1) * H) +
      Fintype.card ι * Real.log (((Fintype.card ι * g + 2) * (g + 2) : ℕ)) := by
    intro l
    have h := log_card_le_of_nat_deg_lem Finset.univ (fun l' => if l' = l then (1 : F[X]) else B l') g
      (fun l' _ => by split_ifs <;> simp [h_step_hyp_16512])
    rw [hcard] at h
    have h2 : ∑ l' ∈ Finset.univ, IsCoeffNatDegLePred16 g (if l' = l then (1 : F[X]) else B l') ≤
        ∑ _l' ∈ (Finset.univ : Finset ι), (g + 1) * H := by
      refine Finset.sum_le_sum fun l' _ => ?_
      split_ifs
      · exact artin_galois_le_of_coeff_lem_8 g fun j => by rw [coeff_one]; split_ifs <;> simp [hH]
      · exact artin_galois_le_of_coeff_lem_8 g (h_mvpoly_poly_ne_zero_hyp l')
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at h2
    rw [hQ]
    beta_reduce at h ⊢
    linarith
  refine ⟨∑ l, C (P l * Q l) * A l, E * ∏ l, B l,
    mul_ne_zero h_step_hyp_4904 (Finset.prod_ne_zero_iff.mpr fun l _ => hB l), ⟨?_, fun i => ?_⟩, ?_,
    fun i j => ?_, fun j => ?_, ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun l _ =>
      (natDegree_C_mul_le _ _).trans ((hA l).1.trans (by nlinarith))
  · rw [h_step_hyp_40776 i]
    exact natDegree_sum_le_of_forall_le _ _ fun l _ => (h_step_hyp_61428 i l).trans (by nlinarith)
  · exact natDegree_mul_le.trans (by nlinarith)
  · rw [h_step_hyp_40776 i]
    have h_card_coeff_le_hyp : (∑ l, P l * Q l * (A l).coeff i).natDegree ≤ g + Fintype.card ι * g + g :=
      natDegree_sum_le_of_forall_le _ _ fun l _ => h_step_hyp_61428 i l
    have h1 := coeff_le_of_nat_deg_lem_14 h_card_coeff_le_hyp j
    have h2 := log_card_sum_le_lem_30 Finset.univ (fun l => P l * Q l * (A l).coeff i)
      (g + Fintype.card ι * g + g)
    rw [hcard] at h2
    have h_step_hyp_54720 := Real.log_natCast_nonneg ((Fintype.card ι + 2) * g + 2)
    have abelianHeightsDef_64 : Real.log (((g + Fintype.card ι * g + 2) * (g + 2) : ℕ)) ≤
        2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)) :=
      log_le_lem_922 (by nlinarith) (by nlinarith)
    have h_le_hyp_10052 : Real.log (((g + 2) * (Fintype.card ι * g + 2) : ℕ)) ≤
        2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)) :=
      log_le_lem_922 (by nlinarith) (by nlinarith)
    have h_log_hyp_48 : Real.log (((Fintype.card ι * g + 2) * (g + 2) : ℕ)) ≤
        2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)) :=
      log_le_lem_922 (by nlinarith) (by nlinarith)
    have idealNormIdealDiscrDef_2 : Real.log (((g + Fintype.card ι * g + g + 2) * (g + Fintype.card ι * g + g + 2) : ℕ)) ≤
        2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)) :=
      log_le_lem_922 (by nlinarith) (by nlinarith)
    have hc0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have h_abs_hyp_36 : ∀ l, IsCoeffNatDegLePred16 (g + Fintype.card ι * g + g) (P l * Q l * (A l).coeff i) ≤
        (g + 1) * Hc + Fintype.card ι * ((g + 1) * H) + (g + 1) * H +
          (Fintype.card ι + 2) * (2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ))) := by
      intro l
      have m1 := log_le_of_nat_deg_lem (natDegree_mul_le.trans (add_le_add (hP l) (h_step_hyp_19510 l)))
        ((hA l).2 i)
      have log_sum_prod_exists_lem := log_le_of_nat_deg_lem (hP l) (h_step_hyp_19510 l)
      have q := hpQ l
      have p1 := artin_galois_le_of_coeff_lem_8 g (h_step_hyp_40060 l)
      have a1 := artin_galois_le_of_coeff_lem_8 g (fun j => h_step_hyp_20170 l i j)
      have h_eq_hyp_8778 := mul_le_mul_of_nonneg_left h_log_hyp_48 hc0
      linarith
    have hs : ∑ l ∈ Finset.univ, IsCoeffNatDegLePred16 (g + Fintype.card ι * g + g) (P l * Q l * (A l).coeff i) ≤
        ∑ _l ∈ (Finset.univ : Finset ι), ((g + 1) * Hc + Fintype.card ι * ((g + 1) * H) +
          (g + 1) * H + (Fintype.card ι + 2) * (2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)))) :=
      Finset.sum_le_sum fun l _ => h_abs_hyp_36 l
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at hs
    have h_eq_hyp_8948 := mul_le_mul_of_nonneg_left idealNormIdealDiscrDef_2 hc0
    have hb := (artin_galois_le_lem_3736 (c := (Fintype.card ι : ℝ)) (g := (g : ℝ)) hc0
      (by exact_mod_cast hg) hH h_ne_zero_hyp_124 h_step_hyp_54720).2
    linarith
  · have hN : (E * ∏ l', B l').natDegree ≤ 1 + Fintype.card ι * g :=
      natDegree_mul_le.trans (add_le_add hE h_card_nat_deg_le_hyp)
    have h1 := coeff_le_of_nat_deg_lem_14 hN j
    have h2 := log_le_of_nat_deg_lem hE h_card_nat_deg_le_hyp
    have h3 := log_card_le_of_nat_deg_lem Finset.univ B g (fun l _ => h_step_hyp_16512 l)
    rw [hcard] at h3
    have h4 : ∑ l ∈ Finset.univ, IsCoeffNatDegLePred16 g (B l) ≤ ∑ _l ∈ (Finset.univ : Finset ι), (g + 1) * H :=
      Finset.sum_le_sum fun l _ => artin_galois_le_of_coeff_lem_8 g (h_mvpoly_poly_ne_zero_hyp l)
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at h4
    have h5 := artin_galois_le_of_coeff_lem_8 1 h_ideal_hyp_78
    norm_num at h5
    have h_step_hyp_54720 := Real.log_natCast_nonneg ((Fintype.card ι + 2) * g + 2)
    have l1 : Real.log (((1 + 2) * (Fintype.card ι * g + 2) : ℕ)) ≤
        2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)) :=
      log_le_lem_922 (by nlinarith) (by nlinarith)
    have sqrtNormIntegralDef : Real.log (((Fintype.card ι * g + 2) * (g + 2) : ℕ)) ≤
        2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)) :=
      log_le_lem_922 (by nlinarith) (by nlinarith)
    have hc0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have core_arithmetic_le_lem_1308 := mul_le_mul_of_nonneg_left sqrtNormIntegralDef hc0
    have hb := (artin_galois_le_lem_3736 (c := (Fintype.card ι : ℝ)) (g := (g : ℝ)) hc0
      (by exact_mod_cast hg) hH h_ne_zero_hyp_124 h_step_hyp_54720).1
    linarith
  · have key : ∀ l, aeval t (P l * Q l) * (aeval t (B l) * f l) =
        aeval t (∏ l', B l') * (aeval t (P l) * f l) := by
      intro l
      rw [← h_step_hyp_18422 l]
      simp only [map_mul]
      ring
    rw [eval₂_finsetSum]
    simp only [eval₂_mul, eval₂_C]
    simp only [← coreArithmeticDef_2274]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    simp only [key]
    rw [← Finset.mul_sum, map_mul]
    field_simp

theorem coeff_le_lem_14 {F : Type} [Field F] [NumberField F] {p : F[X]} {H : ℝ}
    (hH : 0 ≤ H) (hp : ∀ j, ht (p.coeff j) ≤ H) (j : ℕ) : ht ((X * p).coeff j) ≤ H := by
  cases j with
  | zero => simpa [coeff_X_mul_zero] using hH
  | succ n => rw [coeff_X_mul]; exact hp n

theorem log_coeff_le_of_nat_deg_lem {F : Type} [Field F] [NumberField F] {E p : F[X]}
    {H MatrixLinearNs2648 : ℝ} (hH : 0 ≤ H) (hE : E.natDegree ≤ 1) (h_ideal_hyp_78 : ∀ j, ht (E.coeff j) ≤ MatrixLinearNs2648)
    (hp : ∀ j, ht (p.coeff j) ≤ H) (j : ℕ) :
    ht ((E * p).coeff j) ≤ 2 * (H + MatrixLinearNs2648) + Real.log 2 := by
  have h_le_hyp_11748 := Polynomial.eq_X_add_C_of_natDegree_le_one hE
  have h2 : (C (E.coeff 1) * X + C (E.coeff 0)) * p = C (E.coeff 1) * (X * p) + C (E.coeff 0) * p := by
    ring
  rw [h_le_hyp_11748, h2, coeff_add, coeff_C_mul, coeff_C_mul]
  have h3 := log_le_lem_156 (E.coeff 1 * (X * p).coeff j) (E.coeff 0 * p.coeff j)
  have h4 := log_height_le_lem_132 (E.coeff 1) ((X * p).coeff j)
  have h5 := log_height_le_lem_132 (E.coeff 0) (p.coeff j)
  have core_arithmetic_eq_lem_23628 := coeff_le_lem_14 hH hp j
  linarith [h_ideal_hyp_78 0, h_ideal_hyp_78 1, hp j]

theorem log_prop_of_coeff_nat_deg_lem {t y f₀ : K} (matrix_linear_mem_lem_1702 : Transcendental F t) {g : ℕ} {H MatrixLinearNs2648 : ℝ}
    (hH : 0 ≤ H) (h_mem_hyp_2294 : 0 ≤ MatrixLinearNs2648) (hf : CoreArithmeticNs42 F t y g H f₀) (c : F) (E : F[X]) (h_step_hyp_4904 : E ≠ 0)
    (hE : E.natDegree ≤ 1) (h_ideal_hyp_78 : ∀ j, ht (E.coeff j) ≤ MatrixLinearNs2648) :
    CoreArithmeticNs42 F t y (g + 1) (2 * (H + MatrixLinearNs2648) + ht c + Real.log 2) (algebraMap F K c * f₀ / aeval t E) := by
  obtain ⟨A, B, hB, hA, h_step_hyp_16512, h_step_hyp_20170, h_mvpoly_poly_ne_zero_hyp, coreArithmeticDef_2274⟩ := hf
  have h_step_hyp_35400 : aeval t E ≠ 0 := fun h => matrix_linear_mem_lem_1702 ⟨E, h_step_hyp_4904, h⟩
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hc := log_height_le_lem_88 c
  refine ⟨C (C c) * A, E * B, mul_ne_zero h_step_hyp_4904 hB, ⟨?_, fun i => ?_⟩, ?_, fun i j => ?_,
    fun j => ?_, ?_⟩
  · exact (natDegree_C_mul_le _ _).trans (hA.1.trans (Nat.le_succ g))
  · rw [coeff_C_mul]
    exact (natDegree_C_mul_le _ _).trans ((hA.2 i).trans (Nat.le_succ _))
  · exact natDegree_mul_le.trans (by omega)
  · rw [coeff_C_mul, coeff_C_mul]
    have := log_height_le_lem_132 c ((A.coeff i).coeff j)
    linarith [h_step_hyp_20170 i j]
  · have := log_coeff_le_of_nat_deg_lem hH hE h_ideal_hyp_78 h_mvpoly_poly_ne_zero_hyp j
    linarith
  · rw [eval₂_mul, eval₂_C, ← coreArithmeticDef_2274, map_mul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
    field_simp

end IsPolynomialRingsEqPred136

end CombinatoricsGraphArithNs
end Corollaries.Curves
