module

public import Proofs.PolynomialRings.RationalValuesDefsNoRatPairing

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.RationalValues
open Polynomial Filter Topology

namespace WittSubspaceNs154

theorem witt_subspace_eq_lem_996 {A : Type} [CommRing A] [Algebra ℚ A] (x y : A) (p : BinaryPolynomial) :
    aevalAeval x y p = (p.map (aeval x).toRingHom).eval y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, Polynomial.map_add, eval_add]
  | monomial n a => simp [eval_map, aeval_def]

theorem deriv_eq_lem_262 {A B : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (φ : A →ₐ[ℚ] B) (x y : A) (p : BinaryPolynomial) : φ (aevalAeval x y p) = aevalAeval (φ x) (φ y) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | monomial n a => simp [aeval_algHom_apply]

theorem coeff_sum_mem_lem_44 (R : BinaryPolynomial) (s y : ℂ) :
    aevalAeval s y R = ∑ k ∈ Finset.range (R.natDegree + 1), aeval s (R.coeff k) * y ^ k := by
  rw [witt_subspace_eq_lem_996, eval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le)]
  simp [coeff_map]

theorem poly_eq_of_cont_lem_2 (R : BinaryPolynomial) : Continuous fun t : ℂ × ℂ => aevalAeval t.1 t.2 R :=
  (continuous_finsetSum _ fun k _ =>
    ((Polynomial.continuous_aeval _).comp continuous_fst).mul (continuous_snd.pow k)).congr
    fun t => (coeff_sum_mem_lem_44 R t.1 t.2).symm

def MatrixLinearNs108 (R : BinaryPolynomial) (s y y' : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (R.natDegree + 1),
    aeval s (R.coeff k) * ∑ j ∈ Finset.range k, y' ^ j * y ^ (k - 1 - j)

theorem combinatorics_graph_eq_lem_5414 (R : BinaryPolynomial) (s y y' : ℂ) :
    aevalAeval s y' R - aevalAeval s y R = MatrixLinearNs108 R s y y' * (y' - y) := by
  rw [coeff_sum_mem_lem_44, coeff_sum_mem_lem_44, MatrixLinearNs108, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc, geom_sum₂_mul, mul_sub]

theorem poly_eq_of_cont_lem (R : BinaryPolynomial) : Continuous fun t : ℂ × ℂ × ℂ => MatrixLinearNs108 R t.1 t.2.1 t.2.2 :=
  continuous_finsetSum _ fun _ _ => ((Polynomial.continuous_aeval _).comp continuous_fst).mul
    (continuous_finsetSum _ fun j _ => (continuous_snd.snd.pow j).mul (continuous_snd.fst.pow _))

def abs_le_lem_6 (R : BinaryPolynomial) : ℂ[X] := R.map (aeval (0 : ℂ)).toRingHom

theorem combinatorics_graph_eq_lem_3090 (R : BinaryPolynomial) (y : ℂ) : (abs_le_lem_6 R).eval y = aevalAeval 0 y R :=
  (witt_subspace_eq_lem_996 0 y R).symm

theorem convex_measure_prop_lem_290 (R : BinaryPolynomial) : abs_le_lem_6 R = (R.map (evalRingHom 0)).map (algebraMap ℚ ℂ) := by
  rw [abs_le_lem_6, Polynomial.map_map]
  congr 1
  ext <;> simp

theorem nat_deg_eq_lem_8 {R : BinaryPolynomial} (hR : R.Monic) : (abs_le_lem_6 R).Monic := hR.map _

theorem deriv_nat_deg_eq_lem_20 {R : BinaryPolynomial} (hR : R.Monic) : (abs_le_lem_6 R).natDegree = R.natDegree :=
  hR.natDegree_map _

theorem deriv_nat_deg_sum_le_lem (R : BinaryPolynomial) (a : ℂ) : MatrixLinearNs108 R 0 a a = (abs_le_lem_6 R).derivative.eval a := by
  rw [derivative_eval, sum_over_range' (abs_le_lem_6 R) (fun n => by simp) (R.natDegree + 1)
    (Nat.lt_succ_of_le (natDegree_map_le : (abs_le_lem_6 R).natDegree ≤ R.natDegree)), MatrixLinearNs108]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : ∑ j ∈ Finset.range k, a ^ j * a ^ (k - 1 - j) = k * a ^ (k - 1) := by
    rw [Finset.sum_congr rfl fun j hj => (by
      rw [← pow_add, show j + (k - 1 - j) = k - 1 by have := Finset.mem_range.mp hj; omega] :
        a ^ j * a ^ (k - 1 - j) = a ^ (k - 1))]
    simp
  rw [h, abs_le_lem_6, coeff_map]
  simp [mul_assoc]

theorem deriv_ne_zero_lem_46 {R : BinaryPolynomial} (hsep : (abs_le_lem_6 R).Separable) {a : ℂ}
    (ha : (abs_le_lem_6 R).IsRoot a) : (abs_le_lem_6 R).derivative.eval a ≠ 0 := by
  simpa using hsep.aeval_derivative_ne_zero (x := a) (by simpa using ha)

theorem convex_measure_prop_lem_20 {R : BinaryPolynomial} (hR : R.Monic) {a : ℂ} (h0 : (abs_le_lem_6 R).eval a = 0)
    (h1 : (abs_le_lem_6 R).derivative.eval a ≠ 0) :
    ∃ η : PowerSeries ℂ, aevalAeval PowerSeries.X η R = 0 ∧ PowerSeries.constantCoeff η = a := by
  set f := R.map (aeval (PowerSeries.X : PowerSeries ℂ)).toRingHom
  have hc : (PowerSeries.constantCoeff : PowerSeries ℂ →+* ℂ).comp
      (aeval (R := ℚ) (PowerSeries.X : PowerSeries ℂ)).toRingHom =
        (aeval (R := ℚ) (0 : ℂ)).toRingHom := by
    ext <;> simp
  have hf : f.map PowerSeries.constantCoeff = abs_le_lem_6 R := by
    rw [Polynomial.map_map, hc]
    rfl
  have key : ∀ p : (PowerSeries ℂ)[X], PowerSeries.constantCoeff (p.eval (PowerSeries.C a)) =
      (p.map PowerSeries.constantCoeff).eval a := fun p => by
    simpa using (eval_map_apply (p := p) PowerSeries.constantCoeff (PowerSeries.C a)).symm
  obtain ⟨η, witt_subspace_prop_of_mvpoly_poly_lem_138, hmem⟩ := HenselianRing.is_henselian (I := Ideal.span {PowerSeries.X}) f
    (hR.map _) (PowerSeries.C a)
    (by rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, key, hf, h0])
    ((PowerSeries.isUnit_iff_constantCoeff.mpr (by
      rw [key, ← derivative_map, hf]
      exact h1.isUnit)).map _)
  refine ⟨η, by rw [witt_subspace_eq_lem_996]; exact witt_subspace_prop_of_mvpoly_poly_lem_138, ?_⟩
  rwa [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C,
    sub_eq_zero] at hmem

theorem combinatorics_graph_eq_lem_1420 {R : BinaryPolynomial} {η : PowerSeries ℂ} (hη : aevalAeval PowerSeries.X η R = 0)
    (M : ℕ) : ∃ H : ℂ[X], ∀ s : ℂ,
      aevalAeval s ((PowerSeries.trunc M η).eval s) R = s ^ M * H.eval s := by
  have hG : X ^ M ∣ (aevalAeval (X : ℂ[X]) (PowerSeries.trunc M η) R : ℂ[X]) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro k hk
    rw [← Polynomial.coeff_coe]
    have e := deriv_eq_lem_262 ((Polynomial.coeToPowerSeries.algHom ℂ).restrictScalars ℚ)
        X (PowerSeries.trunc M η) R
    simp only [AlgHom.coe_restrictScalars', Polynomial.coeToPowerSeries.algHom_apply,
      Algebra.algebraMap_self, PowerSeries.map_id, Polynomial.coe_X, id] at e
    have hdvd : (PowerSeries.X : PowerSeries ℂ) ^ M ∣
        ((aevalAeval (X : ℂ[X]) (PowerSeries.trunc M η) R : ℂ[X]) : PowerSeries ℂ) := by
      rw [e, ← sub_zero (aevalAeval _ _ R), ← hη, witt_subspace_eq_lem_996, witt_subspace_eq_lem_996]
      refine dvd_trans ?_ (sub_dvd_eval_sub _ _ _)
      rw [PowerSeries.X_pow_dvd_iff]
      intro m hm
      simp [PowerSeries.coeff_trunc, hm]
    exact PowerSeries.X_pow_dvd_iff.mp hdvd k hk
  obtain ⟨H, hH⟩ := hG
  refine ⟨H, fun s => ?_⟩
  have h := deriv_eq_lem_262 ((Polynomial.aeval s).restrictScalars ℚ) X (PowerSeries.trunc M η) R
  simp only [AlgHom.coe_restrictScalars', aeval_X, coe_aeval_eq_eval] at h
  rw [← h, hH, eval_mul, eval_pow, eval_X]

theorem norm_exists_lem_148 {R : BinaryPolynomial} (hR : R.Monic) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s θ : ℂ, ‖s‖ ≤ 1 → aevalAeval s θ R = 0 → ‖θ‖ ≤ K := by
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (f := fun s => ∑ k ∈ Finset.range R.natDegree, ‖aeval s (R.coeff k)‖)
    (continuous_finsetSum _ fun _ _ => (Polynomial.continuous_aeval _).norm).continuousOn
  refine ⟨max 1 L, zero_le_one.trans (le_max_left _ _), fun s θ hs hθ => ?_⟩
  rw [coeff_sum_mem_lem_44, Finset.sum_range_succ, hR.coeff_natDegree, map_one, one_mul] at hθ
  by_contra hlt
  push Not at hlt
  have h1 : 1 < ‖θ‖ := (le_max_left _ _).trans_lt hlt
  have hL' : ∑ k ∈ Finset.range R.natDegree, ‖aeval s (R.coeff k)‖ ≤ L := by
    have := hL s (mem_closedBall_zero_iff.mpr hs)
    rwa [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at this
  rcases Nat.eq_zero_or_pos R.natDegree with hd | hd
  · simp [hd] at hθ
  have deriv_coeff_nat_deg_le_lem_6 : ‖θ‖ ^ R.natDegree ≤ L * ‖θ‖ ^ (R.natDegree - 1) := calc
    ‖θ‖ ^ R.natDegree = ‖∑ k ∈ Finset.range R.natDegree, aeval s (R.coeff k) * θ ^ k‖ := by
      rw [← norm_pow, eq_neg_of_add_eq_zero_right hθ, norm_neg]
    _ ≤ ∑ k ∈ Finset.range R.natDegree, ‖aeval s (R.coeff k)‖ * ‖θ‖ ^ k :=
      (norm_sum_le _ _).trans (le_of_eq (by simp [norm_pow]))
    _ ≤ ∑ k ∈ Finset.range R.natDegree, ‖aeval s (R.coeff k)‖ * ‖θ‖ ^ (R.natDegree - 1) :=
      Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ h1.le (by have := Finset.mem_range.mp hk; omega)) (norm_nonneg _)
    _ ≤ L * ‖θ‖ ^ (R.natDegree - 1) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hL' (by positivity)
  rw [← Nat.sub_add_cancel hd, pow_succ', Nat.add_sub_cancel] at deriv_coeff_nat_deg_le_lem_6
  exact (not_lt.mpr (le_of_mul_le_mul_right deriv_coeff_nat_deg_le_lem_6 (by positivity))) ((le_max_right _ _).trans_lt hlt)

theorem norm_exists_of_mvpoly_poly_lem_12 {R : BinaryPolynomial} (hR : R.Monic) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ > 0, ∀ s θ : ℂ, ‖s‖ < σ → aevalAeval s θ R = 0 → ∃ a ∈ (abs_le_lem_6 R).roots, ‖θ - a‖ < ε := by
  obtain ⟨K, -, hK⟩ := norm_exists_lem_148 hR
  have hU := ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) K)
    ).uniformContinuousOn_of_continuous (poly_eq_of_cont_lem_2 R).continuousOn
  obtain ⟨σ₀, h_step_hyp_41162, hσ⟩ := Metric.uniformContinuousOn_iff.mp hU (ε ^ R.natDegree) (by positivity)
  refine ⟨min 1 σ₀, lt_min one_pos h_step_hyp_41162, fun s θ hs hθ => ?_⟩
  have hs1 : ‖s‖ ≤ 1 := (hs.trans_le (min_le_left _ _)).le
  have h_step_hyp_9248 := hK s θ hs1 hθ
  have h_step_hyp_47216 : ‖(abs_le_lem_6 R).eval θ‖ < ε ^ R.natDegree := by
    have := hσ (s, θ) ⟨by simpa using hs1, by simpa using h_step_hyp_9248⟩ (0, θ) ⟨by simp, by simpa using h_step_hyp_9248⟩
      (by simpa [Prod.dist_eq] using hs.trans_le (min_le_right _ _))
    rw [combinatorics_graph_eq_lem_3090]
    simpa [hθ, dist_eq_norm] using this
  by_contra hno
  push Not at hno
  have hfac := prod_multiset_X_sub_C_of_monic_of_roots_card_eq (nat_deg_eq_lem_8 hR)
    IsAlgClosed.card_roots_eq_natDegree
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ‖(abs_le_lem_6 R).eval θ‖ = ((abs_le_lem_6 R).roots.map fun a => ‖θ - a‖).prod := by
    conv_lhs => rw [← hfac]
    rw [eval_multiset_prod, ← normHom_apply, map_multiset_prod, Multiset.map_map, Multiset.map_map]
    simp
  have hle := Multiset.prod_map_le_prod_map₀ (s := (abs_le_lem_6 R).roots) (fun _ => ε)
    (fun a => ‖θ - a‖) (fun _ _ => hε.le) hno
  rw [← matrix_linear_eq_of_mvpoly_poly_lem_12, Multiset.map_const', Multiset.prod_replicate, IsAlgClosed.card_roots_eq_natDegree,
    deriv_nat_deg_eq_lem_20 hR] at hle
  exact (not_lt.mpr hle) h_step_hyp_47216

theorem deriv_norm_lt_of_separable_lem {R : BinaryPolynomial} (hR : R.Monic) (hsep : (abs_le_lem_6 R).Separable) :
    ∃ ρ > 0, ∀ a ∈ (abs_le_lem_6 R).roots, ∀ s y y' : ℂ, ‖s‖ < ρ → ‖y - a‖ < ρ → ‖y' - a‖ < ρ →
      ‖(abs_le_lem_6 R).derivative.eval a‖ / 2 < ‖MatrixLinearNs108 R s y y'‖ := by
  have hS : ∀ᶠ t in 𝓝 (0 : ℂ × ℂ × ℂ), ∀ a ∈ (abs_le_lem_6 R).roots.toFinset,
      ‖(abs_le_lem_6 R).derivative.eval a‖ / 2 < ‖MatrixLinearNs108 R t.1 (a + t.2.1) (a + t.2.2)‖ := by
    rw [eventually_all_finset]
    intro a ha
    have hc : Continuous fun t : ℂ × ℂ × ℂ => ‖MatrixLinearNs108 R t.1 (a + t.2.1) (a + t.2.2)‖ :=
      ((poly_eq_of_cont_lem R).comp (continuous_fst.prodMk ((continuous_const.add
        continuous_snd.fst).prodMk (continuous_const.add continuous_snd.snd)))).norm
    refine (hc.tendsto 0).eventually_const_lt ?_
    have coeff_ne_zero_of_val_lem := deriv_ne_zero_lem_46 hsep ((mem_roots (nat_deg_eq_lem_8 hR).ne_zero).mp
      (Multiset.mem_toFinset.mp ha))
    simpa [deriv_nat_deg_sum_le_lem] using half_lt_self (norm_pos_iff.mpr coeff_ne_zero_of_val_lem)
  obtain ⟨ρ, hρ, h_mem_hyp_3278⟩ := Metric.eventually_nhds_iff.mp hS
  refine ⟨ρ, hρ, fun a ha s y y' hs hy hy' => ?_⟩
  have := h_mem_hyp_3278 (y := (s, y - a, y' - a)) (by simp [dist_eq_norm, hs, hy, hy'])
    a (Multiset.mem_toFinset.mpr ha)
  simpa using this

theorem norm_eventually_lem_10 (η : ℂ → PowerSeries ℂ) (T : Finset ℂ) (M : ℕ) {ρ : ℝ}
    (hρ : 0 < ρ) : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ a ∈ T, 0 < M →
      ‖(PowerSeries.trunc M (η a)).eval s - PowerSeries.constantCoeff (η a)‖ < ρ := by
  rw [eventually_all_finset]
  intro a _
  rcases Nat.eq_zero_or_pos M with hM | hM
  · exact Eventually.of_forall fun _ h => absurd h (by omega)
  have h0 : (PowerSeries.trunc M (η a)).eval 0 = PowerSeries.constantCoeff (η a) := by
    simp [← coeff_zero_eq_eval_zero, PowerSeries.coeff_trunc, hM]
  have ht := (PowerSeries.trunc M (η a)).continuous.tendsto 0
  rw [h0] at ht
  exact (ht.eventually (Metric.ball_mem_nhds _ hρ)).mono fun s hs _ => by
    simpa [dist_eq_norm] using hs

theorem convex_measure_exists_lem_396 {R : BinaryPolynomial} (hR : R.Monic) (hsep : (abs_le_lem_6 R).Separable)
    (η : ℂ → PowerSeries ℂ) (hη : ∀ a ∈ (abs_le_lem_6 R).roots,
      aevalAeval PowerSeries.X (η a) R = 0 ∧ PowerSeries.constantCoeff (η a) = a) (M : ℕ) :
    ∃ B δ : ℝ, 0 < δ ∧ ∀ s θ : ℂ, ‖s‖ ≤ δ → aevalAeval s θ R = 0 → ∃ a ∈ (abs_le_lem_6 R).roots,
      ‖θ - (PowerSeries.trunc M (η a)).eval s‖ ≤ B * ‖s‖ ^ M ∧
      ∀ θ' : ℂ, aevalAeval s θ' R = 0 → ‖θ' - θ‖ ≤ δ → θ' = θ := by
  set T := (abs_le_lem_6 R).roots.toFinset
  set v : ℂ → ℝ := fun a => ‖(abs_le_lem_6 R).derivative.eval a‖
  obtain ⟨ρ, hρ, h_step_hyp_49996⟩ := deriv_norm_lt_of_separable_lem hR hsep
  obtain ⟨σ₁, h_step_hyp_15786, h_step_hyp_47996⟩ := norm_exists_of_mvpoly_poly_lem_12 hR (half_pos hρ)
  have hC : ∀ a, ∃ C : ℝ, 0 ≤ C ∧ (a ∈ (abs_le_lem_6 R).roots → ∀ s : ℂ, ‖s‖ ≤ 1 →
      ‖aevalAeval s ((PowerSeries.trunc M (η a)).eval s) R‖ ≤ C * ‖s‖ ^ M) := by
    intro a
    by_cases ha : a ∈ (abs_le_lem_6 R).roots
    · obtain ⟨H, hH⟩ := combinatorics_graph_eq_lem_1420 (hη a ha).1 M
      obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
        (f := fun s => H.eval s) H.continuous.continuousOn
      refine ⟨max C 0, le_max_right _ _, fun _ s hs => ?_⟩
      rw [hH, norm_mul, norm_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hC s (mem_closedBall_zero_iff.mpr hs)).trans
        (le_max_left _ _)) (by positivity)
    · exact ⟨0, le_rfl, fun h => absurd h ha⟩
  choose C val_fld_5594 hC using hC
  obtain ⟨K, hK0, hK⟩ := norm_exists_lem_148 hR
  have h_abs_hyp_36 : ∀ a, 0 ≤ 2 * C a / v a := fun a => by have := val_fld_5594 a; positivity
  obtain ⟨σ₂, h_lt_hyp_2044, h_step_hyp_40370⟩ := Metric.eventually_nhds_iff.mp (norm_eventually_lem_10 η T M hρ)
  have hm : 0 < min (min σ₁ σ₂) (min 1 ρ) := lt_min (lt_min h_step_hyp_15786 h_lt_hyp_2044) (lt_min one_pos hρ)
  refine ⟨K + ∑ a ∈ T, 2 * C a / v a, min (min σ₁ σ₂) (min 1 ρ) / 2, half_pos hm,
    fun s θ hs hθ => ?_⟩
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ‖s‖ < min (min σ₁ σ₂) (min 1 ρ) := hs.trans_lt (half_lt_self hm)
  simp only [lt_min_iff] at polynomial_rings_eq_of_mvpoly_poly_lem_560
  obtain ⟨⟨hs₁, hs₂⟩, hs1, h_lt_hyp_108⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_560
  have h_step_hyp_2738 : min (min σ₁ σ₂) (min 1 ρ) / 2 ≤ ρ / 2 :=
    div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) two_pos.le
  obtain ⟨a, ha, h_step_hyp_3008⟩ := h_step_hyp_47996 s θ hs₁ hθ
  have h_step_hyp_25766 : a ∈ T := Multiset.mem_toFinset.mpr ha
  have core_arithmetic_eq_lem_15176 : 0 < v a := norm_pos_iff.mpr (deriv_ne_zero_lem_46 hsep
    ((mem_roots (nat_deg_eq_lem_8 hR).ne_zero).mp ha))
  refine ⟨a, ha, ?_, fun θ' h_step_hyp_27092 hd => ?_⟩
  · rcases Nat.eq_zero_or_pos M with hM | hM
    · subst hM
      simpa using (hK s θ hs1.le hθ).trans (le_add_of_nonneg_right (Finset.sum_nonneg
        fun b _ => h_abs_hyp_36 b))
    set y := (PowerSeries.trunc M (η a)).eval s
    have hy : ‖y - a‖ < ρ := by
      simpa [(hη a ha).2] using h_step_hyp_40370 (y := s) (by simpa using hs₂) a h_step_hyp_25766 hM
    have polynomial_rings_eq_lem_5442 := h_step_hyp_49996 a ha s y θ h_lt_hyp_108 hy (by linarith)
    have heq := combinatorics_graph_eq_lem_5414 R s y θ
    rw [hθ, zero_sub] at heq
    have hnorm : ‖MatrixLinearNs108 R s y θ‖ * ‖θ - y‖ ≤ C a * ‖s‖ ^ M := by
      rw [← norm_mul, ← heq, norm_neg]
      exact hC a ha s hs1.le
    have h1 : v a / 2 * ‖θ - y‖ ≤ C a * ‖s‖ ^ M :=
      (mul_le_mul_of_nonneg_right polynomial_rings_eq_lem_5442.le (norm_nonneg _)).trans hnorm
    have h2 : ‖θ - y‖ ≤ 2 * C a / v a * ‖s‖ ^ M := by
      rw [div_mul_eq_mul_div, le_div_iff₀ core_arithmetic_eq_lem_15176]
      nlinarith
    have h3 : 2 * C a / v a ≤ K + ∑ a ∈ T, 2 * C a / v a :=
      (Finset.single_le_sum (f := fun b => 2 * C b / v b) (fun b _ => h_abs_hyp_36 b) h_step_hyp_25766).trans
        (le_add_of_nonneg_left hK0)
    exact h2.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
  · have h_norm_lt_hyp_38 : ‖θ' - a‖ < ρ := calc
      ‖θ' - a‖ = ‖(θ' - θ) + (θ - a)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖θ' - θ‖ + ‖θ - a‖ := norm_add_le _ _
      _ < ρ := by linarith
    have polynomial_rings_eq_lem_5442 := h_step_hyp_49996 a ha s θ θ' h_lt_hyp_108 (by linarith) h_norm_lt_hyp_38
    have heq := combinatorics_graph_eq_lem_5414 R s θ θ'
    rw [hθ, h_step_hyp_27092, sub_zero] at heq
    have coeff_ne_zero_of_val_lem : MatrixLinearNs108 R s θ θ' ≠ 0 := norm_pos_iff.mp ((by positivity : 0 ≤ v a / 2).trans_lt polynomial_rings_eq_lem_5442)
    exact sub_eq_zero.mp ((mul_eq_zero.mp heq.symm).resolve_left coeff_ne_zero_of_val_lem)

end WittSubspaceNs154

open WittSubspaceNs154 in
theorem witt_subspace_eq_lem_2160 : WittSubspaceNs154 := by
  intro R hR h_lt_hyp_1828
  have hsep : (abs_le_lem_6 R).Separable := by
    rw [convex_measure_prop_lem_290]
    exact h_lt_hyp_1828.map
  have hlift : ∀ a : ℂ, ∃ η : PowerSeries ℂ, a ∈ (abs_le_lem_6 R).roots →
      aevalAeval PowerSeries.X η R = 0 ∧ PowerSeries.constantCoeff η = a := by
    intro a
    by_cases ha : a ∈ (abs_le_lem_6 R).roots
    · have hr := (mem_roots (nat_deg_eq_lem_8 hR).ne_zero).mp ha
      obtain ⟨η, h⟩ := convex_measure_prop_lem_20 hR hr (deriv_ne_zero_lem_46 hsep hr)
      exact ⟨η, fun _ => h⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose η hη using hlift
  have hcard : (abs_le_lem_6 R).roots.toFinset.card = R.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree,
      deriv_nat_deg_eq_lem_20 hR]
  set e := Finset.equivFinOfCardEq hcard
  refine ⟨fun i => η (e.symm i), fun i => (hη _ (Multiset.mem_toFinset.mp (e.symm i).2)).1,
    fun M => ?_⟩
  obtain ⟨B, δ, hδ, h⟩ := convex_measure_exists_lem_396 hR hsep η hη M
  refine ⟨B, δ, hδ, fun s θ hs hθ => ?_⟩
  obtain ⟨a, ha, h1, h2⟩ := h s θ hs hθ
  exact ⟨e ⟨a, Multiset.mem_toFinset.mpr ha⟩, by simpa using h1, h2⟩

end Arithmetic2.Deduction.RationalValues
