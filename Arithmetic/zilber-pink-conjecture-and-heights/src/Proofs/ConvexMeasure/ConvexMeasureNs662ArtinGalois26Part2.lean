module
public import Proofs.ConvexMeasure.ConvexMeasureNs662AbsSumEventuallyPart2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs662
variable {R : ConvexMeasureNs2052} {a b c : ℕ → ℕ}

noncomputable def artinGaloisDef_26 (W : ConvexMeasureNs908 R a b c) (d : ConvexMeasureNs908.SchemesCurvesNs262 R) (k : d.ι) : W.X :=
  W.K (fun α : {α // d.core_arithmetic_eq_lem_17920 α = k} => d.Z α) fun p => top R.n 1 p.2

def core_arithmetic_le_lem_104 (d : ConvexMeasureNs908.SchemesCurvesNs262 R) : Set (ℕ → ℝ) :=
  Set.range fun p : d.σ × ℕ => fun i => d.z p.1 i + p.2 * Real.log (2 * R.J i ^ 2 * R.P₀ i)

theorem coprime_exists_of_sum_lem (W : ConvexMeasureNs908 R a b c) (d : ConvexMeasureNs908.SchemesCurvesNs262 R) {N : ℕ → ℕ} (hN : R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 N))
    (val_fld_4070 : ∀ i, 0 < N i) {m : ℕ} (l : Fin m → d.ι) {w : ℝ} (hw : 0 < w) {r : ℕ} (hr : 0 < r)
    (ht : ∀ k, ∑ β with l β = k, r * w < d.t k) :
    ∃ (u : Fin m → ℕ → ℕ) (pt : ∀ β, W.B (.fin (u β))), (∀ β, (CoreArithmeticNs226.fin (u β)).ConvexMeasureSitesNs2 R ∧ (CoreArithmeticNs226.fin (u β)).depth R = w) ∧
      (∀ i, Pairwise fun β β' => Nat.Coprime (u β i) (u β' i)) ∧ (∀ β i, Squarefree (u β i)) ∧
      (∀ β i, Nat.Coprime (u β i) (N i)) ∧
      (∃ H : Fin m → Set ProjectiveVarieties, ConvexMeasureNs2052.ConvexMeasureNs1580 H ∧ ∀ β, ∀ g ∈ H β, g • pt β = pt β) ∧
      ∀ β, dist (pt β) (W.ν _ ((r : ℝ≥0) • artinGaloisDef_26 W d (l β))) ≤ convexMeasureDef_468 R.n r * r * √W.toConvexMeasureNs1562.matrix_linear_ne_zero_lem_38 := by
  classical
  obtain ⟨𝒢, h𝒢, h_step_hyp_56812, h_step_hyp_58940⟩ := W.good (core_arithmetic_le_lem_104 d) (Set.countable_range _)
  obtain ⟨Ps, hsub, hdisj, hN', h_step_hyp_42784⟩ := R.tendsto_log_mem_of_abs_lem 𝒢 h𝒢 h_step_hyp_56812 N hN val_fld_4070 m hw
  have h_le_hyp_860 : ∀ β i, Ps β i ⊆ R.coreArithmeticDef_804 i := fun β i => (hsub β i).trans (h𝒢 i)
  have hprime : ∀ β i, ∀ P ∈ Ps β i, P.Prime := fun β i P hP => (Finset.mem_filter.1 (h_le_hyp_860 β i hP)).2
  set u : Fin m → ℕ → ℕ := fun β i => ∏ P ∈ Ps β i, P
  have submodule_abs_mem_lem_42 : ∀ β i, 0 < u β i := fun β i => Finset.prod_pos fun P hP => (hprime β i P hP).pos
  have hcop : ∀ i, Pairwise fun β β' => Nat.Coprime (u β i) (u β' i) := fun i β β' coeff_ne_zero_of_val_lem =>
    Nat.Coprime.prod_left fun P hP => Nat.Coprime.prod_right fun Q hQ =>
      (Nat.coprime_primes (hprime β i P hP) (hprime β' i Q hQ)).2 fun hPQ =>
        Finset.disjoint_left.1 (hdisj i coeff_ne_zero_of_val_lem) hP (hPQ ▸ hQ)
  obtain ⟨H, hH, h_witt_le_hyp⟩ := convex_measure_mem_of_tendsto_log_lem d l submodule_abs_mem_lem_42 hw h_step_hyp_42784 hcop hr ht
  have matrix_linear_exists_lem_288 : ∀ β, ∃ p : W.B (.fin (u β)), (∀ g ∈ H β, g • p = p) ∧
      dist p (W.ν _ ((r : ℝ≥0) • artinGaloisDef_26 W d (l β))) ≤ convexMeasureDef_468 R.n r * r * √W.toConvexMeasureNs1562.matrix_linear_ne_zero_lem_38 := by
    intro β
    obtain ⟨K, hK⟩ := hH.convex_measure_eq_lem_4 β
    have h_step_hyp_35992 : ∀ g, g ∈ K ↔ g ∈ H β := fun g => by rw [← SetLike.mem_coe, hK]
    obtain ⟨p, fix, sum_ne_zero_of_abs_lem⟩ := mvpoly_poly_ne_zero_lem_8 W.toConvexMeasureNs1562 (Ps := Ps β) (h_le_hyp_860 β)
      (fun P hP => h_step_hyp_58940 P (hP.mono fun i hi => hsub β i hi)) (convex_measure_prop_of_tendsto_log_lem_2 hw (h_step_hyp_42784 β))
      (σ := {α // d.core_arithmetic_eq_lem_17920 α = l β}) (by rw [Fintype.card_subtype]; exact d.card _)
      (fun α => ⟨fun k => ⟨(α.1, k), rfl⟩, d.artin_galois_lt_lem_786 α⟩) (d.val_fld_160 (l β)) hr K
      fun g hg α => h_witt_le_hyp β g ((h_step_hyp_35992 g).1 hg) α α.2
    exact ⟨p, fun g hg => fix g ((h_step_hyp_35992 g).2 hg), sum_ne_zero_of_abs_lem⟩
  choose pt hfix h_step_hyp_47996 using matrix_linear_exists_lem_288
  refine ⟨u, pt, fun β => ⟨convex_measure_prop_of_tendsto_log_lem_2 hw (h_step_hyp_42784 β), ConvexMeasureNs2052.artin_galois_eventually_lem_6 (h_step_hyp_42784 β)⟩, hcop, fun β i => ?_,
    fun β i => Nat.Coprime.prod_left fun P hP =>
      (Nat.Prime.coprime_iff_not_dvd (hprime β i P hP)).2 (hN' β i P hP),
    ⟨H, hH, hfix⟩, h_step_hyp_47996⟩
  exact Finset.squarefree_prod_of_pairwise_isCoprime (fun P hP Q hQ coeff_ne_zero_of_val_lem =>
    Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (hprime β i P hP) (hprime β i Q hQ)).2 coeff_ne_zero_of_val_lem))
    fun P hP => (hprime β i P hP).squarefree

theorem convex_measure_le_lem_4004 (W : ConvexMeasureNs1562 R) {𝔭 : CoreArithmeticNs226} (h : 𝔭.ConvexMeasureSitesNs2 R) (x ω : W.X) (r : ℝ≥0) {p : W.B 𝔭} {e : ℝ}
    (sum_ne_zero_of_abs_lem : dist p (W.ν 𝔭 (r • ω)) ≤ e) : r * tensorLiouvilleDef_126 x ω - norm_integral_eq_of_measurable_lem x * e ≤ W.convexMeasureDef_398 𝔭 x p := by
  have hb := W.core_arithmetic_le_lem_6208 𝔭 x (r • ω) h
  have hl := W.convex_measure_le_lem_464 h x (W.ν 𝔭 (r • ω)) p
  rw [ConvexMeasureNs1358.convex_measure_eq_lem_5838] at hb
  rw [dist_comm] at hl
  nlinarith [mul_le_mul_of_nonneg_left sum_ne_zero_of_abs_lem (show 0 ≤ norm_integral_eq_of_measurable_lem x from dist_nonneg)]

theorem convex_measure_le_lem_2262 (W : ConvexMeasureNs1562 R) {𝔭 : CoreArithmeticNs226} (h : 𝔭.ConvexMeasureSitesNs2 R) (ω : W.X) (r : ℝ≥0) {p : W.B 𝔭} {e : ℝ}
    (sum_ne_zero_of_abs_lem : dist p (W.ν 𝔭 (r • ω)) ≤ e) : dist p (W.ν 𝔭 0) ≤ r * norm_integral_eq_of_measurable_lem ω + e := by
  have ht := dist_triangle p (W.ν 𝔭 (r • ω)) (W.ν 𝔭 0)
  rw [W.prop_fld_1890 𝔭 (r • ω) h, ConvexMeasureNs1358.convex_measure_eq_lem_6884] at ht
  linarith

theorem sum_le_of_abs_lem_16 (W : ConvexMeasureNs908 R a b c) (d : ConvexMeasureNs908.SchemesCurvesNs262 R) {s : d.ι → ℝ} {v : ℝ}
    (hs : ∀ k, |d.t k - s k| ≤ v) (x : W.X) :
    W.MatrixLinearNs596 d x - v * (∑ k, norm_integral_eq_of_measurable_lem (artinGaloisDef_26 W d k)) * norm_integral_eq_of_measurable_lem x ≤ ∑ k, s k * tensorLiouvilleDef_126 x (artinGaloisDef_26 W d k) := by
  have key : ∀ k, d.t k * tensorLiouvilleDef_126 x (artinGaloisDef_26 W d k) - v * norm_integral_eq_of_measurable_lem (artinGaloisDef_26 W d k) * norm_integral_eq_of_measurable_lem x ≤ s k * tensorLiouvilleDef_126 x (artinGaloisDef_26 W d k) := fun k => by
    have h1 := (le_abs_self ((d.t k - s k) * tensorLiouvilleDef_126 x (artinGaloisDef_26 W d k))).trans_eq (abs_mul _ _)
    have h2 := mul_le_mul (hs k) ((ConvexMeasureNs1358.abs_le_lem_606 x (artinGaloisDef_26 W d k)).trans_eq (mul_comm _ _)) (abs_nonneg _)
      ((abs_nonneg _).trans (hs k))
    nlinarith
  have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => key k
  rw [Finset.sum_sub_distrib] at this
  simpa [ConvexMeasureNs908.MatrixLinearNs596, artinGaloisDef_26, Finset.sum_mul, Finset.mul_sum, mul_assoc] using this

theorem polynomial_rings_exists_of_coprime_lem_6 (W : ConvexMeasureNs908 R a b c) (d : ConvexMeasureNs908.SchemesCurvesNs262 R) {N : ℕ → ℕ} (hN : R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 N))
    (val_fld_4070 : ∀ i, 0 < N i) {r : ℕ} (hr : 0 < r) {v : ℝ} (core_arithmetic_eq_lem_15176 : 0 < v) :
    ∃ τ : W.toConvexMeasureNs1562.ConvexMeasureNs, (∀ k i, Nat.Coprime (τ.u k i) (N i)) ∧ τ.m * v ≤ ∑ k, d.t k ∧
      τ.𝔞 = v * (∑ k, norm_integral_eq_of_measurable_lem (artinGaloisDef_26 W d k) + convexMeasureDef_468 R.n r * √W.toConvexMeasureNs1562.matrix_linear_ne_zero_lem_38) ∧
      ∀ x, W.MatrixLinearNs596 d x - (v * ∑ k, norm_integral_eq_of_measurable_lem (artinGaloisDef_26 W d k) + (∑ k, d.t k) * (convexMeasureDef_468 R.n r * √W.toConvexMeasureNs1562.matrix_linear_ne_zero_lem_38)) * norm_integral_eq_of_measurable_lem x ≤
        τ.wittSubspaceDef_534 x := by
  classical
  choose B hB using fun k => convex_measure_le_lem_1102 (d.convex_measure_le_lem_750 k) core_arithmetic_eq_lem_15176
  obtain ⟨m, l, hl⟩ := abs_sum_eventually_lem B
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  set e := convexMeasureDef_468 R.n r * √W.toConvexMeasureNs1562.matrix_linear_ne_zero_lem_38 with h_step_hyp_55846
  have he : 0 ≤ e := by rw [h_step_hyp_55846, convexMeasureDef_468]; positivity
  have ht : ∀ k, ∑ β with l β = k, (r : ℝ) * (v / r) < d.t k := fun k => by
    have := hl fun k' => if k' = k then (r : ℝ) * (v / r) else 0
    rw [Finset.sum_filter, this, mul_div_cancel₀ _ hr'.ne']
    simpa using (hB k).1
  obtain ⟨u, pt, h_step_hyp_7150, hcop, h_step_hyp_39206, hN', hfix, h_step_hyp_47996⟩ := coprime_exists_of_sum_lem W d hN val_fld_4070 l (div_pos core_arithmetic_eq_lem_15176 hr') hr ht
  have hm : (m : ℝ) * v ≤ ∑ k, d.t k := by
    have := hl fun _ => v
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    rw [this]
    exact Finset.sum_le_sum fun k _ => (hB k).1.le
  have hω : ∀ β, norm_integral_eq_of_measurable_lem (artinGaloisDef_26 W d (l β)) ≤ ∑ k, norm_integral_eq_of_measurable_lem (artinGaloisDef_26 W d k) := fun β =>
    Finset.single_le_sum (f := fun k => norm_integral_eq_of_measurable_lem (artinGaloisDef_26 W d k)) (fun k _ => dist_nonneg) (Finset.mem_univ _)
  refine ⟨⟨m, u, pt, fun β => (h_step_hyp_7150 β).1, fun β β' coeff_ne_zero_of_val_lem => Eventually.of_forall fun i => hcop i coeff_ne_zero_of_val_lem, h_step_hyp_39206, hfix,
      v * (∑ k, norm_integral_eq_of_measurable_lem (artinGaloisDef_26 W d k) + e), fun β => ?_⟩, hN', hm, rfl, fun x => ?_⟩
  ·
    have h1 := convex_measure_le_lem_2262 W.toConvexMeasureNs1562 (h_step_hyp_7150 β).1 (artinGaloisDef_26 W d (l β)) (r : ℝ≥0) (h_step_hyp_47996 β)
    push_cast at h1
    rw [(h_step_hyp_7150 β).2, div_mul_eq_mul_div, div_le_iff₀ hr']
    nlinarith [mul_le_mul_of_nonneg_left h1 core_arithmetic_eq_lem_15176.le, mul_le_mul_of_nonneg_left (hω β) (mul_nonneg core_arithmetic_eq_lem_15176.le hr'.le)]
  ·
    have hx : 0 ≤ norm_integral_eq_of_measurable_lem x := dist_nonneg
    have h_abs_hyp_36 : ∀ β, v * tensorLiouvilleDef_126 x (artinGaloisDef_26 W d (l β)) - v * e * norm_integral_eq_of_measurable_lem x ≤ (CoreArithmeticNs226.fin (u β)).depth R * W.convexMeasureDef_398 _ x (pt β) := by
      intro β
      have h := convex_measure_le_lem_4004 W.toConvexMeasureNs1562 (h_step_hyp_7150 β).1 x (artinGaloisDef_26 W d (l β)) (r : ℝ≥0) (h_step_hyp_47996 β)
      push_cast at h
      rw [(h_step_hyp_7150 β).2, div_mul_eq_mul_div, le_div_iff₀ hr', h_step_hyp_55846]
      nlinarith [mul_le_mul_of_nonneg_left h core_arithmetic_eq_lem_15176.le]
    have hsum := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => h_abs_hyp_36 β
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have h_step_hyp_26934 : ∑ β, v * tensorLiouvilleDef_126 x (artinGaloisDef_26 W d (l β)) = ∑ k, (B k * v) * tensorLiouvilleDef_126 x (artinGaloisDef_26 W d k) := by
      rw [hl fun k => v * tensorLiouvilleDef_126 x (artinGaloisDef_26 W d k)]
      exact Finset.sum_congr rfl fun k _ => by ring
    have val_fld_4140 := sum_le_of_abs_lem_16 W d (s := fun k => B k * v) (v := v)
      (fun k => abs_le.2 ⟨by linarith [(hB k).1], by linarith [(hB k).2]⟩) x
    have hmul := mul_le_mul_of_nonneg_right hm (mul_nonneg he hx)
    change _ ≤ ∑ β, (CoreArithmeticNs226.fin (u β)).depth R * W.convexMeasureDef_398 _ x (pt β)
    nlinarith [hsum, h_step_hyp_26934, val_fld_4140, hmul]

end PlacedTensorLiouville.Heights.ConvexMeasureNs662
