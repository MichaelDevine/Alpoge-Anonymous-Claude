module

public import Proofs.ConvexMeasure.ConvexMeasureNs662AbsSumEventually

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
  obtain ⟨𝒢, h_le_hyp_860, h_step_hyp_56812, h_step_hyp_58940⟩ := W.good (core_arithmetic_le_lem_104 d) (Set.countable_range _)
  obtain ⟨Ps, hPs, hdisj, hoff, h_step_hyp_42784⟩ := R.tendsto_log_mem_of_abs_lem 𝒢 h_le_hyp_860 h_step_hyp_56812 N hN val_fld_4070 m hw
  have prime : ∀ β i, ∀ P ∈ Ps β i, P.Prime := fun β i P hP => (Finset.mem_filter.1 (h_le_hyp_860 i (hPs β i hP))).2
  have hcop : ∀ i, Pairwise fun β β' => Nat.Coprime (∏ P ∈ Ps β i, P) (∏ P ∈ Ps β' i, P) := fun i β β' h =>
    Nat.Coprime.prod_left fun P hP => Nat.Coprime.prod_right fun P' hP' =>
      (Nat.coprime_primes (prime β i P hP) (prime β' i P' hP')).2 ((hdisj i h).forall_ne_finset hP hP')
  obtain ⟨H, hH, h_integral_hyp_50⟩ := convex_measure_mem_of_tendsto_log_lem d l (u := fun β i => ∏ P ∈ Ps β i, P)
    (fun β i => Finset.prod_pos fun P hP => (prime β i P hP).pos) hw h_step_hyp_42784 hcop hr ht
  have point := fun β => (hH.convex_measure_eq_lem_4 β).elim fun G hG => (mvpoly_poly_ne_zero_lem_8 W.toConvexMeasureNs1562 (𝔖 := core_arithmetic_le_lem_104 d)
    (fun i => (hPs β i).trans (h_le_hyp_860 i)) (fun P hP => h_step_hyp_58940 P (hP.mono fun i hi => hPs β i hi))
    (convex_measure_prop_of_tendsto_log_lem_2 hw (h_step_hyp_42784 β)) ((Fintype.card_subtype _).trans_le (d.card (l β)))
    (fun α => ⟨fun k => ⟨(α, k), rfl⟩, d.artin_galois_lt_lem_786 α⟩) (d.val_fld_160 (l β)) hr G
    fun g hg α => h_integral_hyp_50 β g (hG ▸ hg) α α.2).imp fun p hp =>
      And.intro (fun g (hg : g ∈ H β) => hp.1 g (by rwa [← hG] at hg)) hp.2
  choose pt fix sum_ne_zero_of_abs_lem using point
  refine ⟨fun β i => ∏ P ∈ Ps β i, P, pt, fun β => ⟨convex_measure_prop_of_tendsto_log_lem_2 hw (h_step_hyp_42784 β), ConvexMeasureNs2052.artin_galois_eventually_lem_6 (h_step_hyp_42784 β)⟩, hcop,
    fun β i => ?_, fun β i => ?_, ⟨H, hH, fix⟩, sum_ne_zero_of_abs_lem⟩
  · refine Finset.squarefree_prod_of_pairwise_isCoprime (fun P hP P' hP' h => ?_)
      fun P hP => (prime β i P hP).squarefree
    exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (prime β i P hP) (prime β i P' hP')).2 h)
  · exact Nat.Coprime.prod_left fun P hP => (prime β i P hP).coprime_iff_not_dvd.2 (hoff β i P hP)

theorem convex_measure_le_lem_4004 (W : ConvexMeasureNs1562 R) {𝔭 : CoreArithmeticNs226} (h : 𝔭.ConvexMeasureSitesNs2 R) (x ω : W.X) (r : ℝ≥0) {p : W.B 𝔭} {e : ℝ}
    (sum_ne_zero_of_abs_lem : dist p (W.ν 𝔭 (r • ω)) ≤ e) : r * tensorLiouvilleDef_126 x ω - norm_integral_eq_of_measurable_lem x * e ≤ W.convexMeasureDef_398 𝔭 x p := by
  have h₁ := W.core_arithmetic_le_lem_6208 𝔭 x (r • ω) h
  have h₂ := W.convex_measure_le_lem_464 h x (W.ν 𝔭 (r • ω)) p
  have h₃ := mul_le_mul_of_nonneg_left sum_ne_zero_of_abs_lem (dist_nonneg : 0 ≤ norm_integral_eq_of_measurable_lem x)
  rw [ConvexMeasureNs1358.convex_measure_eq_lem_5838] at h₁
  rw [dist_comm] at h₂
  linarith

theorem convex_measure_le_lem_2262 (W : ConvexMeasureNs1562 R) {𝔭 : CoreArithmeticNs226} (h : 𝔭.ConvexMeasureSitesNs2 R) (ω : W.X) (r : ℝ≥0) {p : W.B 𝔭} {e : ℝ}
    (sum_ne_zero_of_abs_lem : dist p (W.ν 𝔭 (r • ω)) ≤ e) : dist p (W.ν 𝔭 0) ≤ r * norm_integral_eq_of_measurable_lem ω + e := by
  have h₁ := dist_triangle p (W.ν 𝔭 (r • ω)) (W.ν 𝔭 0)
  rw [W.prop_fld_1890 𝔭 _ h, ConvexMeasureNs1358.convex_measure_eq_lem_6884] at h₁
  linarith

theorem sum_le_of_abs_lem_16 (W : ConvexMeasureNs908 R a b c) (d : ConvexMeasureNs908.SchemesCurvesNs262 R) {s : d.ι → ℝ} {v : ℝ}
    (hs : ∀ k, |d.t k - s k| ≤ v) (x : W.X) :
    W.MatrixLinearNs596 d x - v * (∑ k, norm_integral_eq_of_measurable_lem (artinGaloisDef_26 W d k)) * norm_integral_eq_of_measurable_lem x ≤ ∑ k, s k * tensorLiouvilleDef_126 x (artinGaloisDef_26 W d k) := by
  rw [ConvexMeasureNs908.MatrixLinearNs596, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h := mul_le_mul (hs k) (ConvexMeasureNs1358.abs_le_lem_606 x (artinGaloisDef_26 W d k)) (abs_nonneg _) ((abs_nonneg _).trans (hs k))
  rw [← abs_mul] at h
  have := (le_abs_self _).trans h
  unfold artinGaloisDef_26 at this ⊢
  linarith

theorem polynomial_rings_exists_of_coprime_lem_6 (W : ConvexMeasureNs908 R a b c) (d : ConvexMeasureNs908.SchemesCurvesNs262 R) {N : ℕ → ℕ} (hN : R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 N))
    (val_fld_4070 : ∀ i, 0 < N i) {r : ℕ} (hr : 0 < r) {v : ℝ} (core_arithmetic_eq_lem_15176 : 0 < v) :
    ∃ τ : W.toConvexMeasureNs1562.ConvexMeasureNs, (∀ k i, Nat.Coprime (τ.u k i) (N i)) ∧ τ.m * v ≤ ∑ k, d.t k ∧
      τ.𝔞 = v * (∑ k, norm_integral_eq_of_measurable_lem (artinGaloisDef_26 W d k) + convexMeasureDef_468 R.n r * √W.toConvexMeasureNs1562.matrix_linear_ne_zero_lem_38) ∧
      ∀ x, W.MatrixLinearNs596 d x - (v * ∑ k, norm_integral_eq_of_measurable_lem (artinGaloisDef_26 W d k) + (∑ k, d.t k) * (convexMeasureDef_468 R.n r * √W.toConvexMeasureNs1562.matrix_linear_ne_zero_lem_38)) * norm_integral_eq_of_measurable_lem x ≤
        τ.wittSubspaceDef_534 x := by
  choose B hB hB' using fun k => convex_measure_le_lem_1102 (d.convex_measure_le_lem_750 k) core_arithmetic_eq_lem_15176
  obtain ⟨m, l, hl⟩ := abs_sum_eventually_lem B
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hrw : r * (v / r) = v := mul_div_cancel₀ v hr'.ne'
  have fibre : ∀ k, ∑ β with l β = k, r * (v / r) < d.t k := fun k => by
    rw [hrw, Finset.sum_filter, hl fun k' => if k' = k then v else 0]
    simpa using hB k
  obtain ⟨u, pt, ok, core_arithmetic_eq_of_prime_lem_4, polynomial_rings_prop_of_prime_lem_38, off, fixed, sum_ne_zero_of_abs_lem⟩ := coprime_exists_of_sum_lem W d hN val_fld_4070 l (div_pos core_arithmetic_eq_lem_15176 hr') hr fibre
  set e := convexMeasureDef_468 R.n r * √W.toConvexMeasureNs1562.matrix_linear_ne_zero_lem_38 with he
  have he0 : 0 ≤ e := by
    rw [he, convexMeasureDef_468]
    positivity
  have mvpoly_poly_val_iff_lem_2 : ∀ β, dist (pt β) (W.ν _ ((r : ℝ≥0) • artinGaloisDef_26 W d (l β))) ≤ r * e := fun β =>
    (sum_ne_zero_of_abs_lem β).trans_eq (by rw [he]; ring)
  have count : m * v ≤ ∑ k, d.t k := by
    have := hl fun _ => v
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at this
    exact this.trans_le (Finset.sum_le_sum fun k _ => (hB k).le)
  have prop_fld_466 : ∀ β, (CoreArithmeticNs226.fin (u β)).depth R * dist (pt β) (W.ν _ 0) ≤ v * (∑ k, norm_integral_eq_of_measurable_lem (artinGaloisDef_26 W d k) + e) := fun β => by
    have h₁ := convex_measure_le_lem_2262 W.toConvexMeasureNs1562 (ok β).1 _ _ (mvpoly_poly_val_iff_lem_2 β)
    have h₂ : norm_integral_eq_of_measurable_lem (artinGaloisDef_26 W d (l β)) ≤ ∑ k, norm_integral_eq_of_measurable_lem (artinGaloisDef_26 W d k) :=
      Finset.single_le_sum (f := fun k => norm_integral_eq_of_measurable_lem (artinGaloisDef_26 W d k)) (fun _ _ => dist_nonneg) (Finset.mem_univ _)
    rw [(ok β).2, div_mul_eq_mul_div, div_le_iff₀ hr', mul_assoc]
    refine mul_le_mul_of_nonneg_left (h₁.trans ?_) core_arithmetic_eq_lem_15176.le
    rw [NNReal.coe_natCast, ← mul_add, mul_comm]
    gcongr
  refine ⟨⟨m, u, pt, fun β => (ok β).1, fun β β' h => Eventually.of_forall fun i => core_arithmetic_eq_of_prime_lem_4 i h, polynomial_rings_prop_of_prime_lem_38, fixed, _, prop_fld_466⟩,
    off, count, rfl, fun x => ?_⟩
  have one : ∀ β, v * tensorLiouvilleDef_126 x (artinGaloisDef_26 W d (l β)) - v * (e * norm_integral_eq_of_measurable_lem x) ≤ (CoreArithmeticNs226.fin (u β)).depth R * W.convexMeasureDef_398 _ x (pt β) :=
    fun β => by
      rw [(ok β).2]
      refine le_trans (le_of_eq ?_)
        (mul_le_mul_of_nonneg_left (convex_measure_le_lem_4004 W.toConvexMeasureNs1562 (ok β).1 x _ _ (mvpoly_poly_val_iff_lem_2 β)) (div_pos core_arithmetic_eq_lem_15176 hr').le)
      rw [NNReal.coe_natCast]
      field_simp
  have total := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_sub_distrib, hl fun k => v * tensorLiouvilleDef_126 x (artinGaloisDef_26 W d k), Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, ← mul_assoc] at total
  have round := sum_le_of_abs_lem_16 W d (s := fun k => B k * v) (v := v)
    (fun k => abs_le.2 ⟨by linarith [hB k], by linarith [hB' k]⟩) x
  have tail := mul_le_mul_of_nonneg_right count (mul_nonneg he0 (dist_nonneg : 0 ≤ norm_integral_eq_of_measurable_lem x))
  simp only [mul_assoc] at round total tail
  refine le_trans ?_ total
  linarith

end PlacedTensorLiouville.Heights.ConvexMeasureNs662
