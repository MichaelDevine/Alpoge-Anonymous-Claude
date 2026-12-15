module

public import Proofs.ConvexMeasure.ConvexMeasureNs1770MeasurableAbsLe
import Proofs.ConvexMeasure.ConvexMeasureNs342ProdEqIntegrable

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
open ConvexMeasureNs826 CoreArithmeticNs170

variable {B : Type} [Fintype B]

instance (j : B → ℕ) (κ : ℝ) : IsProbabilityMeasure (convexMeasureDef_662 j κ) := by unfold convexMeasureDef_662; infer_instance
theorem measurable_eq_lem_82 (s t : B → ℝ≥0) : Measurable (matrix_linear_prop_of_mvpoly_poly_lem_16 s t) := by
  unfold matrix_linear_prop_of_mvpoly_poly_lem_16
  fun_prop
theorem measurable_abs_eq_lem : Measurable (polynomial_rings_eq_lem_2610 : ConvexMeasureSitesNs B → B → ℝ) := by
  unfold polynomial_rings_eq_lem_2610
  fun_prop
private theorem measurable_abs_prop_lem {q : B → ConvexMeasureSitesNs B → Prop} (h : ∀ β, MeasurableSet {ω | q β ω}) :
    MeasurableSet {ω | ∀ β, q β ω} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter h
private theorem measurable_eq_lem_210 (β : B) : Measurable fun ω : ConvexMeasureSitesNs B => polynomial_rings_eq_lem_2610 ω β := (measurable_pi_apply β).comp measurable_abs_eq_lem
namespace ConvexMeasureNs1122
variable (P : ConvexMeasureNs1122)
theorem measurable_eq_lem_112 : MeasurableSet (P.CoreArithmeticNs918 : Set (ConvexMeasureSitesNs B)) :=
  measurable_abs_prop_lem fun β => (measurableSet_le measurable_const (measurable_eq_lem_210 β)).inter
    (measurableSet_le measurable_const (by fun_prop : Measurable fun ω : ConvexMeasureSitesNs B => (ω β).2))
theorem measurable_eq_lem_64 : MeasurableSet (P.IsAbsSumExistsPred4 : Set (ConvexMeasureSitesNs B)) := by
  refine P.measurable_eq_lem_112.inter (.union ?_ (measurableSet_le measurable_const (by fun_prop)))
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun β => measurableSet_le measurable_const (measurable_eq_lem_210 β)
theorem measurable_eq_lem_120 : MeasurableSet (P.IsAbsLePred50 : Set (ConvexMeasureSitesNs B)) :=
  measurable_abs_prop_lem fun β => (measurableSet_le measurable_const (measurable_eq_lem_210 β)).inter
    (measurableSet_lt (measurable_eq_lem_210 β) measurable_const)
theorem measurable_abs_lt_lem : MeasurableSet (P.PolynomialRingsNs1660 : Set (ConvexMeasureSitesNs B)) :=
  P.measurable_eq_lem_120.inter <| measurable_abs_prop_lem fun β =>
    have h : Measurable fun ω : ConvexMeasureSitesNs B => (ω β).2 := by fun_prop
    (measurableSet_le measurable_const h).inter (measurableSet_lt h measurable_const)
theorem measurable_eq_lem_226 : Measurable (P.y : ConvexMeasureSitesNs B → B → ℝ) := by
  unfold y
  fun_prop
theorem measurable_eq_lem_228 {G : Set (B → ℝ)} (h : MeasurableSet G) : MeasurableSet (P.absDef_52 G) :=
  P.measurable_eq_lem_120.inter ((by fun_prop : Measurable fun (ω : ConvexMeasureSitesNs B) β => (ω β).2) h)
theorem measurable_card_abs_le_lem {G : Set (B → ℝ)} (h : MeasurableSet G) : MeasurableSet (P.absDef_334 G) :=
  P.measurable_eq_lem_120.inter (P.measurable_eq_lem_226 h)

private theorem card_abs_mem_of_measurable_lem (hΔ : 0 ≤ P.Δ) {g : ℝ × ℝ → ℝ}
    (hg : MeasurePreserving (fun u : ℝ × ℝ => (u.1 + u.2, g u)) volume volume)
    {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.IsAbsLePred50 ∩ {ω : ConvexMeasureSitesNs B | (fun β => g (ω β)) ∈ G}) = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G := by
  have hmp := (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ B).comp
    (measurePreserving_pi (fun _ : B => volume) (fun _ : B => volume) fun _ => hg)
  have prod_prop_lem : MeasurableSet (Set.univ.pi fun _ : B => Set.Ico P.A (P.A + P.Δ)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hvol := hmp.measure_preimage (prod_prop_lem.prod h).nullMeasurableSet
  rw [Measure.volume_eq_prod (B → ℝ), Measure.prod_prod, Real.volume_pi_Ico] at hvol
  simp only [add_sub_cancel_left, Finset.prod_const, Finset.card_univ, ← ENNReal.ofReal_pow hΔ] at hvol
  rw [← hvol]
  congr 1
  ext ω
  simp [IsAbsLePred50, polynomial_rings_eq_lem_2610, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]

theorem card_eq_of_measurable_lem (hΔ : 0 ≤ P.Δ) {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.absDef_52 G) = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G :=
  P.card_abs_mem_of_measurable_lem hΔ (g := Prod.snd) (measurePreserving_add_prod volume volume) h
theorem card_eq_of_measurable_lem_12 (hΔ : 0 ≤ P.Δ) {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.absDef_334 G) = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G := by
  refine P.card_abs_mem_of_measurable_lem hΔ (g := fun u => P.A + P.Δ - u.1) ?_ h
  have h₁ : MeasurePreserving (fun u : ℝ × ℝ => (u.1, u.1 + u.2)) volume volume :=
    measurePreserving_prod_add volume volume
  have h₂ : MeasurePreserving (Prod.map (id : ℝ → ℝ) fun t : ℝ => P.A + P.Δ - t) volume volume :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_sub_left volume _)
  exact h₂.comp ((Measure.measurePreserving_swap).comp h₁)

private theorem flat (j : B → ℕ) {κ : ℝ} (hκ : 0 < κ) (hε : 0 < P.ε)
    (hε' : 100 * (Fintype.card B + 1) * P.ε ≤ 1) (hA : 0 ≤ P.A) (hΔ : 0 ≤ P.Δ) (hAN : P.A * P.N = P.ε * κ)
    (hN : P.N ^ 2 ≤ P.ε ^ 2 * κ) (hr : P.r = (ConvexMeasureNs342.convexMeasureDef_24 j κ fun _ => (P.A, 0)) * P.Δ ^ Fintype.card B)
    {G : Set (B → ℝ)} (hG : ∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) {S : Set (ConvexMeasureSitesNs B)} (hS : MeasurableSet S)
    (hvol : volume S = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G)
    (prod_prop_lem : ∀ ω ∈ S, ∀ β, |(ω β).1 - P.A| ≤ 4 * P.N ∧ |(ω β).2| ≤ 4 * P.N) :
    |(convexMeasureDef_662 j κ).real S - P.r * volume.real G| ≤ 10 * Fintype.card B * P.ε * (P.r * volume.real G) := by
  have h_ne_hyp_262 : volume G ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_Icc (a := 0) (b := fun _ => 4 * P.N)).measure_ne_top
      (measure_mono fun x hx => ⟨fun β => (hG x hx β).1, fun β => (hG x hx β).2⟩)
  have hfin : volume S ≠ ⊤ := hvol ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top h_ne_hyp_262
  have h_eq_hyp_6764 : volume.real S = P.Δ ^ Fintype.card B * volume.real G := by
    rw [Measure.real, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hΔ _), Measure.real]
  have h := ConvexMeasureNs342.card_abs_le_lem_20 j hκ hS hfin fun ω hω => ConvexMeasureNs342.card_abs_le_lem_82 j hκ hε hε' hA hAN hN (prod_prop_lem ω hω)
  rw [h_eq_hyp_6764] at h
  simpa only [hr, mul_assoc] using h
end ConvexMeasureNs1122

private theorem exp_le_lem_494 (b : ℕ) {n ε : ℝ} (hn : 0 < n) (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ 20 * n ≤ A ∧ Real.exp (-(A / (4 * n)) ^ 2) * 3 ^ b ≤ ε ^ 2 * ε ^ b := by
  have h₁ : Tendsto (fun A : ℝ => (A / (4 * n)) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp (tendsto_id.atTop_div_const (by positivity))
  have h₂ : Tendsto (fun A : ℝ => Real.exp (-(A / (4 * n)) ^ 2) * 3 ^ b) atTop (𝓝 (0 * 3 ^ b)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp h₁).mul_const _
  rw [zero_mul] at h₂
  exact ((eventually_ge_atTop 1).and ((eventually_ge_atTop (20 * n)).and
    (h₂.eventually (eventually_le_nhds (by positivity))))).exists

private theorem tendsto_le_lem_6 (m a : ℝ) {c : ℝ} (hc : 0 < c) : ∃ ρ : ℝ, 0 < ρ ∧ a ≤ ρ ∧ m / ρ ^ 2 ≤ c := by
  have h : Tendsto (fun ρ : ℝ => m / ρ ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  exact ((eventually_gt_atTop 0).and ((eventually_ge_atTop a).and (h.eventually (eventually_le_nhds hc)))).exists

private theorem card_eq_lem_580 (j : B → ℕ) (A d : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (ConvexMeasureNs342.convexMeasureDef_24 j (σ ^ 2) fun _ => (A * σ, 0)) * (d * σ) ^ Fintype.card B * σ ^ Fintype.card B =
      (ConvexMeasureNs342.convexMeasureDef_24 j 1 fun _ => (A, 0)) * d ^ Fintype.card B := by
  simp only [ConvexMeasureNs342.convexMeasureDef_24, ConvexMeasureNs342.convex_measure_eq_lem_6116 _ hσ, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, mul_pow]
  field_simp
  ring

theorem witt_subspace_eq_lem_3394 (j : B → ℕ) {ε : ℝ} (hε : 0 < ε) (hε' : 100 * (Fintype.card B + 1) * ε ≤ 1) :
    ∃ A ρ v₀ σ₀ : ℝ, 0 < A ∧ 0 < v₀ ∧ ∀ σ, σ₀ ≤ σ → ∃ P : ConvexMeasureNs1122, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧
      P.ε = ε ∧ P.ConvexMeasureSitesNs2 j (σ ^ 2) ∧ v₀ ≤ P.r * volume.real (primeDef_218 B P.N) := by
  set b := Fintype.card B with hb
  have hε₁ : ε ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) hε.le]
  obtain ⟨n, hn, hjn⟩ : ∃ n : ℝ, 0 < n ∧ ∀ β, (j β : ℝ) + 1 ≤ n :=
    ⟨(Finset.univ.sup j : ℕ) + 1, by positivity, fun β =>
      add_le_add_left (Nat.cast_le.2 (Finset.le_sup (Finset.mem_univ β))) 1⟩
  obtain ⟨A, hA₁, hAn, h_step_hyp_47216⟩ := exp_le_lem_494 b hn hε
  have hA : 0 < A := one_pos.trans_le hA₁
  set ν := ε / A with hν
  have h_lt_hyp_968 : 0 < ν := by positivity
  have h_le_hyp_11900 : ν ≤ ε := div_le_self hε.le hA₁
  have h_step_hyp_3204 : A * ν = ε := by rw [hν]; field_simp
  set c := (ConvexMeasureNs342.convexMeasureDef_24 j 1 fun _ => (A, 0)) * (ε * ν) ^ b with hc
  have hc₀ : 0 < c := mul_pos (Finset.prod_pos fun β _ => ConvexMeasureNs342.convex_measure_lt_lem_184 _ one_pos _) (by positivity)
  obtain ⟨ρ, hρ, h_step_hyp_35572, htail⟩ := tendsto_le_lem_6 (∑ β, ((j β : ℝ) + 1)) (5 * ν)
    (c := ε ^ 2 * (c * (ε * ν) ^ b)) (by positivity)
  have hv₀ : 0 < (ν / b) ^ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · simp [h]
    · positivity
  refine ⟨A, ρ, c * (ν / b) ^ b, max 3 (8 / (ε * (ε * ν))), hA, mul_pos hc₀ hv₀, fun σ h_step_hyp_41162 => ?_⟩
  have h_le_hyp_6674 : 3 ≤ σ := (le_max_left _ _).trans h_step_hyp_41162
  have hσ : 0 < σ := by linarith
  have h_eq_hyp_6070 : 8 ≤ σ * (ε * (ε * ν)) := (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans h_step_hyp_41162)
  let P : ConvexMeasureNs1122 :=
    { A := A * σ, N := ν * σ, Δ := ε * (ν * σ), R := ρ * σ, ε := ε, s := A * σ / (2 * n)
      r := (ConvexMeasureNs342.convexMeasureDef_24 j (σ ^ 2) fun _ => (A * σ, 0)) * (ε * (ν * σ)) ^ b }
  have hr : P.r * σ ^ b = c := by simpa only [P, hc, hb, mul_assoc] using card_eq_lem_580 j A (ε * ν) hσ
  have hr₀ : 0 < P.r := (mul_pos_iff_of_pos_right (pow_pos hσ b)).1 (hr ▸ hc₀)
  have hN : 0 < P.N := mul_pos h_lt_hyp_968 hσ
  have hΔ : 0 < P.Δ := mul_pos hε hN
  have h_step_hyp_46558 : P.Δ ≤ P.N := mul_le_of_le_one_left hN.le hε₁
  have matrix_linear_exists_of_mvpoly_poly_lem_80 := @P.flat B _ j (σ ^ 2) (by positivity) hε hε' (mul_pos hA hσ).le hΔ.le
    (show A * σ * (ν * σ) = ε * σ ^ 2 by rw [← h_step_hyp_3204]; ring)
    (show (ν * σ) ^ 2 ≤ ε ^ 2 * σ ^ 2 by rw [mul_pow]; gcongr) rfl
  refine ⟨P, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · refine
      { ε_pos := hε, card_le_lem_534 := hε', abelian_heights_eq_lem_1160 := rfl, combinatorics_graph_lt_lem_578 := mul_pos hA hσ
        matrix_linear_mem_of_mvpoly_poly_lem_134 := show 8 ≤ ε * (ε * (ν * σ)) by linarith
        prop_fld_1190 := show 5 * (ν * σ) ≤ ρ * σ by nlinarith
        r_pos := hr₀
        measurable_le_fld := fun G hG hG' => matrix_linear_exists_of_mvpoly_poly_lem_80 hG' (P.measurable_eq_lem_228 hG) (P.card_eq_of_measurable_lem hΔ.le hG) ?_
        measurable_le_fld_2 := fun G hG hG' => matrix_linear_exists_of_mvpoly_poly_lem_80 hG' (P.measurable_card_abs_le_lem hG) (P.card_eq_of_measurable_lem_12 hΔ.le hG) ?_
        tail := ?_
        prop_fld_844 := show 0 ≤ A * σ / (2 * n) by positivity
        abelian_heights_eq_lem_3072 := fun β => ?_
        small := ?_ }
    · rintro ω ⟨core_arithmetic_eq_lem_15176, hx⟩ β
      have h₁ := core_arithmetic_eq_lem_15176 β
      have h₂ := hG' _ hx β
      simp only [polynomial_rings_eq_lem_2610, abs_le] at h₁ h₂ ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    · rintro ω ⟨core_arithmetic_eq_lem_15176, hx⟩ β
      have h₁ := core_arithmetic_eq_lem_15176 β
      have h₂ := hG' _ hx β
      simp only [polynomial_rings_eq_lem_2610, ConvexMeasureNs1122.y, abs_le] at h₁ h₂ ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    · refine (ConvexMeasureNs342.abs_sum_exists_lem_22 j (by positivity) (mul_pos hρ hσ)).trans ?_
      have h₁ : P.r * P.Δ ^ b = c * (ε * ν) ^ b := by
        rw [← hr]
        simp only [P, mul_pow]
        ring
      rw [h₁, mul_pow, mul_div_mul_right _ _ (by positivity)]
      exact htail
    ·
      have hq : 5 * σ ≤ A * σ / (4 * n) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have h₁ : A * σ / n ≤ (P.A + P.Δ) / (j β + 1) :=
        div_le_div₀ (add_pos (mul_pos hA hσ) hΔ).le (le_add_of_nonneg_right hΔ.le) (by positivity) (hjn β)
      have h₂ : P.N ≤ σ := mul_le_of_le_one_left hσ.le (h_le_hyp_11900.trans hε₁)
      have h₃ : A * σ / n = 4 * (A * σ / (4 * n)) := by field_simp
      have h₄ : P.s = 2 * (A * σ / (4 * n)) := by
        simp only [P]
        field_simp
        norm_num
      linarith
    · have h₁ : -P.s ^ 2 / (4 * σ ^ 2) = -(A / (4 * n)) ^ 2 := by
        simp only [P]
        field_simp
        norm_num
      rw [h₁, show P.Δ = ε * P.N from rfl, mul_pow 3, mul_pow ε, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h_step_hyp_47216 (pow_nonneg hN.le _)
  · have h₁ : c * (ν / b) ^ b = P.r * (P.N / b) ^ b := by
      rw [← hr, mul_assoc, ← mul_pow]
      congr 2
      simp only [P]
      ring
    rw [h₁]
    exact mul_le_mul_of_nonneg_left (card_le_lem_528 hN) hr₀.le

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
