module

public import Proofs.ConvexMeasure.ConvexMeasureNs1770MeasurableAbsLePart2
import Proofs.ConvexMeasure.ConvexMeasureNs342ProdEqIntegrablePart2

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
open ConvexMeasureNs826 CoreArithmeticNs170

variable {B : Type} [Fintype B]

instance (j : B → ℕ) (κ : ℝ) : IsProbabilityMeasure (convexMeasureDef_662 j κ) := by unfold convexMeasureDef_662; infer_instance
theorem measurable_eq_lem_82 (s t : B → ℝ≥0) : Measurable (matrix_linear_prop_of_mvpoly_poly_lem_16 s t) := by
  unfold matrix_linear_prop_of_mvpoly_poly_lem_16; fun_prop
theorem measurable_abs_eq_lem : Measurable (polynomial_rings_eq_lem_2610 : ConvexMeasureSitesNs B → B → ℝ) := by
  unfold polynomial_rings_eq_lem_2610; fun_prop
namespace ConvexMeasureNs1122
variable (P : ConvexMeasureNs1122)
theorem measurable_eq_lem_112 : MeasurableSet (P.CoreArithmeticNs918 : Set (ConvexMeasureSitesNs B)) := by
  unfold CoreArithmeticNs918 polynomial_rings_eq_lem_2610; measurability
theorem measurable_eq_lem_64 : MeasurableSet (P.IsAbsSumExistsPred4 : Set (ConvexMeasureSitesNs B)) := by
  unfold IsAbsSumExistsPred4 polynomial_rings_eq_lem_2610
  exact P.measurable_eq_lem_112.inter
    (.union (by measurability) (measurableSet_le measurable_const (by fun_prop)))
theorem measurable_eq_lem_120 : MeasurableSet (P.IsAbsLePred50 : Set (ConvexMeasureSitesNs B)) := by
  unfold IsAbsLePred50 polynomial_rings_eq_lem_2610; measurability
theorem measurable_abs_lt_lem : MeasurableSet (P.PolynomialRingsNs1660 : Set (ConvexMeasureSitesNs B)) := by
  unfold PolynomialRingsNs1660 IsAbsLePred50 polynomial_rings_eq_lem_2610; measurability
theorem measurable_eq_lem_226 : Measurable (P.y : ConvexMeasureSitesNs B → B → ℝ) := by
  unfold y; fun_prop
theorem measurable_eq_lem_228 {G : Set (B → ℝ)} (h : MeasurableSet G) : MeasurableSet (P.absDef_52 G) :=
  P.measurable_eq_lem_120.inter (h.preimage (f := fun ω : ConvexMeasureSitesNs B => fun β => (ω β).2) (by fun_prop))
theorem measurable_card_abs_le_lem {G : Set (B → ℝ)} (h : MeasurableSet G) : MeasurableSet (P.absDef_334 G) :=
  P.measurable_eq_lem_120.inter (h.preimage P.measurable_eq_lem_226)

private theorem card_abs_mem_of_measurable_lem (hΔ : 0 ≤ P.Δ) {g : ℝ × ℝ → ℝ}
    (hg : MeasurePreserving (fun u : ℝ × ℝ => (u.1 + u.2, g u)) volume volume)
    {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.IsAbsLePred50 ∩ {ω : ConvexMeasureSitesNs B | (fun β => g (ω β)) ∈ G}) =
      ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G := by
  have hF := (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ B).comp
    (measurePreserving_pi _ _ fun _ : B => hg)
  refine Eq.trans ?_ ((hF.measure_preimage (((MeasurableSet.univ_pi fun _ : B =>
    measurableSet_Ico (a := P.A) (b := P.A + P.Δ)).prod h).nullMeasurableSet)).trans ?_)
  · congr 1
    ext ω
    exact ⟨fun h => ⟨fun i _ => h.1 i, h.2⟩, fun h => ⟨fun i => h.1 i trivial, h.2⟩⟩
  · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_pi_Ico]
    simp [ENNReal.ofReal_pow hΔ]

theorem card_eq_of_measurable_lem (hΔ : 0 ≤ P.Δ) {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.absDef_52 G) = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G :=
  P.card_abs_mem_of_measurable_lem hΔ (g := fun u => u.2) (measurePreserving_add_prod (volume : Measure ℝ) volume) h
theorem card_eq_of_measurable_lem_12 (hΔ : 0 ≤ P.Δ) {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.absDef_334 G) = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G :=
  P.card_abs_mem_of_measurable_lem hΔ (g := fun u => P.A + P.Δ - u.1) (((MeasurePreserving.id volume).prod
    (Measure.measurePreserving_sub_left volume _)).comp (Measure.measurePreserving_swap.comp
    (measurePreserving_prod_add (volume : Measure ℝ) volume))) h

private theorem flat (j : B → ℕ) {κ : ℝ} (hκ : 0 < κ) (hε : 0 < P.ε)
    (hε' : 100 * (Fintype.card B + 1) * P.ε ≤ 1) (hA : 0 ≤ P.A) (hΔ : 0 ≤ P.Δ)
    (hAN : P.A * P.N = P.ε * κ) (hN : P.N ^ 2 ≤ P.ε ^ 2 * κ)
    (hr : P.r = (ConvexMeasureNs342.convexMeasureDef_24 j κ fun _ => (P.A, 0)) * P.Δ ^ Fintype.card B)
    {G : Set (B → ℝ)} (hG : ∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) {S : Set (ConvexMeasureSitesNs B)}
    (hS : MeasurableSet S)
    (hvol : volume S = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G)
    (prod_prop_lem : ∀ ω ∈ S, ∀ β, |(ω β).1 - P.A| ≤ 4 * P.N ∧ |(ω β).2| ≤ 4 * P.N) :
    |(convexMeasureDef_662 j κ).real S - P.r * volume.real G| ≤
      10 * Fintype.card B * P.ε * (P.r * volume.real G) := by
  have hsub : G ⊆ Set.univ.pi fun _ => Set.Icc (0 : ℝ) (4 * P.N) := fun x hx =>
    Set.mem_univ_pi.2 fun β => hG x hx β
  have hfin : volume S ≠ ⊤ := by
    rw [hvol]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((measure_mono hsub).trans_lt
      (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top).ne
  have h_step_hyp_868 : volume.real S = P.Δ ^ Fintype.card B * volume.real G := by
    simp only [measureReal_def, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hΔ _)]
  have := ConvexMeasureNs342.card_abs_le_lem_20 j hκ hS hfin fun ω hω =>
    ConvexMeasureNs342.card_abs_le_lem_82 j hκ hε hε' hA hAN hN (prod_prop_lem ω hω)
  simpa only [h_step_hyp_868, hr, mul_assoc] using this
end ConvexMeasureNs1122

private theorem exp_le_lem_494 (b : ℕ) {n ε : ℝ} (hn : 0 < n) (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ 20 * n ≤ A ∧ Real.exp (-(A / (4 * n)) ^ 2) * 3 ^ b ≤ ε ^ 2 * ε ^ b := by
  have ht : Tendsto (fun A : ℝ => Real.exp (-(A / (4 * n)) ^ 2) * 3 ^ b) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_pow_atTop two_ne_zero).comp
      (tendsto_id.atTop_div_const (by positivity : (0 : ℝ) < 4 * n)))).mul_const ((3 : ℝ) ^ b)
  exact ((eventually_ge_atTop 1).and ((eventually_ge_atTop (20 * n)).and
    (ht.eventually (eventually_le_nhds (by positivity))))).exists

private theorem tendsto_le_lem_6 (m a : ℝ) {c : ℝ} (hc : 0 < c) : ∃ ρ : ℝ, 0 < ρ ∧ a ≤ ρ ∧ m / ρ ^ 2 ≤ c :=
  ((eventually_gt_atTop 0).and ((eventually_ge_atTop a).and
    ((tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)).eventually
      (eventually_le_nhds hc)))).exists

private theorem card_eq_lem_580 (j : B → ℕ) (A d : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (ConvexMeasureNs342.convexMeasureDef_24 j (σ ^ 2) fun _ => (A * σ, 0)) * (d * σ) ^ Fintype.card B *
        σ ^ Fintype.card B =
      (ConvexMeasureNs342.convexMeasureDef_24 j 1 fun _ => (A, 0)) * d ^ Fintype.card B := by
  simp only [ConvexMeasureNs342.convexMeasureDef_24, ConvexMeasureNs342.convex_measure_eq_lem_6116 _ hσ, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ]
  field_simp
  ring

theorem witt_subspace_eq_lem_3394 (j : B → ℕ) {ε : ℝ} (hε : 0 < ε) (hε' : 100 * (Fintype.card B + 1) * ε ≤ 1) :
    ∃ A ρ v₀ σ₀ : ℝ, 0 < A ∧ 0 < v₀ ∧ ∀ σ, σ₀ ≤ σ → ∃ P : ConvexMeasureNs1122, P.A = A * σ ∧ P.N = ε / A * σ ∧
      P.R = ρ * σ ∧
      P.ε = ε ∧ P.ConvexMeasureSitesNs2 j (σ ^ 2) ∧ v₀ ≤ P.r * volume.real (primeDef_218 B P.N) := by
  obtain ⟨n, hn, hjn⟩ : ∃ n : ℝ, 0 < n ∧ ∀ β, (j β : ℝ) + 1 ≤ n :=
    ⟨(Finset.univ.sup j : ℕ) + 1, by positivity, fun β => by
      exact_mod_cast Nat.add_le_add_right (Finset.le_sup (f := j) (Finset.mem_univ β)) 1⟩
  obtain ⟨A, hA1, h_le_hyp_4768, h_step_hyp_12108⟩ := exp_le_lem_494 (Fintype.card B) hn hε
  have hA : 0 < A := by linarith
  have prop_fld_734 : ε ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card B)) hε.le]
  set ν := ε / A
  have h_lt_hyp_468 : 0 < ν := by positivity
  have h_le_hyp_11900 : ν ≤ ε := div_le_self hε.le hA1
  have h_step_hyp_3204 : A * ν = ε := mul_div_cancel₀ ε hA.ne'
  have hd : ∀ κ : ℝ, 0 < κ → ∀ ω, 0 < ConvexMeasureNs342.convexMeasureDef_24 j κ ω := fun κ hκ ω =>
    Finset.prod_pos fun β _ => ConvexMeasureNs342.convex_measure_lt_lem_184 _ hκ _
  set c := (ConvexMeasureNs342.convexMeasureDef_24 j 1 fun _ => (A, 0)) * (ε * ν) ^ Fintype.card B
  have hc0 : 0 < c := mul_pos (hd 1 one_pos _) (by positivity)
  obtain ⟨ρ, hρ, h_step_hyp_35572, h_mem_hyp_3336⟩ := tendsto_le_lem_6 (∑ β, ((j β : ℝ) + 1)) (5 * ν)
    (by positivity : 0 < ε ^ 2 * (c * (ε * ν) ^ Fintype.card B))
  have abs_sum_le_lem_246 : 0 < (ν / Fintype.card B) ^ Fintype.card B := by
    rcases (Fintype.card B).eq_zero_or_pos with h | h
    · simp [h]
    · exact pow_pos (div_pos h_lt_hyp_468 (Nat.cast_pos.2 h)) _
  refine ⟨A, ρ, c * (ν / Fintype.card B) ^ Fintype.card B, max 3 (8 / (ε ^ 2 * ν)), hA,
    mul_pos hc0 abs_sum_le_lem_246, fun σ hσ => ?_⟩
  have h_mem_hyp_2798 : 3 ≤ σ := le_of_max_le_left hσ
  have h_lt_hyp_618 := (div_le_iff₀ (by positivity : (0 : ℝ) < ε ^ 2 * ν)).1 (le_of_max_le_right hσ)
  have h_le_hyp_11494 : 0 < σ := by linarith
  have hκ : (0 : ℝ) < σ ^ 2 := by positivity
  have hn' := hn.ne'
  have hσ' := h_le_hyp_11494.ne'
  obtain ⟨r, hr⟩ : ∃ r, r = (ConvexMeasureNs342.convexMeasureDef_24 j (σ ^ 2) fun _ => (A * σ, 0)) *
      (ε * (ν * σ)) ^ Fintype.card B := ⟨_, rfl⟩
  have hrs : r * σ ^ Fintype.card B = c := by
    rw [hr, ← mul_assoc ε ν σ]; exact card_eq_lem_580 j A (ε * ν) h_le_hyp_11494
  have hr0 : 0 < r := by rw [hr]; exact mul_pos (hd _ hκ _) (by positivity)
  obtain ⟨P, h_step_hyp_15192, hPN, h_step_hyp_25468, hPR, hPε, h_prod_le_hyp_18, hPs⟩ : ∃ P : ConvexMeasureNs1122, P.A = A * σ ∧ P.N = ν * σ ∧
      P.Δ = ε * (ν * σ) ∧ P.R = ρ * σ ∧ P.ε = ε ∧ P.r = r ∧ P.s = A * σ / (2 * n) :=
    ⟨⟨_, _, _, _, _, _, _⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have val_fld_4070 : 0 < P.N := by rw [hPN]; positivity
  have h_le_hyp_10234 : 0 ≤ P.Δ := by rw [h_step_hyp_25468]; positivity
  have h_step_hyp_46558 : P.Δ ≤ P.N := by rw [h_step_hyp_25468, hPN]; nlinarith [mul_pos h_lt_hyp_468 h_le_hyp_11494]
  have h_ne_zero_hyp_1368 : 0 < P.A := by rw [h_step_hyp_15192]; positivity
  have hAN : P.A * P.N = P.ε * σ ^ 2 := by rw [h_step_hyp_15192, hPN, hPε]; linear_combination σ ^ 2 * h_step_hyp_3204
  have hNN : P.N ^ 2 ≤ P.ε ^ 2 * σ ^ 2 := by rw [hPN, hPε, ← mul_pow]; gcongr
  have h_eq_hyp_2206 : P.r = (ConvexMeasureNs342.convexMeasureDef_24 j (σ ^ 2) fun _ => (P.A, 0)) * P.Δ ^ Fintype.card B := by
    rw [h_prod_le_hyp_18, h_step_hyp_15192, h_step_hyp_25468, hr]
  have prod_prop_lem : ∀ {G : Set (B → ℝ)}, (∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) →
      (∀ ω ∈ P.absDef_52 G, ∀ β, |(ω β).1 - P.A| ≤ 4 * P.N ∧ |(ω β).2| ≤ 4 * P.N) ∧
      ∀ ω ∈ P.absDef_334 G, ∀ β, |(ω β).1 - P.A| ≤ 4 * P.N ∧ |(ω β).2| ≤ 4 * P.N := by
    intro G hG
    refine ⟨fun ω hω β => ?_, fun ω hω β => ?_⟩
    all_goals
      have h1 := hω.1 β
      have h2 := hG _ hω.2 β
      simp only [polynomial_rings_eq_lem_2610, ConvexMeasureNs1122.y] at h1 h2
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  refine ⟨P, h_step_hyp_15192, hPN, hPR, hPε, ⟨hPε ▸ hε, hPε ▸ hε', by rw [h_step_hyp_25468, hPε, hPN], ?_, h_ne_zero_hyp_1368,
    ?_, h_prod_le_hyp_18 ▸ hr0, fun G hG h_eq_hyp_696 => P.flat j hκ (hPε ▸ hε) (hPε ▸ hε') h_ne_zero_hyp_1368.le h_le_hyp_10234 hAN hNN h_eq_hyp_2206 h_eq_hyp_696
      (P.measurable_eq_lem_228 hG) (P.card_eq_of_measurable_lem h_le_hyp_10234 hG) (prod_prop_lem h_eq_hyp_696).1,
    fun G hG h_eq_hyp_696 => P.flat j hκ (hPε ▸ hε) (hPε ▸ hε') h_ne_zero_hyp_1368.le h_le_hyp_10234 hAN hNN h_eq_hyp_2206 h_eq_hyp_696
      (P.measurable_card_abs_le_lem hG) (P.card_eq_of_measurable_lem_12 h_le_hyp_10234 hG) (prod_prop_lem h_eq_hyp_696).2, ?_, by rw [hPs]; positivity,
    ?_, ?_⟩, ?_⟩
  · rw [hPε, h_step_hyp_25468]; linarith [show ε * (ε * (ν * σ)) = σ * (ε ^ 2 * ν) by ring]
  · rw [hPN, hPR, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h_step_hyp_35572 h_le_hyp_11494.le
  · refine (ConvexMeasureNs342.abs_sum_exists_lem_22 j hκ (by rw [hPR]; positivity)).trans ?_
    rw [hPR, mul_pow, mul_div_mul_right _ _ (pow_ne_zero 2 hσ'), hPε, h_prod_le_hyp_18, h_step_hyp_25468]
    convert h_mem_hyp_3336 using 2
    rw [← hrs]; ring
  · intro β
    rw [hPs, h_step_hyp_15192, h_step_hyp_25468, hPN]
    have hq : 5 * σ ≤ A * σ / (4 * n) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith only [h_le_hyp_4768, h_le_hyp_11494]
    have h4 := div_le_div₀ (by positivity)
      (le_add_of_nonneg_right (a := A * σ) (by positivity : 0 ≤ ε * (ν * σ))) (by positivity)
      (hjn β)
    have : ν * σ ≤ σ := by nlinarith only [h_le_hyp_11900, prop_fld_734, h_le_hyp_11494]
    linarith [show A * σ / (2 * n) = 2 * (A * σ / (4 * n)) by ring,
      show A * σ / n = 4 * (A * σ / (4 * n)) by ring]
  · rw [hPs, hPN, hPε, h_step_hyp_25468, show -(A * σ / (2 * n)) ^ 2 / (4 * σ ^ 2) = -(A / (4 * n)) ^ 2 by
      field_simp; ring]
    have := mul_le_mul_of_nonneg_right h_step_hyp_12108
      (pow_nonneg (by positivity : (0 : ℝ) ≤ ν * σ) (Fintype.card B))
    convert this using 1 <;> ring
  · rw [h_prod_le_hyp_18]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (card_le_lem_528 val_fld_4070) hr0.le)
    rw [hPN, ← hrs]; ring

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
