module

public import Proofs.ArtinGalois.ArtinGaloisNs2494ArtinGaloisLe
public import Proofs.ConvexMeasure.ConvexMeasureNs324SumExists78
public import Proofs.ConvexMeasure.AnalyticZeroFreeBoxConvexMeasureLe
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLtPart3
public import Proofs.ArtinGalois.QuantitativeArtinGaloisEqPart10

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2494
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem zmod_eq_lem_988 (E : SchemesCurvesNs564 L) (r : ℕ) {q : ℕ} (X : towerBound → convexMeasureDef_696 E.w.D q) (o : towerBound) :
    E.tensor_liouville_le_lem_2 r X o = fun c => (((X o c).val : ℤ) : ZMod (E.P ^ r)) := by
  funext c
  simp only [SchemesCurvesNs564.tensor_liouville_le_lem_2, AnalyticZeroFree.Field.zmodDef_370, Quantitative.CombinatoricsGraphNs232.artinGaloisDef_1058]
  rw [Quantitative.CombinatoricsGraphNs232.artin_galois_eq_lem_4590 E.w]

theorem artin_galois_le_lem_270 {A B : towerBound → Prop} (h : ∀ o, A o → B o) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B :=
  measureReal_mono fun o ho => h o ho

theorem artin_galois_le_lem_2114 (E : SchemesCurvesNs564 L) {m r q : ℕ} (hq : E.IsArtinGaloisLePred72 m (2 * r) q) : E.P ^ (2 * r) ≤ q := by
  have h1 := hq.2.1
  have hP0 : E.P ≠ 0 := (Fact.out : E.P.Prime).ne_zero
  have h3 : 1 ≤ E.Υ ^ 4 := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (pow_ne_zero _ hP0))
  exact_mod_cast (Nat.le_mul_of_pos_right _ h3).trans (by exact_mod_cast h1)

theorem log_card_le_lem_226 (E : SchemesCurvesNs564 L) {m r q : ℕ} (h_step_hyp_14174 : ConvexMeasureNs1540 E.w E.sc m q) (hq : E.IsArtinGaloisLePred72 m (2 * r) q) :
    (Fintype.card E.w.D : ℝ) * ((2 * r : ℕ) * Real.log (E.P : ℝ)) ≤ E.sc.T := by
  have hP0 : 0 < E.P := Nat.pos_of_ne_zero (Fact.out : E.P.Prime).ne_zero
  have h1 : ((E.P ^ (2 * r) : ℕ) : ℝ) ≤ q := by exact_mod_cast artin_galois_le_lem_2114 E hq
  have h2 : Real.log ((E.P ^ (2 * r) : ℕ) : ℝ) ≤ Real.log q :=
    Real.log_le_log (by positivity) h1
  push_cast at h2
  rw [Real.log_pow] at h2
  exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h_step_hyp_14174.2

theorem log_card_le_lem_154 (E : SchemesCurvesNs564 L) {m r q j : ℕ} (hj : j < r) (h_step_hyp_14174 : ConvexMeasureNs1540 E.w E.sc m q)
    (hq : E.IsArtinGaloisLePred72 m (2 * r) q) : Real.log (Fintype.card (convexMeasureDef_696 E.w.D (E.P ^ (j + 1)))) ≤ E.sc.T := by
  have hP1 : 1 ≤ (E.P : ℝ) := by exact_mod_cast (Fact.out : E.P.Prime).one_lt.le
  simp only [AnalyticZeroFree.Field.convexMeasureDef_696, Fintype.card_fun, ZMod.card]
  push_cast
  rw [Real.log_pow, Real.log_pow]
  refine le_trans ?_ (log_card_le_lem_226 E h_step_hyp_14174 hq)
  have hl : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
  have hj' : ((j + 1 : ℕ) : ℝ) ≤ ((2 * r : ℕ) : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ 2 * r)
  push_cast at hj'
  push_cast
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj' hl) (by positivity)

theorem norm_le_of_poly_log_height_lem (k : ℕ) (E : SchemesCurvesNs564 L) (hE : E.ConvexMeasureSitesNs2 (4 * k + 20)) {m r q : ℕ} (hq : E.IsArtinGaloisLePred72 m (2 * r) q) :
    (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) / q ≤ (E.sc.T ^ (4 * (k + 3) + 4))⁻¹ := by
  obtain ⟨hcR, hZT, -⟩ := hE
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := by linarith
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have hW := E.exp_eventually_lem_18.1.2
  have h_mem_hyp_3552 : E.sc.T ^ E.matrixDef_284 ≤ E.g.β := hW.2.2.1
  have hlo : (E.g.β * E.sc.T) ^ E.matrixDef_284 ≤ E.sc.lo := hW.2.2.2.1
  have h_le_hyp_2972 : 1 ≤ E.g.β := le_trans (one_le_pow₀ val_fld_5822) h_mem_hyp_3552
  have h_le_hyp_5510 : E.sc.T ^ (4 * k + 20) ≤ E.sc.lo := by
    calc E.sc.T ^ (4 * k + 20) ≤ E.sc.T ^ E.matrixDef_284 := pow_le_pow_right₀ val_fld_5822 hcR
      _ ≤ (E.g.β * E.sc.T) ^ E.matrixDef_284 := pow_le_pow_left₀ (by linarith) (by nlinarith) _
      _ ≤ E.sc.lo := hlo
  have h_le_hyp_3136 : 1 ≤ E.sc.lo := le_trans (one_le_pow₀ val_fld_5822) h_le_hyp_5510
  have h_le_hyp_814 : E.sc.lo ≤ (E.Υ : ℝ) := by
    have := E.prop_fld_1228
    simp only [SchemesCurvesNs564.Υ]
    push_cast
    nlinarith
  have h_le_hyp_10282 : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ (by linarith) (by omega)) hZT
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h5 : (Fintype.card E.w.D : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by
      have : (Fintype.card E.w.D : ℝ) < 2 ^ Fintype.card E.w.D := by
        exact_mod_cast Nat.lt_two_pow_self
      have h2 : (2 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast (E.p.1.P).prop.two_le
      exact this.le.trans (pow_le_pow_left₀ (by norm_num) h2 _)
    exact h5.trans E.pow_le
  have hq' : ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 4 ≤ q := by
    have h1 := hq.2.1
    have hP0 : 0 < E.P := Nat.pos_of_ne_zero (Fact.out : E.P.Prime).ne_zero
    have h2 : E.P ^ r ≤ E.P ^ (2 * r) := Nat.pow_le_pow_right hP0 (by omega)
    have h3 : E.P ^ r * E.Υ ^ 4 ≤ q := le_trans (Nat.mul_le_mul_right _ h2) (by exact_mod_cast h1)
    exact_mod_cast h3
  have h_prod_le_hyp_18 : (0 : ℝ) < ((E.P ^ r : ℕ) : ℝ) := by
    have : 0 < E.P ^ r := pow_pos (Nat.pos_of_ne_zero (Fact.out : E.P.Prime).ne_zero) _
    exact_mod_cast this
  have h_le_hyp_11730 : (1 : ℝ) ≤ E.Υ := h_le_hyp_3136.trans h_le_hyp_814
  have h_le_hyp_6136 : E.sc.T ^ (4 * k + 20) ≤ (E.Υ : ℝ) ^ 4 :=
    (h_le_hyp_5510.trans h_le_hyp_814).trans (le_self_pow₀ h_le_hyp_11730 (by norm_num))
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) hq'
  rw [div_le_iff₀ polynomial_rings_eq_lem_1442]
  have h_prime_mem_hyp_6 : (0 : ℝ) < E.sc.T ^ (4 * (k + 3) + 4) := by positivity
  rw [inv_mul_eq_div, le_div_iff₀ h_prime_mem_hyp_6]
  have e1 : E.sc.T ^ (4 * k + 20) = E.sc.T ^ (4 * (k + 3) + 4) * E.sc.T ^ 4 := by
    rw [← pow_add]; ring_nf
  have val_fld_1524 : E.sc.T ≤ E.sc.T ^ 4 := le_self_pow₀ val_fld_5822 (by norm_num)
  calc (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) * E.sc.T ^ (4 * (k + 3) + 4)
      ≤ E.sc.T * ((E.P ^ r : ℕ) : ℝ) * E.sc.T ^ (4 * (k + 3) + 4) := by gcongr; exact hd.trans h_le_hyp_10282
    _ ≤ ((E.P ^ r : ℕ) : ℝ) * (E.sc.T ^ (4 * (k + 3) + 4) * E.sc.T ^ 4) := by
        have h := mul_le_mul_of_nonneg_left val_fld_1524 (mul_pos h_prod_le_hyp_18 h_prime_mem_hyp_6).le
        linarith [h]
    _ ≤ ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 4 := by rw [← e1]; gcongr
    _ ≤ q := hq'

theorem abelian_heights_le_of_log_lem_6 (k : ℕ) (E : SchemesCurvesNs564 L) (hE : E.ConvexMeasureSitesNs2 (4 * k + 20)) {B δ : ℝ} (hB0 : 0 ≤ B)
    (hB : B ≤ E.sc.T * (E.A : ℝ) ^ 2) (prop_fld_1244 : 0 ≤ δ) (hδ : δ ≤ (E.sc.T ^ (k + 3))⁻¹ / 8) :
    (E.A : ℝ) * δ * (2 * Real.sqrt B + E.A * δ) ≤ E.g.β ^ 2 * (E.Z ^ k)⁻¹ := by
  obtain ⟨hcR, hZT, -⟩ := hE
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := by linarith [E.sc.artin_galois_le_lem_1846]
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_le_hyp_10282 : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ (by linarith) (by omega)) hZT
  have h_le_hyp_2972 : 1 ≤ E.g.β := le_trans (one_le_pow₀ val_fld_5822) E.exp_eventually_lem_18.1.2.2.2.1
  have h_step_hyp_12108 : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (by positivity)
  have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ E.A := E.A.2
  have hsB : Real.sqrt B ≤ E.sc.T * E.A := by
    rw [Real.sqrt_le_left]
    · nlinarith [mul_le_mul_of_nonneg_right val_fld_5822 (sq_nonneg (E.A : ℝ))]
    · positivity
  have h_mem_hyp_3950 : δ ≤ E.sc.T := by
    have : (E.sc.T ^ (k + 3))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_5822)
    linarith
  have h1 : (E.A : ℝ) * δ * (2 * Real.sqrt B + E.A * δ) ≤ 3 * E.sc.T * (E.A : ℝ) ^ 2 * δ := by
    have combinatoricsGraphDef_90 : 0 ≤ (E.A : ℝ) * δ := mul_nonneg h_ne_zero_hyp_1368 prop_fld_1244
    have : 2 * Real.sqrt B + E.A * δ ≤ 3 * (E.sc.T * E.A) := by nlinarith
    nlinarith
  have h_mem_hyp_2734 : (0 : ℝ) < E.sc.T ^ (k + 3) := by positivity
  have h_lt_hyp_1880 : (0 : ℝ) < E.Z ^ k := by positivity
  have h2 : 3 * E.sc.T * (E.A : ℝ) ^ 2 * δ ≤ 3 * E.sc.T * (E.A : ℝ) ^ 2 * ((E.sc.T ^ (k + 3))⁻¹ / 8) :=
    mul_le_mul_of_nonneg_left hδ (by positivity)
  refine h1.trans (h2.trans ?_)
  rw [h_step_hyp_12108]
  have h_step_hyp_18018 : E.Z ^ (k + 2) ≤ E.sc.T ^ (k + 2) := pow_le_pow_left₀ (by linarith) h_le_hyp_10282 _
  rw [show 3 * E.sc.T * (E.g.β * E.Z) ^ 2 * ((E.sc.T ^ (k + 3))⁻¹ / 8) =
      E.g.β ^ 2 * (3 * E.sc.T * E.Z ^ 2 / (8 * E.sc.T ^ (k + 3))) by field_simp]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ h_lt_hyp_1880]
  have e2 : E.sc.T ^ (k + 3) = E.sc.T * E.sc.T ^ (k + 2) := by ring
  have matrix_linear_eq_lem_9940 : E.Z ^ 2 * E.Z ^ k = E.Z ^ (k + 2) := by ring
  rw [e2]
  nlinarith [h_step_hyp_18018, mul_le_mul_of_nonneg_left h_step_hyp_18018 (by linarith : (0 : ℝ) ≤ E.sc.T)]

theorem val_iff_lem_46 (E : SchemesCurvesNs564 L) {m r q : ℕ} (σ : ℕ → ℝ) (hσ : Antitone σ) (hA : ∀ j, σ j ≤ E.A)
    (h0 : ∀ j, r ≤ j → σ j = 0) (h_step_hyp_14174 : ConvexMeasureNs1540 E.w E.sc m q) (hq : E.IsArtinGaloisLePred72 m (2 * r) q) :
    Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 ≤ E.sc.T * (E.A : ℝ) ^ 2 := by
  have hP1 : 1 ≤ (E.P : ℝ) := by exact_mod_cast (Fact.out : E.P.Prime).one_lt.le
  have hl : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
  have hs : ∑ j ∈ Finset.range r, σ j ^ 2 ≤ r * (E.A : ℝ) ^ 2 := by
    calc ∑ j ∈ Finset.range r, σ j ^ 2 ≤ ∑ _j ∈ Finset.range r, (E.A : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have h_le_hyp_4894 : 0 ≤ σ j := by
            have := hσ (le_of_lt (Finset.mem_range.1 hj))
            rw [h0 r le_rfl] at this
            exact this
          exact pow_le_pow_left₀ h_le_hyp_4894 (hA j) 2
      _ = r * (E.A : ℝ) ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have ht := log_card_le_lem_226 E h_step_hyp_14174 hq
  push_cast at ht
  have hx : 0 ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) * r := by positivity
  have he : (Fintype.card E.w.D : ℝ) * (2 * r * Real.log (E.P : ℝ)) =
      2 * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) * r) := by ring
  have hr : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) * r ≤ E.sc.T := by linarith
  calc (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2
      ≤ Fintype.card E.w.D * Real.log (E.P : ℝ) * (r * (E.A : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (Fintype.card E.w.D * Real.log (E.P : ℝ) * r) * (E.A : ℝ) ^ 2 := by ring
    _ ≤ E.sc.T * (E.A : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hr (by positivity)

theorem log_card_sum_eq_zero_lem_2 : ∀ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m r q : ℕ) [NeZero q] (σ : ℕ → ℝ) (X : towerBound → convexMeasureDef_696 E.w.D q),
      Antitone σ → (∀ j, σ j ≤ E.A) → (∀ j, r ≤ j → σ j = 0) → ConvexMeasureNs1540 E.w E.sc m q → E.IsArtinGaloisLePred72 m (2 * r) q →
      MatrixLinearNs1134 X →
      norm_integral_eq_of_measurable_lem (E.prodDef_2 σ r X) ^ 2 ≤
        Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 + E.g.β ^ 2 * (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨4 * k + 20, fun E hE m r q _ σ X hσ hA h0 h_step_hyp_14174 hq hX => ?_⟩
  have hP0 : E.P ≠ 0 := (Fact.out : E.P.Prime).ne_zero
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ hP0⟩
  have h_le_hyp_13692 : (100 : ℝ) ≤ E.sc.T := E.sc.artin_galois_le_lem_1846
  have hk : E.P ^ r ≤ q := by
    have h1 := hq.2.1
    have h2 : E.P ^ r ≤ E.P ^ (2 * r) := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hP0) (by omega)
    have h3 : 1 ≤ E.Υ ^ 4 := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (pow_ne_zero _ hP0))
    exact_mod_cast (h2.trans (Nat.le_mul_of_pos_right _ h3)).trans (by exact_mod_cast h1)
  have h_det_hyp_82 : MatrixLinearNs1134 fun o (_ : Unit) => X o :=
    CombinatoricsGraphVarNs.convex_measure_prop_of_bij_lem_18 hX (Equiv.funUnique Unit (convexMeasureDef_696 E.w.D q)).symm.bijective
  obtain ⟨Ê, h_step_hyp_59994, hpr⟩ := ConvexMeasureNs324.card_zmod_ne_lem_4 (ι := Unit) (E.P ^ r) (fun _ => q)
    (fun _ => X) (fun _ => hk) h_det_hyp_82
  set V := Ê () with h_step_hyp_56340
  have hV : MatrixLinearNs1134 V := ((convex_measure_iff_lem_316 (E := Ê)).1 h_step_hyp_59994).1 ()
  set τ : ℝ := (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) / q with h_step_hyp_22742
  set τ' : ℝ := (E.sc.T ^ (4 * (k + 3) + 4))⁻¹ with h_step_hyp_7552
  have h_le_hyp_8702 : 0 ≤ τ := by positivity
  have h_mem_hyp_2746 : τ ≤ τ' := norm_le_of_poly_log_height_lem k E hE hq
  have h_step_hyp_12626 : card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 r X o ≠ V o) ≤ τ := by
    refine le_trans (le_of_eq ?_) (hpr ())
    simp only [zmod_eq_lem_988 E r X, ne_comm, h_step_hyp_56340]
  have h_le_hyp_9012 : τ' ≤ 1 / 4 := by
    rw [h_step_hyp_7552]
    have : (4 : ℝ) ≤ E.sc.T ^ (4 * (k + 3) + 4) :=
      le_trans (by linarith) (le_self_pow₀ (by linarith) (by omega))
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  set δ := 2 * coreArithmeticDef_620 (τ + τ') E.sc.T with h_step_hyp_59250
  have matrix_eq_lem_1888 := ConvexMeasureNs910.log_eventually_lem_36 (c₁ := k + 3) h_le_hyp_13692 h_le_hyp_8702 h_mem_hyp_2746 h_step_hyp_7552
  have prop_fld_1244 : 0 ≤ δ := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hδ : δ ≤ (E.sc.T ^ (k + 3))⁻¹ / 8 := by rw [h_step_hyp_59250]; linarith
  have hdist : ∀ j < r, dist (IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 (j + 1) X)) (IsMvpolyPolyIdealEqZeroPred12 E.w.W (IsArtinGaloisLePred82 E (j + 1) V)) ≤ δ := by
    intro j hj
    have e := artin_galois_eq_lem_3510 E (Nat.succ_le_of_lt hj) X
    have h_step_hyp_2290 : Loc (E.tensor_liouville_le_lem_2 (j + 1) X) := by
      have e' : E.tensor_liouville_le_lem_2 (j + 1) X = (fun x c => (((x c).val : ℤ) : ZMod (E.P ^ (j + 1)))) ∘ X :=
        funext fun o => zmod_eq_lem_988 E (j + 1) X o
      rw [e']
      exact Loc.comp hX.1 _
    have h_subset_hyp_150 : Loc (IsArtinGaloisLePred82 E (j + 1) V) := Loc.comp hV.1 (fun v c => zmodZmodDef E.P (j + 1) (v c))
    have h_step_hyp_63348 : card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 (j + 1) X o ≠ IsArtinGaloisLePred82 E (j + 1) V o) ≤ τ + τ' := by
      refine (artin_galois_le_lem_270 fun o ho h => ho ?_).trans (h_step_hyp_12626.trans (by linarith))
      rw [e]
      unfold IsArtinGaloisLePred82
      rw [h]
    exact convex_measure_le_of_log_card_lem_4 E.w.W h_step_hyp_2290 h_subset_hyp_150 h_step_hyp_63348 (by linarith) (log_card_le_lem_154 E hj h_step_hyp_14174 hq)
  have h_eq_hyp_1326 := log_sqrt_card_le_lem_4 E σ X V hσ h0 hA hV prop_fld_1244 hdist
  refine h_eq_hyp_1326.trans ((add_le_add_iff_left _).2 ?_)
  exact abelian_heights_le_of_log_lem_6 k E hE (by positivity) (val_iff_lem_46 E σ hσ hA h0 h_step_hyp_14174 hq) prop_fld_1244 hδ

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2494

end
