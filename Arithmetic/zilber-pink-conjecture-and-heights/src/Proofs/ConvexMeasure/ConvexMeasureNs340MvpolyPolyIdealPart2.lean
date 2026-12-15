module

public import Proofs.ConvexMeasure.ConvexMeasureNs340LenCoreArithmeticEqPart2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.ConvexMeasureNs340


def mvpolyPolyIdealDef (c b x : ℝ) : ℝ≥0∞ := if b ≤ x then ENNReal.ofReal (Real.exp c) else 0

def convex_measure_eq_lem_2594 (φ : ℝ → ℝ) (B : Finset ℝ) (x : ℝ) : ℝ≥0∞ := B.sup fun b => mvpolyPolyIdealDef (φ b) b x

section convex_measure_eq_lem_2594
variable {φ : ℝ → ℝ}

private theorem witt_subspace_eq_of_sum_lem_14 (c b : ℝ) :
    mvpolyPolyIdealDef c b = (Ici b).indicator fun _ => ENNReal.ofReal (Real.exp c) := by
  ext x; simp [mvpolyPolyIdealDef, indicator_apply]

theorem measurable_exp_integral_eq_lem (c b : ℝ) : Measurable (mvpolyPolyIdealDef c b) := by
  rw [witt_subspace_eq_of_sum_lem_14]; exact measurable_const.indicator measurableSet_Ici

theorem exp_integral_eq_lem_10 (μ : Measure ℝ) (c b : ℝ) :
    ∫⁻ x, mvpolyPolyIdealDef c b x ∂μ = ENNReal.ofReal (Real.exp c) * μ (Ici b) := by
  rw [witt_subspace_eq_of_sum_lem_14, lintegral_indicator_const measurableSet_Ici]

theorem measurable_eq_lem_30 (b : ℝ) (B : Finset ℝ) (x : ℝ) :
    convex_measure_eq_lem_2594 φ (insert b B) x = mvpolyPolyIdealDef (φ b) b x ⊔ convex_measure_eq_lem_2594 φ B x :=
  Finset.sup_insert

theorem measurable_exp_mono_le_lem (B : Finset ℝ) : Measurable (convex_measure_eq_lem_2594 φ B) :=
  Monotone.measurable fun _ _ h => Finset.sup_mono_fun fun b _ => by
    unfold mvpolyPolyIdealDef; split_ifs <;> first | exact le_rfl | exact zero_le | (exfalso; linarith)

theorem convex_measure_le_lem_556 (hφ : Monotone φ) (B : Finset ℝ) (x : ℝ) :
    convex_measure_eq_lem_2594 φ B x ≤ ENNReal.ofReal (Real.exp (φ x)) :=
  Finset.sup_le fun b _ => by
    unfold mvpolyPolyIdealDef; split_ifs with hb
    exacts [ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hφ hb)), zero_le]

theorem convex_measure_eq_of_mono_lem_2 (hφ : Monotone φ) {B : Finset ℝ} {b b' : ℝ} (hb' : b' ∈ B)
    (last : ∀ c ∈ B, c ≤ b') (hb : b' ≤ b) (x : ℝ) :
    mvpolyPolyIdealDef (φ b) b x ⊓ convex_measure_eq_lem_2594 φ B x = mvpolyPolyIdealDef (φ b') b x := by
  unfold mvpolyPolyIdealDef; split_ifs with hx
  · have hs : convex_measure_eq_lem_2594 φ B x = ENNReal.ofReal (Real.exp (φ b')) := le_antisymm
      (Finset.sup_le fun c hc => by
        rw [mvpolyPolyIdealDef, if_pos ((last c hc).trans (hb.trans hx))]; gcongr; exact hφ (last c hc))
      ((if_pos (hb.trans hx)).symm.trans_le (Finset.le_sup (f := fun c => mvpolyPolyIdealDef (φ c) c x) hb'))
    rw [hs, inf_eq_right]; gcongr; exact hφ hb
  · exact inf_le_left.antisymm zero_le

theorem integral_prop_of_cont_exp_lem (hφ : Continuous φ) (μ : Measure ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂μ ≤
      ⨆ t : Finset ℚ, ∫⁻ x, convex_measure_eq_lem_2594 φ (t.image (↑)) x ∂μ := by
  calc _ ≤ ∫⁻ x, ⨆ t : Finset ℚ, convex_measure_eq_lem_2594 φ (t.image (↑)) x ∂μ := lintegral_mono fun x => by
        obtain ⟨u, -, hu, lim⟩ := Real.exists_seq_rat_strictMono_tendsto x
        exact le_of_tendsto'
          (((ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp hφ)).tendsto x).comp lim)
          fun n => le_iSup_of_le {u n} (by simp [convex_measure_eq_lem_2594, mvpolyPolyIdealDef, (hu n).le])
    _ = _ := lintegral_iSup_directed_of_measurable (fun _ => measurable_exp_mono_le_lem _)
        (Monotone.directed_le fun _ _ h _ => Finset.sup_mono (Finset.image_subset_image h))

end convex_measure_eq_lem_2594

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : PolynomialRingsNs2058 E E}

def convexMeasureDef_794 (ρ : CoreArithmeticNs1212 r) (e : E) (φ : ℝ → ℝ) (B : Finset ℝ) : ρ.Sub Unit :=
  (B.sup fun b => ρ.poly_tot_deg_mem_of_mvpoly_lem e b ⟨0, φ b⟩) ⊔ ρ.K ⟨0, 0⟩

theorem convex_measure_eq_lem_4200 (ρ : CoreArithmeticNs1212 r) (e : E) (φ : ℝ → ℝ) (b : ℝ) (B : Finset ℝ) :
    convexMeasureDef_794 ρ e φ (insert b B) = ρ.poly_tot_deg_mem_of_mvpoly_lem e b ⟨0, φ b⟩ ⊔ convexMeasureDef_794 ρ e φ B := by
  simp [convexMeasureDef_794, sup_assoc]

theorem convex_measure_le_lem_1564 (ρ : CoreArithmeticNs1212 r) (e : E) (φ : ℝ → ℝ) (B : Finset ℝ) :
    ρ.K ⟨0, 0⟩ ≤ convexMeasureDef_794 ρ e φ B :=
  le_sup_right

theorem convex_measure_le_lem_2150 (ρ : CoreArithmeticNs1212 r) (e : E) (φ : ℝ → ℝ) {b : ℝ} {B : Finset ℝ} (hb : b ∈ B) :
    ρ.poly_tot_deg_mem_of_mvpoly_lem e b ⟨0, φ b⟩ ≤ convexMeasureDef_794 ρ e φ B :=
  le_sup_of_le_left (Finset.le_sup (f := fun b => ρ.poly_tot_deg_mem_of_mvpoly_lem e b ⟨0, φ b⟩) hb)

variable (h : CoreArithmeticNs2054 r) {ρ : CoreArithmeticNs1212 r} (W : ConvexMeasureNs1968 ρ) {φ : ℝ → ℝ}
include h

theorem integral_eq_lem_110 (e : E) (b c : ℝ) :
    ρ.M.rel (ρ.poly_tot_deg_mem_of_mvpoly_lem e b ⟨0, c⟩) (ρ.K ⟨0, 0⟩) = ∫⁻ x, mvpolyPolyIdealDef c b x ∂(artinGaloisDef_40 h W e).schemes_curves_eq_lem_2 := by
  rw [exp_integral_eq_lem_10, h.exp_eq_lem_138, ← convex_measure_eq_lem_1974 h ρ, ← convex_measure_eq_lem_3256 h W,
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem convex_measure_eq_of_mono_lem_34 (hφ : Monotone φ) (e : E) {B : Finset ℝ} {b b' : ℝ} (hb' : b' ∈ B)
    (last : ∀ c ∈ B, c ≤ b') (hb : b' ≤ b) :
    ρ.poly_tot_deg_mem_of_mvpoly_lem e b ⟨0, φ b⟩ ⊓ convexMeasureDef_794 ρ e φ B = ρ.poly_tot_deg_mem_of_mvpoly_lem e b ⟨0, φ b'⟩ :=
  le_antisymm ((h.core_arithmetic_le_lem_5442 ρ e b _ _).trans' (inf_le_inf_left _ (sup_le (Finset.sup_le
    fun c hc => (convex_measure_le_lem_3350 ρ e (hφ (last c hc)) le_rfl).trans (convex_measure_le_lem_1070 ρ e c _))
      le_sup_right)))
    (le_inf (convex_measure_le_lem_3350 ρ e (hφ hb) le_rfl)
      ((convex_measure_le_lem_3350 ρ e le_rfl hb).trans (convex_measure_le_lem_2150 ρ e φ hb')))

theorem integral_eq_of_mono_lem (hφ : Monotone φ) (e : E) (B : Finset ℝ) :
    ρ.M.rel (convexMeasureDef_794 ρ e φ B) (ρ.K ⟨0, 0⟩) = ∫⁻ x, convex_measure_eq_lem_2594 φ B x ∂(artinGaloisDef_40 h W e).schemes_curves_eq_lem_2 := by
  induction B using Finset.induction_on_max with
  | empty => simp [convexMeasureDef_794, convex_measure_eq_lem_2594, ρ.M.matrix_linear_eq_zero_lem_1078]
  | insert a s hlt ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa [convexMeasureDef_794, convex_measure_eq_lem_2594, ρ.M.matrix_linear_eq_lem_12718] using integral_eq_lem_110 h W e a (φ a)
    have absDef_164 := core_arithmetic_eq_lem_17832 (convex_measure_le_lem_212 ρ e a ⟨0, φ a⟩) (convex_measure_le_lem_1564 ρ e φ s)
    have key := convex_measure_eq_of_mono_lem_2 hφ (s.max'_mem hs) (s.le_max' · ·) (hlt _ (s.max'_mem hs)).le
    rw [convex_measure_eq_of_mono_lem_34 h hφ e (s.max'_mem hs) (s.le_max' · ·) (hlt _ (s.max'_mem hs)).le,
      ← convex_measure_eq_lem_4200, integral_eq_lem_110 h W, integral_eq_lem_110 h W, ih] at absDef_164
    refine (ENNReal.add_left_inj ?_).1 (absDef_164.trans ?_)
    · rw [← integral_eq_lem_110 h W]; exact core_arithmetic_ne_lem_28 h ρ e a _
    rw [← lintegral_add_left (measurable_exp_integral_eq_lem _ _), ← lintegral_add_left (measurable_exp_mono_le_lem _)]
    exact lintegral_congr fun x => by
      rw [measurable_eq_lem_30, ← key]; exact (min_add_max _ _).symm.trans (add_comm _ _)

theorem exp_integral_eq_of_cont_mono_lem (hφ : Monotone φ) (hφ' : Continuous φ) (e : E) {T : ρ.Sub Unit}
    (hK : ρ.K ⟨0, 0⟩ ≤ T) (below : ∀ b, ρ.poly_tot_deg_mem_of_mvpoly_lem e b ⟨0, φ b⟩ ≤ T)
    (span : ∀ ε > (0 : ℝ≥0∞), ∃ B, ρ.M.rel T (convexMeasureDef_794 ρ e φ B) ≤ ε) :
    ρ.M.rel T (ρ.K ⟨0, 0⟩) = ∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂(artinGaloisDef_40 h W e).schemes_curves_eq_lem_2 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_)
    ((integral_prop_of_cont_exp_lem hφ' _).trans (iSup_le fun t => ?_))
  · obtain ⟨B, hB⟩ := span ε (ENNReal.coe_pos.2 hε)
    rw [add_comm]
    exact (ρ.M.convex_measure_le_lem_2974 _ _ _).trans (add_le_add hB
      ((integral_eq_of_mono_lem h W hφ e B).trans_le (lintegral_mono (convex_measure_le_lem_556 hφ B))))
  · rw [← integral_eq_of_mono_lem h W hφ]
    exact ρ.M.convex_measure_le_lem_2076 (sup_le (Finset.sup_le fun b _ => below b) hK) _

theorem exp_norm_integral_eq_lem (e : E) :
    ∫⁻ x, ENNReal.ofReal (Real.exp x) ∂(artinGaloisDef_40 h W e).schemes_curves_eq_lem_2 =
      ENNReal.ofReal (Real.exp (‖e‖ ^ 2 / 2)) := by
  simpa [exp_norm_eq_lem_20 h] using (exp_integral_eq_of_cont_mono_lem h W (φ := fun x => 0 + x) (monotone_id.const_add 0)
    (by fun_prop) e le_sup_right (fun b => convex_measure_le_lem_3028 ρ e b 0) fun ε hε => by
      obtain ⟨B, hB⟩ := h.core_arithmetic_le_lem_5610 ρ e 0 hε
      exact ⟨B, (ρ.M.convex_measure_le_lem_2076 (sup_le_sup_left (convex_measure_le_lem_1564 ρ e _ B) _) _).trans
        ((ρ.M.matrix_linear_eq_lem_12718 _ _).trans_le hB)⟩).symm

theorem convex_measure_exists_lem_214 (e : E) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ b, ρ.M.rel (ρ.U ⟨0, c⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.poly_tot_deg_mem_of_mvpoly_lem e b ⟨0, c⟩) ≤ ε := by
  obtain ⟨δ, -, hδ, h_le_hyp_7184⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  obtain ⟨b, hb⟩ : ∃ b, b = Real.log δ - c - ‖e‖ ^ 2 / 2 := ⟨_, rfl⟩
  refine ⟨b, ((ENNReal.le_sub_of_add_le_right (core_arithmetic_ne_lem_28 h ρ e b c)
    (ρ.M.rel_add (convex_measure_le_lem_212 ρ e b _) (convex_measure_le_lem_1070 ρ e b c)).ge).trans (le_trans ?_ h_le_hyp_7184.le))⟩
  have key : Real.exp c * (Real.exp (‖e‖ ^ 2 / 2) * Real.exp b) = δ := by
    rw [← Real.exp_add, ← Real.exp_add, hb]; ring_nf; exact Real.exp_log (ENNReal.ofReal_pos.1 hδ)
  rw [exp_norm_eq_lem_20 h, h.exp_eq_lem_138, ← convex_measure_eq_lem_1974 h ρ, ← ENNReal.ofReal_mul (Real.exp_pos c).le,
    ← ENNReal.ofReal_sub _ (mul_nonneg (Real.exp_pos c).le (convex_measure_le_lem_2238 ρ e b))]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [exp_norm_le_lem_106 h ρ e b, Real.exp_pos c])

theorem exp_integral_eq_lem_8 (ξ : E) (β β' : ℝ) : ρ.M.rel (ρ.U ⟨ξ, β⟩ ⊔ ρ.U ⟨0, β'⟩) (ρ.K ⟨0, 0⟩) =
    ∫⁻ x, ENNReal.ofReal (Real.exp (max (x + β) β')) ∂(artinGaloisDef_40 h W ξ).schemes_curves_eq_lem_2 := by
  rw [← ρ.M.matrix_linear_eq_lem_12718]
  refine exp_integral_eq_of_cont_mono_lem h W (φ := fun x => max (x + β) β')
    (fun a b hab => max_le_max_right β' (add_le_add_left hab β)) (by fun_prop) ξ le_sup_right
    (fun b => ?_) fun ε hε => ?_
  · rcases le_total (b + β) β' with hb | hb
    · rw [max_eq_right hb]
      exact (convex_measure_le_lem_1070 ρ ξ b β').trans (sup_le_sup_right le_sup_right _)
    · rw [max_eq_left hb, add_comm]
      exact (convex_measure_le_lem_3028 ρ ξ b β).trans (sup_le_sup_right le_sup_left _)
  obtain ⟨B, hB⟩ := h.core_arithmetic_le_lem_5610 ρ ξ β (ENNReal.half_pos hε.ne')
  obtain ⟨b₀, hb₀⟩ := convex_measure_exists_lem_214 h (ρ := ρ) ξ β' (ENNReal.half_pos hε.ne')
  refine ⟨insert b₀ B, ?_⟩
  rw [sup_assoc, ← ENNReal.add_halves ε]
  refine (matrix_sum_le_lem_8 _ _ _).trans (add_le_add ((ρ.M.convex_measure_le_lem_3936 _ (sup_le
    (Finset.sup_le fun b hb => ?_) (convex_measure_le_lem_1564 ρ ξ _ _))).trans hB)
    ((ρ.M.convex_measure_le_lem_3936 _ ?_).trans hb₀))
  · exact (convex_measure_le_lem_3350 ρ ξ (le_max_of_le_left (add_comm β b).le) le_rfl).trans
      (convex_measure_le_lem_2150 ρ ξ (fun x => max (x + β) β') (Finset.mem_insert_of_mem hb))
  · exact (convex_measure_le_lem_3350 ρ ξ (le_max_right _ _) le_rfl).trans
      (convex_measure_le_lem_2150 ρ ξ (fun x => max (x + β) β') (Finset.mem_insert_self _ _))

end PlacedTensorLiouville.LiouvilleMeasureExtraction.ConvexMeasureNs340
