module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart40
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogExpSqrt
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogSqrtExists
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart59
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MonoPart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618PrimeLe10
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ZmodExists30

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem CombinatoricsGraphNs232.ConvexMeasureNs74.convex_measure_prop_of_measurable_log_lem {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) (hS : 40000 ≤ S)
    {g : ℝ → ℝ≥0} (hgm : Measurable g) (h_le_hyp_7930 : ∀ μ, (g μ : ℝ) ≤ 1 / 4)
    (hP : ∀ P ∈ ω.S, 13 * Real.log ((P : ℕ) : ℝ) ≤ S) {β : L ≃ₐ[ℚ] L} {Q q : ℕ} [NeZero Q] [NeZero q]
    (h_step_hyp_36910 : w.ArtinGaloisNs1154 ω S 13 (fun _ : Unit => Q)) (h_step_hyp_9322 : w.ArtinGaloisNs1154 ω S 1 (fun _ : Unit => Q))
    (hq : w.ArtinGaloisNs1154 ω S 1 (fun _ : Unit => q)) (h_le_hyp_11334 : ∀ P ∈ ω.S, 8 * ((P : ℕ) : ℝ) ^ 1 * S ^ 40 ≤ Q)
    (h_step_hyp_62604 : (q : ℝ) * S ^ 20 ≤ Q) {K : ℝ} (hK0 : 0 ≤ K) (hKG : 12800 * K + 4 * S ^ 30 ≤ G)
    (h : w.ConvexMeasureNs74 ω S 13 (fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 g) β (fun _ => Q) (800 * K) (10 / S)) :
    w.ConvexMeasureNs74 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 fun μ => min (16 * g μ) 1) β (fun _ => q)
      (12800 * K + 4 * S ^ 30) (181 / S) := by
  have hS1 : 1 ≤ S := by linarith
  have h_le_hyp_14602 : 0 ≤ S ^ 30 := pow_nonneg (by linarith) 30
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 / S := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hus : u ≤ 1 / 40000 := by rw [hu]; exact one_div_le_one_div_of_le (by norm_num) hS
  have h_witt_eq_hyp_10 : 1 / S = u := hu.symm
  have h2u : 2 / S = 2 * u := by rw [hu]; ring
  have h_step_hyp_48100 : 10 / S = 10 * u := by rw [hu]; ring
  have h_step_hyp_39582 : 181 / S = 181 * u := by rw [hu]; ring
  have hst : ∀ m, 1 ≤ m → m ≤ 13 → ∀ (M : ℝ) (f : ℝ → ℝ≥0), Measurable f → 0 ≤ M →
      (∀ μ, (f μ : ℝ) ≤ M) → M ≤ S → ConvexMeasureShapesNs ω S m (fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 f) :=
    fun m h1 h13 M f hf hM hfM val_fld_1746 => convex_measure_eq_of_measurable_log_lem hf hM hfM val_fld_1746 h1 hS1 (fun P hP' => by
      have h0 : (0 : ℝ) ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
      have hm : (m : ℝ) ≤ 13 := by exact_mod_cast h13
      nlinarith [hP P hP', mul_le_mul_of_nonneg_right hm h0])
  have hg1 : ∀ μ, (g μ : ℝ) ≤ 1 := fun μ => (h_le_hyp_7930 μ).trans (by norm_num)
  have h_step_hyp_61692 := hst 1 le_rfl (by norm_num) 1 g hgm zero_le_one hg1 (by linarith)
  have h1 : w.ConvexMeasureNs74 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 g) β (fun _ => Q) (800 * K) (10 / S + 1 / S) := by
    intro X hX
    exact (h X hX).sum_le_lem_4 hreg (by norm_num)
      (artin_galois_prop_lem_3100 w hS1 hreg.2.1 (hst 13 (by norm_num) le_rfl 1 g hgm zero_le_one hg1 (by linarith)) h_step_hyp_36910 hX) h_step_hyp_61692
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : (16 : ℝ≥0) • (fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 g) =
      fun _ _ => convexMeasureDef_644 (fun μ => 16 * g μ) := by
    funext P α m μ
    simp only [Pi.smul_apply, smul_eq_mul, convexMeasureDef_644]
    split_ifs <;> simp
  have h_measurable_hyp_44 : Measurable fun μ => 16 * g μ := hgm.const_mul 16
  have h_step_hyp_45990 : ∀ μ, ((16 * g μ : ℝ≥0) : ℝ) ≤ 4 := fun μ => by push_cast; linarith [h_le_hyp_7930 μ]
  have h_eq_hyp_558 := hst 1 le_rfl (by norm_num) 4 (fun μ => 16 * g μ) h_measurable_hyp_44 (by norm_num) h_step_hyp_45990 (by linarith)
  have h2 := CombinatoricsGraphNs232.ConvexMeasureNs74.smul hreg h_step_hyp_61692 (c := 16) (by push_cast; linarith) (by rw [polynomial_rings_eq_of_mvpoly_poly_lem_560]; exact h_eq_hyp_558) h_step_hyp_9322
    (by linarith) (by linarith) (by push_cast; linarith) h1
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_560] at h2
  have h3 := CombinatoricsGraphNs232.ConvexMeasureNs74.exp_le_of_measurable_lem hreg h_eq_hyp_558 (by simp; linarith) h_step_hyp_9322 (fun _ => h_le_hyp_11334) (θ := 1)
    (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) h2
  have h_step_hyp_35970 : (fun (_ : Nat.Primes) (_ : Unit) (i : ℕ) (μ : ℝ) =>
      min (convexMeasureDef_644 (fun μ => 16 * g μ) i μ) (1 : ℝ≥0)) = fun _ _ => convexMeasureDef_644 fun μ => min (16 * g μ) 1 := by
    funext P α i μ
    simp only [convexMeasureDef_644]
    split_ifs <;> simp
  rw [h_step_hyp_35970] at h3
  have h_step_hyp_16730 : Measurable fun μ => min (16 * g μ) (1 : ℝ≥0) := h_measurable_hyp_44.min measurable_const
  have h_step_hyp_39754 : ∀ μ, ((min (16 * g μ) 1 : ℝ≥0) : ℝ) ≤ 1 := fun μ => by
    exact_mod_cast (min_le_right (16 * g μ) (1 : ℝ≥0))
  have h4 := CombinatoricsGraphNs232.ConvexMeasureNs74.submoduleSubmoduleDef hreg (hst 1 le_rfl (by norm_num) 1 _ h_step_hyp_16730 zero_le_one h_step_hyp_39754 (by linarith))
    (by simp; linarith) h_step_hyp_9322 hq (fun _ => h_step_hyp_62604) (by push_cast; linarith) (by push_cast; linarith) h3
  intro X hX
  exact (h4 X hX).mono (by push_cast; linarith) (by push_cast; linarith)


private theorem convex_measure_eq_of_log_sqrt_lem {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S CoreArithmeticNs428 : ℝ} {m Q : ℕ} (prop_fld_2202 : w.artinGaloisDef_1328 ≤ CoreArithmeticNs428)
    (h_finrank_le_hyp_28 : 100 * CoreArithmeticNs428 ≤ Real.sqrt S) (hS0 : 0 ≤ S) (hQ : AnalyticZeroFree.ArtinGaloisNs1154 ω S m (fun _ : Unit => Q))
    (h_log_hyp_64 : Real.log Q ≤ 100 * CoreArithmeticNs428) : w.ArtinGaloisNs1154 ω S m (fun _ : Unit => Q) := by
  intro α
  refine ⟨?_, (hQ α).2⟩
  have hd : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := w.val_fld_6436.convex_measure_le_lem_1108
  have h_le_hyp_13652 : (100 : ℝ) ≤ w.artinGaloisDef_1328 := w.val_fld_6436.hundred
  have h_le_hyp_4022 : 0 ≤ CoreArithmeticNs428 := by linarith
  have h_log_le_hyp_998 : 0 ≤ Real.log (Q : ℝ) := Real.log_natCast_nonneg Q
  have hsq := Real.sq_sqrt hS0
  have h_coeff_nat_deg_mem_hyp := Real.sqrt_nonneg S
  calc (Fintype.card w.D : ℝ) * Real.log (Q : ℝ) ≤ CoreArithmeticNs428 * (100 * CoreArithmeticNs428) :=
        mul_le_mul (hd.trans prop_fld_2202) h_log_hyp_64 h_log_le_hyp_998 h_le_hyp_4022
    _ ≤ S := by nlinarith [mul_le_mul h_finrank_le_hyp_28 h_finrank_le_hyp_28 (by positivity) h_coeff_nat_deg_mem_hyp]

theorem convex_measure_prop_of_galois_lem (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (h : IsLogSqrtExistsPred L) : IsLogExpSqrtExistsPred L := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c * c + 4 * c + 40, fun w ω β S G CoreArithmeticNs428 l Y q _inst hreg prop_fld_2202 hL2 val_fld_5846 h_eq_hyp_9156 hW hT h_finrank_le_hyp_28 h_step_hyp_18126 _ _ h_lt_hyp_74 h_eq_hyp_1020 hq h_ne_zero_hyp_30 => ?_⟩
  have h_le_hyp_1344 : 100 ≤ S := hreg.1.1
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 ≤ S := by linarith
  have hsq := Real.sq_sqrt hS0
  have h_coeff_nat_deg_mem_hyp := Real.sqrt_nonneg S
  have log_height_finrank_eq_zero_of_mvpoly_poly_lem : 200 ≤ Real.sqrt S := by linarith
  have h_sqrt_le_hyp_44 : 200 * Real.sqrt S ≤ S := by nlinarith
  have val_fld_1558 : 40000 ≤ S := by linarith
  have h_le_hyp_4022 : 0 ≤ CoreArithmeticNs428 := by linarith
  have h_step_hyp_43654 : 100 * CoreArithmeticNs428 ≤ S := by linarith
  have h_eq_hyp_9776 : S ≤ l := (le_self_pow₀ hS1 (by omega)).trans h_step_hyp_18126
  have h_ne_zero_hyp_608 : 0 < l := by linarith
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [ω.artin_galois_eq_of_sum_lem_26]; norm_num)
  have hζ : (S ^ (c * c + 4 * c + 40))⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
  have h_lt_hyp_200 : ∀ P : Nat.Primes, (0 : ℝ) < ((P : ℕ) : ℝ) := fun P => by exact_mod_cast P.2.pos
  have h_mem_hyp_3658 : ∀ P ∈ ω.S, ((P : ℕ) : ℝ) ≤ 2 * Y := fun P hP => by
    have h1 := (hT.1 P hP).2
    have h_mem_hyp_2608 : (0 : ℝ) ≤ Y := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hζ h_mem_hyp_2608]
  have h_le_hyp_1716 : (1 : ℝ) ≤ Y := by
    have h7 : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast ω.prop_fld_2172 P₀ hP₀
    linarith [h_mem_hyp_3658 P₀ hP₀]
  have h_log_le_hyp_12 : ∀ P ∈ ω.S, Real.log ((P : ℕ) : ℝ) ≤ CoreArithmeticNs428 := fun P hP =>
    (Real.log_le_iff_le_exp (h_lt_hyp_200 P)).mpr (hW P hP).2
  have h_log_hyp_74 : Real.log Y ≤ CoreArithmeticNs428 := by
    have h_step_hyp_31808 : (Y : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast (hT.1 P₀ hP₀).1.le
    exact (Real.log_le_log (by linarith) h_step_hyp_31808).trans (h_log_le_hyp_12 P₀ hP₀)
  have hinv : (S ^ (c * c + 4 * c + 40))⁻¹ ≤ (S ^ c)⁻¹ :=
    inv_anti₀ (pow_pos (by linarith) c) (pow_le_pow_right₀ hS1 (by nlinarith))
  have hT' : w.ArtinGaloisNs718 ω Y (S ^ c)⁻¹ := CombinatoricsGraphNs232.ArtinGaloisNs718.mono w hinv hT
  obtain ⟨k, h_le_hyp_9958, h_cont_hyp_248, artin_galois_exists_lem_838⟩ := convex_measure_le_lem_2704 c h_le_hyp_1344 h_step_hyp_18126
  obtain ⟨Q, h_ne_zero_hyp_604, h_eq_hyp_5914, h_le_hyp_11334, h_step_hyp_62604, h_log_hyp_64⟩ :=
    log_ne_zero_lem_14 (ω := ω) (q := q) val_fld_1558 hL2 val_fld_5846 h_step_hyp_43654 h_le_hyp_1716 h_log_hyp_74 h_mem_hyp_3658 h_ne_zero_hyp_30
  have : NeZero Q := ⟨h_ne_zero_hyp_604⟩
  have h_le_hyp_10440 : ∀ m ≤ 13, w.ArtinGaloisNs1154 ω S m (fun _ : Unit => Q) := fun m hm =>
    convex_measure_eq_of_log_sqrt_lem prop_fld_2202 h_finrank_le_hyp_28 (by linarith) (h_eq_hyp_5914 m hm) h_log_hyp_64
  have h_step_hyp_36446 : 8 * l ≤ l ^ 2 := by nlinarith
  have h_log_lt_hyp_54 : (8 * l) ^ c ≤ (Y : ℝ) := by
    calc (8 * l) ^ c ≤ (l ^ 2) ^ c := pow_le_pow_left₀ (by linarith) h_step_hyp_36446 c
      _ = l ^ (2 * c) := by rw [pow_mul]
      _ ≤ l ^ (c * c + 4 * c + 40) := pow_le_pow_right₀ (by linarith) (by nlinarith)
      _ ≤ Y := h_eq_hyp_1020
  have h_eq_hyp_7112 : (8 * l) ^ 3 ≤ G := by
    have : (8 * l) ^ 3 ≤ l ^ 4 := by
      nlinarith [mul_le_mul_of_nonneg_left (show (512 : ℝ) ≤ l by linarith) (pow_nonneg h_ne_zero_hyp_608.le 3)]
    linarith
  have hsr := hc w ω β S G CoreArithmeticNs428 (100 * CoreArithmeticNs428) (8 * l) Y 13 4 1 k Q hreg prop_fld_2202 hT' hL2 val_fld_5846 h_eq_hyp_9156 h_log_hyp_74
    (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) h_cont_hyp_248 artin_galois_exists_lem_838 h_log_lt_hyp_54 h_eq_hyp_7112
    (h_le_hyp_10440 13 le_rfl) (by linarith) h_log_hyp_64 h_finrank_le_hyp_28
  obtain ⟨hgm, h_le_hyp_7930, h_step_hyp_46116⟩ := measurable_le_lem_12 h_le_hyp_9958 h_ne_zero_hyp_608
  have h_step_hyp_57742 : card_exists_lem_2 (convexMeasureDef_92 k (8 * l)) (1 / (2 * ((4 : ℕ) : ℝ))) 1 =
      convexMeasureDef_644 fun μ => (max (max (convexMeasureDef_92 k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal := by
    rw [show (1 / (2 * ((4 : ℕ) : ℝ))) = 1 / 8 by norm_num]
    exact convex_measure_eq_lem_4238 _ (by norm_num)
  obtain ⟨hKG, h_finite_hyp_120⟩ := convex_measure_le_lem_3328 c val_fld_1558 hL2 h_step_hyp_43654 h_step_hyp_18126 h_lt_hyp_74
  have h13 : w.ConvexMeasureNs74 ω S 13 (fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 fun μ =>
      (max (max (convexMeasureDef_92 k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal) β (fun _ => Q)
      (800 * (l * CoreArithmeticNs428 ^ (c + 1))) (10 / S) := by
    intro X hX
    have hx := hsr X hX
    rw [h_step_hyp_57742] at hx
    exact hx.mono (le_of_eq (by push_cast; ring)) (le_of_eq (by push_cast; ring))
  have h_le_hyp_9974 : ∀ P ∈ ω.S, 13 * Real.log ((P : ℕ) : ℝ) ≤ S := fun P hP => by linarith [h_log_le_hyp_12 P hP]
  have h4 := CombinatoricsGraphNs232.ConvexMeasureNs74.convex_measure_prop_of_measurable_log_lem hreg val_fld_1558 hgm h_le_hyp_7930 h_le_hyp_9974 (h_le_hyp_10440 13 le_rfl) (h_le_hyp_10440 1 (by norm_num)) hq h_le_hyp_11334
    h_step_hyp_62604 (mul_nonneg h_ne_zero_hyp_608.le (pow_nonneg h_le_hyp_4022 _)) hKG h13
  refine ⟨fun μ => min (16 * (max (max (convexMeasureDef_92 k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal) 1,
    (hgm.const_mul 16).min measurable_const, fun μ => min_le_right _ _, fun μ hμ => ?_, ?_⟩
  · apply min_eq_right
    have := h_step_hyp_46116 μ hμ
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_one, NNReal.coe_ofNat]
    linarith
  · intro X hX
    exact (h4 X hX).mono h_finite_hyp_120 (by rw [div_le_div_iff_of_pos_right (by linarith)]; norm_num)

end AnalyticZeroFree.Field.Quantitative
