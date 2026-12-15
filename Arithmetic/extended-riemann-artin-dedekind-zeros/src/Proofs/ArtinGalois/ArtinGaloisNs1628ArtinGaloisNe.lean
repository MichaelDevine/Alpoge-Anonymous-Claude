module

public import Proofs.ArtinGalois.ArtinGaloisNs1206AbsZmodPred2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1628
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1206

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_ne_lem_42 (E : SchemesCurvesNs564 L) {μ : Type} [Fintype μ] [DecidableEq μ] (e : ℕ) {q : Option μ → ℕ}
    [∀ i, NeZero (q i)] (V : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) (hnone : q none = E.P ^ e)
    (hsome : ∀ k, q (some k) = E.P ^ e * E.Υ ^ 2) (hV : E.IsArtinGaloisPropPred54 V) (hc : 1 ≤ E.matrixDef_284) (hZT : E.Z ≤ E.sc.T)
    (k : μ) :
    card_abs_prod_le_lem (fun o => E.w.artinGaloisDef_1058 1 (E.mvpoly_poly_deriv_exists_lem_52 (V (some k)) (V none)) o ≠ E.w.artinGaloisDef_1058 1 (V (some k)) o + E.w.artinGaloisDef_1058 1 (V none) o) ≤
      E.sc.τ / 8 := by
  classical
  have hsub : ∀ o, E.w.artinGaloisDef_1058 1 (E.mvpoly_poly_deriv_exists_lem_52 (V (some k)) (V none)) o ≠
      E.w.artinGaloisDef_1058 1 (V (some k)) o + E.w.artinGaloisDef_1058 1 (V none) o →
      ∃ j ∈ (Finset.univ : Finset E.w.D), q (some k) - E.P ^ e ≤ (V (some k) o j).val := by
    intro o h
    by_contra hn
    simp only [not_exists, not_and, not_le] at hn
    apply h
    simp only [Quantitative.CombinatoricsGraphNs232.artinGaloisDef_1058, AnalyticZeroFree.Field.core_arithmetic_iff_lem_206]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have ha := hn j (Finset.mem_univ _)
    have hb : (V none o j).val < E.P ^ e := by
      rw [← hnone]
      exact ZMod.val_lt _
    have h_eq_hyp_9456 : (V none o j).val < q (some k) := by omega
    have core_arithmetic_eq_lem_15176 : (E.mvpoly_poly_deriv_exists_lem_52 (V (some k)) (V none) o j).val = (V (some k) o j).val + (V none o j).val := by
      show (V (some k) o j + (((V none o j).val : ℕ) : ZMod (q (some k)))).val = _
      rw [ZMod.val_add_of_lt, ZMod.val_natCast, Nat.mod_eq_of_lt h_eq_hyp_9456]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt h_eq_hyp_9456]
      omega
    rw [core_arithmetic_eq_lem_15176, Nat.cast_add, add_smul]
  have hunion : card_abs_prod_le_lem (fun o => ∃ j ∈ (Finset.univ : Finset E.w.D), q (some k) - E.P ^ e ≤ (V (some k) o j).val) ≤
      ∑ j, card_abs_prod_le_lem (fun o => q (some k) - E.P ^ e ≤ (V (some k) o j).val) := by
    unfold card_abs_prod_le_lem
    have hs : {o | ∃ j ∈ (Finset.univ : Finset E.w.D), q (some k) - E.P ^ e ≤ (V (some k) o j).val} =
        ⋃ j ∈ (Finset.univ : Finset E.w.D), {o | q (some k) - E.P ^ e ≤ (V (some k) o j).val} := by
      ext o
      simp
    rw [hs]
    exact MeasureTheory.measureReal_biUnion_finset_le _ _
  have h_step_hyp_46074 : ∀ j, card_abs_prod_le_lem (fun o => q (some k) - E.P ^ e ≤ (V (some k) o j).val) ≤
      (E.P ^ e : ℕ) / (q (some k) : ℝ) := by
    intro j
    let f : (∀ i, convexMeasureDef_696 E.w.D (q i)) →+ ZMod (q (some k)) :=
      (Pi.evalAddMonoidHom (fun _ : E.w.D => ZMod (q (some k))) j).comp
        (Pi.evalAddMonoidHom (fun i => convexMeasureDef_696 E.w.D (q i)) (some k))
    have hf : Function.Surjective f := fun c => ⟨Pi.single (some k) (fun _ => c), by simp [f]⟩
    have hV' : MatrixLinearNs1134 (fun o i => V i o) := hV
    have hU : MatrixLinearNs1134 (f ∘ fun o i => V i o) := hV'.comp (convex_measure_prop_of_surj_lem_8 f hf)
    have hpr := CombinatoricsGraphNs104.convex_measure_eq_lem_1192 hU (fun a : ZMod (q (some k)) => q (some k) - E.P ^ e ≤ a.val)
    calc card_abs_prod_le_lem (fun o => q (some k) - E.P ^ e ≤ (V (some k) o j).val)
        = ComplexAnalyticNs196.card_abs_prod_le_lem (fun a : ZMod (q (some k)) => q (some k) - E.P ^ e ≤ a.val) := hpr
      _ ≤ (E.P ^ e : ℕ) / (q (some k) : ℝ) := by
        unfold ComplexAnalyticNs196.card_abs_prod_le_lem
        rw [ZMod.card]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        apply Nat.cast_le.mpr
        calc _ ≤ ((Finset.Ico (q (some k) - E.P ^ e) (q (some k))).image (fun n : ℕ => (n : ZMod (q (some k))))).card := by
              apply Finset.card_le_card
              intro a ha
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
              simp only [Finset.mem_image, Finset.mem_Ico]
              exact ⟨a.val, ⟨ha, ZMod.val_lt a⟩, ZMod.natCast_zmod_val a⟩
          _ ≤ (Finset.Ico (q (some k) - E.P ^ e) (q (some k))).card := Finset.card_image_le
          _ = q (some k) - (q (some k) - E.P ^ e) := Nat.card_Ico _ _
          _ ≤ E.P ^ e := by omega
  have h_step_hyp_29356 : 5 ≤ E.P := E.core_arithmetic_le_lem_6742
  have h_lt_hyp_200 : (0 : ℝ) < (E.P : ℝ) := by exact_mod_cast (by omega : 0 < E.P)
  have hm : (0 : ℝ) < ((E.P ^ e : ℕ) : ℝ) := by positivity
  have h_lt_hyp_836 : (0 : ℝ) < (E.Υ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne E.Υ)
  have h_eq_hyp_4880 : ((E.P ^ e : ℕ) : ℝ) / (q (some k) : ℝ) = 1 / (E.Υ : ℝ) ^ 2 := by
    rw [hsome k]
    push_cast
    field_simp
  have hD : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
    have h1 : Fintype.card E.w.D < E.P ^ Fintype.card E.w.D := Nat.lt_pow_self (by omega)
    have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) ≤ (E.P : ℝ) ^ Fintype.card E.w.D := by exact_mod_cast h1.le
    exact h2.trans (E.pow_le.trans hZT)
  have hW := E.exp_eventually_lem_18.1.2
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.artin_galois_le_lem_1846
  have hβ : (1 : ℝ) ≤ E.g.β := (one_le_pow₀ (by linarith)).trans hW.2.2.1
  have hx : (100 : ℝ) ≤ E.g.β * E.sc.T := by nlinarith
  have h_exp_hyp_32 : E.g.β * E.sc.T ≤ E.sc.lo :=
    (le_self_pow₀ (by linarith) (by omega)).trans hW.2.2.2.1
  have h_le_hyp_814 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.prop_fld_1228
    simpa [SchemesCurvesNs564.Υ] using this
  have h_le_hyp_7894 : (E.g.β * E.sc.T) ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by
    have h1 : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo ^ 2 := pow_le_pow_left₀ (by linarith) h_exp_hyp_32 2
    have h2 : (E.g.β * E.sc.T) ^ 2 ≤ (E.Υ : ℝ) := h1.trans h_le_hyp_814
    calc (E.g.β * E.sc.T) ^ 4 = ((E.g.β * E.sc.T) ^ 2) ^ 2 := by ring
      _ ≤ (E.Υ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have hτ : E.g.β⁻¹ ≤ E.sc.τ := E.exp_eventually_lem_18.1.1.2
  calc card_abs_prod_le_lem (fun o => E.w.artinGaloisDef_1058 1 (E.mvpoly_poly_deriv_exists_lem_52 (V (some k)) (V none)) o ≠
               E.w.artinGaloisDef_1058 1 (V (some k)) o + E.w.artinGaloisDef_1058 1 (V none) o)
      ≤ card_abs_prod_le_lem (fun o => ∃ j ∈ (Finset.univ : Finset E.w.D), q (some k) - E.P ^ e ≤ (V (some k) o j).val) :=
        ArtinGaloisNs1206.artin_galois_le_lem_270 hsub
    _ ≤ ∑ j, card_abs_prod_le_lem (fun o => q (some k) - E.P ^ e ≤ (V (some k) o j).val) := hunion
    _ ≤ ∑ _j : E.w.D, ((E.P ^ e : ℕ) : ℝ) / (q (some k) : ℝ) := Finset.sum_le_sum fun j _ => h_step_hyp_46074 j
    _ = (Fintype.card E.w.D : ℝ) / (E.Υ : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_eq_hyp_4880]
        ring
    _ ≤ E.sc.T / (E.g.β * E.sc.T) ^ 4 := div_le_div₀ (by linarith) hD (by positivity) h_le_hyp_7894
    _ ≤ E.g.β⁻¹ / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hx3 : (8 : ℝ) ≤ (E.g.β * E.sc.T) ^ 3 := by
          have := le_self_pow₀ (by linarith : (1 : ℝ) ≤ E.g.β * E.sc.T) (by norm_num : (3 : ℕ) ≠ 0)
          linarith
        have : E.sc.T * 8 ≤ E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 4 := by
          have h_ne_zero_hyp_1696 : E.g.β ≠ 0 := by linarith
          have e1 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 4 = E.sc.T * (E.g.β * E.sc.T) ^ 3 := by
            field_simp
          rw [e1]
          exact mul_le_mul_of_nonneg_left hx3 (by linarith)
        linarith
    _ ≤ E.sc.τ / 8 := by linarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1628

end
