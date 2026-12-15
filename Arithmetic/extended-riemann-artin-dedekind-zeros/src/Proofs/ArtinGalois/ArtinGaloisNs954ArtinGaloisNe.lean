module
public import Proofs.ArtinGalois.ArtinGaloisNs1414ArtinGalois458
public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ConvexMeasure.ConvexMeasureNs2150CombinatoricsGraphAbs
public import Proofs.MatrixLinear.FieldMatrixLinearEqPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs954
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1414

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_ne_lem_34 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ (F : E.ArtinGaloisNs3050) (j : Fin F.M),
    card_abs_prod_le_lem (fun o => E.w.artinGaloisDef_1058 1 (core_arithmetic_eq_lem_22754 F j) o ≠ E.w.artinGaloisDef_1058 1 F.X o + (1 : 𝓞 L) * E.w.artinGaloisDef_1058 1 (F.CombinatoricsGraphNs270 j) o) ≤ E.sc.τ / 8 := by
  refine ⟨1, fun E hE F j => ?_⟩
  obtain ⟨hcR, hZT, -⟩ := hE
  have h_le_hyp_11730 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have polynomial_rings_eq_lem_1442 : 0 < F.q := Nat.pos_of_ne_zero (NeZero.ne _)
  have h_le_hyp_10826 : F.q₁ ≤ F.q := by rw [F.q₁_eq]; exact Nat.div_le_self _ _
  have h_le_hyp_13072 : F.q₁ * E.Υ ≤ F.q := by rw [F.q₁_eq]; exact Nat.div_mul_le_self _ _
  have himp : ∀ o, E.w.artinGaloisDef_1058 1 (core_arithmetic_eq_lem_22754 F j) o ≠ E.w.artinGaloisDef_1058 1 F.X o + (1 : 𝓞 L) * E.w.artinGaloisDef_1058 1 (F.CombinatoricsGraphNs270 j) o →
      ∃ d ∈ (Finset.univ : Finset E.w.D), F.q - F.q₁ ≤ (F.X o d).val := by
    intro o ho
    by_contra hno
    push Not at hno
    apply ho
    have core_arithmetic_eq_lem_15176 : ∀ d, (core_arithmetic_eq_lem_22754 F j o d).val = (F.X o d).val + (F.CombinatoricsGraphNs270 j o d).val := by
      intro d
      have h1 := hno d (Finset.mem_univ _)
      have h2 := ZMod.val_lt (F.CombinatoricsGraphNs270 j o d)
      simp only [core_arithmetic_eq_lem_22754, SchemesCurvesNs564.mvpoly_poly_deriv_exists_lem_52]
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (F.CombinatoricsGraphNs270 j o d).val < F.q),
        Nat.mod_eq_of_lt (by omega)]
    simp only [Quantitative.CombinatoricsGraphNs232.artinGaloisDef_1058, AnalyticZeroFree.Field.core_arithmetic_iff_lem_206, core_arithmetic_eq_lem_15176, Nat.cast_add, add_smul, Finset.sum_add_distrib]
    ring
  refine (AnalyticZeroFree.ConvexMeasureNs2150.zmod_le_lem_32 himp).trans ?_
  refine (AnalyticZeroFree.Field.MatrixLinearNs2174.sum_exists_lem_184 _ _).trans ?_
  have hUX : MatrixLinearNs1134 F.X := convex_measure_eq_lem_6298 (E' := fun ω k => F.CombinatoricsGraphNs270 k ω) F.deriv_norm_eventually_lem
  have hd : ∀ d, card_abs_prod_le_lem (fun o => F.q - F.q₁ ≤ (F.X o d).val) ≤ ((F.q₁ : ℕ) : ℝ) / ((F.q : ℕ) : ℝ) := by
    intro d
    have h_mem_hyp_2866 : MatrixLinearNs1134 (fun o => F.X o d) := by
      have hs : Function.Surjective (Pi.evalAddMonoidHom (fun _ : E.w.D => ZMod F.q) d) :=
        fun y => ⟨fun _ => y, rfl⟩
      exact MatrixLinearNs1134.comp hUX (convex_measure_prop_of_surj_lem_8 _ hs)
    have := AnalyticZeroFree.ConvexMeasureNs2150.convex_measure_le_of_zmod_lem_82 h_mem_hyp_2866 (F.q - F.q₁)
    rwa [Nat.sub_sub_self h_le_hyp_10826] at this
  refine (Finset.sum_le_sum fun d _ => hd d).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  obtain ⟨⟨-, hτ⟩, hW'⟩ := E.exp_eventually_lem_18.1
  obtain ⟨-, -, h_step_hyp_55652, h_le_hyp_10894, -⟩ := hW'
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.artin_galois_le_lem_1846
  have hc1 : 1 ≤ E.matrixDef_284 := le_trans (by norm_num) hcR
  have h_step_hyp_6868 : E.sc.T ≤ E.g.β := le_trans (le_self_pow₀ (by linarith) (by omega)) h_step_hyp_55652
  have polynomial_rings_eq_lem_496 : 0 < E.g.β := by linarith
  have hlo : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (le_self_pow₀ (by nlinarith) (by omega)) h_le_hyp_10894
  have hY : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.prop_fld_1228
    simp only [SchemesCurvesNs564.Υ, Nat.cast_pow]
    exact this
  have hD : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
    have h5 := E.core_arithmetic_le_lem_6742
    have deriv_coeff_nat_deg_le_lem_6 := E.pow_le
    have hlt : Fintype.card E.w.D < (E.p.1.P : ℕ) ^ Fintype.card E.w.D := Nat.lt_pow_self (by omega)
    have : (Fintype.card E.w.D : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by exact_mod_cast hlt.le
    have IsConvexMeasureExistsPred82 : E.Z ≤ E.sc.T := by simpa using hZT
    linarith
  have h_step_hyp_16228 : (0 : ℝ) < (F.q : ℝ) := by exact_mod_cast polynomial_rings_eq_lem_1442
  have h_le_hyp_14954 : (0 : ℝ) < (E.Υ : ℝ) := by exact_mod_cast h_le_hyp_11730
  have h_mem_hyp_1430 : 1 ≤ E.g.β * E.sc.T := by nlinarith
  have h_mem_hyp_2592 : (E.g.β * E.sc.T) ^ 2 ≤ (E.Υ : ℝ) :=
    (pow_le_pow_left₀ (by positivity) hlo 2).trans hY
  have h_eq_hyp_4880 : ((F.q₁ : ℕ) : ℝ) / ((F.q : ℕ) : ℝ) ≤ 1 / (E.g.β * E.sc.T) ^ 2 := by
    rw [div_le_div_iff₀ h_step_hyp_16228 (by positivity)]
    have h1 : ((F.q₁ : ℕ) : ℝ) * (E.Υ : ℝ) ≤ (F.q : ℝ) := by exact_mod_cast h_le_hyp_13072
    have h2 : ((F.q₁ : ℕ) : ℝ) * (E.g.β * E.sc.T) ^ 2 ≤ ((F.q₁ : ℕ) : ℝ) * (E.Υ : ℝ) :=
      mul_le_mul_of_nonneg_left h_mem_hyp_2592 (Nat.cast_nonneg _)
    linarith
  have h_eq_hyp_8288 : 1 ≤ E.sc.τ * E.g.β := by
    have := mul_le_mul_of_nonneg_right hτ polynomial_rings_eq_lem_496.le
    rwa [inv_mul_cancel₀ polynomial_rings_eq_lem_496.ne'] at this
  calc (Fintype.card E.w.D : ℝ) * (((F.q₁ : ℕ) : ℝ) / ((F.q : ℕ) : ℝ))
      ≤ E.sc.T * (1 / (E.g.β * E.sc.T) ^ 2) :=
        mul_le_mul hD h_eq_hyp_4880 (by positivity) (by linarith)
    _ ≤ E.sc.τ / 8 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        have hbt : 100 ≤ E.g.β * E.sc.T := by nlinarith
        have h_le_hyp_8702 : 0 < E.sc.τ := by nlinarith
        have h3 : E.sc.τ * (E.g.β * E.sc.T) ^ 2 = (E.sc.τ * E.g.β) * (E.g.β * E.sc.T) * E.sc.T := by ring
        rw [h3]
        have h4 : E.g.β * E.sc.T * E.sc.T ≤ (E.sc.τ * E.g.β) * (E.g.β * E.sc.T) * E.sc.T := by
          have := mul_le_mul_of_nonneg_right h_eq_hyp_8288 (by positivity : (0 : ℝ) ≤ E.g.β * E.sc.T * E.sc.T)
          nlinarith
        nlinarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs954

end
