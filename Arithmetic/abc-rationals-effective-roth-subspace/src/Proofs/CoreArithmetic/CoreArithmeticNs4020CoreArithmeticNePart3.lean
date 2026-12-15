import Proofs.CoreArithmetic.CoreArithmeticNs4020DefsMatrixLinearNs1420
import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLe

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 PlacedTensorLiouville.MatrixLinearNs370.Chain2 CoreArithmeticNs3666
open Arithmetic2.ConvexMeasureBoxNs (ConvexMeasureSitesNs coeff_abs_eq_zero_lem)

namespace CoreArithmeticNs3830

theorem core_arithmetic_ne_of_prime_zmod_lem {p : ℕ} [Fact p.Prime] [NeZero p] {s : Sc} {n j : ℕ} (hj : j ≤ n) {E : towerBound → ZMod (p ^ n)}
    {V : towerBound → ℤ} (h : ConvexMeasureNs1482 s E V) :
    MatrixLinearNs1134 (zmodZmodDef p j ∘ E) ∧ card_abs_prod_le_lem (fun ω => (zmodZmodDef p j ∘ E) ω ≠ matrixLinearDef_666 (p ^ j) V ω) ≤ s.J⁻¹ ^ 4 := by
  refine ⟨h.1.comp (inj_zmod_eq_lem_18 hj), (ConvexMeasureNs72.convex_measure_iff_lem_124 fun ω coeff_ne_zero_of_val_lem heq => coeff_ne_zero_of_val_lem ?_).trans h.2⟩
  simp only [Function.comp_apply, zmodZmodDef, matrixLinearDef_666] at heq ⊢
  rw [heq, ZMod.natCast_val, ZMod.cast_intCast (pow_dvd_pow p hj)]

end CoreArithmeticNs3830

theorem core_arithmetic_prop_lem_2690 (h_step_hyp_22446 : IsCoreArithmeticLePred426) (h_step_hyp_35164 : IsLogLePred70)
    (h_step_hyp_25558 : CoreArithmeticStruct290) (h_step_hyp_33550 : CoreArithmeticNs722) : CoreArithmeticNs3830 := by
  intro K A d C n a s _ _ _ 𝒮 Δ k j Q _ Z x v R B ς e δ b Y hA hs schemes_curves_mem_lem_272 _ hj hQ core_arithmetic_eq_lem_15176 hR hB hsrc hY hper
  have ok := hs.ok
  have hL : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureConeNs24 s := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1798.1 Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_328 s ok
  obtain ⟨C₁, rfl, prod_prop_lem⟩ := Arithmetic2.ConvexMeasureBoxNs.zmod_eventually_lem (C₀ := 10) hA le_rfl 2 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  obtain ⟨C₂, rfl, h_step_hyp_27034⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_98 (n := n) (C₀ := 10) hA le_rfl 3
    (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  have hcop := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1798.1
    (Arithmetic2.ConvexMeasureBoxNs.core_arithmetic_eq_of_prime_lem_4 (n := n) (C₀ := 10) hA le_rfl 3 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))) s ok
  rw [Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1798] at prod_prop_lem h_step_hyp_27034
  have h_step_hyp_4828 : ∀ p, Eqv ((Y p).up n) := fun p g E hE => (hY p).1 g _ (hE.comp (inj_zmod_eq_lem_18 hj))
  have hJ2 : s.J ≤ s.J ^ 2 := le_self_pow₀ (hL.matrix_linear_le_lem_14.trans hL.J) two_ne_zero
  have h_le_hyp_4776 : s.lam ^ 138 ≤ s.J := (hL.artin_galois_le_of_nat_deg_lem (by have := K.prop_fld_234; omega)).trans ok.2.2.1
  have h3 : R + s.lam * coeff_abs_eq_zero_lem s ^ 2 + 2 ≤ s.lam ^ 3 := by
    linarith [hL.convex_measure_le_lem_4136, hL.convex_measure_le_lem_766 (show 2 < 3 by omega), hL.convex_measure_le_lem_26 2]
  have hti : s.convexMeasureDef_126 3 ≤ s.convexMeasureDef_126 1 := hL.convex_measure_le_lem_3056 (by omega)
  have h_eq_hyp_5236 := hL.convex_measure_le_lem_3678 3
  have key : ∀ V, ArtinGaloisNs1154 s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.matrix_linear_le_lem_4 n 10 k) →
      ∃ u, IsRat d u (R + s.lam * coeff_abs_eq_zero_lem s ^ 2 + 2) (B + s.lam ^ 138) ∧
        Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs256 𝒮 (ς + 2 * s.convexMeasureDef_126 1) (e + δ + 4) u (fun p => (Y p).up n) V := by
    intro V h_eq_hyp_5914 hV
    rcases isEmpty_or_nonempty (PolynomialRingsNs922 10 s.J) with hP | ⟨⟨p₀⟩⟩
    · exact ⟨v, core_arithmetic_eq_lem_15176.mono (by nlinarith [mul_nonneg hL.tendsto_eventually_lem_46.le (sq_nonneg (coeff_abs_eq_zero_lem s))]) (by linarith [hL.convex_measure_le_lem_26 138]),
        ConvexMeasureNs2124.mono hper (by linarith [hL.convex_measure_le_lem_2670 1]) fun p => isEmptyElim p⟩
    have IsConvexMeasureExistsPred82 := (hsrc p₀).loc
    obtain ⟨g, -, hind⟩ := h_step_hyp_25558 (T := fun _ : towerBound => ()) (ConvexMeasureNs72.convex_measure_eq_lem_6748 IsConvexMeasureExistsPred82).symm h_eq_hyp_5914.1
    set V' := convex_measure_eq_lem_1760 g V
    have h_step_hyp_3678 : Indep V' Z := ConvexMeasureNs72.convex_measure_eq_lem_6492 hind fun _ _ e => congrArg Prod.fst e
    have h_step_hyp_54750 : Loc V' := h_eq_hyp_5914.1.convex_measure_eq_lem_1760 g
    have hW : MatrixLinearNs1134 (mvpolyPolyDef_12 (x ∘ Z) V') := zmod_eq_lem_600 (hsrc p₀).deriv_norm_eventually_lem (ConvexMeasureNs72.convex_measure_eq_lem_6492 h_step_hyp_3678.symm fun _ _ e => congrArg x e)
    have h_step_hyp_47216 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasurePermNs s Q := by
      have h_eq_hyp_3446 := (h_step_hyp_35164 hs).2.2.2.2.2.2.2
      have h_ne_zero_hyp_604 : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
      have diff_on_diff_exists_lem_8 : Real.log Q ≤ Real.log (size n s 0) := Real.log_le_log h_ne_zero_hyp_604 (by exact_mod_cast hQ)
      have h_ne_zero_hyp_608 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
      have hn : (1 : ℝ) ≤ n := by exact_mod_cast hs.order
      unfold Arithmetic2.ConvexMeasureBoxNs.ConvexMeasurePermNs
      nlinarith
    obtain ⟨v₁, hv₁, -, zmod_eq_fld_2⟩ := prod_prop_lem s ok _ v R B hW h_step_hyp_47216 core_arithmetic_eq_lem_15176 (by linarith [hL.convex_measure_le_lem_26 2]) hB
    rw [show 3 * 2 + 11 = 17 from rfl] at hv₁
    obtain ⟨w, hw, -, zmod_eq_fld⟩ := h_step_hyp_27034 s ok 𝒮 V' v₁ _ _ (fun p => b p ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (𝒮 p).W (mvpolyPolyDef_12 (x ∘ Z) V')) h_step_hyp_54750 hv₁
      (by linarith) (by linarith [hL.artin_galois_le_of_nat_deg_lem (show 17 ≤ 138 by omega)])
    rw [show 30 * 3 + 47 = 137 from rfl] at hw
    have lift : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs256 𝒮 (ς + 2 * s.convexMeasureDef_126 1) (e + δ + 4) w (fun p => (Y p).up n) V' := by
      refine ConvexMeasureNs2124.mono ((hper.core_arithmetic_eq_lem_264 zmod_eq_fld_2).core_arithmetic_eq_lem_264 zmod_eq_fld) (by linarith) ?_
      rintro p ⟨⟨⟨hpe, hpd⟩, hp₁⟩, hp₂⟩ E hE
      obtain ⟨h_step_hyp_57612, h_eq_hyp_6414⟩ := CoreArithmeticNs3830.core_arithmetic_ne_of_prime_zmod_lem hj hE
      have sum_ne_zero_of_abs_lem := h_step_hyp_33550 ((h_step_hyp_22446 hs) p).1 hj (hsrc p) (hY p) hpd V' h_step_hyp_3678
        (fun ω => by have := hV (g.1.symm ω); simp only [V', convex_measure_eq_lem_1760, Function.comp_apply]; linarith) _ h_step_hyp_57612 h_eq_hyp_6414
      have h_eq_hyp_534 : (𝒮 p).convexMeasureDef_4 (b p ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (𝒮 p).W (mvpolyPolyDef_12 (x ∘ Z) V')) =
          (𝒮 p).convexMeasureDef_4 (b p) ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (A.res p.1) (mvpolyPolyDef_12 (x ∘ Z) V') := by
        rw [ConvexMeasureIncNs.convex_measure_eq_lem_510, ConvexMeasureIncNs.convex_measure_eq_zero_lem_566, ConvexMeasureIncNs.convex_measure_iff_lem_276 _ hW.1]
      rw [h_eq_hyp_534] at hp₂
      have hb := convex_measure_eq_lem_7224 (A.primeDef_126 p.1 v) (s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (A.res p.1) (mvpolyPolyDef_12 (x ∘ Z) V')) ((𝒮 p).convexMeasureDef_4 (b p))
        (s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (A.res p.1) (mvpolyPolyDef_12 (x ∘ Z) V'))
      rw [dist_self] at hb
      rw [← (𝒮 p).prime_iff_lem_38] at sum_ne_zero_of_abs_lem
      have := dist_triangle (A.primeDef_126 p.1 w) ((𝒮 p).convexMeasureDef_4 (coreArithmeticDef_2774 Z x (b p) s.idealNormIdealDiscrDef_2 V')) ((𝒮 p).convexMeasureDef_4 ((Y p).up n E))
      have := dist_triangle (A.primeDef_126 p.1 v₁) (A.primeDef_126 p.1 v ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (A.res p.1) (mvpolyPolyDef_12 (x ∘ Z) V'))
        ((𝒮 p).convexMeasureDef_4 (b p) ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (A.res p.1) (mvpolyPolyDef_12 (x ∘ Z) V'))
      change dist _ ((𝒮 p).convexMeasureDef_4 (coreArithmeticDef_2774 Z x (b p) s.idealNormIdealDiscrDef_2 V')) ≤ _ at hp₂
      change dist _ ((𝒮 p).convexMeasureDef_4 ((Y p) (zmodZmodDef p.1 j ∘ E))) ≤ _ at sum_ne_zero_of_abs_lem
      change dist _ ((𝒮 p).convexMeasureDef_4 ((Y p) (zmodZmodDef p.1 j ∘ E))) ≤ _
      linarith
    refine ⟨g⁻¹ • w, (hw.g hA g⁻¹).mono (by linarith) ?_, ?_⟩
    · linarith [hL.convex_measure_le_lem_3190 (show 17 < 138 by omega) (show 137 < 138 by omega)]
    · have back : convex_measure_eq_lem_1760 g⁻¹ V' = V := funext fun ω => congrArg V (g.1.symm_apply_apply ω)
      simpa only [back] using lift.g h_step_hyp_4828 h_step_hyp_54750 g⁻¹
  refine ⟨?_, key⟩
  have : NeZero (s.matrix_linear_le_lem_4 n 10 k) := ⟨by have := s.convex_measure_le_lem_1610 n 10 k; omega⟩
  have h_eq_hyp_5914 := (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1798.1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_174 (C₀ := 10) n le_rfl)) s ok k 0 schemes_curves_mem_lem_272
  obtain ⟨u, hu, lift⟩ := key _ h_eq_hyp_5914 fun ω => by
    have := ZMod.val_lt (artinGaloisDef_50 (s.matrix_linear_le_lem_4 n 10 k) 0 ω)
    rw [core_arithmetic_iff_lem_206, abs_of_nonneg (by positivity)]
    exact_mod_cast this.le
  choose E₀ h_step_hyp_40588 using Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1798.1 Arithmetic2.ConvexMeasureBoxNs.zmod_prop_lem_54 s ok h_eq_hyp_5914
  have core_arithmetic_eq_of_prime_lem_4 := hcop 𝒮 u _ _ (fun p => (Y p).up n (E₀ p)) hu h3 (by linarith)
  refine (lift.core_arithmetic_eq_lem_264 core_arithmetic_eq_of_prime_lem_4).mono (by linarith) fun p hp E hE => ?_
  obtain ⟨h_step_hyp_57612, -⟩ := CoreArithmeticNs3830.core_arithmetic_ne_of_prime_zmod_lem hj (h_step_hyp_40588 p)
  obtain ⟨g, rfl⟩ := conj' h_step_hyp_57612.1 hE.1 fun c => (h_step_hyp_57612.2 c).trans (hE.2 c).symm
  rw [← (hY p).1 g _ h_step_hyp_57612, (convex_measure_eq_lem_3160 g _).1]
  have := hp.1 _ (h_step_hyp_40588 p)
  have := hp.2
  linarith

end Arithmetic2.E.CoreArithmeticNs4020
