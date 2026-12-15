module
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureNs1776
public import Proofs.CoreArithmetic.AnalyticZeroFreeLogAbsLe
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.CombinatoricsGraph.ConvexMeasureNs72ConvexMeasureNe
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2
public import Proofs.ConvexMeasure.AnalyticZeroFreeZmodZmod64

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1086

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34

theorem convex_measure_eq_of_abs_lem_6 {Pl h_step_hyp_49496 σ : Type} [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
    {N Q Q₂ : σ → ℕ} [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] [∀ α, NeZero (Q₂ α)] (u : ℤ) {t : ℝ}
    (ht : 0 ≤ t) (hN : ∀ α, (N α : ℝ) ≤ t * Q α) (hQ : ∀ α, (Q α : ℝ) ≤ t * Q₂ α)
    (val_fld_2332 : ∀ π, |(u : ℝ)| * Q (e.lo π) ≤ t * Q (e.up π))
    {B' : towerBound → Box Q} {Z : towerBound → Box N} {D : towerBound → Box Q₂} (hU : MatrixLinearNs1134 fun o => (B' o, Z o, D o)) (α : σ) :
    card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 (fun o => e.wittSubspaceDef_454 u (D o) α) (core_arithmetic_iff_lem_206 fun o => e.wittSubspaceDef_454 u (IsZmodZmodEqPred20 (B' o) (Z o)) α)) o ≠
      core_arithmetic_iff_lem_206 (fun o => e.wittSubspaceDef_454 u (IsZmodZmodEqPred20 (D o + fun β => ((B' o β).val : ZMod (Q₂ β))) (Z o)) α) o) ≤ 4 * t := by
  classical
  have h_not_hyp_64 : ∀ π, ¬ e.IsSchemesCurvesEqPred360 (e.lo π) := by
    rintro π ⟨π', h⟩
    have := e.injective h
    simp at this
  by_cases hα : e.IsSchemesCurvesEqPred360 α
  · obtain ⟨π, rfl⟩ := hα
    have hab : e.up π ≠ e.lo π := by
      intro h
      have := e.injective h
      simp at this
    let g : Box Q × Box N × Box Q₂ →+ ZMod (Q₂ (e.lo π)) × ZMod (Q (e.up π)) × ZMod (Q (e.lo π)) ×
        ZMod (N (e.lo π)) × ZMod (N (e.up π)) :=
      { toFun := fun p => (p.2.2 (e.lo π), p.1 (e.up π), p.1 (e.lo π), p.2.1 (e.lo π), p.2.1 (e.up π))
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hg : Function.Surjective g := by
      rintro ⟨d, a, b, y, z⟩
      refine ⟨(Pi.single (e.up π) a + Pi.single (e.lo π) b, Pi.single (e.lo π) y + Pi.single (e.up π) z,
        Pi.single (e.lo π) d), ?_⟩
      simp [g, hab, hab.symm]
    have h_step_hyp_31472 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => D o (e.lo π)) (mvpoly_poly_eq_lem_28 (fun o => B' o (e.up π))
        (mvpoly_poly_eq_lem_28 (fun o => B' o (e.lo π)) (mvpoly_poly_eq_lem_28 (fun o => Z o (e.lo π)) (fun o => Z o (e.up π)))))) :=
      hU.comp (convex_measure_prop_of_surj_lem_8 g hg)
    obtain ⟨hd, h1, h_step_hyp_5394⟩ := convex_measure_iff_lem_102.1 h_step_hyp_31472
    obtain ⟨ha, h2, haI⟩ := convex_measure_iff_lem_102.1 h1
    obtain ⟨hb, h3, h_eq_hyp_5670⟩ := convex_measure_iff_lem_102.1 h2
    set h_zmod_hyp : towerBound → ZMod (Q (e.lo π)) := fun o =>
      B' o (e.lo π) + (((Z o (e.lo π)).val : ℕ) : ZMod (Q (e.lo π))) with h_le_hyp_3202
    set V : towerBound → ℤ := fun o => ((Z o (e.up π)).val : ℤ) + u * ((h_zmod_hyp o).val : ℤ) with hV
    have h_step_hyp_56302 : (0 : ℝ) < Q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have h_step_hyp_20778 : (0 : ℝ) < Q (e.lo π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have h_lt_hyp_2098 : (0 : ℝ) < Q₂ (e.lo π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have pb : card_abs_prod_le_lem (fun o => (((B' o (e.lo π) + ((((Z o (e.lo π)).val : ℤ)) : ZMod (Q (e.lo π)))).val : ℤ) ≠
        ((B' o (e.lo π)).val : ℤ) + ((Z o (e.lo π)).val : ℤ))) ≤ t := by
      refine (ConvexMeasureNs72.convex_measure_ne_lem_50 hb (h_eq_hyp_5670.mono (fun _ _ h => h) ?_) (b := N (e.lo π)) ?_).trans ?_
      · intro o o' h
        simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
        simp [h.1]
      · intro o
        have := ZMod.val_lt (Z o (e.lo π))
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast this.le
      · rw [div_le_iff₀ h_step_hyp_20778]; linarith [hN (e.lo π)]
    have pa : card_abs_prod_le_lem (fun o => (((D o (e.lo π) + ((((h_zmod_hyp o).val : ℤ)) : ZMod (Q₂ (e.lo π)))).val : ℤ) ≠
        ((D o (e.lo π)).val : ℤ) + ((h_zmod_hyp o).val : ℤ))) ≤ t := by
      refine (ConvexMeasureNs72.convex_measure_ne_lem_50 hd (h_step_hyp_5394.mono (fun _ _ h => h) ?_) (b := Q (e.lo π)) ?_).trans ?_
      · intro o o' h
        simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
        simp [h_le_hyp_3202, h.2.1, h.2.2.1]
      · intro o
        have := ZMod.val_lt (h_zmod_hyp o)
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast this.le
      · rw [div_le_iff₀ h_lt_hyp_2098]; linarith [hQ (e.lo π)]
    have pc : card_abs_prod_le_lem (fun o => (((B' o (e.up π) + ((V o : ℤ) : ZMod (Q (e.up π)))).val : ℤ) ≠
        ((B' o (e.up π)).val : ℤ) + V o)) ≤ 2 * t := by
      refine (ConvexMeasureNs72.convex_measure_ne_lem_50 ha (haI.mono (fun _ _ h => h) ?_) (b := N (e.up π) + |(u : ℝ)| * Q (e.lo π)) ?_).trans ?_
      · intro o o' h
        simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
        simp [hV, h_le_hyp_3202, h.1, h.2.1, h.2.2]
      · intro o
        have hz := ZMod.val_lt (Z o (e.up π))
        have hx := ZMod.val_lt (h_zmod_hyp o)
        have hz' : ((Z o (e.up π)).val : ℝ) ≤ N (e.up π) := by exact_mod_cast hz.le
        have hx' : ((h_zmod_hyp o).val : ℝ) ≤ Q (e.lo π) := by exact_mod_cast hx.le
        simp only [hV]
        push_cast
        calc |((Z o (e.up π)).val : ℝ) + (u : ℝ) * ((h_zmod_hyp o).val : ℝ)|
            ≤ |((Z o (e.up π)).val : ℝ)| + |(u : ℝ) * ((h_zmod_hyp o).val : ℝ)| := abs_add_le _ _
          _ ≤ N (e.up π) + |(u : ℝ)| * Q (e.lo π) := by
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((Z o (e.up π)).val : ℝ)),
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((h_zmod_hyp o).val : ℝ))]
            exact add_le_add hz' (mul_le_mul_of_nonneg_left hx' (abs_nonneg _))
      · rw [div_le_iff₀ h_step_hyp_56302]; linarith [hN (e.up π), val_fld_2332 π]
    refine le_trans (ConvexMeasureNs72.convex_measure_iff_lem_124 (B := fun o =>
      ((((D o (e.lo π) + ((((h_zmod_hyp o).val : ℤ)) : ZMod (Q₂ (e.lo π)))).val : ℤ) ≠
        ((D o (e.lo π)).val : ℤ) + ((h_zmod_hyp o).val : ℤ)) ∨
      (((B' o (e.lo π) + ((((Z o (e.lo π)).val : ℤ)) : ZMod (Q (e.lo π)))).val : ℤ) ≠
        ((B' o (e.lo π)).val : ℤ) + ((Z o (e.lo π)).val : ℤ))) ∨
      (((B' o (e.up π) + ((V o : ℤ) : ZMod (Q (e.up π)))).val : ℤ) ≠ ((B' o (e.up π)).val : ℤ) + V o)) ?_) ?_
    · intro o coeff_ne_zero_of_val_lem
      by_contra hcon
      simp only [not_or, not_not] at hcon
      obtain ⟨⟨matrix_linear_eq_lem_13958, artin_galois_le_lem_2990⟩, mvpoly_poly_eq_lem_1066⟩ := hcon
      apply coeff_ne_zero_of_val_lem
      have hX1 : e.wittSubspaceDef_454 u (IsZmodZmodEqPred20 (B' o) (Z o)) (e.up π) =
          B' o (e.up π) + ((V o : ℤ) : ZMod (Q (e.up π))) := by
        rw [CombinatoricsGraphPairNs.zmod_eq_lem_522]
        simp only [IsZmodZmodEqPred20, hV, h_le_hyp_3202]
        push_cast
        ring
      have h_eq_hyp_7772 : (((e.wittSubspaceDef_454 u (IsZmodZmodEqPred20 (B' o) (Z o)) (e.up π)).val : ℤ)) = ((B' o (e.up π)).val : ℤ) + V o := by
        rw [hX1]; exact mvpoly_poly_eq_lem_1066
      have h_eq_hyp_5734 : ((h_zmod_hyp o).val : ℤ) = ((B' o (e.lo π)).val : ℤ) + ((Z o (e.lo π)).val : ℤ) := by
        have := artin_galois_le_lem_2990
        simp only [Int.cast_natCast] at this
        exact this
      have h_exp_hyp_66 : (IsZmodZmodEqPred20 (D o + fun β => ((B' o β).val : ZMod (Q₂ β))) (Z o)) (e.lo π) =
          D o (e.lo π) + ((((h_zmod_hyp o).val : ℤ)) : ZMod (Q₂ (e.lo π))) := by
        simp only [IsZmodZmodEqPred20, Pi.add_apply]
        rw [h_eq_hyp_5734]
        push_cast
        ring
      have hR : e.wittSubspaceDef_454 u (IsZmodZmodEqPred20 (D o + fun β => ((B' o β).val : ZMod (Q₂ β))) (Z o)) (e.up π) =
          e.wittSubspaceDef_454 u (D o) (e.up π) + ((((B' o (e.up π)).val : ℤ) + V o : ℤ) : ZMod (Q₂ (e.up π))) := by
        rw [CombinatoricsGraphPairNs.zmod_eq_lem_522, CombinatoricsGraphPairNs.zmod_eq_lem_522, h_exp_hyp_66, matrix_linear_eq_lem_13958]
        simp only [IsZmodZmodEqPred20, Pi.add_apply, hV]
        push_cast
        ring
      simp only [core_arithmetic_iff_lem_206, mvpolyPolyDef_12]
      rw [h_eq_hyp_7772, hR]
    · refine (AnalyticZeroFree.ConvexMeasureNs540.convex_measure_ne_lem_36 _ _).trans ?_
      refine (add_le_add (AnalyticZeroFree.ConvexMeasureNs540.convex_measure_ne_lem_36 _ _) pc).trans ?_
      linarith
  · have hX1 : ∀ o, e.wittSubspaceDef_454 u (IsZmodZmodEqPred20 (B' o) (Z o)) α =
        B' o α + ((((Z o α).val : ℤ)) : ZMod (Q α)) := by
      intro o
      rw [e.core_arithmetic_eq_lem_1172 u _ α hα]
      simp [IsZmodZmodEqPred20]
    have hDs : ∀ o, e.wittSubspaceDef_454 u (D o) α = D o α := fun o => e.core_arithmetic_eq_lem_1172 u _ α hα
    have hX2 : ∀ o, e.wittSubspaceDef_454 u (IsZmodZmodEqPred20 (D o + fun β => ((B' o β).val : ZMod (Q₂ β))) (Z o)) α =
        D o α + ((B' o α).val : ZMod (Q₂ α)) + ((Z o α).val : ZMod (Q₂ α)) := by
      intro o
      rw [e.core_arithmetic_eq_lem_1172 u _ α hα]
      rfl
    let g : Box Q × Box N × Box Q₂ →+ ZMod (Q α) × ZMod (N α) :=
      { toFun := fun p => (p.1 α, p.2.1 α)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hg : Function.Surjective g := by
      rintro ⟨a, z⟩
      exact ⟨(Pi.single α a, Pi.single α z, 0), by simp [g]⟩
    have h_step_hyp_31472 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => B' o α) (fun o => Z o α)) := hU.comp (convex_measure_prop_of_surj_lem_8 g hg)
    obtain ⟨hb, -, h_eq_hyp_5670⟩ := convex_measure_iff_lem_102.1 h_step_hyp_31472
    have h_step_hyp_19758 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have pb : card_abs_prod_le_lem (fun o => (((B' o α + ((((Z o α).val : ℤ)) : ZMod (Q α))).val : ℤ) ≠
        ((B' o α).val : ℤ) + ((Z o α).val : ℤ))) ≤ t := by
      refine (ConvexMeasureNs72.convex_measure_ne_lem_50 hb (h_eq_hyp_5670.mono (fun _ _ h => h) (fun o o' h => by simp [h])) (b := N α) ?_).trans ?_
      · intro o
        have := ZMod.val_lt (Z o α)
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast this.le
      · rw [div_le_iff₀ h_step_hyp_19758]; linarith [hN α]
    refine le_trans (ConvexMeasureNs72.convex_measure_iff_lem_124 ?_) (pb.trans (by linarith))
    intro o coeff_ne_zero_of_val_lem
    by_contra hcon
    apply coeff_ne_zero_of_val_lem
    have core_arithmetic_eq_lem_15176 := hcon
    simp only [core_arithmetic_iff_lem_206, mvpolyPolyDef_12]
    rw [hX1, core_arithmetic_eq_lem_15176, hDs, hX2]
    congr 1
    push_cast
    ring_nf


theorem convex_measure_le_lem_1818 {T T₃ M e₂ τ : ℝ} (c c₂ c' : ℕ) (hc : 8 * c₂ + 40 ≤ c) (hc' : 8 * c₂ + 40 ≤ c')
    (hT : 100 ≤ T) (h_le_hyp_7322 : 0 ≤ T₃) (hT₃ : T₃ ≤ 2 * T) (hM : M ≤ T) (he0 : 0 ≤ e₂)
    (he : e₂ ≤ (T ^ c')⁻¹) (h_le_hyp_8702 : 0 ≤ τ) (hτ : τ ≤ (T ^ c)⁻¹) :
    √M * (50 * e₂ + 4 * coreArithmeticDef_620 ((T ^ c)⁻¹ + τ) T₃) +
      M * (20 * e₂ + 20 * coreArithmeticDef_620 (2 * (4 * (T ^ c)⁻¹) + 2 * τ) T₃) ≤ (T ^ c₂)⁻¹ := by
  have val_fld_5822 : (1:ℝ) ≤ T := by linarith
  have val_fld_2864 : (0:ℝ) < T := by linarith
  have matrix_eq_lem_224 : ∀ a b : ℝ, 0 ≤ coreArithmeticDef_620 a b := fun a b => Real.sqrt_nonneg _
  set P : ℝ := T ^ (c₂ + 3) with hP
  have hP1 : 1 ≤ P := one_le_pow₀ val_fld_5822
  have hP0 : 0 < P := by linarith
  set s : ℝ := P⁻¹ with hs
  have hs0 : 0 < s := inv_pos.2 hP0
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ hP1
  set y : ℝ := (T ^ c)⁻¹ with hy
  have hy0 : 0 ≤ y := by positivity
  have h_mem_hyp_1064 : P ^ 4 * T ^ 28 ≤ T ^ c := by
    rw [hP, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ val_fld_5822 (by omega)
  have h_le_hyp_13310 : (405:ℝ) ≤ T ^ 28 := by
    calc (405:ℝ) ≤ 100 ^ 28 := by norm_num
      _ ≤ T ^ 28 := pow_le_pow_left₀ (by norm_num) hT 28
  have h_le_hyp_12684 : 40 * T ^ 2 ≤ T ^ c := by
    have h3 : 40 * T ^ 2 ≤ T ^ 3 := by nlinarith [pow_pos val_fld_2864 2]
    exact h3.trans (pow_le_pow_right₀ val_fld_5822 (by omega))
  have h_step_hyp_56252 : 10 * y ≤ 2 * (s / 3) ^ 4 := by
    have h1 : y ≤ (P ^ 4 * T ^ 28)⁻¹ := inv_anti₀ (by positivity) h_mem_hyp_1064
    have h2 : 10 * (P ^ 4 * T ^ 28)⁻¹ ≤ 2 * (s / 3) ^ 4 := by
      have ha : 0 < (P ^ 4)⁻¹ := by positivity
      have hb : (T ^ 28)⁻¹ ≤ 1 / 405 := by rw [one_div]; exact inv_anti₀ (by norm_num) h_le_hyp_13310
      have e1 : (P ^ 4 * T ^ 28)⁻¹ = (P ^ 4)⁻¹ * (T ^ 28)⁻¹ := mul_inv _ _
      have e2 : (s / 3) ^ 4 = (P ^ 4)⁻¹ / 81 := by rw [hs, div_pow, inv_pow]; norm_num
      rw [e1, e2]
      nlinarith
    linarith
  have hyT : 10 * y * T₃ ^ 2 ≤ 1 := by
    have h1 : y ≤ (40 * T ^ 2)⁻¹ := inv_anti₀ (by positivity) h_le_hyp_12684
    have h2 : T₃ ^ 2 ≤ 4 * T ^ 2 := by nlinarith
    have h3 : y * (40 * T ^ 2) ≤ 1 := by
      calc y * (40 * T ^ 2) ≤ (40 * T ^ 2)⁻¹ * (40 * T ^ 2) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    nlinarith
  have key : ∀ x : ℝ, 0 ≤ x → x ≤ 10 * y → coreArithmeticDef_620 x T₃ ≤ s := by
    intro x hx0 hx
    have h4 : x ≤ 2 * (s / 3) ^ 4 := hx.trans h_step_hyp_56252
    have hxh : x ≤ 1 / 2 := by
      have : (s / 3) ^ 4 ≤ (1 / 3) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
      norm_num at this
      linarith
    have h_step_hyp_16180 : x * T₃ ≤ √x := by
      have hx2 : x * T₃ ^ 2 ≤ 1 :=
        (mul_le_mul_of_nonneg_right hx (sq_nonneg T₃)).trans hyT
      have hsq : √x * T₃ ≤ 1 := by
        have e : √x * T₃ = √(x * T₃ ^ 2) := by rw [Real.sqrt_mul hx0, Real.sqrt_sq h_le_hyp_7322]
        rw [e]
        calc √(x * T₃ ^ 2) ≤ √1 := Real.sqrt_le_sqrt hx2
          _ = 1 := Real.sqrt_one
      calc x * T₃ = √x * (√x * T₃) := by rw [← mul_assoc, Real.mul_self_sqrt hx0]
        _ ≤ √x * 1 := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
        _ = √x := mul_one _
    have := AnalyticZeroFree.core_arithmetic_le_lem_862 hx0 (by positivity : 0 ≤ s / 3) hxh h4 h_step_hyp_16180
    linarith
  have hf1 := key (y + τ) (by positivity) (by linarith)
  have hf2 := key (2 * (4 * y) + 2 * τ) (by positivity) (by linarith)
  have core_arithmetic_eq_lem_4516 : e₂ ≤ s := he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by omega)))
  have h_step_hyp_40234 : √M ≤ T := by
    calc √M ≤ √T := Real.sqrt_le_sqrt hM
      _ ≤ √(T ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = T := Real.sqrt_sq val_fld_2864.le
  have hA : 0 ≤ 50 * e₂ + 4 * coreArithmeticDef_620 (y + τ) T₃ := by have := matrix_eq_lem_224 (y + τ) T₃; positivity
  have hB : 0 ≤ 20 * e₂ + 20 * coreArithmeticDef_620 (2 * (4 * y) + 2 * τ) T₃ := by
    have := matrix_eq_lem_224 (2 * (4 * y) + 2 * τ) T₃; positivity
  have hP' : P = T ^ c₂ * T ^ 3 := by rw [hP, pow_add]
  have val_fld_5644 : 94 * T ≤ T ^ 3 := by nlinarith [pow_pos val_fld_2864 2]
  have hc0 : 0 < (T ^ c₂)⁻¹ := by positivity
  have hfin : 94 * (T * s) ≤ (T ^ c₂)⁻¹ := by
    rw [hs, hP', mul_inv]
    have h1 : 94 * (T * (T ^ 3)⁻¹) ≤ 1 := by
      rw [← mul_assoc, ← div_eq_mul_inv, div_le_one (by positivity)]; exact val_fld_5644
    calc 94 * (T * ((T ^ c₂)⁻¹ * (T ^ 3)⁻¹)) = (T ^ c₂)⁻¹ * (94 * (T * (T ^ 3)⁻¹)) := by ring
      _ ≤ (T ^ c₂)⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 hc0.le
      _ = (T ^ c₂)⁻¹ := mul_one _
  calc √M * (50 * e₂ + 4 * coreArithmeticDef_620 (y + τ) T₃) + M * (20 * e₂ + 20 * coreArithmeticDef_620 (2 * (4 * y) + 2 * τ) T₃)
      ≤ T * (50 * s + 4 * s) + T * (20 * s + 20 * s) :=
        add_le_add (mul_le_mul h_step_hyp_40234 (by linarith) hA val_fld_2864.le) (mul_le_mul hM (by linarith) hB val_fld_2864.le)
    _ = 94 * (T * s) := by ring
    _ ≤ (T ^ c₂)⁻¹ := hfin


end ArtinDedekindLSeries.ConvexMeasureNs1086
