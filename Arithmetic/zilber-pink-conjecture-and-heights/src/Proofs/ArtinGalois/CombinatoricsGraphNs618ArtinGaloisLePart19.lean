module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureNs1206
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CardLt12
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Zmod96
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Smul
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ArtinGaloisEqPart5
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart43
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ZmodLeAbs
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618LogSum12
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SubmoduleLe94

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L) {sc : CoreArithmeticNs3364} {β : L ≃ₐ[ℚ] L}

private theorem artin_galois_le_of_card_lem_30 {G : ℝ} (core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D) (hsq : 1 ≤ √G) :
    0 ≤ w.artinGaloisDef_1328 * (√G + 1) :=
  mul_nonneg (le_trans (by norm_num) (le_trans core_arithmetic_eq_lem_3242 w.finrank_card_le_lem_22)) (by linarith)

private theorem artin_galois_le_of_card_lem_24 {G : ℝ} (core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D) (hG : 100 ≤ G) :
    w.artinGaloisDef_1328 * (√G + 1) ≤ 3000 * w.artinGaloisDef_1328 * G := by
  have h_step_hyp_40126 : 0 ≤ w.artinGaloisDef_1328 := le_trans (by norm_num) (le_trans core_arithmetic_eq_lem_3242 w.finrank_card_le_lem_22)
  have hsG : √G ≤ G := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hb : √G + 1 ≤ 3000 * G := by linarith
  have := mul_le_mul_of_nonneg_left hb h_step_hyp_40126
  linarith

private theorem artin_galois_le_of_card_lem_8 {G : ℝ} (core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D) (hG : 100 ≤ G) :
    G ≤ 3000 * w.artinGaloisDef_1328 * G := by
  have h_ne_hyp_148 : 1 ≤ w.artinGaloisDef_1328 := le_trans core_arithmetic_eq_lem_3242 w.finrank_card_le_lem_22
  nlinarith

theorem CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_abs_zmod_lem {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc β q a)
    (hc : w.artinGaloisDef_1328 ≤ sc.T) {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) {Δ : Type} [Fintype Δ] {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z)
    (hXZ : Indep X Z) (hH : H Z ≤ sc.G) (inf_place_fld_8 : Δ → 𝓞 L)
    (hκ : ∀ c, (Fintype.card w.D : ℝ) * coreArithmeticDef_548 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (inf_place_fld_8 c) ≤ sc.τ * q / 4) :
    dist (J.Y (w.zmodDef_188 β X (inf_place_fld_8 ∘ Z)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W Z) (J.Y X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W Z) ≤ 50 * sc.e := by
  have hω : w.ArtinGaloisNs846 sc.ω := J.artin_galois_le_lem_506
  have hX' : MatrixLinearNs1134 (w.zmodDef_188 β X (inf_place_fld_8 ∘ Z)) :=
    (Indep.wittSubspaceDef_454 hX hXZ fun c => Equiv.addRight (zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem β) q (inf_place_fld_8 c))).1
  have hτ : 0 < sc.τ := sc.core_arithmetic_lt_lem_244
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  have h_step_hyp_56812 : sc.ω.ConvexMeasureNs2124 (1 / 2) fun P =>
      dist (w.zmodZmodDef P (J.Y (w.zmodDef_188 β X (inf_place_fld_8 ∘ Z))) ⊞₂ w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z))
        (w.zmodZmodDef P (J.Y X) ⊞₂ w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z)) ≤ 2 * sc.e := by
    have n₁ : sc.ω.ConvexMeasureNs2124 sc.e _ := J.names _ hX'
    have n₂ : sc.ω.ConvexMeasureNs2124 sc.e _ := J.names X hX
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω n₁ n₂)
      (by linarith [le_trans sc.tot_deg_le_lem_36 (one_div_le_one_div_of_le (by norm_num) sc.artin_galois_le_lem_1846)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := hω hP
    have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.prop_fld_2172 P hP
    obtain ⟨E, h_step_hyp_57612, h_step_hyp_30520, hE, h_exp_le_hyp_114⟩ := zmod_le_of_abs_lem w hX hXZ inf_place_fld_8 hκ hSp sc.n
    have matrix_linear_iff_lem_194 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ polynomial_rings_eq_lem_1442]
      push_cast
      have h_mem_hyp_3346 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_step_hyp_49020 _
      have h_tot_deg_le_hyp_96 : sc.Y ^ sc.n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n :=
        le_mul_of_one_le_left (le_trans (by positivity) h_mem_hyp_3346) core_arithmetic_eq_lem_3242
      linarith only [h_mem_hyp_3346, J.hat, h_tot_deg_le_hyp_96]
    have h_ideal_hyp_78 : w.ConvexMeasureNs1418 P sc.n sc.τ E (fun o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X o)) := ⟨h_step_hyp_57612, by linarith⟩
    have h_step_hyp_4754 : w.ConvexMeasureNs1418 P sc.n sc.τ (fun o => E o + w.matrix_linear_exists_lem_470 P sc.n (inf_place_fld_8 (Z o)))
        (fun o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (w.zmodDef_188 β X (inf_place_fld_8 ∘ Z) o)) := by
      refine ⟨(Indep.wittSubspaceDef_454 h_step_hyp_57612 h_step_hyp_30520 fun c => Equiv.addRight (w.matrix_linear_exists_lem_470 P sc.n (inf_place_fld_8 c))).1, ?_⟩
      have h4 : sc.τ * q / 4 / q = sc.τ / 4 := by field_simp
      linarith
    have d₁ := h₁ _ h_step_hyp_4754
    have d₂ := h₂ _ h_ideal_hyp_78
    have hcone : w.combinatoricsGraphDef_32.cone_2 P sc.n a (fun o => E o + w.matrix_linear_exists_lem_470 P sc.n (inf_place_fld_8 (Z o))) ⊞₂
        IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z = w.combinatoricsGraphDef_32.cone_2 P sc.n a E ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z := by
      simp only [AnalyticZeroFree.CombinatoricsGraphNs232.cone_2, dif_pos h7]
      simp only [CombinatoricsGraphNs232.combinatoricsGraphDef_32]
      rw [← (w.core P).convex_measure_iff_lem_276 IsConvexMeasureExistsPred82]
      erw [← (w.core P).convex_measure_eq_lem_510, ← (w.core P).convex_measure_eq_lem_510]
      congr 1
      have := AnalyticZeroFree.Cone.convex_measure_eq_of_zmod_lem_312 (w.sys P h7) (fun c => w.matrix_linear_exists_lem_470 P sc.n (inf_place_fld_8 c)) J.convex_measure_eq_lem_2594
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) h_step_hyp_57612 h_step_hyp_30520
      simpa only [one_smul] using this
    rw [w.artin_galois_eq_lem_9932 hSp IsConvexMeasureExistsPred82]
    calc dist (w.zmodZmodDef P (J.Y (w.zmodDef_188 β X (inf_place_fld_8 ∘ Z))) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) (w.zmodZmodDef P (J.Y X) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z)
        ≤ dist (w.zmodZmodDef P (J.Y (w.zmodDef_188 β X (inf_place_fld_8 ∘ Z))) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z)
            (w.combinatoricsGraphDef_32.cone_2 P sc.n a (fun o => E o + w.matrix_linear_exists_lem_470 P sc.n (inf_place_fld_8 (Z o))) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) +
          dist (w.combinatoricsGraphDef_32.cone_2 P sc.n a (fun o => E o + w.matrix_linear_exists_lem_470 P sc.n (inf_place_fld_8 (Z o))) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z)
            (w.zmodZmodDef P (J.Y X) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) := dist_triangle _ _ _
      _ ≤ (sc.e + 0) + (sc.e + 0) := by
          refine add_le_add (le_trans (convex_measure_eq_lem_7224 _ _ _ _) ?_) ?_
          · erw [dist_self]; exact add_le_add d₁ le_rfl
          · rw [hcone]
            refine le_trans (convex_measure_eq_lem_7224 _ _ _ _) ?_
            erw [dist_self]; exact add_le_add ((dist_comm _ _).trans_le d₂) le_rfl
      _ = 2 * sc.e := by ring
  have hG : 100 ≤ sc.G := le_trans sc.artin_galois_le_lem_1846 sc.polynomial_rings_le_lem_1844
  have he : 0 < sc.e := sc.polynomial_rings_lt_lem_40
  have he1 : sc.e ≤ 1 := le_trans sc.tot_deg_le_lem_36 (by rw [div_le_one (by linarith [sc.artin_galois_le_lem_1846])]; linarith [sc.artin_galois_le_lem_1846])
  have hF0 : (IsMvpolyPolyIdealEqZeroPred12 w.W Z).integrable_integral_eq_of_tendsto_lem = 0 := (w.W.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 IsConvexMeasureExistsPred82)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have h_eq_hyp_9090 : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := artin_galois_prop_lem_1498 w IsConvexMeasureExistsPred82 hsq he he1 (by rw [h_eq_hyp_9090]; exact hH)
  rw [h_eq_hyp_9090] at hFa
  have key := w.core_arithmetic_prop_lem_2284 sc hω hc (J.approx _ hX') (J.approx X hX) hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _))
    (artin_galois_le_of_card_lem_30 w core_arithmetic_eq_lem_3242 hsq) (artin_galois_le_of_card_lem_24 w core_arithmetic_eq_lem_3242 hG) h_step_hyp_56812
  linarith

theorem CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_zmod_lem_128 {q q' : ℕ} [NeZero q] [NeZero q'] {a a' : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc β q a)
    (hc : w.artinGaloisDef_1328 ≤ sc.T) (J' : w.ConvexMeasureNs1206 sc β q' a') (ha : ∀ m μ, a m μ ≤ a' m μ) {X : towerBound → convexMeasureDef_696 w.D q}
    {Y' : towerBound → convexMeasureDef_696 w.D q'} (hXY : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y')) (hq : (Fintype.card w.D : ℝ) * q' ≤ sc.τ * q / 4) :
    dist (J.Y (w.zmodDef_188 β X (w.artinGaloisDef_1058 β Y')) ⊞₂ J'.Y Y') (J.Y X ⊞₂ J'.Y Y') ≤ 50 * sc.e := by
  have hω : w.ArtinGaloisNs846 sc.ω := J.artin_galois_le_lem_506
  obtain ⟨hX, hY, h_step_hyp_136⟩ := convex_measure_iff_lem_102.1 hXY
  have hX' : MatrixLinearNs1134 (w.zmodDef_188 β X (w.artinGaloisDef_1058 β Y')) :=
    (Indep.wittSubspaceDef_454 hX h_step_hyp_136 fun c => Equiv.addRight (zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem β) q (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) c))).1
  have hτ : 0 < sc.τ := sc.core_arithmetic_lt_lem_244
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_step_hyp_23164 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  have h_step_hyp_56812 : sc.ω.ConvexMeasureNs2124 (1 / 2) fun P =>
      dist (w.zmodZmodDef P (J.Y (w.zmodDef_188 β X (w.artinGaloisDef_1058 β Y'))) ⊞₂ w.zmodZmodDef P (J'.Y Y'))
        (w.zmodZmodDef P (J.Y X) ⊞₂ w.zmodZmodDef P (J'.Y Y')) ≤ 4 * sc.e := by
    have n₁ : sc.ω.ConvexMeasureNs2124 sc.e _ := J.names _ hX'
    have n₂ : sc.ω.ConvexMeasureNs2124 sc.e _ := J.names X hX
    have n₃ : sc.ω.ConvexMeasureNs2124 sc.e _ := J'.names Y' hY
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω n₁ n₂) n₃)
      (by linarith [le_trans sc.tot_deg_le_lem_36 (one_div_le_one_div_of_le (by norm_num) sc.artin_galois_le_lem_1846)]) ?_
    rintro P hP ⟨⟨h₁, h₂⟩, h₃⟩
    have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := hω hP
    have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.prop_fld_2172 P hP
    have h_mem_hyp_3346 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_step_hyp_49020 _
    have h_tot_deg_le_hyp_96 : sc.Y ^ sc.n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n :=
      le_mul_of_one_le_left (le_trans (by positivity) h_mem_hyp_3346) core_arithmetic_eq_lem_3242
    obtain ⟨E, h_zmod_hyp_14, h_step_hyp_336, hE, h_step_hyp_43178, hsum⟩ := zmod_ne_lem_20 w (β := β) hXY hSp sc.n
    obtain ⟨h_step_hyp_57612, h_step_hyp_34078, h_lt_hyp_2190⟩ := convex_measure_iff_lem_102.1 h_step_hyp_336
    have matrix_linear_iff_lem_194 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ polynomial_rings_eq_lem_1442]; push_cast; linarith only [h_mem_hyp_3346, J.hat, h_tot_deg_le_hyp_96]
    have h_le_hyp_1382 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q' ≤ sc.τ / 10 := by
      rw [div_le_iff₀ h_step_hyp_23164]; push_cast; linarith only [h_mem_hyp_3346, J'.hat, h_tot_deg_le_hyp_96]
    have h_step_hyp_62604 : (Fintype.card w.D : ℝ) * q' / q ≤ sc.τ / 4 := by rw [div_le_iff₀ polynomial_rings_eq_lem_1442]; linarith
    have d₁ := h₁ (fun o => E o + h_zmod_hyp_14 o)
      ⟨(Indep.wittSubspaceDef_454 h_step_hyp_34078 h_lt_hyp_2190.symm fun c => Equiv.addLeft c).1, by linarith⟩
    have d₂ := h₂ E ⟨h_step_hyp_57612, by linarith⟩
    have d₃ := h₃ h_zmod_hyp_14 ⟨h_step_hyp_34078, by linarith⟩
    have hcone : w.combinatoricsGraphDef_32.cone_2 P sc.n a (fun o => E o + h_zmod_hyp_14 o) ⊞₂ w.combinatoricsGraphDef_32.cone_2 P sc.n a' h_zmod_hyp_14 =
        w.combinatoricsGraphDef_32.cone_2 P sc.n a E ⊞₂ w.combinatoricsGraphDef_32.cone_2 P sc.n a' h_zmod_hyp_14 := by
      simp only [AnalyticZeroFree.CombinatoricsGraphNs232.cone_2, dif_pos h7]
      simp only [CombinatoricsGraphNs232.combinatoricsGraphDef_32]
      erw [← (w.core P).convex_measure_eq_lem_510, ← (w.core P).convex_measure_eq_lem_510]
      congr 1
      have := AnalyticZeroFree.Cone.zmod_eq_lem_432 (w.sys P h7) J.convex_measure_eq_lem_2594 J'.convex_measure_eq_lem_2594 0 (fun m μ _ => by simpa using ha m μ) 1 1 h_step_hyp_336
      simpa using this
    calc dist (w.zmodZmodDef P (J.Y (w.zmodDef_188 β X (w.artinGaloisDef_1058 β Y'))) ⊞₂ w.zmodZmodDef P (J'.Y Y'))
          (w.zmodZmodDef P (J.Y X) ⊞₂ w.zmodZmodDef P (J'.Y Y'))
        ≤ dist (w.zmodZmodDef P (J.Y (w.zmodDef_188 β X (w.artinGaloisDef_1058 β Y'))) ⊞₂ w.zmodZmodDef P (J'.Y Y'))
            (w.combinatoricsGraphDef_32.cone_2 P sc.n a (fun o => E o + h_zmod_hyp_14 o) ⊞₂ w.combinatoricsGraphDef_32.cone_2 P sc.n a' h_zmod_hyp_14) +
          dist (w.combinatoricsGraphDef_32.cone_2 P sc.n a (fun o => E o + h_zmod_hyp_14 o) ⊞₂ w.combinatoricsGraphDef_32.cone_2 P sc.n a' h_zmod_hyp_14)
            (w.zmodZmodDef P (J.Y X) ⊞₂ w.zmodZmodDef P (J'.Y Y')) := dist_triangle _ _ _
      _ ≤ (sc.e + sc.e) + (sc.e + sc.e) := by
          refine add_le_add (le_trans (convex_measure_eq_lem_7224 _ _ _ _) (add_le_add d₁ d₃)) ?_
          rw [hcone]
          refine le_trans (convex_measure_eq_lem_7224 _ _ _ _) ?_
          exact add_le_add ((dist_comm _ _).trans_le d₂) ((dist_comm _ _).trans_le d₃)
      _ = 4 * sc.e := by ring
  have hG : 100 ≤ sc.G := le_trans sc.artin_galois_le_lem_1846 sc.polynomial_rings_le_lem_1844
  have he : 0 < sc.e := sc.polynomial_rings_lt_lem_40
  have he1 : sc.e ≤ 1 := le_trans sc.tot_deg_le_lem_36 (by rw [div_le_one (by linarith [sc.artin_galois_le_lem_1846])]; linarith [sc.artin_galois_le_lem_1846])
  have h_step_hyp_26470 : sc.G ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]; nlinarith only [he1, hG, he]
  have key := w.core_arithmetic_prop_lem_2284 sc hω hc (J.approx _ hX') (J.approx X hX) (J'.coreArithmeticDef_824 Y' hY).integrable_integral_eq_of_tendsto_lem
    (J'.approx Y' hY) (by linarith) (by linarith) (by linarith) (artin_galois_le_of_card_lem_8 w core_arithmetic_eq_lem_3242 hG) h_step_hyp_56812
  linarith

theorem CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_abs_zmod_lem_6 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc β q a)
    (hc : w.artinGaloisDef_1328 ≤ sc.T) {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) {Δ : Type} [Fintype Δ] {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z)
    (hXZ : Indep X Z) (hH : H Z ≤ sc.G) (inf_place_fld_8 : Δ → 𝓞 L) {τ₀ : ℝ} (h_step_hyp_15398 : τ₀ ≤ 1 / 4)
    (hκ : ∀ c, (Fintype.card w.D : ℝ) * coreArithmeticDef_548 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (inf_place_fld_8 c) ≤ τ₀ * q) :
    dist (J.Y (w.zmodDef_188 β X (inf_place_fld_8 ∘ Z)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W Z) (J.Y X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W Z) ≤
      50 * sc.e + 20 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T := by
  have hω : w.ArtinGaloisNs846 sc.ω := J.artin_galois_le_lem_506
  have hX' : MatrixLinearNs1134 (w.zmodDef_188 β X (inf_place_fld_8 ∘ Z)) :=
    (Indep.wittSubspaceDef_454 hX hXZ fun c => Equiv.addRight (zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem β) q (inf_place_fld_8 c))).1
  have hτ : 0 < sc.τ := sc.core_arithmetic_lt_lem_244
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  have hT : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have he : 0 < sc.e := sc.polynomial_rings_lt_lem_40
  have he1 : sc.e ≤ 1 := le_trans sc.tot_deg_le_lem_36 (by rw [div_le_one (by linarith)]; linarith)
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have h1 : sc.e / sc.T ≤ 1 / 100 := by
      rw [div_le_iff₀ (by linarith)]; linarith only [he1, hT]
    have h2 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
      pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
    linarith [sc.prop_fld_2020]
  have h_le_hyp_176 : 0 ≤ coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  by_cases hε : 2 * τ₀ + 2 * sc.τ ≤ 1 / 2
  swap
  ·
    push_neg at hε
    have hn₁ := CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_lem_2132 w J hX'
    have hn₂ := CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_lem_2132 w J hX
    have hd : dist (J.Y (w.zmodDef_188 β X (inf_place_fld_8 ∘ Z)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W Z) (J.Y X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W Z) ≤ 4 * √sc.T := by
      refine le_trans (convex_measure_eq_lem_7224 _ _ _ _) ?_
      erw [dist_self]; rw [add_zero]
      refine le_trans (dist_triangle _ 0 _) ?_
      rw [dist_comm 0]
      change norm_integral_eq_of_measurable_lem _ + norm_integral_eq_of_measurable_lem _ ≤ _
      linarith
    have prop_fld_734 : 2 * τ₀ + 2 * sc.τ ≤ 1 := by linarith
    have h_step_hyp_27254 : 0 ≤ Real.binEntropy (2 * τ₀ + 2 * sc.τ) := Real.binEntropy_nonneg (by linarith) prop_fld_734
    have hs : √(sc.T / 4) ≤ coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T :=
      Real.sqrt_le_sqrt (by nlinarith only [h_step_hyp_27254, hε, hT])
    have h_le_hyp_1842 : √(sc.T / 4) = √sc.T / 2 := by
      rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have h_sum_hyp_338 : 0 ≤ √sc.T := Real.sqrt_nonneg _
    linarith
  have h_step_hyp_56812 : sc.ω.ConvexMeasureNs2124 (1 / 2) fun P =>
      dist (w.zmodZmodDef P (J.Y (w.zmodDef_188 β X (inf_place_fld_8 ∘ Z))) ⊞₂ w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z))
        (w.zmodZmodDef P (J.Y X) ⊞₂ w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z)) ≤
          2 * sc.e + 4 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T := by
    have n₁ : sc.ω.ConvexMeasureNs2124 sc.e _ := J.names _ hX'
    have n₂ : sc.ω.ConvexMeasureNs2124 sc.e _ := J.names X hX
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω n₁ n₂)
      (by linarith [le_trans sc.tot_deg_le_lem_36 (one_div_le_one_div_of_le (by norm_num) sc.artin_galois_le_lem_1846)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := hω hP
    have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.prop_fld_2172 P hP
    obtain ⟨E, h_step_hyp_57612, h_step_hyp_30520, hE, h_exp_le_hyp_114⟩ := zmod_le_of_abs_lem w hX hXZ inf_place_fld_8 hκ hSp sc.n
    obtain ⟨E'', h_step_hyp_398⟩ := w.prime_exists_lem_16 hSp (n := sc.n) hX'
    have matrix_linear_iff_lem_194 : ((((P : ℕ) ^ sc.n) : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ polynomial_rings_eq_lem_1442]; push_cast
      have h_mem_hyp_3346 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_step_hyp_49020 _
      have h_tot_deg_le_hyp_96 : sc.Y ^ sc.n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n :=
        le_mul_of_one_le_left (le_trans (by positivity) h_mem_hyp_3346) core_arithmetic_eq_lem_3242
      linarith only [h_mem_hyp_3346, J.hat, h_tot_deg_le_hyp_96]
    have h_ne_zero_hyp_1444 : τ₀ * q / q = τ₀ := by field_simp
    rw [h_ne_zero_hyp_1444] at h_exp_le_hyp_114
    have h_step_hyp_49948 : MatrixLinearNs1134 (fun o => E o + w.matrix_linear_exists_lem_470 P sc.n (inf_place_fld_8 (Z o))) :=
      (Indep.wittSubspaceDef_454 h_step_hyp_57612 h_step_hyp_30520 fun c => Equiv.addRight (w.matrix_linear_exists_lem_470 P sc.n (inf_place_fld_8 c))).1
    have d₁ := h₁ E'' ⟨h_step_hyp_398.1, by linarith [h_step_hyp_398.2]⟩
    have d₂ := h₂ E ⟨h_step_hyp_57612, by linarith⟩
    have hcone : w.combinatoricsGraphDef_32.cone_2 P sc.n a (fun o => E o + w.matrix_linear_exists_lem_470 P sc.n (inf_place_fld_8 (Z o))) ⊞₂
        IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z = w.combinatoricsGraphDef_32.cone_2 P sc.n a E ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z := by
      simp only [AnalyticZeroFree.CombinatoricsGraphNs232.cone_2, dif_pos h7]
      simp only [CombinatoricsGraphNs232.combinatoricsGraphDef_32]
      rw [← (w.core P).convex_measure_iff_lem_276 IsConvexMeasureExistsPred82]
      erw [← (w.core P).convex_measure_eq_lem_510, ← (w.core P).convex_measure_eq_lem_510]
      congr 1
      have := AnalyticZeroFree.Cone.convex_measure_eq_of_zmod_lem_312 (w.sys P h7) (fun c => w.matrix_linear_exists_lem_470 P sc.n (inf_place_fld_8 c)) J.convex_measure_eq_lem_2594
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) h_step_hyp_57612 h_step_hyp_30520
      simpa only [one_smul] using this
    have hp : card_abs_prod_le_lem (fun o => E'' o - (E o + w.matrix_linear_exists_lem_470 P sc.n (inf_place_fld_8 (Z o))) ≠ 0) ≤ 2 * τ₀ + 2 * sc.τ := by
      have h0 := ConvexMeasureNs72.convex_measure_le_lem_3616 (fun o => E o + w.matrix_linear_exists_lem_470 P sc.n (inf_place_fld_8 (Z o)) ≠
        w.matrix_linear_exists_lem_470 P sc.n (w.artinGaloisDef_1058 β (w.zmodDef_188 β X (inf_place_fld_8 ∘ Z)) o))
      have : card_abs_prod_le_lem (fun o => E'' o - (E o + w.matrix_linear_exists_lem_470 P sc.n (inf_place_fld_8 (Z o))) ≠ 0) ≤
          card_abs_prod_le_lem (fun o => E'' o ≠ w.matrix_linear_exists_lem_470 P sc.n (w.artinGaloisDef_1058 β (w.zmodDef_188 β X (inf_place_fld_8 ∘ Z)) o)) +
            card_abs_prod_le_lem (fun o => E o + w.matrix_linear_exists_lem_470 P sc.n (inf_place_fld_8 (Z o)) ≠ w.matrix_linear_exists_lem_470 P sc.n (w.artinGaloisDef_1058 β (w.zmodDef_188 β X (inf_place_fld_8 ∘ Z)) o)) :=
        ConvexMeasureNs72.convex_measure_le_lem_1206 (fun o h1 h2 h3 => h3 (by push_neg at h1 h2; rw [h1, h2, sub_self]))
      linarith [h_step_hyp_398.2]
    have h_step_hyp_27702 : card_abs_prod_le_lem (fun o => E'' o ≠ w.matrix_linear_exists_lem_470 P sc.n (w.artinGaloisDef_1058 β (w.zmodDef_188 β X (inf_place_fld_8 ∘ Z)) o)) ≤
        (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q := h_step_hyp_398.2
    have h_log_le_hyp_546 : Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) ≤ sc.T := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have h_log_le_hyp_12 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by positivity) h_step_hyp_49020
      have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
      linarith only [sc.log_le_fld_60, mul_le_mul_of_nonneg_left h_log_le_hyp_12 core_arithmetic_le_lem_1142]
    have h_log_le_hyp_148 : 0 ≤ Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hH : H (fun o => E'' o - (E o + w.matrix_linear_exists_lem_470 P sc.n (inf_place_fld_8 (Z o)))) ≤
        Real.binEntropy (card_abs_prod_le_lem fun o => E'' o - (E o + w.matrix_linear_exists_lem_470 P sc.n (inf_place_fld_8 (Z o))) ≠ 0) +
          (card_abs_prod_le_lem fun o => E'' o - (E o + w.matrix_linear_exists_lem_470 P sc.n (inf_place_fld_8 (Z o))) ≠ 0) *
            Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      log_card_ne_lem_2 (ConvexMeasureNs72.convex_measure_eq_lem_6678 h_step_hyp_398.1.1 h_step_hyp_49948.1 (fun a b => a - b)) 0
    have hp0 := ConvexMeasureNs72.convex_measure_le_lem_3616 (fun o => E'' o - (E o + w.matrix_linear_exists_lem_470 P sc.n (inf_place_fld_8 (Z o))) ≠ 0)
    have h_step_hyp_27254 : Real.binEntropy (card_abs_prod_le_lem fun o => E'' o - (E o + w.matrix_linear_exists_lem_470 P sc.n (inf_place_fld_8 (Z o))) ≠ 0) ≤
        Real.binEntropy (2 * τ₀ + 2 * sc.τ) :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, by linarith⟩ ⟨by linarith, by linarith⟩ hp
    have hmul := mul_le_mul hp h_log_le_hyp_546 h_log_le_hyp_148 (by linarith)
    have absDef_164 : dist (w.combinatoricsGraphDef_32.cone_2 P sc.n a E'')
        (w.combinatoricsGraphDef_32.cone_2 P sc.n a (fun o => E o + w.matrix_linear_exists_lem_470 P sc.n (inf_place_fld_8 (Z o)))) ≤
        4 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T := by
      simp only [AnalyticZeroFree.CombinatoricsGraphNs232.cone_2, dif_pos h7]
      simp only [CombinatoricsGraphNs232.combinatoricsGraphDef_32]
      erw [(w.core P).convex_measure_eq_lem_1636.dist_eq]
      refine le_trans (AnalyticZeroFree.Cone.convex_measure_le_of_zmod_lem_106 (w.sys P h7) J.convex_measure_eq_lem_2594 (ϱ := 1) (fun μ _ => J.le_one 0 μ)
        h_step_hyp_398.1 h_step_hyp_49948) ?_
      simp only [NNReal.coe_one, mul_one]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num)
    rw [w.artin_galois_eq_lem_9932 hSp IsConvexMeasureExistsPred82]
    calc dist (w.zmodZmodDef P (J.Y (w.zmodDef_188 β X (inf_place_fld_8 ∘ Z))) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) (w.zmodZmodDef P (J.Y X) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z)
        ≤ dist (w.zmodZmodDef P (J.Y (w.zmodDef_188 β X (inf_place_fld_8 ∘ Z))) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z)
            (w.combinatoricsGraphDef_32.cone_2 P sc.n a E'' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) +
          dist (w.combinatoricsGraphDef_32.cone_2 P sc.n a E'' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z)
            (w.combinatoricsGraphDef_32.cone_2 P sc.n a (fun o => E o + w.matrix_linear_exists_lem_470 P sc.n (inf_place_fld_8 (Z o))) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) +
          dist (w.combinatoricsGraphDef_32.cone_2 P sc.n a (fun o => E o + w.matrix_linear_exists_lem_470 P sc.n (inf_place_fld_8 (Z o))) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z)
            (w.zmodZmodDef P (J.Y X) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) := dist_triangle4 _ _ _ _
      _ ≤ (sc.e + 0) + (4 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T + 0) + (sc.e + 0) := by
          refine add_le_add (add_le_add (le_trans (convex_measure_eq_lem_7224 _ _ _ _) ?_) (le_trans (convex_measure_eq_lem_7224 _ _ _ _) ?_)) ?_
          · erw [dist_self]; exact add_le_add d₁ le_rfl
          · erw [dist_self]; exact add_le_add absDef_164 le_rfl
          · rw [hcone]
            refine le_trans (convex_measure_eq_lem_7224 _ _ _ _) ?_
            erw [dist_self]; exact add_le_add ((dist_comm _ _).trans_le d₂) le_rfl
      _ = 2 * sc.e + 4 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T := by ring
  have hG : 100 ≤ sc.G := le_trans sc.artin_galois_le_lem_1846 sc.polynomial_rings_le_lem_1844
  have hF0 : (IsMvpolyPolyIdealEqZeroPred12 w.W Z).integrable_integral_eq_of_tendsto_lem = 0 := (w.W.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 IsConvexMeasureExistsPred82)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have h_eq_hyp_9090 : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := artin_galois_prop_lem_1498 w IsConvexMeasureExistsPred82 hsq he he1 (by rw [h_eq_hyp_9090]; exact hH)
  rw [h_eq_hyp_9090] at hFa
  have key := w.core_arithmetic_prop_lem_2284 sc hω hc (J.approx _ hX') (J.approx X hX) hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _))
    (artin_galois_le_of_card_lem_30 w core_arithmetic_eq_lem_3242 hsq) (artin_galois_le_of_card_lem_24 w core_arithmetic_eq_lem_3242 hG) h_step_hyp_56812
  linarith

end AnalyticZeroFree.Field.Quantitative
