module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2422
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CardLe90
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618LogSum12
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Smul
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumIntegral
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ArtinGaloisLePart2
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ZmodLeAbs
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SubmoduleLe94

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666

variable (w : CombinatoricsGraphNs232) {sc : CoreArithmeticNs3364}

theorem CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_abs_zmod_lem {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc q a) {X : towerBound → ZMod q}
    (hX : MatrixLinearNs1134 X) {Δ : Type} [Fintype Δ] {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z) (hXZ : Indep X Z) (hH : H Z ≤ sc.G)
    (inf_place_fld_8 : Δ → ℤ) (hκ : ∀ c, |(inf_place_fld_8 c : ℝ)| ≤ sc.τ * q / 4) :
    dist (J.Y (mvpolyPolyDef_12 X (inf_place_fld_8 ∘ Z)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) (J.Y X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) ≤ 50 * sc.e := by
  have hX' : MatrixLinearNs1134 (mvpolyPolyDef_12 X (inf_place_fld_8 ∘ Z)) :=
    (Indep.wittSubspaceDef_454 hX hXZ fun c => Equiv.addRight ((inf_place_fld_8 c : ℤ) : ZMod q)).1
  have hτ : 0 < sc.τ := sc.core_arithmetic_lt_lem_244
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_step_hyp_56812 : sc.ω.ConvexMeasureNs2124 (1 / 2) fun P =>
      dist (w.A.primeDef_126 P (J.Y (mvpolyPolyDef_12 X (inf_place_fld_8 ∘ Z))) ⊞₂ w.A.primeDef_126 P (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z))
        (w.A.primeDef_126 P (J.Y X) ⊞₂ w.A.primeDef_126 P (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z)) ≤ 2 * sc.e := by
    have n₁ : sc.ω.ConvexMeasureNs2124 sc.e _ := J.names _ hX'
    have n₂ : sc.ω.ConvexMeasureNs2124 sc.e _ := J.names X hX
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω n₁ n₂)
      (by linarith [le_trans sc.tot_deg_le_lem_36 (one_div_le_one_div_of_le (by norm_num) sc.artin_galois_le_lem_1846)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.prop_fld_2172 P hP
    obtain ⟨E, h_step_hyp_57612, h_step_hyp_30520, hE, h_exp_le_hyp_114⟩ := zmod_le_of_abs_lem hX hXZ inf_place_fld_8 hκ ((P : ℕ) ^ sc.n)
    have matrix_linear_iff_lem_194 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ polynomial_rings_eq_lem_1442]
      push_cast
      have h_mem_hyp_3346 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_step_hyp_49020 _
      linarith only [h_mem_hyp_3346, J.hat]
    have h_ideal_hyp_78 : ConvexMeasureNs634 sc.τ E (core_arithmetic_iff_lem_206 X) := ⟨h_step_hyp_57612, by linarith⟩
    have h_step_hyp_4754 : ConvexMeasureNs634 sc.τ (fun ω => E ω + ((inf_place_fld_8 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X (inf_place_fld_8 ∘ Z))) := by
      refine ⟨(Indep.wittSubspaceDef_454 h_step_hyp_57612 h_step_hyp_30520 fun c => Equiv.addRight ((inf_place_fld_8 c : ℤ) : ZMod ((P : ℕ) ^ sc.n))).1, ?_⟩
      have h4 : sc.τ * q / 4 / q = sc.τ / 4 := by field_simp
      linarith
    have d₁ := h₁ _ h_step_hyp_4754
    have d₂ := h₂ _ h_ideal_hyp_78
    have hcone : w.cone_2 P sc.n a (fun ω => E ω + ((inf_place_fld_8 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂
        IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z = w.cone_2 P sc.n a E ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z := by
      simp only [CombinatoricsGraphNs232.cone_2, dif_pos h7]
      rw [← (w.core P).convex_measure_iff_lem_276 IsConvexMeasureExistsPred82, ← (w.core P).convex_measure_eq_lem_510, ← (w.core P).convex_measure_eq_lem_510]
      congr 1
      have := AnalyticZeroFree.Cone.convex_measure_eq_of_zmod_lem_312 (w.sys P h7) (fun c => ((inf_place_fld_8 c : ℤ) : ZMod ((P : ℕ) ^ sc.n))) J.convex_measure_eq_lem_2594
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) h_step_hyp_57612 h_step_hyp_30520
      simpa only [one_smul] using this
    rw [convex_measure_eq_lem_3152 P IsConvexMeasureExistsPred82]
    calc dist (w.A.primeDef_126 P (J.Y (mvpolyPolyDef_12 X (inf_place_fld_8 ∘ Z))) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) (w.A.primeDef_126 P (J.Y X) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z)
        ≤ dist (w.A.primeDef_126 P (J.Y (mvpolyPolyDef_12 X (inf_place_fld_8 ∘ Z))) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z)
            (w.cone_2 P sc.n a (fun ω => E ω + ((inf_place_fld_8 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) +
          dist (w.cone_2 P sc.n a (fun ω => E ω + ((inf_place_fld_8 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z)
            (w.A.primeDef_126 P (J.Y X) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) := dist_triangle _ _ _
      _ ≤ (sc.e + 0) + (sc.e + 0) := by
          refine add_le_add (le_trans (convex_measure_eq_lem_7224 _ _ _ _) ?_) ?_
          · rw [dist_self]; exact add_le_add d₁ le_rfl
          · rw [hcone]
            refine le_trans (convex_measure_eq_lem_7224 _ _ _ _) ?_
            rw [dist_self, dist_comm]; exact add_le_add d₂ le_rfl
      _ = 2 * sc.e := by ring
  have hG : 100 ≤ sc.G := le_trans sc.artin_galois_le_lem_1846 sc.polynomial_rings_le_lem_1844
  have he : 0 < sc.e := sc.polynomial_rings_lt_lem_40
  have he1 : sc.e ≤ 1 := le_trans sc.tot_deg_le_lem_36 (by rw [div_le_one (by linarith [sc.artin_galois_le_lem_1846])]; linarith [sc.artin_galois_le_lem_1846])
  have hF0 : (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z).integrable_integral_eq_of_tendsto_lem = 0 := (w.A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 IsConvexMeasureExistsPred82)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have h_eq_hyp_9090 : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := artin_galois_prop_lem_1498 w IsConvexMeasureExistsPred82 hsq he he1 (by rw [h_eq_hyp_9090]; exact hH)
  rw [h_eq_hyp_9090] at hFa
  have hsG : √sc.G ≤ sc.G :=
    calc √sc.G = √sc.G * 1 := by ring
      _ ≤ √sc.G * √sc.G := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = sc.G := Real.mul_self_sqrt (by linarith)
  have key := w.core_arithmetic_prop_lem_2284 sc (J.approx _ hX') (J.approx X hX) hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _)) (by positivity)
    (by linarith only [hsG, hG]) h_step_hyp_56812
  linarith

theorem CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_zmod_lem_128 {q q' : ℕ} [NeZero q] [NeZero q'] {a a' : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc q a)
    (J' : w.ConvexMeasureNs1206 sc q' a') (ha : ∀ m μ, a m μ ≤ a' m μ) {X : towerBound → ZMod q} {Y' : towerBound → ZMod q'}
    (hXY : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y')) (hq : (q' : ℝ) ≤ sc.τ * q / 4) :
    dist (J.Y (mvpolyPolyDef_12 X (core_arithmetic_iff_lem_206 Y')) ⊞₂ J'.Y Y') (J.Y X ⊞₂ J'.Y Y') ≤ 50 * sc.e := by
  obtain ⟨hX, hY, h_step_hyp_136⟩ := convex_measure_iff_lem_102.1 hXY
  have hX' : MatrixLinearNs1134 (mvpolyPolyDef_12 X (core_arithmetic_iff_lem_206 Y')) :=
    (Indep.wittSubspaceDef_454 hX h_step_hyp_136 fun c => Equiv.addRight (((c.val : ℕ) : ℤ) : ZMod q)).1
  have hτ : 0 < sc.τ := sc.core_arithmetic_lt_lem_244
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_step_hyp_23164 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have h_step_hyp_56812 : sc.ω.ConvexMeasureNs2124 (1 / 2) fun P =>
      dist (w.A.primeDef_126 P (J.Y (mvpolyPolyDef_12 X (core_arithmetic_iff_lem_206 Y'))) ⊞₂ w.A.primeDef_126 P (J'.Y Y'))
        (w.A.primeDef_126 P (J.Y X) ⊞₂ w.A.primeDef_126 P (J'.Y Y')) ≤ 4 * sc.e := by
    have n₁ : sc.ω.ConvexMeasureNs2124 sc.e _ := J.names _ hX'
    have n₂ : sc.ω.ConvexMeasureNs2124 sc.e _ := J.names X hX
    have n₃ : sc.ω.ConvexMeasureNs2124 sc.e _ := J'.names Y' hY
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω n₁ n₂) n₃)
      (by linarith [le_trans sc.tot_deg_le_lem_36 (one_div_le_one_div_of_le (by norm_num) sc.artin_galois_le_lem_1846)]) ?_
    rintro P hP ⟨⟨h₁, h₂⟩, h₃⟩
    have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.prop_fld_2172 P hP
    have h_mem_hyp_3346 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_step_hyp_49020 _
    obtain ⟨E, h_zmod_hyp_14, h_step_hyp_336, hE, h_step_hyp_43178, hsum⟩ := zmod_ne_lem_20 hXY ((P : ℕ) ^ sc.n)
    obtain ⟨h_step_hyp_57612, h_step_hyp_34078, h_lt_hyp_2190⟩ := convex_measure_iff_lem_102.1 h_step_hyp_336
    have matrix_linear_iff_lem_194 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ polynomial_rings_eq_lem_1442]; push_cast; linarith only [h_mem_hyp_3346, J.hat]
    have h_le_hyp_1382 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q' ≤ sc.τ / 10 := by
      rw [div_le_iff₀ h_step_hyp_23164]; push_cast; linarith only [h_mem_hyp_3346, J'.hat]
    have h_step_hyp_62604 : (q' : ℝ) / q ≤ sc.τ / 4 := by rw [div_le_iff₀ polynomial_rings_eq_lem_1442]; linarith
    have d₁ := h₁ (fun ω => E ω + h_zmod_hyp_14 ω)
      ⟨(Indep.wittSubspaceDef_454 h_step_hyp_34078 h_lt_hyp_2190.symm fun c => Equiv.addLeft c).1, by linarith⟩
    have d₂ := h₂ E ⟨h_step_hyp_57612, by linarith⟩
    have d₃ := h₃ h_zmod_hyp_14 ⟨h_step_hyp_34078, by linarith⟩
    have hcone : w.cone_2 P sc.n a (fun ω => E ω + h_zmod_hyp_14 ω) ⊞₂ w.cone_2 P sc.n a' h_zmod_hyp_14 =
        w.cone_2 P sc.n a E ⊞₂ w.cone_2 P sc.n a' h_zmod_hyp_14 := by
      simp only [CombinatoricsGraphNs232.cone_2, dif_pos h7]
      rw [← (w.core P).convex_measure_eq_lem_510, ← (w.core P).convex_measure_eq_lem_510]
      congr 1
      have := AnalyticZeroFree.Cone.zmod_eq_lem_432 (w.sys P h7) J.convex_measure_eq_lem_2594 J'.convex_measure_eq_lem_2594 0 (fun m μ _ => by simpa using ha m μ) 1 1 h_step_hyp_336
      simpa using this
    calc dist (w.A.primeDef_126 P (J.Y (mvpolyPolyDef_12 X (core_arithmetic_iff_lem_206 Y'))) ⊞₂ w.A.primeDef_126 P (J'.Y Y'))
          (w.A.primeDef_126 P (J.Y X) ⊞₂ w.A.primeDef_126 P (J'.Y Y'))
        ≤ dist (w.A.primeDef_126 P (J.Y (mvpolyPolyDef_12 X (core_arithmetic_iff_lem_206 Y'))) ⊞₂ w.A.primeDef_126 P (J'.Y Y'))
            (w.cone_2 P sc.n a (fun ω => E ω + h_zmod_hyp_14 ω) ⊞₂ w.cone_2 P sc.n a' h_zmod_hyp_14) +
          dist (w.cone_2 P sc.n a (fun ω => E ω + h_zmod_hyp_14 ω) ⊞₂ w.cone_2 P sc.n a' h_zmod_hyp_14)
            (w.A.primeDef_126 P (J.Y X) ⊞₂ w.A.primeDef_126 P (J'.Y Y')) := dist_triangle _ _ _
      _ ≤ (sc.e + sc.e) + (sc.e + sc.e) := by
          refine add_le_add (le_trans (convex_measure_eq_lem_7224 _ _ _ _) (add_le_add d₁ d₃)) ?_
          rw [hcone]
          refine le_trans (convex_measure_eq_lem_7224 _ _ _ _) ?_
          rw [dist_comm (w.cone_2 P sc.n a E), dist_comm (w.cone_2 P sc.n a' h_zmod_hyp_14)]
          exact add_le_add d₂ d₃
      _ = 4 * sc.e := by ring
  have hG : 100 ≤ sc.G := le_trans sc.artin_galois_le_lem_1846 sc.polynomial_rings_le_lem_1844
  have he : 0 < sc.e := sc.polynomial_rings_lt_lem_40
  have he1 : sc.e ≤ 1 := le_trans sc.tot_deg_le_lem_36 (by rw [div_le_one (by linarith [sc.artin_galois_le_lem_1846])]; linarith [sc.artin_galois_le_lem_1846])
  have h_step_hyp_26470 : sc.G ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]; nlinarith only [he1, hG, he]
  have key := w.core_arithmetic_prop_lem_2284 sc (J.approx _ hX') (J.approx X hX) (J'.mean Y' hY) (J'.approx Y' hY)
    (by linarith) (by linarith) (by linarith) (by linarith) h_step_hyp_56812
  linarith

theorem CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_abs_zmod_lem_6 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc q a)
    {X : towerBound → ZMod q} (hX : MatrixLinearNs1134 X) {Δ : Type} [Fintype Δ] {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z) (hXZ : Indep X Z)
    (hH : H Z ≤ sc.G) (inf_place_fld_8 : Δ → ℤ) {τ₀ : ℝ} (h_step_hyp_15398 : τ₀ ≤ 1 / 4) (hκ : ∀ c, |(inf_place_fld_8 c : ℝ)| ≤ τ₀ * q) :
    dist (J.Y (mvpolyPolyDef_12 X (inf_place_fld_8 ∘ Z)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) (J.Y X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) ≤
      50 * sc.e + 20 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T := by
  have hX' : MatrixLinearNs1134 (mvpolyPolyDef_12 X (inf_place_fld_8 ∘ Z)) :=
    (Indep.wittSubspaceDef_454 hX hXZ fun c => Equiv.addRight ((inf_place_fld_8 c : ℤ) : ZMod q)).1
  have hτ : 0 < sc.τ := sc.core_arithmetic_lt_lem_244
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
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
    have hd : dist (J.Y (mvpolyPolyDef_12 X (inf_place_fld_8 ∘ Z)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) (J.Y X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) ≤
        4 * √sc.T := by
      refine le_trans (convex_measure_eq_lem_7224 _ _ _ _) ?_
      rw [dist_self, add_zero]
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
      dist (w.A.primeDef_126 P (J.Y (mvpolyPolyDef_12 X (inf_place_fld_8 ∘ Z))) ⊞₂ w.A.primeDef_126 P (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z))
        (w.A.primeDef_126 P (J.Y X) ⊞₂ w.A.primeDef_126 P (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z)) ≤
          2 * sc.e + 4 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T := by
    have n₁ : sc.ω.ConvexMeasureNs2124 sc.e _ := J.names _ hX'
    have n₂ : sc.ω.ConvexMeasureNs2124 sc.e _ := J.names X hX
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω n₁ n₂)
      (by linarith [le_trans sc.tot_deg_le_lem_36 (one_div_le_one_div_of_le (by norm_num) sc.artin_galois_le_lem_1846)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.prop_fld_2172 P hP
    obtain ⟨E, h_step_hyp_57612, h_step_hyp_30520, hE, h_exp_le_hyp_114⟩ := zmod_le_of_abs_lem hX hXZ inf_place_fld_8 hκ ((P : ℕ) ^ sc.n)
    obtain ⟨E'', h_step_hyp_398⟩ := prime_exists_lem_16 (m := ((P : ℕ) ^ sc.n)) hX'
    have matrix_linear_iff_lem_194 : ((((P : ℕ) ^ sc.n) : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ polynomial_rings_eq_lem_1442]; push_cast
      have h_mem_hyp_3346 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_step_hyp_49020 _
      linarith only [h_mem_hyp_3346, J.hat]
    have h_ne_zero_hyp_1444 : τ₀ * q / q = τ₀ := by field_simp
    rw [h_ne_zero_hyp_1444] at h_exp_le_hyp_114
    have h_step_hyp_49948 : MatrixLinearNs1134 (fun ω => E ω + ((inf_place_fld_8 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) :=
      (Indep.wittSubspaceDef_454 h_step_hyp_57612 h_step_hyp_30520 fun c => Equiv.addRight ((inf_place_fld_8 c : ℤ) : ZMod ((P : ℕ) ^ sc.n))).1
    have d₁ := h₁ E'' ⟨h_step_hyp_398.1, by linarith [h_step_hyp_398.2]⟩
    have d₂ := h₂ E ⟨h_step_hyp_57612, by linarith⟩
    have hcone : w.cone_2 P sc.n a (fun ω => E ω + ((inf_place_fld_8 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂
        IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z = w.cone_2 P sc.n a E ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z := by
      simp only [CombinatoricsGraphNs232.cone_2, dif_pos h7]
      rw [← (w.core P).convex_measure_iff_lem_276 IsConvexMeasureExistsPred82, ← (w.core P).convex_measure_eq_lem_510, ← (w.core P).convex_measure_eq_lem_510]
      congr 1
      have := AnalyticZeroFree.Cone.convex_measure_eq_of_zmod_lem_312 (w.sys P h7) (fun c => ((inf_place_fld_8 c : ℤ) : ZMod ((P : ℕ) ^ sc.n))) J.convex_measure_eq_lem_2594
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) h_step_hyp_57612 h_step_hyp_30520
      simpa only [one_smul] using this
    have hp : card_abs_prod_le_lem (fun ω => E'' ω - (E ω + ((inf_place_fld_8 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) ≤ 2 * τ₀ + 2 * sc.τ := by
      have h0 := ConvexMeasureNs72.convex_measure_le_lem_3616 (fun ω => E ω + ((inf_place_fld_8 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) ≠
        matrixLinearDef_666 ((P : ℕ) ^ sc.n) (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X (inf_place_fld_8 ∘ Z))) ω)
      have : card_abs_prod_le_lem (fun ω => E'' ω - (E ω + ((inf_place_fld_8 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) ≤
          card_abs_prod_le_lem (fun ω => E'' ω ≠ matrixLinearDef_666 ((P : ℕ) ^ sc.n) (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X (inf_place_fld_8 ∘ Z))) ω) +
            card_abs_prod_le_lem (fun ω => E ω + ((inf_place_fld_8 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) ≠ matrixLinearDef_666 ((P : ℕ) ^ sc.n) (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X (inf_place_fld_8 ∘ Z))) ω) :=
        ConvexMeasureNs72.convex_measure_le_lem_1206 (fun ω h1 h2 h3 => h3 (by push_neg at h1 h2; rw [h1, h2, sub_self]))
      linarith [h_step_hyp_398.2]
    have h_log_le_hyp_546 : Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) ≤ sc.T := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have h_log_le_hyp_12 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by positivity) h_step_hyp_49020
      have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
      linarith only [sc.log_le_fld_60, mul_le_mul_of_nonneg_left h_log_le_hyp_12 core_arithmetic_le_lem_1142]
    have h_log_le_hyp_148 : 0 ≤ Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hH : H (fun ω => E'' ω - (E ω + ((inf_place_fld_8 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)))) ≤
        Real.binEntropy (card_abs_prod_le_lem fun ω => E'' ω - (E ω + ((inf_place_fld_8 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) +
          (card_abs_prod_le_lem fun ω => E'' ω - (E ω + ((inf_place_fld_8 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) *
            Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      log_card_ne_lem_2 (ConvexMeasureNs72.convex_measure_eq_lem_6678 h_step_hyp_398.1.1 h_step_hyp_49948.1 (fun a b => a - b)) 0
    have hp0 := ConvexMeasureNs72.convex_measure_le_lem_3616 (fun ω => E'' ω - (E ω + ((inf_place_fld_8 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0)
    have h_step_hyp_27254 : Real.binEntropy (card_abs_prod_le_lem fun ω => E'' ω - (E ω + ((inf_place_fld_8 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) ≤
        Real.binEntropy (2 * τ₀ + 2 * sc.τ) :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, by linarith⟩ ⟨by linarith, by linarith⟩ hp
    have hmul := mul_le_mul hp h_log_le_hyp_546 h_log_le_hyp_148 (by linarith)
    have absDef_164 : dist (w.cone_2 P sc.n a E'') (w.cone_2 P sc.n a (fun ω => E ω + ((inf_place_fld_8 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)))) ≤
        4 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T := by
      simp only [CombinatoricsGraphNs232.cone_2, dif_pos h7]
      rw [(w.core P).convex_measure_eq_lem_1636.dist_eq]
      refine le_trans (AnalyticZeroFree.Cone.convex_measure_le_of_zmod_lem_106 (w.sys P h7) J.convex_measure_eq_lem_2594 (ϱ := 1) (fun μ _ => J.le_one 0 μ) h_step_hyp_398.1 h_step_hyp_49948) ?_
      simp only [NNReal.coe_one, mul_one]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num)
    rw [convex_measure_eq_lem_3152 P IsConvexMeasureExistsPred82]
    calc dist (w.A.primeDef_126 P (J.Y (mvpolyPolyDef_12 X (inf_place_fld_8 ∘ Z))) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) (w.A.primeDef_126 P (J.Y X) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z)
        ≤ dist (w.A.primeDef_126 P (J.Y (mvpolyPolyDef_12 X (inf_place_fld_8 ∘ Z))) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) (w.cone_2 P sc.n a E'' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) +
          dist (w.cone_2 P sc.n a E'' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z)
            (w.cone_2 P sc.n a (fun ω => E ω + ((inf_place_fld_8 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) +
          dist (w.cone_2 P sc.n a (fun ω => E ω + ((inf_place_fld_8 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z)
            (w.A.primeDef_126 P (J.Y X) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) := dist_triangle4 _ _ _ _
      _ ≤ (sc.e + 0) + (4 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T + 0) + (sc.e + 0) := by
          refine add_le_add (add_le_add (le_trans (convex_measure_eq_lem_7224 _ _ _ _) ?_) (le_trans (convex_measure_eq_lem_7224 _ _ _ _) ?_)) ?_
          · rw [dist_self]; exact add_le_add d₁ le_rfl
          · rw [dist_self]; exact add_le_add absDef_164 le_rfl
          · rw [hcone]
            refine le_trans (convex_measure_eq_lem_7224 _ _ _ _) ?_
            rw [dist_self, dist_comm]; exact add_le_add d₂ le_rfl
      _ = 2 * sc.e + 4 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T := by ring
  have hG : 100 ≤ sc.G := le_trans sc.artin_galois_le_lem_1846 sc.polynomial_rings_le_lem_1844
  have hF0 : (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z).integrable_integral_eq_of_tendsto_lem = 0 := (w.A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 IsConvexMeasureExistsPred82)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have h_eq_hyp_9090 : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := artin_galois_prop_lem_1498 w IsConvexMeasureExistsPred82 hsq he he1 (by rw [h_eq_hyp_9090]; exact hH)
  rw [h_eq_hyp_9090] at hFa
  have hsG : √sc.G ≤ sc.G :=
    calc √sc.G = √sc.G * 1 := by ring
      _ ≤ √sc.G * √sc.G := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = sc.G := Real.mul_self_sqrt (by linarith)
  have key := w.core_arithmetic_prop_lem_2284 sc (J.approx _ hX') (J.approx X hX) hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _)) (by positivity)
    (by linarith only [hsG, hG]) h_step_hyp_56812
  linarith

end AnalyticZeroFree
