module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618BoxConvexMeasureLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666

variable {K : Type} [Field K] (W : ConvexMeasureNs210 K) {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, towerBound → Γ j}

theorem core_arithmetic_prop_of_abs_lem_44 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {σ : Type} [DecidableEq σ]
    (u : σ → X) {i j : σ} (hij : i ≠ j) (hu : ∀ k, k ≠ i → k ≠ j → u k = 0) :
    ∀ l : List σ, l.Nodup →
      (l.map u).foldr (· ⊞₂ ·) 0 = (if i ∈ l then u i else 0) ⊞₂ (if j ∈ l then u j else 0)
  | [], _ => by simp
  | a :: t, hl => by
    have ha : a ∉ t := (List.nodup_cons.1 hl).1
    have ih := core_arithmetic_prop_of_abs_lem_44 u hij hu t (List.nodup_cons.1 hl).2
    simp only [List.map_cons, List.foldr_cons, List.mem_cons]
    rw [ih]
    by_cases hai : a = i
    · subst hai
      have h_ne_hyp_46 : j ≠ a := Ne.symm hij
      simp [ha, h_ne_hyp_46]
    · by_cases haj : a = j
      · subst haj
        have hia : i ≠ a := Ne.symm hai
        simp only [ha, hia, false_or, if_false, true_or, if_true, convex_measure_eq_lem_2852]
        exact convex_measure_eq_lem_5090 _ _
      · have hia : i ≠ a := Ne.symm hai
        have h_ne_hyp_46 : j ≠ a := Ne.symm haj
        simp [hu a hai haj, hia, h_ne_hyp_46]

theorem sum_mem_lem_1466 (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (IsConvexMeasureExistsPred82 : CombinatoricsGraphNs454 Z) (hL : ∀ j, Loc (Z j)) {κ : Type} (s : Finset κ) (τ : κ → ι → ℝ≥0) :
    core_arithmetic_prop_lem_1546 s (fun i => coreArithmeticDef_1216 W Z (τ i)) = coreArithmeticDef_1216 W Z (∑ i ∈ s, τ i) := by
  have h0 : coreArithmeticDef_1216 W Z 0 = 0 := by simpa using convex_measure_eq_lem_4372 W (Z := Z) (0 : ℝ≥0) (0 : ι → ℝ≥0)
  have key : ∀ l : List κ, (l.map fun i => coreArithmeticDef_1216 W Z (τ i)).foldr (· ⊞₂ ·) 0 = coreArithmeticDef_1216 W Z (l.map τ).sum := by
    intro l
    induction l with
    | nil => simp [h0]
    | cons a t ih => simp only [List.map_cons, List.foldr_cons, List.sum_cons, ih, core_arithmetic_eq_lem_20712 W hK IsConvexMeasureExistsPred82 hL]
  unfold core_arithmetic_prop_lem_1546
  rw [key]
  congr 1
  exact Finset.sum_map_toList s τ

theorem core_arithmetic_eq_lem_22204 [DecidableEq ι] (IsConvexMeasureExistsPred82 : CombinatoricsGraphNs454 Z) (hL : ∀ j, Loc (Z j)) {i j : ι} (hij : i ≠ j) :
    IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (Z i) (Z j)) = coreArithmeticDef_1216 W Z (Pi.single i 1 + Pi.single j 1) := by
  have hR : coreArithmeticDef_1216 W Z (Pi.single i 1 + Pi.single j 1) = IsMvpolyPolyIdealEqZeroPred12 W (Z i) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (Z j) := by
    unfold coreArithmeticDef_1216 core_arithmetic_prop_lem_1546
    rw [core_arithmetic_prop_of_abs_lem_44 _ hij ?_ _ (Finset.nodup_toList _)]
    · simp [Pi.single_apply, hij, Ne.symm hij]
    · intro k hki hkj
      simp [Pi.single_apply, hki, hkj]
  rw [hR]
  obtain ⟨g, I, hd, h_lin_indep_not_hyp⟩ := IsConvexMeasureExistsPred82.disjoint_exists_lem_48
  have key := (convex_measure_eq_zero_lem_1022 (W := W) (convex_measure_prop_of_disjoint_lem_2 (h_lin_indep_not_hyp i) (h_lin_indep_not_hyp j) (hd hij))).1
  have core_arithmetic_eq_lem_15176 : convex_measure_eq_lem_1760 g (mvpoly_poly_eq_lem_28 (Z i) (Z j)) = mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g (Z i)) (convex_measure_eq_lem_1760 g (Z j)) := rfl
  rw [← core_arithmetic_eq_lem_15176, ← convex_measure_eq_lem_5350 g ((hL i).mvpoly_poly_eq_lem_28 (hL j)), ← convex_measure_eq_lem_5350 g (hL i), ← convex_measure_eq_lem_5350 g (hL j), ← convex_measure_eq_lem_3814] at key
  exact MulAction.injective g key

theorem sum_eq_of_inj_lem_16 [DecidableEq ι] (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (IsConvexMeasureExistsPred82 : CombinatoricsGraphNs454 Z) (hL : ∀ j, Loc (Z j)) {κ : Type} [Fintype κ]
    (e : κ → ι) (he : Function.Injective e) :
    IsMvpolyPolyIdealEqZeroPred12 W (fun ω k => Z (e k) ω) = coreArithmeticDef_1216 W Z (∑ k, Pi.single (e k) 1) := by
  obtain ⟨g, I, hd, h_lin_indep_not_hyp⟩ := IsConvexMeasureExistsPred82.disjoint_exists_lem_48
  have h_step_hyp_25244 : ∀ j, Loc (convex_measure_eq_lem_1760 g (Z j)) := fun j => (hL j).convex_measure_eq_lem_1760 g
  have hY : CombinatoricsGraphNs454 fun j => convex_measure_eq_lem_1760 g (Z j) := CombinatoricsGraphNs104.convex_measure_prop_of_disjoint_lem_26 h_lin_indep_not_hyp hd
  have h_step_hyp_32108 : CombinatoricsGraphNs454 fun k => convex_measure_eq_lem_1760 g (Z (e k)) :=
    CombinatoricsGraphNs104.convex_measure_prop_of_disjoint_lem_26 (fun k => h_lin_indep_not_hyp (e k)) fun a b hab => hd (he.ne hab)
  have card_le_lem_1152 : IsMvpolyPolyIdealEqZeroPred12 W (fun ω k => convex_measure_eq_lem_1760 g (Z (e k)) ω) =
      coreArithmeticDef_1216 W (fun j => convex_measure_eq_lem_1760 g (Z j)) (∑ k, Pi.single (e k) 1) := by
    rw [← sum_mem_lem_1466 W hK hY h_step_hyp_25244 Finset.univ,
      show IsMvpolyPolyIdealEqZeroPred12 W (fun ω k => convex_measure_eq_lem_1760 g (Z (e k)) ω) = coreArithmeticDef_1216 W (fun k => convex_measure_eq_lem_1760 g (Z (e k))) 1 from
        (zmod_exists_lem_20 W h_step_hyp_32108 fun k => h_step_hyp_25244 (e k)).symm]
    simp only [convex_measure_exists_lem_474]
    unfold coreArithmeticDef_1216
    simp
  have h_step_hyp_45158 : IsMvpolyPolyIdealEqZeroPred12 W (fun ω k => convex_measure_eq_lem_1760 g (Z (e k)) ω) = g • IsMvpolyPolyIdealEqZeroPred12 W (fun ω k => Z (e k) ω) :=
    (convex_measure_eq_lem_5350 g (Loc.coreArithmeticDef_34 fun k => hL (e k))).symm
  have h_step_hyp_16344 : ∀ t : ι → ℝ≥0, coreArithmeticDef_1216 W (fun j => convex_measure_eq_lem_1760 g (Z j)) t = g • coreArithmeticDef_1216 W Z t := by
    intro t
    unfold coreArithmeticDef_1216
    rw [abs_eq_lem_178]
    congr 1
    funext j
    rw [smul_comm, convex_measure_eq_lem_5350 g (hL j)]
  refine MulAction.injective g ?_
  show g • _ = g • _
  rw [← h_step_hyp_45158, ← h_step_hyp_16344]
  exact card_le_lem_1152

theorem sum_le_lem_38 (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) {Z' : ∀ j, towerBound → Γ j} (h_step_hyp_33202 : CombinatoricsGraphNs454 fun j => mvpoly_poly_eq_lem_28 (Z j) (Z' j)) (hL : ∀ j, Loc (Z j))
    (hL' : ∀ j, Loc (Z' j)) (t : ι → ℝ≥0) :
    dist (coreArithmeticDef_1216 W Z t) (coreArithmeticDef_1216 W Z' t) ^ 2 ≤ ∑ j, (t j : ℝ) ^ 2 * dist (IsMvpolyPolyIdealEqZeroPred12 W (Z j)) (IsMvpolyPolyIdealEqZeroPred12 W (Z' j)) ^ 2 := by
  obtain ⟨g, I, hd, h_lin_indep_not_hyp⟩ := h_step_hyp_33202.disjoint_exists_lem_48
  have h1 : ∀ j, DependsOn (convex_measure_eq_lem_1760 g (Z j)) (I j : Set CombinatoricsGraphNs16) := fun j _ _ h => congrArg Prod.fst (h_lin_indep_not_hyp j h)
  have h2 : ∀ j, DependsOn (convex_measure_eq_lem_1760 g (Z' j)) (I j : Set CombinatoricsGraphNs16) := fun j _ _ h => congrArg Prod.snd (h_lin_indep_not_hyp j h)
  have h_step_hyp_25244 : ∀ j, Loc (convex_measure_eq_lem_1760 g (Z j)) := fun j => (hL j).convex_measure_eq_lem_1760 g
  have h_log_abs_hyp : ∀ j, Loc (convex_measure_eq_lem_1760 g (Z' j)) := fun j => (hL' j).convex_measure_eq_lem_1760 g
  have h_le_hyp_6506 : CombinatoricsGraphNs454 fun j => convex_measure_eq_lem_1760 g (Z j) := CombinatoricsGraphNs104.convex_measure_prop_of_disjoint_lem_26 h1 hd
  have h_step_hyp_17328 : CombinatoricsGraphNs454 fun j => convex_measure_eq_lem_1760 g (Z' j) := CombinatoricsGraphNs104.convex_measure_prop_of_disjoint_lem_26 h2 hd
  have h_step_hyp_16344 : ∀ V : ∀ j, towerBound → Γ j, (∀ j, Loc (V j)) → coreArithmeticDef_1216 W (fun j => convex_measure_eq_lem_1760 g (V j)) t = g • coreArithmeticDef_1216 W V t := by
    intro V hV
    unfold coreArithmeticDef_1216
    rw [abs_eq_lem_178]
    congr 1
    funext j
    rw [smul_comm, convex_measure_eq_lem_5350 g (hV j)]
  have hF : ∀ j, dist (IsMvpolyPolyIdealEqZeroPred12 W (Z j)) (IsMvpolyPolyIdealEqZeroPred12 W (Z' j)) = dist (IsMvpolyPolyIdealEqZeroPred12 W (convex_measure_eq_lem_1760 g (Z j))) (IsMvpolyPolyIdealEqZeroPred12 W (convex_measure_eq_lem_1760 g (Z' j))) := by
    intro j
    rw [← convex_measure_eq_lem_5350 g (hL j), ← convex_measure_eq_lem_5350 g (hL' j), _root_.dist_smul]
  rw [← _root_.dist_smul g (coreArithmeticDef_1216 W Z t) (coreArithmeticDef_1216 W Z' t), ← h_step_hyp_16344 Z hL, ← h_step_hyp_16344 Z' hL']
  simp only [hF]
  have h_step_hyp_10702 : ∀ j, (t j : ℝ) * tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W (convex_measure_eq_lem_1760 g (Z j))) (IsMvpolyPolyIdealEqZeroPred12 W (convex_measure_eq_lem_1760 g (Z' j))) ≤
      tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W (convex_measure_eq_lem_1760 g (Z j))) (coreArithmeticDef_1216 W (fun j => convex_measure_eq_lem_1760 g (Z' j)) t) := by
    intro j
    have hsum : ∑ k, tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W (convex_measure_eq_lem_1760 g (Z j))) (t k • IsMvpolyPolyIdealEqZeroPred12 W (convex_measure_eq_lem_1760 g (Z' k))) =
        (t j : ℝ) * tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W (convex_measure_eq_lem_1760 g (Z j))) (IsMvpolyPolyIdealEqZeroPred12 W (convex_measure_eq_lem_1760 g (Z' j))) := by
      rw [Finset.sum_eq_single j]
      · rw [convex_measure_eq_lem_5064]
      · intro k _ hkj
        rw [convex_measure_eq_lem_5064, (convex_measure_eq_zero_lem_1022 (W := W) (convex_measure_prop_of_disjoint_lem_2 (h1 j) (h2 k) (hd (Ne.symm hkj)))).2, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ j) h
    rw [← hsum]
    unfold coreArithmeticDef_1216
    exact abs_sum_le_lem_160 _ _ _
  have hab : ∑ j, (t j : ℝ) ^ 2 * tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W (convex_measure_eq_lem_1760 g (Z j))) (IsMvpolyPolyIdealEqZeroPred12 W (convex_measure_eq_lem_1760 g (Z' j))) ≤
      tensorLiouvilleDef_126 (coreArithmeticDef_1216 W (fun j => convex_measure_eq_lem_1760 g (Z j)) t) (coreArithmeticDef_1216 W (fun j => convex_measure_eq_lem_1760 g (Z' j)) t) := by
    have hb : ∑ j, tensorLiouvilleDef_126 (coreArithmeticDef_1216 W (fun j => convex_measure_eq_lem_1760 g (Z' j)) t) (t j • IsMvpolyPolyIdealEqZeroPred12 W (convex_measure_eq_lem_1760 g (Z j))) ≤
        tensorLiouvilleDef_126 (coreArithmeticDef_1216 W (fun j => convex_measure_eq_lem_1760 g (Z' j)) t) (coreArithmeticDef_1216 W (fun j => convex_measure_eq_lem_1760 g (Z j)) t) := by
      conv_rhs => rw [show coreArithmeticDef_1216 W (fun j => convex_measure_eq_lem_1760 g (Z j)) t =
        core_arithmetic_prop_lem_1546 Finset.univ (fun j => t j • IsMvpolyPolyIdealEqZeroPred12 W (convex_measure_eq_lem_1760 g (Z j))) from rfl]
      exact abs_sum_le_lem_160 _ _ _
    calc ∑ j, (t j : ℝ) ^ 2 * tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W (convex_measure_eq_lem_1760 g (Z j))) (IsMvpolyPolyIdealEqZeroPred12 W (convex_measure_eq_lem_1760 g (Z' j)))
        = ∑ j, (t j : ℝ) * ((t j : ℝ) * tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W (convex_measure_eq_lem_1760 g (Z j))) (IsMvpolyPolyIdealEqZeroPred12 W (convex_measure_eq_lem_1760 g (Z' j)))) :=
          Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j, (t j : ℝ) * tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W (convex_measure_eq_lem_1760 g (Z j))) (coreArithmeticDef_1216 W (fun j => convex_measure_eq_lem_1760 g (Z' j)) t) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h_step_hyp_10702 j) (t j).2
      _ = ∑ j, tensorLiouvilleDef_126 (coreArithmeticDef_1216 W (fun j => convex_measure_eq_lem_1760 g (Z' j)) t) (t j • IsMvpolyPolyIdealEqZeroPred12 W (convex_measure_eq_lem_1760 g (Z j))) :=
          Finset.sum_congr rfl fun j _ => by rw [convex_measure_eq_lem_5064, convex_measure_eq_lem_500]
      _ ≤ _ := hb
      _ = _ := convex_measure_eq_lem_500 _ _
  have hna : norm_integral_eq_of_measurable_lem (coreArithmeticDef_1216 W (fun j => convex_measure_eq_lem_1760 g (Z j)) t) ^ 2 = ∑ j, (t j : ℝ) * t j * H (convex_measure_eq_lem_1760 g (Z j)) := by
    rw [← convex_measure_eq_zero_lem_266, convex_measure_eq_lem_2882 W hK h_le_hyp_6506 h_step_hyp_25244]
  have hnb : norm_integral_eq_of_measurable_lem (coreArithmeticDef_1216 W (fun j => convex_measure_eq_lem_1760 g (Z' j)) t) ^ 2 = ∑ j, (t j : ℝ) * t j * H (convex_measure_eq_lem_1760 g (Z' j)) := by
    rw [← convex_measure_eq_zero_lem_266, convex_measure_eq_lem_2882 W hK h_step_hyp_17328 h_log_abs_hyp]
  have hr : ∀ j, (t j : ℝ) ^ 2 * dist (IsMvpolyPolyIdealEqZeroPred12 W (convex_measure_eq_lem_1760 g (Z j))) (IsMvpolyPolyIdealEqZeroPred12 W (convex_measure_eq_lem_1760 g (Z' j))) ^ 2 =
      (t j : ℝ) * t j * H (convex_measure_eq_lem_1760 g (Z j)) + (t j : ℝ) * t j * H (convex_measure_eq_lem_1760 g (Z' j)) -
        2 * ((t j : ℝ) ^ 2 * tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W (convex_measure_eq_lem_1760 g (Z j))) (IsMvpolyPolyIdealEqZeroPred12 W (convex_measure_eq_lem_1760 g (Z' j)))) := by
    intro j
    rw [abs_le_lem_16, convex_measure_eq_lem_5852 (h_step_hyp_25244 j), convex_measure_eq_lem_5852 (h_log_abs_hyp j)]
    ring
  rw [abs_le_lem_16, hna, hnb, Finset.sum_congr rfl fun j _ => hr j, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith [hab]

end AnalyticZeroFree
