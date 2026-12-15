module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Zmod96
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618BoxConvexMeasureLe
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart10
public import Proofs.WittSubspace.PlacedTensorLiouvilleMvpolyPolyEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem artin_galois_mem_of_disjoint_lem_2 {K : Type} [Field K] (W : ConvexMeasureNs210 K) {ι : Type} {Γ : ι → Type}
    {Z : ∀ j, towerBound → Γ j} {I : ι → Finset CombinatoricsGraphNs16} (h_lin_indep_not_hyp : ∀ j, DependsOn (Z j) (I j : Set CombinatoricsGraphNs16))
    (hd : Pairwise fun j k => Disjoint (I j) (I k)) (l : List ι) (hl : l.Nodup) :
    IsMvpolyPolyIdealEqZeroPred12 W (fun ω (j : {j // j ∈ l}) => Z j.1 ω) = List.foldr (· ⊞₂ ·) 0 (l.map fun j => IsMvpolyPolyIdealEqZeroPred12 W (Z j)) := by
  classical
  induction l with
  | nil =>
    rw [List.map_nil, List.foldr_nil, ← convex_measure_eq_zero_lem_312 (W := W) ()]
    exact convex_measure_eq_lem_5488 (fun _ _ _ => funext fun j => absurd j.2 (by simp)) fun _ _ _ => rfl
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have hdl : DependsOn (fun ω (j : {j // j ∈ l}) => Z j.1 ω) (l.toFinset.biUnion I : Set CombinatoricsGraphNs16) := by
      intro x y hxy
      funext j
      exact h_lin_indep_not_hyp j.1 fun i hi => hxy i (Finset.mem_coe.2 (Finset.mem_biUnion.2
        ⟨j.1, List.mem_toFinset.2 j.2, Finset.mem_coe.1 hi⟩))
    have hdis : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hd fun h => hl.1 (h ▸ List.mem_toFinset.1 hj)
    rw [List.map_cons, List.foldr_cons, ← ih hl.2, ← (convex_measure_eq_zero_lem_1022 (W := W) (convex_measure_prop_of_disjoint_lem_2 (h_lin_indep_not_hyp a) hdl hdis)).1]
    apply convex_measure_eq_lem_5488
    · intro ω ω' e
      simp only [mvpoly_poly_eq_lem_28, Prod.ext_iff] at e
      funext ⟨j, hj⟩
      rcases List.mem_cons.1 hj with rfl | hj'
      · exact e.1
      · exact congrFun e.2 ⟨j, hj'⟩
    · intro ω ω' e
      exact Prod.ext (congrFun e ⟨a, by simp⟩) (funext fun j => congrFun e ⟨j.1, List.mem_cons_of_mem a j.2⟩)

private theorem artin_galois_eq_lem_4646 {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, towerBound → Γ j}
    (hL : ∀ j, Loc (Z j)) : Loc fun ω j => Z j ω := by
  classical
  choose I hI using hL
  refine ⟨Finset.univ.biUnion I, fun x y hxy => funext fun j => hI j fun i hi => hxy i ?_⟩
  exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finset.mem_coe.1 hi⟩)

private theorem artin_galois_eq_lem_1010 (w : CombinatoricsGraphNs232 L) (p : CoreArithmeticNs226 L) {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34) (hx' : x'.CombinatoricsGraphNs34)
    (t : ℝ≥0) : dist ((w.norm_iff_lem p).nu_2 (t • w.W.F x)) ((w.norm_iff_lem p).nu_2 (t • w.W.F x')) =
      t * dist (w.W.F x) (w.W.F x') := by
  by_cases ht : t = 0
  · subst ht
    rw [((w.norm_iff_lem p).abs_eq_zero_lem_218 (w.W.F x) (w.W.F x)).2.2.2.1,
      ((w.norm_iff_lem p).abs_eq_zero_lem_218 (w.W.F x') (w.W.F x)).2.2.2.1]
    simp
  · have h_lt_hyp_462 : (0 : ℝ) < t := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
    obtain ⟨K, hK⟩ := hx
    obtain ⟨K', hK'⟩ := hx'
    have hxs : (x.tensorLiouvilleDef_6 t).CombinatoricsGraphNs34 := ⟨K, hK.tensorLiouvilleDef_6 h_lt_hyp_462⟩
    have hxs' : (x'.tensorLiouvilleDef_6 t).CombinatoricsGraphNs34 := ⟨K', hK'.tensorLiouvilleDef_6 h_lt_hyp_462⟩
    have hsx := w.W.scale t x ht ⟨K, hK⟩
    have h_fin_place_supp_eq_hyp_12 := w.W.scale t x' ht ⟨K', hK'⟩
    rw [← hsx, ← h_fin_place_supp_eq_hyp_12, w.toConvexMeasureReductionNs.convex_measure_eq_lem_1334 p hxs hxs', core_arithmetic_eq_zero_lem_808 (w.W.convex_measure_eq_zero_lem_364 hxs).1,
      core_arithmetic_eq_zero_lem_808 (w.W.convex_measure_eq_zero_lem_364 hxs').1, hsx, h_fin_place_supp_eq_hyp_12, CoreArithmeticNs3666.convex_measure_eq_zero_lem]

private theorem artin_galois_le_of_disjoint_lem_8 (w : CombinatoricsGraphNs232 L) (p : CoreArithmeticNs226 L) {n : (w.norm_iff_lem p).T.toConvexMeasureNs1682.X}
    (hn : (w.norm_iff_lem p).convex_measure_eq_lem_7024 n = 0) {N : ℕ} {Γ : Type} {Z : Fin N → towerBound → Γ} {I : Fin N → Finset CombinatoricsGraphNs16}
    (hd : Pairwise fun j k => Disjoint (I j) (I k)) (h_lin_indep_not_hyp : ∀ j, DependsOn (Z j) (I j : Set CombinatoricsGraphNs16))
    (l : List (Fin N)) (hl : l.Nodup) :
    (l.map fun j => (w.norm_iff_lem p).b (IsMvpolyPolyIdealEqZeroPred12 w.W (Z j)) n).sum ≤
      (w.norm_iff_lem p).b ((l.map fun j => IsMvpolyPolyIdealEqZeroPred12 w.W (Z j)).foldr (· ⊞₂ ·) 0) n := by
  induction l with
  | nil => simp [Place.mvpoly_poly_eq_lem_1076]
  | cons a l ih =>
    have hl' := List.nodup_cons.mp hl
    have ht : IsMvpolyPolyIdealEqZeroPred12 w.W (fun ω (j : {j // j ∈ l}) => Z j.1 ω) =
        (l.map fun j => IsMvpolyPolyIdealEqZeroPred12 w.W (Z j)).foldr (· ⊞₂ ·) 0 := artin_galois_mem_of_disjoint_lem_2 w.W h_lin_indep_not_hyp hd l hl'.2
    have h_le_hyp_5712 : Loc (Z a) := ⟨I a, h_lin_indep_not_hyp a⟩
    have h_le_hyp_606 : Loc (fun ω (j : {j // j ∈ l}) => Z j.1 ω) := by
      refine ⟨Finset.univ.biUnion I, fun x y hxy => funext fun j => h_lin_indep_not_hyp j.1 fun i hi => hxy i ?_⟩
      exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j.1, Finset.mem_univ _, Finset.mem_coe.1 hi⟩)
    have hb := core_arithmetic_le_lem_6570 (w.norm_iff_lem p) (w.W.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 h_le_hyp_5712)).1 (w.W.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 h_le_hyp_606)).1
      (artin_galois_eq_lem_1010 w p (convex_measure_eq_lem_3392 h_le_hyp_5712) (convex_measure_eq_lem_3392 h_le_hyp_606)) hn
    have hb' : (w.norm_iff_lem p).b (IsMvpolyPolyIdealEqZeroPred12 w.W (Z a)) n + (w.norm_iff_lem p).b (IsMvpolyPolyIdealEqZeroPred12 w.W (fun ω (j : {j // j ∈ l}) => Z j.1 ω)) n ≤
        (w.norm_iff_lem p).b (IsMvpolyPolyIdealEqZeroPred12 w.W (Z a) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W (fun ω (j : {j // j ∈ l}) => Z j.1 ω)) n := hb
    have h_eq_hyp_6674 := ih hl'.2
    rw [← ht] at h_eq_hyp_6674
    rw [List.map_cons, List.sum_cons, List.map_cons, List.foldr_cons, ← ht]
    linarith

theorem log_le_of_card_lem (w : CombinatoricsGraphNs232 L) (p : CoreArithmeticNs226 L) (n : (w.norm_iff_lem p).T.toConvexMeasureNs1682.X) (hn : (w.norm_iff_lem p).convex_measure_eq_lem_7024 n = 0)
    {N : ℕ} {Γ : Type} [Fintype Γ] (Y : Fin N → towerBound → Γ) (hY : MatrixLinearNs1134 fun ω j => Y j ω) {θ T ε : ℝ} (hT : 0 ≤ T)
    (hcard : Real.log (Fintype.card Γ) ≤ T) (hε : 0 < ε) (prop_fld_734 : ε ≤ 1)
    (hθ : ∀ j, θ ≤ (w.norm_iff_lem p).b (IsMvpolyPolyIdealEqZeroPred12 w.W (Y j)) n) :
    N * θ ≤ (√(N * T) + 10 * N * ε) * dist n Chain2.o +
      10 ^ 6 * w.artinGaloisDef_1328 * (N : ℝ) ^ 2 * (T + 1) / ε * Real.log (100 * N * (T + 1) / ε ^ 2) := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨h_eq_hyp_1366, h_step_hyp_26658⟩ := convex_measure_iff_lem_316.mp hY
  have h_step_hyp_52250 : ∀ j, Loc (Y j) := fun j => (h_eq_hyp_1366 j).1
  have h_le_hyp_12380 : Loc (fun ω j => Y j ω) := artin_galois_eq_lem_4646 h_step_hyp_52250
  have h_eq_hyp_7448 : H (fun ω j => Y j ω) = N * Real.log (Fintype.card Γ) := by
    rw [hY.H, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [Real.log_pow]
  have prod_prop_lem : core_arithmetic_prop_lem_1546 (Finset.univ : Finset (Fin N)) (fun j => IsMvpolyPolyIdealEqZeroPred12 w.W (Y j)) = IsMvpolyPolyIdealEqZeroPred12 w.W (fun ω j => Y j ω) := by
    rw [← zmod_exists_lem_20 w.W h_step_hyp_26658 h_step_hyp_52250]
    unfold coreArithmeticDef_1216
    simp
  obtain ⟨g, I, hd, h_lin_indep_not_hyp⟩ := h_step_hyp_26658.disjoint_exists_lem_48
  set n' := (w.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 g n
  have hn' : (w.norm_iff_lem p).convex_measure_eq_lem_7024 n' = 0 := by
    rw [← hn]
    exact (w.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convex_measure_eq_lem_7024 g n.pt.2
  have hlist := artin_galois_le_of_disjoint_lem_8 w p hn' hd h_lin_indep_not_hyp (Finset.univ : Finset (Fin N)).toList (Finset.nodup_toList _)
  have e1 : ∀ j, (w.norm_iff_lem p).b (IsMvpolyPolyIdealEqZeroPred12 w.W (convex_measure_eq_lem_1760 g (Y j))) n' = (w.norm_iff_lem p).b (IsMvpolyPolyIdealEqZeroPred12 w.W (Y j)) n := fun j => by
    rw [← convex_measure_eq_lem_5350 g (h_step_hyp_52250 j), ConvexMeasureNs210.convex_measure_eq_lem_14]
    exact w.toConvexMeasureReductionNs.core_arithmetic_eq_lem_3396 p g _ n
  have e2 : g • core_arithmetic_prop_lem_1546 Finset.univ (fun j => IsMvpolyPolyIdealEqZeroPred12 w.W (Y j)) =
      ((Finset.univ : Finset (Fin N)).toList.map fun j => IsMvpolyPolyIdealEqZeroPred12 w.W (convex_measure_eq_lem_1760 g (Y j))).foldr (· ⊞₂ ·) 0 := by
    rw [abs_eq_lem_178]
    unfold core_arithmetic_prop_lem_1546
    congr 1
    apply List.map_congr_left
    intro j _
    exact convex_measure_eq_lem_5350 g (h_step_hyp_52250 j)
  simp only [e1] at hlist
  rw [Finset.sum_map_toList, ← e2, ConvexMeasureNs210.convex_measure_eq_lem_14, w.toConvexMeasureReductionNs.core_arithmetic_eq_lem_3396 p g _ n, prod_prop_lem] at hlist
  have h0 : (IsMvpolyPolyIdealEqZeroPred12 w.W (fun ω j => Y j ω)).integrable_integral_eq_of_tendsto_lem = 0 := (w.W.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 h_le_hyp_12380)).1
  have hnb : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W (fun ω j => Y j ω)) ≤ √(N * T) := by
    have h2 := convex_measure_eq_lem_5852 (W := w.W) hY.1
    rw [h_eq_hyp_7448] at h2
    rw [← Real.sqrt_sq (convex_measure_eq_zero_lem_728 _), h2]
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left hcard (by positivity)
  have hdn : 0 ≤ dist n Chain2.o := dist_nonneg
  have hbv : (w.norm_iff_lem p).b (IsMvpolyPolyIdealEqZeroPred12 w.W (fun ω j => Y j ω)) n ≤ √(N * T) * dist n Chain2.o := by
    calc (w.norm_iff_lem p).b (IsMvpolyPolyIdealEqZeroPred12 w.W (fun ω j => Y j ω)) n ≤ |(w.norm_iff_lem p).b (IsMvpolyPolyIdealEqZeroPred12 w.W (fun ω j => Y j ω)) n| :=
          le_abs_self _
      _ ≤ norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W (fun ω j => Y j ω)).matrix_linear_eq_lem_3254 * dist n Chain2.o := (w.norm_iff_lem p).abs_le_lem_1136 _ n
      _ = norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W (fun ω j => Y j ω)) * dist n Chain2.o := by rw [core_arithmetic_eq_zero_lem_808 h0]
      _ ≤ √(N * T) * dist n Chain2.o := mul_le_mul_of_nonneg_right hnb hdn
  have hθs : N * θ ≤ ∑ j : Fin N, (w.norm_iff_lem p).b (IsMvpolyPolyIdealEqZeroPred12 w.W (Y j)) n := by
    have := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin N))) => hθ j)
    simpa using this
  have prop_fld_2202 : 0 ≤ w.artinGaloisDef_1328 := le_trans (by positivity) w.finrank_card_le_lem_22
  have h_lt_hyp_1904 : 0 < ε ^ 2 := by positivity
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (100 * N * (T + 1) / ε ^ 2) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ h_lt_hyp_1904]
    nlinarith
  have h_sum_mem_hyp_20 : 0 ≤ 10 ^ 6 * w.artinGaloisDef_1328 * (N : ℝ) ^ 2 * (T + 1) / ε * Real.log (100 * N * (T + 1) / ε ^ 2) :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) prop_fld_2202) (by positivity))
      (by linarith)) hε.le) diff_on_diff_exists_lem_8
  have hε0 : 0 ≤ 10 * N * ε * dist n Chain2.o := by positivity
  have matrix_linear_eq_lem_5150 : (√(N * T) + 10 * N * ε) * dist n Chain2.o = √(N * T) * dist n Chain2.o + 10 * N * ε * dist n Chain2.o := by
    ring
  linarith

end AnalyticZeroFree.Field.Quantitative
