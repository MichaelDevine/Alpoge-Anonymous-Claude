import Proofs.CoreArithmetic.CoreArithmeticNs4020CoreArithmeticStruct290
import Proofs.ConvexMeasure.ConvexMeasureNs1282ConvexMeasureEqPart2
import Proofs.CombinatoricsGraph.CoreArithmeticNs2200CombinatoricsGraphNs282Part2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart56

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 CoreArithmeticNs3666

namespace CoreArithmeticNs1088
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ}

omit [W.IsDense] in
theorem abs_eq_lem_1510 (L : WittSubspaceNs138 D η l) (j : ℕ) : Le (L.G j) (IsMvpolyPolyIdealEqZeroPred12 W) := by
  cases j with
  | zero => rw [L.zero]; intro E E' _; rfl
  | succ k =>
    obtain ⟨O, hG', -, -⟩ := L.step k
    simpa using hG'.le

theorem core_arithmetic_eq_lem_1588 (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (L : WittSubspaceNs138 D η l) (j : ℕ) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    ConvexMeasureStruct116 (exp_le_of_measurable_lem W l.toNNReal fun E => ρ • L.q j E) ∧
      Le (exp_le_of_measurable_lem W l.toNNReal fun E => ρ • L.q j E) fun E => l.toNNReal • L.G (j + 1) E := by
  obtain ⟨O, hG', hq, -⟩ := L.step j
  have hG := L.good j
  have hm := O.convex_measure_eq_lem_3408 h hG hq hρ
  obtain ⟨S, -, hA, hS⟩ := ConvexMeasureNs1282.measurable_exists_lem_12 h hG hG' (x := L.G (j + 1)) (Or.inr rfl)
  refine ⟨hm.convex_measure_eq_lem_1910, hm.mono h hG hS le_rfl fun μ _ => ?_⟩
  by_cases hμ : μ ∈ coreArithmeticDef_804 η l
  · rw [Set.indicator_of_mem (hA hμ)]
    exact inf_le_left
  · have : IsSuppAbsLePred η l μ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 fun e => hμ ((h.convex_measure_le_lem_36 μ).2.1 e))
    simp [this]


omit [NeZero p] [W.IsDense] in
private theorem core_arithmetic_eq_of_zmod_lem_110 {j : ℕ} (x y : ConvexMeasureNs1340 W (j + 1)) (A₁ A₂ : towerBound → ZMod (p ^ (j + 1))) {s : ℕ} (hs : s < p) :
    convexMeasureDef_462 x y A₁ A₂ (CoreArithmeticNs2200.coreArithmeticDef_22 p s) = x (mvpolyPolyDef_42 A₁ A₂ s) ⊞₂ y A₂ := by
  have e : ((s : ZMod p)).val = s := ZMod.val_cast_of_lt hs
  simp only [convexMeasureDef_462, CoreArithmeticNs2200.coreArithmeticDef_22, Int.cast_natCast]
  have hl : mvpolyPolyDef_42 A₁ A₂ (s : ℤ) = fun ω => A₁ ω + (s : ZMod (p ^ (j + 1))) * A₂ ω := funext fun ω => by simp [mvpolyPolyDef_42]
  simp only [absZmodDef_14, absZmodDef_26, e, hl]

omit [Fact p.Prime] [NeZero p] [W.IsDense] in
private theorem log_le_lem_222 {j n : ℕ} (hp : 1 ≤ p) (hj : j < n) {t : ℝ} (hn : n * Real.log p ≤ t ^ 2) :
    (j + 1) * Real.log p ≤ t ^ 2 := by
  have : ((j : ℝ) + 1) ≤ n := by exact_mod_cast hj
  have lp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp)
  nlinarith

def IsConvexMeasureExistsPred58 (L : WittSubspaceNs138 D η l) (j : ℕ) (A₁ A₂ : towerBound → ZMod (p ^ (j + 1))) (v : Fin 3) : W.M.F :=
  l.toNNReal • convexMeasureDef_394 (L.G j) (mvpolyPolyDef_42 A₁ A₂ (convexMeasureDef_106 v)) ⊞₂ l.toNNReal • (L.G j).up (j + 1) A₂

theorem split (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (L : WittSubspaceNs138 D η l) {j n : ℕ} (hp : 7 ≤ p) (hj : j < n) {t : ℝ}
    (hn : n * Real.log p ≤ t ^ 2) (ht : 0 ≤ t) (hθ : (convexMeasureDef_858 η l : ℝ) ≤ 2 * l) {Δ : Type} (A₁ A₂ : towerBound → ZMod (p ^ (j + 1)))
    (Z : towerBound → Δ) (c : Fin 3 → W.M.F) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A₁ A₂)) (hi : Indep (mvpoly_poly_eq_lem_28 A₁ A₂) Z) (hc : ∀ v, ConvexMeasureConeNs2 Z (c v)) :
    dist (IsConvexMeasureLePred26 (convexMeasureDef_858 η l) fun v => IsConvexMeasureExistsPred58 L j A₁ A₂ v ⊞₂ c v)
      ((L.q j (mvpolyPolyDef_42 A₁ A₂ 6) ⊞₂ convexMeasureDef_912 η l • (L.G j).up (j + 1) A₂) ⊞₂ IsConvexMeasureLePred26 (convexMeasureDef_858 η l) c) ^ 2 ≤
        20 * l * t * norm_integral_eq_of_measurable_lem (absDef_564 (IsConvexMeasureLePred26 (convexMeasureDef_858 η l) c)) := by
  obtain ⟨O, hG', hq, -⟩ := L.step j
  have hG := L.good j
  have hl : 0 ≤ l := by linarith [h.sqrtNormIntegralDef]
  obtain ⟨S, hS, hA, hx⟩ := ConvexMeasureNs1282.measurable_exists_lem_12 h hG hG' (x := convexMeasureDef_394 (L.G j)) (Or.inl rfl)
  obtain ⟨coreArithmeticDef_824, h_step_hyp_55182⟩ := ConvexMeasureNs1282.zmod_eq_of_measurable_lem_6 h hG hq hS hA hx hE
  set x := IsConvexMeasureExistsPred58 L j A₁ A₂ with h_step_hyp_6264
  set X := convexMeasureDef_462 (fun E => l.toNNReal • convexMeasureDef_394 (L.G j) E) (fun E => l.toNNReal • (L.G j).up (j + 1) E) A₁ A₂
  have lt : ∀ v : Fin 3, convexMeasureDef_106 v < p := fun v => by fin_cases v <;> simp [convexMeasureDef_106] <;> omega
  have h_step_hyp_17088 : ∀ v : Fin 3, X (CoreArithmeticNs2200.coreArithmeticDef_22 p (convexMeasureDef_106 v)) = x v := fun v => by
    exact core_arithmetic_eq_of_zmod_lem_110 (fun E => l.toNNReal • convexMeasureDef_394 (L.G j) E) (fun E => l.toNNReal • (L.G j).up (j + 1) E) A₁ A₂ (lt v)
  set c' := Function.extend (fun v : Fin 3 => CoreArithmeticNs2200.coreArithmeticDef_22 p (convexMeasureDef_106 v)) c fun _ => 0
  have ext : ∀ v, c' (CoreArithmeticNs2200.coreArithmeticDef_22 p (convexMeasureDef_106 v)) = c v :=
    (CoreArithmeticNs2200.inj_eq_lem_146 (CoreArithmeticNs2200.inj_zmod_lt_lem hp)).extend_apply c _
  have complex_analytic_ne_zero_lem_6 : CoreArithmeticNs2200.coreArithmeticDef_22 p 6 = ((6 : ZMod p) : OnePoint (ZMod p)) := by simp [CoreArithmeticNs2200.coreArithmeticDef_22]
  have hx₁ : IsConvexMeasureExistsPred82 p (fun v => (convexMeasureDef_106 v : ℤ)) x 6 = zmodDef_6 p (zmodDef_28 p) X (6 : ZMod p) := by
    rw [CoreArithmeticNs2200.combinatorics_graph_eq_of_zmod_lem_4 h_step_hyp_17088, CoreArithmeticNs2200.combinatorics_graph_eq_lem_990, complex_analytic_ne_zero_lem_6]
  have hc₁ : IsConvexMeasureExistsPred82 p (fun v => (convexMeasureDef_106 v : ℤ)) c 6 = zmodDef_6 p (zmodDef_28 p) c' (6 : ZMod p) := by
    rw [CoreArithmeticNs2200.combinatorics_graph_eq_of_zmod_lem_4 ext, CoreArithmeticNs2200.combinatorics_graph_eq_lem_990, complex_analytic_ne_zero_lem_6]
  have hy : ∀ v ∈ zmodDef_28 p, ConvexMeasureConeNs2 Z (c' v) := fun v core_arithmetic_eq_lem_15176 => by
    rw [← CoreArithmeticNs2200.combinatorics_graph_eq_lem_990] at core_arithmetic_eq_lem_15176
    obtain ⟨i, rfl⟩ : ∃ i, CoreArithmeticNs2200.coreArithmeticDef_22 p (convexMeasureDef_106 i) = v := by simpa [CoreArithmeticNs2200.convexMeasureDef_14] using core_arithmetic_eq_lem_15176
    exact (ext i).symm ▸ hc i
  have box := hx.convex_measure_eq_of_zmod_lem_328 h hG hE (zmodDef_28 p) hi c' hy (6 : ZMod p)
  have hsum : IsConvexMeasureExistsPred82 p (fun v => (convexMeasureDef_106 v : ℤ)) (fun v => x v ⊞₂ c v) 6 =
      IsConvexMeasureExistsPred82 p (fun v => (convexMeasureDef_106 v : ℤ)) x 6 ⊞₂ IsConvexMeasureExistsPred82 p (fun v => (convexMeasureDef_106 v : ℤ)) c 6 := by
    rw [hx₁, hc₁, ← box, CoreArithmeticNs2200.combinatorics_graph_eq_of_zmod_lem_4 (w := fun s => X s ⊞₂ c' s) (fun v => by simp only [h_step_hyp_17088, ext]),
      CoreArithmeticNs2200.combinatorics_graph_eq_lem_990, complex_analytic_ne_zero_lem_6]
  set u₁ := IsConvexMeasureExistsPred82 p (fun v => (convexMeasureDef_106 v : ℤ)) x 6
  set tensorLiouvilleDef_56 := IsConvexMeasureExistsPred82 p (fun v => (convexMeasureDef_106 v : ℤ)) c 6
  have h_eq_hyp_8084 := (convex_measure_iff_lem_102.1 hE).2.1
  have mvpolyPolyAbsDef_50 : ConvexMeasureConeNs2 A₂ ((L.G j).up (j + 1) A₂) := (O.convex_measure_prop_lem_1486 h hG).convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem h_eq_hyp_8084
  have fx : ∀ v, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 A₁ A₂) (x v) := fun v => ConvexMeasureNs1908.convex_measure_eq_lem_178
    (ConvexMeasureNs1908.convex_measure_eq_lem_7566 (((O.convex_measure_prop_lem_18 h hG).convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hE _)).1).mono
      (convex_measure_eq_lem_2946 (fun _ _ e => congrArg Prod.fst e) (fun _ _ e => congrArg Prod.snd e) _)) _) (ConvexMeasureNs1908.convex_measure_eq_lem_7566 (mvpolyPolyAbsDef_50.mono fun _ _ e => congrArg Prod.snd e) _)
  have h_step_hyp_45052 : core_arithmetic_prop_lem_2 W (convexMeasureDef_858 η l) u₁ = L.q j (mvpolyPolyDef_42 A₁ A₂ 6) ⊞₂ convexMeasureDef_912 η l • (L.G j).up (j + 1) A₂ := by
    rw [hx₁]
    refine h_step_hyp_55182.trans ?_
    have e := core_arithmetic_eq_of_zmod_lem_110 (L.q j) (fun E => PolynomialRingsNs1156 η l • (L.G j).up (j + 1) E) A₁ A₂ (s := 6) (by omega)
    simp only [Nat.cast_ofNat] at e
    rw [← complex_analytic_ne_zero_lem_6]
    exact e
  obtain ⟨h_step_hyp_62058, -, iL⟩ := convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hE 6)
  have h_step_hyp_42414 : ConvexMeasureConeNs14 u₁ := by rw [hx₁]; exact coreArithmeticDef_824
  have h_step_hyp_30052 : ConvexMeasureConeNs14 (core_arithmetic_prop_lem_2 W (convexMeasureDef_858 η l) u₁) := by
    rw [h_step_hyp_45052]
    exact (convex_measure_eq_lem_350 iL (hq.convex_measure_eq_lem_1910.coreArithmeticDef_824 _ h_step_hyp_62058) (hq.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem h_step_hyp_62058) (ConvexMeasureNs1908.convex_measure_eq_lem_7566 mvpolyPolyAbsDef_50 _)).2
      (((O.convex_measure_prop_lem_1486 h hG).convex_measure_eq_lem_1910.coreArithmeticDef_824 _ h_eq_hyp_8084).smul _)
  have key := convex_measure_le_lem_2700 hE hi (convex_measure_prop_of_inj_zmod_lem (inj_zmod_mem_lem hp) fx 6) (convex_measure_prop_of_inj_zmod_lem (inj_zmod_mem_lem hp) hc 6) (convexMeasureDef_858 η l) h_step_hyp_42414 h_step_hyp_30052
  rw [h_step_hyp_45052] at key
  have diff_on_diff_exists_lem_8 := log_le_lem_222 (by omega) hj hn
  have h_step_hyp_52440 : ∀ {y : ConvexMeasureNs1340 W (j + 1)}, ConvexMeasureStruct116 y → Le y (IsMvpolyPolyIdealEqZeroPred12 W) → ∀ E, MatrixLinearNs1134 E → norm_integral_eq_of_measurable_lem (y E) ≤ t := fun hy hle E h_exp_le_hyp_114 =>
    (log_card_le_lem_262 hy hle h_exp_le_hyp_114).trans (by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      push_cast
      exact (Real.sqrt_le_sqrt diff_on_diff_exists_lem_8).trans (Real.sqrt_sq ht).le)
  have IsCombinatoricsGraphLePred60 : ∀ v, norm_integral_eq_of_measurable_lem (x v) ≤ 2 * l * t := fun v => by
    refine (ConvexMeasureNs1908.convex_measure_le_lem_1508 _ _).trans ?_
    rw [convex_measure_eq_lem_6884, convex_measure_eq_lem_6884, Real.coe_toNNReal _ hl]
    have a := h_step_hyp_52440 (O.convex_measure_prop_lem_18 h hG).convex_measure_eq_lem_1910 (by simpa using (O.convex_measure_prop_lem_18 h hG).le) _ (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hE (convexMeasureDef_106 v))).1
    have b := h_step_hyp_52440 (O.convex_measure_prop_lem_1486 h hG).convex_measure_eq_lem_1910 (by simpa using (O.convex_measure_prop_lem_1486 h hG).le) _ h_eq_hyp_8084
    nlinarith
  have hu₁ : norm_integral_eq_of_measurable_lem u₁ ≤ 6 * l * t := (sum_le_lem_174 p (inj_zmod_mem_lem hp) x 6).trans (by
    rw [Fin.sum_univ_three]
    linarith [IsCombinatoricsGraphLePred60 0, IsCombinatoricsGraphLePred60 1, IsCombinatoricsGraphLePred60 2])
  have hH : √(H (mvpoly_poly_eq_lem_28 A₁ A₂)) ≤ 3 / 2 * t := by
    refine (Real.sqrt_le_sqrt ?_).trans (Real.sqrt_sq (by positivity)).le
    rw [hE.H, Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have h_le_hyp_7252 : (convexMeasureDef_858 η l : ℝ) * √(H (mvpoly_poly_eq_lem_28 A₁ A₂)) ≤ 2 * l * (3 / 2 * t) :=
    mul_le_mul hθ hH (Real.sqrt_nonneg _) (by positivity)
  change dist (core_arithmetic_prop_lem_2 W (convexMeasureDef_858 η l) (IsConvexMeasureExistsPred82 p (fun v => (convexMeasureDef_106 v : ℤ)) (fun v => x v ⊞₂ c v) 6)) _ ^ 2 ≤ _
  rw [hsum]
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (convex_measure_eq_zero_lem_728 _))
  nlinarith [mul_nonneg hl ht]

end CoreArithmeticNs1088
theorem core_arithmetic_eq_lem_8160 : CoreArithmeticNs1088 := by
  intro p _ _ W _ n j l ρ t J η D L hN h hj hρ
  have hl : ((l : ℝ)).toNNReal = l := Real.toNNReal_coe
  obtain ⟨O, -, hq, -⟩ := L.step j
  have hG := L.good j
  obtain ⟨nm, h_step_hyp_30954⟩ := CoreArithmeticNs1088.core_arithmetic_eq_lem_1588 h L j hρ
  rw [hl] at nm h_step_hyp_30954
  refine ⟨⟨⟨(O.convex_measure_prop_lem_18 h hG).convex_measure_eq_lem_1910, hG.convex_measure_eq_lem_1910, hq.convex_measure_eq_lem_1910⟩, ⟨by simpa using (O.convex_measure_prop_lem_18 h hG).le, CoreArithmeticNs1088.abs_eq_lem_1510 L j, hq.le⟩,
    fun A₁ A₂ Z c hE hi hc => ?_⟩, nm, h_step_hyp_30954⟩
  have e := CoreArithmeticNs1088.split h L hN.computable_eq_lem_80 hj hN.artinGaloisDef_934.1 (by linarith [hN.artinGaloisDef_934.2.1]) (by exact_mod_cast hN.le.1)
    A₁ A₂ Z c hE hi hc
  simpa only [CoreArithmeticNs1088.IsConvexMeasureExistsPred58, hl] using e

end Arithmetic2.E.CoreArithmeticNs4020
