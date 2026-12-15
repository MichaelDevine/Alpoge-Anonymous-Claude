import Proofs.CoreArithmetic.CoreArithmeticNs4020CoreArithmeticStruct290Part2
import Proofs.ConvexMeasure.ConvexMeasureNs1282IntegralLe56
import Proofs.CombinatoricsGraph.CoreArithmeticNs2200CombinatoricsGraphNs282
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart11

section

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
private theorem core_arithmetic_eq_of_zmod_lem_110 {j : ℕ} (x y : ConvexMeasureNs1340 W (j + 1)) (A₁ A₂ : towerBound → ZMod (p ^ (j + 1))) {s : ℕ}
    (hs : s < p) :
    convexMeasureDef_462 x y A₁ A₂ (CoreArithmeticNs2200.coreArithmeticDef_22 p s) = x (mvpolyPolyDef_42 A₁ A₂ s) ⊞₂ y A₂ := by
  have e : ((s : ZMod p)).val = s := ZMod.val_cast_of_lt hs
  simp only [convexMeasureDef_462, CoreArithmeticNs2200.coreArithmeticDef_22, Int.cast_natCast]
  have hl : mvpolyPolyDef_42 A₁ A₂ (s : ℤ) = fun ω => A₁ ω + (s : ZMod (p ^ (j + 1))) * A₂ ω := funext fun ω => by
    simp [mvpolyPolyDef_42]
  simp only [absZmodDef_14, absZmodDef_26, e, hl]

omit [Fact p.Prime] [NeZero p] [W.IsDense] in
private theorem log_le_lem_222 {j n : ℕ} (hp : 1 ≤ p) (hj : j < n) {t : ℝ} (hn : n * Real.log p ≤ t ^ 2) :
    (j + 1) * Real.log p ≤ t ^ 2 := by
  have : ((j : ℝ) + 1) ≤ n := by exact_mod_cast hj
  have lp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp)
  nlinarith

def IsConvexMeasureExistsPred58 (L : WittSubspaceNs138 D η l) (j : ℕ) (A₁ A₂ : towerBound → ZMod (p ^ (j + 1))) (v : Fin 3) : W.M.F :=
  l.toNNReal • convexMeasureDef_394 (L.G j) (mvpolyPolyDef_42 A₁ A₂ (convexMeasureDef_106 v)) ⊞₂ l.toNNReal • (L.G j).up (j + 1) A₂

theorem split (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (L : WittSubspaceNs138 D η l) {j n : ℕ} (hp : 7 ≤ p)
    (hj : j < n) {t : ℝ}
    (hn : n * Real.log p ≤ t ^ 2) (ht : 0 ≤ t) (hθ : (convexMeasureDef_858 η l : ℝ) ≤ 2 * l) {Δ : Type}
    (A₁ A₂ : towerBound → ZMod (p ^ (j + 1)))
    (Z : towerBound → Δ) (c : Fin 3 → W.M.F) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A₁ A₂)) (hi : Indep (mvpoly_poly_eq_lem_28 A₁ A₂) Z)
    (hc : ∀ v, ConvexMeasureConeNs2 Z (c v)) :
    dist (IsConvexMeasureLePred26 (convexMeasureDef_858 η l) fun v => IsConvexMeasureExistsPred58 L j A₁ A₂ v ⊞₂ c v)
      ((L.q j (mvpolyPolyDef_42 A₁ A₂ 6) ⊞₂ convexMeasureDef_912 η l • (L.G j).up (j + 1) A₂) ⊞₂ IsConvexMeasureLePred26 (convexMeasureDef_858 η l) c) ^ 2 ≤
        20 * l * t * norm_integral_eq_of_measurable_lem (absDef_564 (IsConvexMeasureLePred26 (convexMeasureDef_858 η l) c)) := by
  obtain ⟨O, hG', hq, -⟩ := L.step j
  have hG := L.good j
  have hl : 0 ≤ l := by linarith [h.sqrtNormIntegralDef]
  obtain ⟨S, hS, hA, hx⟩ := ConvexMeasureNs1282.measurable_exists_lem_12 h hG hG' (x := convexMeasureDef_394 (L.G j)) (Or.inl rfl)
  obtain ⟨coreArithmeticDef_824, h_step_hyp_55182⟩ := ConvexMeasureNs1282.zmod_eq_of_measurable_lem_6 h hG hq hS hA hx hE
  set x := IsConvexMeasureExistsPred58 L j A₁ A₂ with h_step_hyp_6264
  set X := convexMeasureDef_462 (fun E => l.toNNReal • convexMeasureDef_394 (L.G j) E)
      (fun E => l.toNNReal • (L.G j).up (j + 1) E) A₁ A₂
  have lt : ∀ v : Fin 3, convexMeasureDef_106 v < p := fun v => by fin_cases v <;> simp [convexMeasureDef_106] <;> omega
  have h_step_hyp_17088 : ∀ v : Fin 3, X (CoreArithmeticNs2200.coreArithmeticDef_22 p (convexMeasureDef_106 v)) = x v := fun v => by
    exact core_arithmetic_eq_of_zmod_lem_110 (fun E => l.toNNReal • convexMeasureDef_394 (L.G j) E)
        (fun E => l.toNNReal • (L.G j).up (j + 1) E) A₁ A₂ (lt v)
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
    rw [hx₁, hc₁, ← box, CoreArithmeticNs2200.combinatorics_graph_eq_of_zmod_lem_4 (w := fun s => X s ⊞₂ c' s)
        (fun v => by simp only [h_step_hyp_17088, ext]),
      CoreArithmeticNs2200.combinatorics_graph_eq_lem_990, complex_analytic_ne_zero_lem_6]
  set u₁ := IsConvexMeasureExistsPred82 p (fun v => (convexMeasureDef_106 v : ℤ)) x 6
  set tensorLiouvilleDef_56 := IsConvexMeasureExistsPred82 p (fun v => (convexMeasureDef_106 v : ℤ)) c 6
  have h_eq_hyp_8084 := (convex_measure_iff_lem_102.1 hE).2.1
  have mvpolyPolyAbsDef_50 : ConvexMeasureConeNs2 A₂ ((L.G j).up (j + 1) A₂) := (O.convex_measure_prop_lem_1486 h hG).convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem h_eq_hyp_8084
  have fx : ∀ v, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 A₁ A₂) (x v) := fun v => ConvexMeasureNs1908.convex_measure_eq_lem_178
    (ConvexMeasureNs1908.convex_measure_eq_lem_7566 (((O.convex_measure_prop_lem_18 h hG).convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hE _)).1).mono
      (convex_measure_eq_lem_2946 (fun _ _ e => congrArg Prod.fst e) (fun _ _ e => congrArg Prod.snd e) _)) _)
          (ConvexMeasureNs1908.convex_measure_eq_lem_7566 (mvpolyPolyAbsDef_50.mono fun _ _ e => congrArg Prod.snd e) _)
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
  have h_step_hyp_52440 : ∀ {y : ConvexMeasureNs1340 W (j + 1)}, ConvexMeasureStruct116 y → Le y (IsMvpolyPolyIdealEqZeroPred12 W) → ∀ E, MatrixLinearNs1134 E → norm_integral_eq_of_measurable_lem (y E) ≤ t :=
      fun hy hle E h_exp_le_hyp_114 =>
    (log_card_le_lem_262 hy hle h_exp_le_hyp_114).trans (by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      push_cast
      exact (Real.sqrt_le_sqrt diff_on_diff_exists_lem_8).trans (Real.sqrt_sq ht).le)
  have IsCombinatoricsGraphLePred60 : ∀ v, norm_integral_eq_of_measurable_lem (x v) ≤ 2 * l * t := fun v => by
    refine (ConvexMeasureNs1908.convex_measure_le_lem_1508 _ _).trans ?_
    rw [convex_measure_eq_lem_6884, convex_measure_eq_lem_6884, Real.coe_toNNReal _ hl]
    have a := h_step_hyp_52440 (O.convex_measure_prop_lem_18 h hG).convex_measure_eq_lem_1910 (by simpa using (O.convex_measure_prop_lem_18 h hG).le) _
        (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hE (convexMeasureDef_106 v))).1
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
  refine ⟨⟨⟨(O.convex_measure_prop_lem_18 h hG).convex_measure_eq_lem_1910, hG.convex_measure_eq_lem_1910, hq.convex_measure_eq_lem_1910⟩,
      ⟨by simpa using (O.convex_measure_prop_lem_18 h hG).le, CoreArithmeticNs1088.abs_eq_lem_1510 L j, hq.le⟩,
    fun A₁ A₂ Z c hE hi hc => ?_⟩, nm, h_step_hyp_30954⟩
  have e := CoreArithmeticNs1088.split h L hN.computable_eq_lem_80 hj hN.artinGaloisDef_934.1 (by linarith [hN.artinGaloisDef_934.2.1])
      (by exact_mod_cast hN.le.1)
    A₁ A₂ Z c hE hi hc
  simpa only [CoreArithmeticNs1088.IsConvexMeasureExistsPred58, hl] using e

end Arithmetic2.E.CoreArithmeticNs4020

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 CoreArithmeticNs3666

namespace CoreArithmeticNs1102

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {j : ℕ}

omit [W.IsDense] in
theorem core_arithmetic_prop_of_zmod_lem_66 {y : ConvexMeasureNs1340 W (j + 1)} {y' : ConvexMeasureNs1340 W j} (hy : Eqv y) (hy' : Eqv y')
    {E E₂ : towerBound → ZMod (p ^ (j + 1))} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E₂)) (v : Fin 3) :
    ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E E₂) (y (mvpolyPolyDef_42 E E₂ ((convexMeasureDef_106 v : ℤ) - 6)) ⊞₂ y'.up (j + 1) E₂) :=
  convex_measure_eq_lem_178 ((hy.polynomial_rings_exists_lem (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hE _)).1).mono
      (convex_measure_eq_lem_2946 (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 _ _) (CombinatoricsGraphNs104.inj_eq_lem_156 _ _) _))
    (((hy'.comp (inj_zmod_eq_lem_18 (Nat.le_succ j))).polynomial_rings_exists_lem (convex_measure_iff_lem_102.1 hE).2.1).mono
      (CombinatoricsGraphNs104.inj_eq_lem_156 _ _))

theorem core_arithmetic_eq_of_zmod_lem_24 (hp : 7 ≤ p) (θ : ℝ≥0) {y : ConvexMeasureNs1340 W (j + 1)} {y' : ConvexMeasureNs1340 W j} (hy : Eqv y)
    (hy' : Eqv y')
    {E E₂ : towerBound → ZMod (p ^ (j + 1))} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E₂)) (g : convexMeasureDef_312) :
    g • zmodDef_208 θ y y' E E₂ = zmodDef_208 θ y y' (convex_measure_eq_lem_1760 g E) (convex_measure_eq_lem_1760 g E₂) := by
  unfold zmodDef_208
  rw [convex_measure_eq_lem_4742 hp hE.1 (core_arithmetic_prop_of_zmod_lem_66 hy hy' hE) θ g]
  congr 1
  funext v
  rw [convex_measure_eq_lem_3814, hy g _ (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hE _)).1, convex_measure_eq_lem_5410,
    (hy'.comp (inj_zmod_eq_lem_18 (Nat.le_succ j))) g _ (convex_measure_iff_lem_102.1 hE).2.1]

end CoreArithmeticNs1102

open CoreArithmeticNs1102 in
theorem core_arithmetic_eq_lem_7574 : CoreArithmeticNs1102 := by
  intro p _ _ W _ j θ y y' hp hy hy'
  obtain ⟨A, hA, -⟩ := sum_eq_zero_of_submodule_card_lem (ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)))
    (Z := fun _ : towerBound => (0 : ZMod 1)) ⟨∅, fun _ _ _ => rfl⟩
  set A₁ : towerBound → ZMod (p ^ (j + 1)) := fun ω => (A ω).1
  set A₂ : towerBound → ZMod (p ^ (j + 1)) := fun ω => (A ω).2
  replace hA : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A₁ A₂) := hA
  have u₁ := (convex_measure_iff_lem_102.1 hA).1
  obtain ⟨eqv, -⟩ := convex_measure_eq_lem_4758 u₁ (convex_measure_le_lem_1530 A₁ (zmodDef_208 θ y y' A₁ A₂))
  refine ⟨_, eqv, fun E E₂ hE => ?_⟩
  obtain ⟨g, hg⟩ := conj' hA.1 hE.1 fun c => (hA.2 c).trans (hE.2 c).symm
  have g₁ : convex_measure_eq_lem_1760 g A₁ = E := congrArg (fun Z ω => (Z ω).1) hg
  have g₂ : convex_measure_eq_lem_1760 g A₂ = E₂ := congrArg (fun Z ω => (Z ω).2) hg
  rw [← g₁, convex_measure_exists_lem_258 (convex_measure_le_lem_1530 _ _), convex_measure_eq_lem_4778, core_arithmetic_eq_of_zmod_lem_24 hp θ hy hy' hA, g₂]

end Arithmetic2.E.CoreArithmeticNs4020

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 CoreArithmeticNs3666

namespace CoreArithmeticNs722

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense]

theorem core_arithmetic_le_of_log_zmod_lem_2 {n Q : ℕ} [NeZero Q] {l θ R : ℝ≥0} {t J : ℝ} (hN : CoreArithmeticNs2644 p n l θ R t J)
    (hQ : Real.log Q ≤ J) {A B : towerBound → ZMod Q} (hA : MatrixLinearNs1134 A) (hB : MatrixLinearNs1134 B)
    (hAB : card_abs_prod_le_lem (fun ω => A ω ≠ B ω) ≤ 2 * J⁻¹ ^ 3) : dist (l • IsMvpolyPolyIdealEqZeroPred12 W A) (l • IsMvpolyPolyIdealEqZeroPred12 W B) ≤ 1 := by
  have matrix_eq_zero_lem_168 : 16 ≤ J := by nlinarith [hN.artinGaloisDef_934.2.1, hN.artinGaloisDef_934.2.2]
  have val_fld_5744 : J⁻¹ ^ 3 ≤ 1 / 4 := by
    rw [inv_pow]
    have h4 : (4 : ℝ) ≤ J ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) matrix_eq_zero_lem_168 3)
    exact inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact h4)
  have h_le_hyp_8702 : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
  have h := log_card_le_lem_302 (x := fun E : towerBound → ZMod Q => l • IsMvpolyPolyIdealEqZeroPred12 W E) (convex_measure_eq_lem_2526 convex_measure_eq_zero_lem_496 l)
      (val_iff_lem.1 (convex_measure_eq_lem_2336.smul l)) hA hB hAB (by linarith)
  rw [ZMod.card] at h
  have hs : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log Q) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by
    gcongr
  have hl : 0 ≤ (l : ℝ) := l.coe_nonneg
  nlinarith [hN.coreArithmeticDef_620, mul_le_mul_of_nonneg_left hs hl]

end CoreArithmeticNs722

open CoreArithmeticNs722 in
theorem core_arithmetic_eq_lem_2102 (h_step_hyp_25558 : CoreArithmeticStruct290) : CoreArithmeticNs722 := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y hN _ hS hY hP V idealDef_208 hV E submoduleDef_44 hat
  obtain ⟨g, h_step_hyp_49058, h_step_hyp_49034⟩ := h_step_hyp_25558 idealDef_208 submoduleDef_44.1
  have h_step_hyp_9118 : MatrixLinearNs1134 (convex_measure_eq_lem_1760 g E) := submoduleDef_44.convex_measure_eq_lem_1760 g
  have h_step_hyp_47218 : card_abs_prod_le_lem (fun ω => convex_measure_eq_lem_1760 g E ω ≠ matrixLinearDef_666 _ V ω) ≤ J⁻¹ ^ 4 := by
    have loc : Loc fun ω => E ω ≠ matrixLinearDef_666 (p ^ j) V ω := (submoduleDef_44.1.mvpoly_poly_eq_lem_28 idealDef_208.1).convex_measure_eq_lem_7476 (by tac_step_22)
    rw [← h_step_hyp_49058]
    exact (convex_measure_eq_lem_3330 g loc).trans_le hat
  have red : dist (coreArithmeticDef_2774 Z x a l V) (Y E) = dist (coreArithmeticDef_2774 Z x a l V) (Y (convex_measure_eq_lem_1760 g E)) := by
    have combinatoricsGraphDef_404 : g • coreArithmeticDef_2774 Z x a l V = coreArithmeticDef_2774 Z x a l V := convex_measure_le_lem_1530 V _ g h_step_hyp_49058
    rw [← hY.1 g E submoduleDef_44, ← _root_.dist_smul g, combinatoricsGraphDef_404]
  rw [red, hY.2 _ h_step_hyp_9118 (ConvexMeasureNs506.convex_measure_eq_lem_6492 h_step_hyp_49034 (ConvexMeasureNs506.convex_measure_eq_lem_7102 _ _))]
  clear red hat
  generalize convex_measure_eq_lem_1760 g E = E' at h_step_hyp_9118 h_step_hyp_47218 h_step_hyp_49034
  let S : ZMod (p ^ j) × ℤ → ℤ := fun e => if e.1 =
      (e.2 : ZMod (p ^ j)) then e.2 - ((e.1.val : ℕ) : ℤ) else 0
  have hS' : ∀ ω, E' ω = matrixLinearDef_666 _ V ω → S (mvpoly_poly_eq_lem_28 E' V ω) = V ω - core_arithmetic_iff_lem_206 E' ω := fun ω e => ite_eq_left e
  obtain ⟨h, ⟨hT, h_coeff_eq_hyp_48⟩, ha⟩ := hP (mvpoly_poly_eq_lem_28 E' V) S h_step_hyp_49034 fun ω => by
    have hm := hS.size.1
    have core_arithmetic_eq_lem_15176 := abs_le.1 (show |(V ω : ℝ)| ≤ m / 2 by linarith [hV ω])
    have h₁ : ((E' ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast (ZMod.val_lt (E' ω)).le
    by_cases e : E' ω = matrixLinearDef_666 _ V ω
    · rw [hS' ω e]
      refine ⟨?_, ?_⟩
      · simp only [core_arithmetic_iff_lem_206]
        push_cast
        rw [abs_le]
        constructor <;> linarith [(E' ω).val.cast_nonneg (α := ℝ)]
      · have c : ((V ω - core_arithmetic_iff_lem_206 E' ω : ℤ) : ZMod (p ^ j)) = 0 := by
          rw [Int.cast_sub, ConvexMeasureNs506.zmod_le_lem_2, e, matrixLinearDef_666, sub_self]
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ j)).1 c
    · have : S (mvpoly_poly_eq_lem_28 E' V ω) = 0 := ite_eq_right e
      rw [this]
      exact ⟨by rw [Int.cast_zero, abs_zero]; linarith
                  [pow_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) j], dvd_zero _⟩
  have h_exp_le_hyp_114 : convex_measure_eq_lem_1760 h E' = E' := convex_measure_eq_lem_7710 hT (ConvexMeasureNs506.convex_measure_eq_lem_7102 _ _)
  have iX : Indep (x ∘ Z) (mvpoly_poly_eq_lem_28 E' V) := ConvexMeasureNs506.convex_measure_eq_lem_6492 h_step_hyp_49034.symm fun _ _ e => congrArg x e
  obtain ⟨core_arithmetic_mem_lem_1174, -⟩ := ConvexMeasureNs506.convex_measure_prop_of_zmod_lem_138 (V := core_arithmetic_iff_lem_206 E') hS.deriv_norm_eventually_lem iX (by tac_step_22)
  obtain ⟨h_eq_hyp_9048, -⟩ := ConvexMeasureNs506.convex_measure_prop_of_zmod_lem_138 (V := V) hS.deriv_norm_eventually_lem iX (by tac_step_22)
  have matrix_linear_mem_of_ideal_lem_42 : convex_measure_eq_lem_1760 h (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 E')) = mvpolyPolyDef_12 (convex_measure_eq_lem_1760 h (x ∘ Z)) (core_arithmetic_iff_lem_206 E') := by
    conv_rhs => rw [← h_exp_le_hyp_114]
    rfl
  have log_eventually_lem_8 : card_abs_prod_le_lem (fun ω => mvpolyPolyDef_12 (convex_measure_eq_lem_1760 h (x ∘ Z)) (core_arithmetic_iff_lem_206 E') ω ≠ mvpolyPolyDef_12 (x ∘ Z) V ω) ≤ 2 * J⁻¹ ^ 3 := by
    have matrix_eq_zero_lem_168 : 1 ≤ J := by nlinarith [hN.artinGaloisDef_934.2.1, hN.artinGaloisDef_934.2.2]
    have h_eq_hyp_9418 : J⁻¹ ^ 4 ≤ J⁻¹ ^ 3 := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ matrix_eq_zero_lem_168)
        (by norm_num)
    refine (ConvexMeasureNs506.convex_measure_le_lem_1206 h_coeff_eq_hyp_48 h_step_hyp_47218 fun ω h₁ h₂ => ?_).trans (by linarith)
    push Not at h₁ h₂ ⊢
    simp only [mvpolyPolyDef_12] at h₁ ⊢
    rw [h₁]
    simp only [Function.comp_apply]
    rw [hS' ω h₂]
    push_cast
    ring
  have hu : dist (h • (a ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 E')))) (a ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (mvpolyPolyDef_12 (x ∘ Z) V)) ≤
      d + 1 := by
    rw [convex_measure_eq_lem_3814, smul_comm h l, convex_measure_eq_zero_lem_496 h _ core_arithmetic_mem_lem_1174, matrix_linear_mem_of_ideal_lem_42]
    exact (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add ha
      (core_arithmetic_le_of_log_zmod_lem_2 hN hS.size.2.2 (matrix_linear_mem_of_ideal_lem_42 ▸ core_arithmetic_mem_lem_1174.convex_measure_eq_lem_1760 h) h_eq_hyp_9048 log_eventually_lem_8))
  have f₁ : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z E') (a ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 E'))) :=
    convex_measure_eq_lem_178 (hS.fix.mono (ConvexMeasureNs506.convex_measure_eq_lem_7102 _ _))
        (convex_measure_eq_lem_7566 ((convex_measure_eq_zero_lem_496.polynomial_rings_exists_lem core_arithmetic_mem_lem_1174).mono (by tac_step_22)) l)
  have f₂ : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z V) (a ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (mvpolyPolyDef_12 (x ∘ Z) V)) :=
    convex_measure_eq_lem_178 (hS.fix.mono (ConvexMeasureNs506.convex_measure_eq_lem_7102 _ _))
        (convex_measure_eq_lem_7566 ((convex_measure_eq_zero_lem_496.polynomial_rings_exists_lem h_eq_hyp_9048).mono (by tac_step_22)) l)
  have p₁ := convex_measure_eq_lem_3882 h_step_hyp_49034.symm (ConvexMeasureNs506.convex_measure_eq_lem_7102 _ _) f₁
  rw [convex_measure_eq_lem_4194 (ConvexMeasureNs506.zmod_eq_lem_1072 E') (by tac_step_22)] at p₁
  have p₂ := convex_measure_eq_lem_3882 h_step_hyp_49034.symm (ConvexMeasureNs506.inj_eq_lem_156 _ _) f₂
  have p₃ := convex_measure_eq_lem_4778 h (mvpoly_poly_eq_lem_28 E' V) (a ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 E')))
  rw [hT, convex_measure_le_lem_1530 _ _ h hT] at p₃
  unfold coreArithmeticDef_2774
  rw [← p₁, ← p₂, p₃, dist_comm]
  exact (convex_measure_le_lem_992 _ _ _).trans hu

end Arithmetic2.E.CoreArithmeticNs4020

end

end

section

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506 CoreArithmeticNs3666

namespace CoreArithmeticNs516

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {Q : ℕ} [NeZero Q]
  {Δ Γ Θ : Type}

omit [NeZero p] in
theorem core_arithmetic_eq_lem_22256 {D : towerBound → Γ} {T : towerBound → Θ} {V : towerBound → Δ} (h : Indep D T) (hV : IsConvexMeasureEqPred184 V T) {a : W.M.F}
    (ha : MatrixLinearNs370.ConvexMeasureConeNs2 T a) (l : ℝ≥0) : l • IsMvpolyPolyIdealEqZeroPred12 W D ⊞₂ (a ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W V) =
        a ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 D V) := by
  have polynomialRingsDef_480 := (convex_measure_eq_lem_3042 (W := W) h.1).smul l
  have mvpolyPolyDerivDef_68 : MatrixLinearNs370.ConvexMeasureConeNs2 D (l • IsMvpolyPolyIdealEqZeroPred12 W D) := convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 h.1) l
  have polynomial_rings_eq_lem_1896 : MatrixLinearNs370.ConvexMeasureConeNs2 T (l • IsMvpolyPolyIdealEqZeroPred12 W V) := (convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 (h.2.1.convex_measure_eq_lem_7476 hV)) l).mono hV
  rw [(convex_measure_eq_zero_lem_1022 (convex_measure_eq_lem_5114 h hV)).1, convex_measure_eq_lem_5054, convex_measure_eq_lem_5090 a, (convex_measure_eq_lem_3186 h polynomialRingsDef_480 mvpolyPolyDerivDef_68 polynomial_rings_eq_lem_1896 ha).2]
  exact convex_measure_eq_lem_5090 _ _

omit [NeZero Q] in
theorem core_arithmetic_eq_of_zmod_lem_236 {j : ℕ} {Z : towerBound → Δ} {x : Δ → ZMod Q} {a : W.M.F} {l : ℝ≥0} {Y : ConvexMeasureNs1340 W j}
    (hY : IsCoreArithmeticEqPred1442 Z x a l Y) (ha : MatrixLinearNs370.ConvexMeasureConeNs2 Z a) {D E : towerBound → ZMod (p ^ j)}
    (hu : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 D E))
    (hi : Indep (mvpoly_poly_eq_lem_28 D E) Z) :
    l • IsMvpolyPolyIdealEqZeroPred12 W D ⊞₂ Y E = absDef_484 (mvpoly_poly_eq_lem_28 D E) (a ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 D (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 E)))) := by
  obtain ⟨-, submoduleDef_44, h_step_hyp_1240⟩ := convex_measure_iff_lem_102.1 hu
  have tensorLiouvilleDef_188 : Indep D (mvpoly_poly_eq_lem_28 Z E) := convex_measure_eq_lem_5114 (convex_measure_ne_lem_56 h_step_hyp_1240 hi)
      (core_arithmetic_eq_lem_21136 (inj_eq_lem_156 _ _) (convex_measure_eq_lem_7102 _ _))
  have polynomial_rings_eq_lem_1896 : IsConvexMeasureEqPred184 (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 E)) (mvpoly_poly_eq_lem_28 Z E) := by tac_step_22
  have matrixLinearDef_580 : MatrixLinearNs370.ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z E) (a ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 E))) :=
    convex_measure_eq_lem_178 (ha.mono (convex_measure_eq_lem_7102 _ _)) (convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 ((tensorLiouvilleDef_188.2.1).convex_measure_eq_lem_7476 polynomial_rings_eq_lem_1896)) l |>.mono polynomial_rings_eq_lem_1896)
  rw [hY.2 E submoduleDef_44 (convex_measure_eq_lem_6492 hi (inj_eq_lem_156 _ _)), coreArithmeticDef_2774, convex_measure_eq_lem_4194 (by tac_step_22) (zmod_eq_lem_1072 E),
    ← convex_measure_eq_lem_5218 tensorLiouvilleDef_188 (inj_eq_lem_156 _ _) ((convex_measure_eq_lem_3042 (W := W) tensorLiouvilleDef_188.1).smul l)
        (convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 tensorLiouvilleDef_188.1) l) matrixLinearDef_580,
    core_arithmetic_eq_lem_22256 tensorLiouvilleDef_188 polynomial_rings_eq_lem_1896 (ha.mono (convex_measure_eq_lem_7102 _ _))]

theorem log_card_zmod_le_lem_10 {n j : ℕ} {l θ R : ℝ≥0} {t J : ℝ} (hN : CoreArithmeticNs2644 p n l θ R t J) (hj : j ≤ n)
    (hQ : Real.log Q ≤ J) :
    J⁻¹ ^ 3 ≤ 1 / 2 ∧
      4 * l * √(Real.binEntropy (J⁻¹ ^ 3) + J⁻¹ ^ 3 * Real.log
          (Fintype.card (ZMod (p ^ j) × ZMod Q))) ≤ 1 := by
  obtain ⟨hn, ht, htJ⟩ := hN.artinGaloisDef_934
  have matrix_eq_zero_lem_168 : 16 ≤ J := by nlinarith
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have lp : 0 ≤ Real.log p := Real.log_nonneg hp
  have card : Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by positivity) (by exact_mod_cast NeZero.ne Q), Real.log_pow]
    have : (j : ℝ) * Real.log p ≤ n * Real.log p :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hj) lp
    linarith
  have h_lt_hyp_930 : 0 < J⁻¹ ^ 3 := by positivity
  have h_le_hyp_8912 : 2 * J⁻¹ ^ 3 ≤ 2⁻¹ := by
    have : J⁻¹ ≤ 16⁻¹ := inv_anti₀ (by norm_num) matrix_eq_zero_lem_168
    have : J⁻¹ ^ 3 ≤ 16⁻¹ ^ 3 := pow_le_pow_left₀ (by positivity) this 3
    norm_num at this ⊢
    linarith
  have mono : Real.binEntropy (J⁻¹ ^ 3) ≤ Real.binEntropy (2 * J⁻¹ ^ 3) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨h_lt_hyp_930.le, by linarith⟩ ⟨by linarith, h_le_hyp_8912⟩ (by linarith)
  have inner : J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J⁻¹ ^ 3 * J := by
    nlinarith
  have root := Real.sqrt_le_sqrt (add_le_add mono inner)
  have := hN.coreArithmeticDef_620
  have convexMeasureDef_642 : (0 : ℝ) ≤ l := l.2
  have s0 := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  exact ⟨by linarith, by nlinarith [mul_le_mul_of_nonneg_left root convexMeasureDef_642]⟩

end CoreArithmeticNs516

open CoreArithmeticNs516 in
theorem core_arithmetic_eq_lem_22496 : CoreArithmeticNs516 := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y hN hj hs hY hP
  obtain ⟨E, submoduleDef_44, h_step_hyp_43428⟩ := sum_eq_zero_of_submodule_card_lem (ZMod (p ^ j)) hs.loc
  obtain ⟨D, uD, tensorLiouvilleDef_188⟩ := sum_eq_zero_of_submodule_card_lem (ZMod (p ^ j)) (submoduleDef_44.1.mvpoly_poly_eq_lem_28 hs.loc)
  have h_step_hyp_1240 : Indep D E := convex_measure_eq_lem_5114 tensorLiouvilleDef_188 (convex_measure_eq_lem_7102 _ _)
  have h_step_hyp_49034 : Indep (mvpoly_poly_eq_lem_28 D E) Z := (convex_measure_prop_lem_478 tensorLiouvilleDef_188 h_step_hyp_43428).symm
  set E' : towerBound → ZMod (p ^ j) := fun ω => E ω + D ω with h_exp_le_hyp_114
  have h_step_hyp_48936 : IsConvexMeasureEqPred184 E' (mvpoly_poly_eq_lem_28 D E) := by rw [h_exp_le_hyp_114]; tac_step_22
  obtain ⟨h_step_hyp_9118, h_step_hyp_49964⟩ := shift submoduleDef_44 h_step_hyp_1240.symm (core_arithmetic_eq_lem_17244 D)
  have part : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 D E) (mvpoly_poly_eq_lem_28 D E') := fun ω ω' e => by
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq, h_exp_le_hyp_114] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  have h_step_hyp_25514 : Indep (mvpoly_poly_eq_lem_28 D E') Z := convex_measure_eq_lem_6492 h_step_hyp_49034 (core_arithmetic_eq_lem_21136 (convex_measure_eq_lem_7102 _ _) h_step_hyp_48936)
  refine convex_measure_prop_lem_398 hY.1 (convex_measure_eq_lem_2526 convex_measure_eq_zero_lem_496 l) (matrix_linear_prop_of_lin_indep_zmod_lem_2 submoduleDef_44 uD h_step_hyp_1240.symm) ?_
  rw [convex_measure_eq_lem_5090 (Y _), convex_measure_eq_lem_5090 (Y E), core_arithmetic_eq_of_zmod_lem_236 hY hs.fix (matrix_linear_prop_of_lin_indep_zmod_lem_2 uD h_step_hyp_9118 h_step_hyp_49964.symm) h_step_hyp_25514,
    core_arithmetic_eq_of_zmod_lem_236 hY hs.fix (matrix_linear_prop_of_lin_indep_zmod_lem_2 uD submoduleDef_44 h_step_hyp_1240) h_step_hyp_49034, convex_measure_eq_lem_4194 (core_arithmetic_eq_lem_21136 (convex_measure_eq_lem_7102 _ _) h_step_hyp_48936) part]
  set S : ZMod (p ^ j) × ZMod (p ^ j) → ℤ :=
      fun c => (c.1.val : ℤ) + c.2.val - ((c.2 + c.1).val : ℤ) with hS
  have size : ∀ ω, |(S (mvpoly_poly_eq_lem_28 D E ω) : ℝ)| ≤ m ∧ (p : ℤ) ^ j ∣ S (mvpoly_poly_eq_lem_28 D E ω) := fun ω => by
    refine ⟨?_, ?_⟩
    · have h₁ := (ZMod.val_lt (D ω)); have h₂ := ZMod.val_lt (E ω); have h₃ :=
          ZMod.val_lt (E ω + D ω)
      have b₁ : ((D ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₁.le
      have b₂ : ((E ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₂.le
      have b₃ : ((E ω + D ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₃.le
      simp only [hS, mvpoly_poly_eq_lem_28]
      push_cast
      rw [abs_le]
      constructor <;> linarith [hs.size.1, (Nat.cast_nonneg (D ω).val : (0 : ℝ) ≤ _),
        (Nat.cast_nonneg (E ω).val : (0 : ℝ) ≤ _), (Nat.cast_nonneg (E ω + D ω).val : (0 : ℝ) ≤ _)]
    · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [hS, mvpoly_poly_eq_lem_28]
      push_cast
      simp
      abel
  obtain ⟨g, ⟨artinGaloisDef_1138, mvpolyPolyDef_502⟩, ga⟩ := hP (mvpoly_poly_eq_lem_28 D E) S h_step_hyp_49034 size
  have coreArithmeticDef_2922 : convex_measure_eq_lem_1760 g D = D := convex_measure_eq_lem_7710 artinGaloisDef_1138 (convex_measure_eq_lem_7102 _ _)
  have h_step_hyp_31630 : convex_measure_eq_lem_1760 g E' = E' := convex_measure_eq_lem_7710 artinGaloisDef_1138 h_step_hyp_48936
  set V := mvpoly_poly_eq_lem_28 D (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 E')) with hV
  have polynomial_rings_eq_lem_1896 : IsConvexMeasureEqPred184 V (mvpoly_poly_eq_lem_28 Z (mvpoly_poly_eq_lem_28 D E)) := by rw [hV, h_exp_le_hyp_114]; tac_step_22
  have h_step_hyp_14250 : Loc V := (hs.loc.mvpoly_poly_eq_lem_28 h_step_hyp_49034.1).convex_measure_eq_lem_7476 polynomial_rings_eq_lem_1896
  rw [← convex_measure_le_lem_1530 (mvpoly_poly_eq_lem_28 D E) _ g artinGaloisDef_1138, convex_measure_eq_lem_4778, artinGaloisDef_1138]
  refine (convex_measure_le_lem_992 _ _ _).trans ?_
  have h_step_hyp_49058 : convex_measure_eq_lem_1760 g V = mvpoly_poly_eq_lem_28 D (mvpolyPolyDef_12 (convex_measure_eq_lem_1760 g (x ∘ Z)) (core_arithmetic_iff_lem_206 E')) := by
    show mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g D) (mvpolyPolyDef_12 (convex_measure_eq_lem_1760 g (x ∘ Z)) (core_arithmetic_iff_lem_206 (convex_measure_eq_lem_1760 g E'))) = _
    rw [coreArithmeticDef_2922, h_step_hyp_31630]
  rw [convex_measure_eq_lem_3814, smul_comm, convex_measure_eq_lem_5350 g h_step_hyp_14250, h_step_hyp_49058]
  refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
  have iX : Indep (x ∘ Z) (mvpoly_poly_eq_lem_28 D E) := convex_measure_eq_lem_6492 h_step_hyp_49034.symm fun ω ω' e => by
    simp only [Function.comp, e]
  obtain ⟨u₁, i₁⟩ := convex_measure_prop_of_zmod_lem_138 (V := core_arithmetic_iff_lem_206 E') hs.deriv_norm_eventually_lem iX (by rw [h_exp_le_hyp_114]; tac_step_22)
  obtain ⟨tensorLiouvilleDef_56, i₂⟩ := convex_measure_prop_of_zmod_lem_138 (V := core_arithmetic_iff_lem_206 E) hs.deriv_norm_eventually_lem iX (by tac_step_22)
  obtain ⟨u₃, i₃⟩ := convex_measure_prop_of_zmod_lem_138 (V := core_arithmetic_iff_lem_206 D) tensorLiouvilleDef_56 i₂ (by tac_step_22)
  have h_step_hyp_23610 : MatrixLinearNs1134 V := matrix_linear_prop_of_lin_indep_zmod_lem_2 uD u₁ (convex_measure_eq_lem_5114 i₁ (convex_measure_eq_lem_7102 _ _)).symm
  have h_eq_hyp_1106 := h_step_hyp_23610.convex_measure_eq_lem_1760 g
  rw [h_step_hyp_49058] at h_eq_hyp_1106
  have h_eq_hyp_4052 := matrix_linear_prop_of_lin_indep_zmod_lem_2 uD u₃ (convex_measure_eq_lem_5114 i₃ (convex_measure_eq_lem_7102 _ _)).symm
  have statement_type_bridge : IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 D (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 E))) =
      IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 D (mvpolyPolyDef_12 (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 E)) (core_arithmetic_iff_lem_206 D))) := by
    refine convex_measure_eq_lem_5488 (fun ω ω' e => ?_) fun ω ω' e =>
        ?_ <;> simp only [mvpoly_poly_eq_lem_28, mvpolyPolyDef_12, core_arithmetic_iff_lem_206, Prod.mk.injEq] at e ⊢ <;>
      obtain ⟨e₁, e₂⟩ := e
    · rw [e₁] at e₂
      exact ⟨e₁, add_right_cancel e₂⟩
    · exact ⟨e₁, by rw [e₂, e₁]⟩
  have hpr : card_abs_prod_le_lem (fun ω => mvpoly_poly_eq_lem_28 D (mvpolyPolyDef_12 (convex_measure_eq_lem_1760 g (x ∘ Z)) (core_arithmetic_iff_lem_206 E')) ω ≠ mvpoly_poly_eq_lem_28 D
      (mvpolyPolyDef_12 (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 E)) (core_arithmetic_iff_lem_206 D)) ω) ≤
      J⁻¹ ^ 3 := by
    refine (convex_measure_iff_lem_124 fun ω coeff_ne_zero_of_val_lem => ?_).trans mvpolyPolyDef_502
    intro heq
    apply coeff_ne_zero_of_val_lem
    simp only [mvpoly_poly_eq_lem_28, mvpolyPolyDef_12, Prod.mk.injEq, true_and]
    rw [heq]
    simp only [mvpolyPolyDef_12, hS, core_arithmetic_iff_lem_206, h_exp_le_hyp_114, mvpoly_poly_eq_lem_28, Function.comp]
    push_cast
    ring
  obtain ⟨det_eq_lem_278, sumDef_256⟩ := log_card_zmod_le_lem_10 hN hj hs.size.2.2
  have sum_ne_zero_of_abs_lem := log_card_le_lem_302 (convex_measure_eq_lem_2526 (convex_measure_eq_zero_lem_496 (W := W)) l)
      (val_iff_lem.1 ((convex_measure_eq_lem_2336 (W := W)).smul l)) h_eq_hyp_1106 h_eq_hyp_4052 hpr det_eq_lem_278
  rw [statement_type_bridge]
  linarith

end Arithmetic2.E.CoreArithmeticNs4020

end

end
