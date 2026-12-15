module

public import Proofs.ConvexMeasure.ConvexMeasureNs1282SuppAbsExists

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1282
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {i j n : ℕ}

def IsSurjZmodLePred (h : j ≤ n) : ZMod (p ^ n) →+ ZMod (p ^ j) := AddMonoidHom.mk' (zmodZmodDef p j) (zmod_le_lem_42 h)
theorem surj_zmod_iff_lem (h : j ≤ n) : Function.Surjective (IsSurjZmodLePred (p := p) h) := fun y =>
  (ZMod.castHom_surjective (pow_dvd_pow p h) y).imp fun x hx => (zmod_eq_lem_752 h x).trans hx
theorem zmod_iff_lem_14 (h : j ≤ n) (x : ZMod (p ^ n)) : IsSurjZmodLePred h x = 0 ↔ (p : ZMod (p ^ n)) ^ j ∣ x := by
  rw [← map_zero (IsSurjZmodLePred h), ← sub_zero x, ← zmod_iff_lem_40 h, sub_zero]
  rfl
theorem zmod_eq_lem_114 (h : j ≤ n) (m : ℕ) : zmodZmodDef p j (m : ZMod (p ^ n)) = m := by rw [zmod_eq_lem_752 h, map_natCast]

variable {E E' : towerBound → ZMod (p ^ n)}
theorem convex_measure_le_lem_882 (h : j ≤ n) (hE : MatrixLinearNs1134 E) : MatrixLinearNs1134 (zmodZmodDef p j ∘ E) := hE.comp (inj_zmod_eq_lem_18 h)
theorem zmod_le_lem_34 (h : i ≤ n) (h' : j ≤ n) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (zmodZmodDef p i ∘ E) (zmodZmodDef p j ∘ E')) :=
  convex_measure_iff_lem_102.2 ⟨convex_measure_le_lem_882 h hE.computable_eq_lem_10, convex_measure_le_lem_882 h' hE.snd,
    hE.mvpoly_poly_val_le_lem.mono (fun _ _ => congrArg _) fun _ _ => congrArg _⟩
theorem convex_measure_eq_of_zmod_lem_2 (h : j ≤ n) (E E' : towerBound → ZMod (p ^ n)) :
    (zmodZmodDef p j ∘ fun ω => E ω + E' ω) = fun ω => (zmodZmodDef p j ∘ E) ω + (zmodZmodDef p j ∘ E') ω := funext fun _ => zmod_le_lem_42 h _ _
theorem zmod_eq_lem_1042 (h : j ≤ n) (E E' : towerBound → ZMod (p ^ n)) :
    (zmodZmodDef p j ∘ fun ω => E ω + (p : ZMod (p ^ n)) * E' ω) =
      fun ω => (zmodZmodDef p j ∘ E) ω + (p : ZMod (p ^ j)) * (zmodZmodDef p j ∘ E') ω :=
  funext fun _ => by simp only [Function.comp_apply, zmod_le_lem_42 h, zmod_le_lem_74 h, zmod_eq_lem_114 h]

variable {x y : ConvexMeasureNs1340 W j}
theorem core_arithmetic_eq_lem_5634 (h : i ≤ j) (h' : j ≤ n) (x : ConvexMeasureNs1340 W i) : (x.up j).up n = x.up n :=
  funext fun _ => congrArg x (funext fun _ => zmod_iff_lem_56 h h' _)
theorem convex_measure_le_of_zmod_lem_160 (h : j ≤ n) (x : ConvexMeasureNs1340 W j) (e : ∀ ω, (p : ZMod (p ^ n)) ^ j ∣ E ω - E' ω) : x.up n E = x.up n E' :=
  congrArg x (funext fun ω => (zmod_iff_lem_40 h _ _).2 (e ω))
theorem convex_measure_le_lem_4338 (h : j ≤ n) (hx : ConvexMeasureStruct116 x) : ConvexMeasureStruct116 (x.up n) :=
  ⟨hx.eqv.comp (inj_zmod_eq_lem_18 h), fun _ hE => hx.coreArithmeticDef_824 _ (convex_measure_le_lem_882 h hE)⟩
theorem core_arithmetic_le_lem_6642 (h : j ≤ n) (le : Le x y) : Le (x.up n) (y.up n) := fun E E' hE => by
  rw [ConvexMeasureNs1340.up, convex_measure_eq_of_zmod_lem_2 h]
  exact le _ _ (zmod_le_lem_34 h h hE)
theorem convex_measure_eq_of_zmod_lem_180 (h : j ≤ n) (hx : ∀ (β : (ZMod (p ^ j))ˣ) E, MatrixLinearNs1134 E → x (fun ω => β * E ω) = x E)
    (β : (ZMod (p ^ n))ˣ) (hE : MatrixLinearNs1134 E) : x.up n (fun ω => β * E ω) = x.up n E := by
  obtain ⟨β', hβ⟩ := zmod_iff_lem_34 h β.isUnit
  simpa only [ConvexMeasureNs1340.up, Function.comp_def, zmod_le_lem_74 h, hβ] using hx β' _ (convex_measure_le_lem_882 h hE)
theorem convex_measure_eq_lem_2878 (h : j ≤ n)
    (hx : ∀ L L', MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L') → x (fun ω => L ω + p * L' ω) ⊞₂ y L' = x L ⊞₂ y L') (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) :
    x.up n (fun ω => E ω + p * E' ω) ⊞₂ y.up n E' = x.up n E ⊞₂ y.up n E' := by
  rw [ConvexMeasureNs1340.up, zmod_eq_lem_1042 h]
  exact hx _ _ (zmod_le_lem_34 h h hE)
theorem convex_measure_eq_of_zmod_lem_440 (h : j ≤ n) (x y : ConvexMeasureNs1340 W j) (E₁ E₂ : towerBound → ZMod (p ^ n)) :
    convexMeasureDef_462 (x.up n) (y.up n) E₁ E₂ = convexMeasureDef_462 x y (zmodZmodDef p j ∘ E₁) (zmodZmodDef p j ∘ E₂) := funext fun s => by
  induction s using OnePoint.rec with
  | infty => rfl
  | coe s =>
    refine congrArg (x · ⊞₂ _) (funext fun ω => ?_)
    simp only [absZmodDef_14, Function.comp_apply, zmod_le_lem_42 h, zmod_le_lem_74 h, zmod_eq_lem_114 h]

variable [W.IsDense]
theorem convex_measure_eq_lem_1050 (h : j ≤ n) (hx : Eqv x) {ϱ : ℝ≥0} (le : Le x fun E => ϱ • IsMvpolyPolyIdealEqZeroPred12 W E) :
    Le (x.up n) fun E => ϱ • IsMvpolyPolyIdealEqZeroPred12 W E := fun E E' hE => by
  rw [ConvexMeasureNs1340.up, convex_measure_eq_of_zmod_lem_2 h]
  exact convex_measure_eq_lem_4232 hx le (convex_measure_le_lem_882 h hE.computable_eq_lem_10) (hE.mvpoly_poly_val_le_lem.mono (fun _ _ => congrArg _) fun _ _ e => e) (zmodZmodDef p j)
theorem convex_measure_eq_lem_218 (h : j ≤ n) (hx : Eqv x) (le : Le x (IsMvpolyPolyIdealEqZeroPred12 W)) : Le (x.up n) (IsMvpolyPolyIdealEqZeroPred12 W) := by
  simpa only [one_smul] using convex_measure_eq_lem_1050 h hx (ϱ := 1) (by simpa only [one_smul] using le)
theorem convex_measure_eq_lem_1142 (h : j ≤ n) (hy : Eqv y) (c : ℝ≥0) (hE : MatrixLinearNs1134 E) :
    exp_le_of_measurable_lem W c (y.up n) E = exp_le_of_measurable_lem W c y (zmodZmodDef p j ∘ E) :=
  convex_measure_eq_of_surj_lem_6 (surj_zmod_iff_lem h) hy c hE
theorem convex_measure_eq_lem_4598 {D : ConvexMeasureNs90 W} {η l : ℝ} (h : ConvexMeasureNs1122 p η l) {G : ConvexMeasureNs1340 W j} (hG : CoreArithmeticNs3170 D η l j G) (hn : j + 1 ≤ n)
    {c ϱ : ℝ≥0} (h_lt_hyp_82 : c ≤ ϱ) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) :
    absDef_484 E (c • IsMvpolyPolyIdealEqZeroPred12 W (fun ω => E ω + p * E' ω) ⊞₂ ϱ • G.up n E') = c • (convexMeasureDef_394 G).up n E := by
  have hj := j.le_succ.trans hn
  have u := zmod_le_lem_34 hn hj hE
  have maps : ∀ x, IsSurjZmodLePred hj x = 0 → IsSurjZmodLePred hn (AddMonoidHom.mulLeft (p : ZMod (p ^ n)) x) = 0 := fun x hx => by
    rw [zmod_iff_lem_14] at hx ⊢
    rw [pow_succ']
    exact mul_dvd_mul_left _ hx
  have combinatorics_graph_eq_lem_462 : ∀ y, IsSurjZmodLePred hn y = 0 → ∃ x, IsSurjZmodLePred hj x = 0 ∧ AddMonoidHom.mulLeft (p : ZMod (p ^ n)) x = y :=
    fun y hy => by
      obtain ⟨t, rfl⟩ := (zmod_iff_lem_14 hn y).1 hy
      exact ⟨p ^ j * t, (zmod_iff_lem_14 hj _).2 (dvd_mul_right _ _), by rw [pow_succ', mul_assoc]; rfl⟩
  have fix : ConvexMeasureConeNs2 (IsSurjZmodLePred hj ∘ E') (ϱ • G.up n E') := (closed_abs_eq_lem_2 _).1.smul ϱ _ (hG.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem u.snd)
  have low : (fun ω => IsSurjZmodLePred hn (E ω + AddMonoidHom.mulLeft (p : ZMod (p ^ n)) (E' ω))) =
      fun ω => (zmodZmodDef p (j + 1) ∘ E) ω + up p j ((zmodZmodDef p j ∘ E') ω) := funext fun ω => by
    rw [Function.comp_apply, Function.comp_apply, ← zmod_iff_lem_56 j.le_succ hn, sum_zmod_exists_lem]
    exact congrFun (zmod_eq_lem_1042 hn E E') ω
  have drop := convex_measure_eq_of_surj_lem_4 (surj_zmod_iff_lem hn) (surj_zmod_iff_lem hj) maps combinatorics_graph_eq_lem_462 hE c fix
  rw [low] at drop
  exact drop.trans (hG.convex_measure_eq_of_zmod_lem_64 h h_lt_hyp_82 u)

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1282
