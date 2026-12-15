module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs104SuppAbsExists

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (zmod_eq_lem_752 zmod_iff_lem_40 convex_measure_eq_lem_4232)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1282
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {i j n : ℕ}

def IsSurjZmodLePred (h : j ≤ n) : ZMod (p ^ n) →+ ZMod (p ^ j) := AddMonoidHom.mk' (zmodZmodDef p j) (zmod_le_lem_42 h)

theorem surj_zmod_iff_lem (h : j ≤ n) : Function.Surjective (IsSurjZmodLePred (p := p) h) := fun y =>
  (ZMod.ringHom_surjective (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j))) y).imp
    fun x hx => (zmod_eq_lem_752 h x).trans hx

theorem zmod_iff_lem_14 (h : j ≤ n) (x : ZMod (p ^ n)) :
    IsSurjZmodLePred h x = 0 ↔ (p : ZMod (p ^ n)) ^ j ∣ x := by
  rw [← map_zero (IsSurjZmodLePred (p := p) h)]; exact (zmod_iff_lem_40 h x 0).trans (by rw [sub_zero])

theorem zmod_eq_lem_114 (h : j ≤ n) (m : ℕ) : zmodZmodDef p j (m : ZMod (p ^ n)) = m := by
  rw [zmod_eq_lem_752 h, map_natCast]

variable {E E' : towerBound → ZMod (p ^ n)}

theorem convex_measure_le_lem_882 (h : j ≤ n) (hE : MatrixLinearNs1134 E) : MatrixLinearNs1134 (zmodZmodDef p j ∘ E) := hE.comp (inj_zmod_eq_lem_18 h)

theorem zmod_le_lem_34 (h : i ≤ n) (h' : j ≤ n) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (zmodZmodDef p i ∘ E) (zmodZmodDef p j ∘ E')) := by
  obtain ⟨h1, h2, h3⟩ := convex_measure_iff_lem_102.1 hE
  exact convex_measure_iff_lem_102.2 ⟨h1.comp (inj_zmod_eq_lem_18 h), h2.comp (inj_zmod_eq_lem_18 h'),
    h3.mono (fun _ _ e => congrArg (zmodZmodDef p i) e) fun _ _ e => congrArg (zmodZmodDef p j) e⟩

theorem convex_measure_eq_of_zmod_lem_2 (h : j ≤ n) (E E' : towerBound → ZMod (p ^ n)) :
    (zmodZmodDef p j ∘ fun ω => E ω + E' ω) = fun ω => (zmodZmodDef p j ∘ E) ω + (zmodZmodDef p j ∘ E') ω :=
  funext fun _ => zmod_le_lem_42 h _ _

theorem zmod_eq_lem_1042 (h : j ≤ n) (E E' : towerBound → ZMod (p ^ n)) :
    (zmodZmodDef p j ∘ fun ω => E ω + (p : ZMod (p ^ n)) * E' ω) =
      fun ω => (zmodZmodDef p j ∘ E) ω + (p : ZMod (p ^ j)) * (zmodZmodDef p j ∘ E') ω := by
  funext ω; simp [zmod_le_lem_42 h, zmod_le_lem_74 h, zmod_eq_lem_114 h]

variable {x y : ConvexMeasureNs1340 W j}

theorem core_arithmetic_eq_lem_5634 (h : i ≤ j) (h' : j ≤ n) (x : ConvexMeasureNs1340 W i) : (x.up j).up n = x.up n :=
  funext fun _ => congrArg x (funext fun _ => zmod_iff_lem_56 h h' _)

theorem convex_measure_le_of_zmod_lem_160 (h : j ≤ n) (x : ConvexMeasureNs1340 W j) (e : ∀ ω, (p : ZMod (p ^ n)) ^ j ∣ E ω - E' ω) :
    x.up n E = x.up n E' :=
  congrArg x (funext fun ω => (zmod_iff_lem_40 h _ _).2 (e ω))

theorem convex_measure_le_lem_4338 (h : j ≤ n) (hx : ConvexMeasureStruct116 x) : ConvexMeasureStruct116 (x.up n) :=
  ⟨hx.eqv.comp (inj_zmod_eq_lem_18 h), fun _ hE => hx.coreArithmeticDef_824 _ (convex_measure_le_lem_882 h hE)⟩

theorem core_arithmetic_le_lem_6642 (h : j ≤ n) (le : Le x y) : Le (x.up n) (y.up n) := fun E E' hE => by
  simp only [ConvexMeasureNs1340.up]; rw [convex_measure_eq_of_zmod_lem_2 h]; exact le _ _ (zmod_le_lem_34 h h hE)

theorem convex_measure_eq_of_zmod_lem_180 (h : j ≤ n) (hx : ∀ (β : (ZMod (p ^ j))ˣ) E, MatrixLinearNs1134 E → x (fun ω => β * E ω) = x E)
    (β : (ZMod (p ^ n))ˣ) (hE : MatrixLinearNs1134 E) : x.up n (fun ω => β * E ω) = x.up n E := by
  obtain ⟨u, hu⟩ := zmod_iff_lem_34 h β.isUnit
  simp only [ConvexMeasureNs1340.up]; rw [← hx u _ (convex_measure_le_lem_882 h hE)]
  exact congrArg x (funext fun _ => by simp [zmod_le_lem_74 h, hu])

theorem convex_measure_eq_lem_2878 (h : j ≤ n)
    (hx : ∀ L L', MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L') → x (fun ω => L ω + p * L' ω) ⊞₂ y L' = x L ⊞₂ y L')
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) :
    x.up n (fun ω => E ω + p * E' ω) ⊞₂ y.up n E' = x.up n E ⊞₂ y.up n E' := by
  simp only [ConvexMeasureNs1340.up]; rw [zmod_eq_lem_1042 h]; exact hx _ _ (zmod_le_lem_34 h h hE)

theorem convex_measure_eq_of_zmod_lem_440 (h : j ≤ n) (x y : ConvexMeasureNs1340 W j) (E₁ E₂ : towerBound → ZMod (p ^ n)) :
    convexMeasureDef_462 (x.up n) (y.up n) E₁ E₂ = convexMeasureDef_462 x y (zmodZmodDef p j ∘ E₁) (zmodZmodDef p j ∘ E₂) := by
  funext s
  cases s <;> simp only [convexMeasureDef_462, absZmodDef_14, absZmodDef_26, ConvexMeasureNs1340.up]
  congr 2; funext ω; simp only [Function.comp_apply, zmod_le_lem_42 h, zmod_le_lem_74 h, zmod_eq_lem_114 h]

variable [W.IsDense]

theorem convex_measure_eq_lem_1050 (h : j ≤ n) (hx : Eqv x) {ϱ : ℝ≥0} (le : Le x fun E => ϱ • IsMvpolyPolyIdealEqZeroPred12 W E) :
    Le (x.up n) fun E => ϱ • IsMvpolyPolyIdealEqZeroPred12 W E := fun E E' hE => by
  obtain ⟨h1, -, h3⟩ := convex_measure_iff_lem_102.1 hE
  simp only [ConvexMeasureNs1340.up]; rw [convex_measure_eq_of_zmod_lem_2 h]
  exact convex_measure_eq_lem_4232 hx le (h1.comp (inj_zmod_eq_lem_18 h))
    (h3.mono (fun _ _ e => congrArg (zmodZmodDef p j) e) fun _ _ e => e) (zmodZmodDef p j)

theorem convex_measure_eq_lem_218 (h : j ≤ n) (hx : Eqv x) (le : Le x (IsMvpolyPolyIdealEqZeroPred12 W)) : Le (x.up n) (IsMvpolyPolyIdealEqZeroPred12 W) := by
  simpa using convex_measure_eq_lem_1050 h hx (ϱ := 1) (by simpa using le)

theorem convex_measure_eq_lem_1142 (h : j ≤ n) (hy : Eqv y) (c : ℝ≥0) (hE : MatrixLinearNs1134 E) :
    exp_le_of_measurable_lem W c (y.up n) E = exp_le_of_measurable_lem W c y (zmodZmodDef p j ∘ E) :=
  convex_measure_eq_of_surj_lem_6 (φ := IsSurjZmodLePred h) (surj_zmod_iff_lem h) hy c hE

theorem convex_measure_eq_lem_4598 {D : ConvexMeasureNs90 W} {η l : ℝ} (h : ConvexMeasureNs1122 p η l) {G : ConvexMeasureNs1340 W j}
    (hG : CoreArithmeticNs3170 D η l j G) (hn : j + 1 ≤ n) {c ϱ : ℝ≥0} (h_lt_hyp_82 : c ≤ ϱ) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) :
    absDef_484 E (c • IsMvpolyPolyIdealEqZeroPred12 W (fun ω => E ω + p * E' ω) ⊞₂ ϱ • G.up n E') = c • (convexMeasureDef_394 G).up n E := by
  have hj := Nat.le_of_succ_le hn
  refine (convex_measure_eq_of_surj_lem_4 (φ := IsSurjZmodLePred hn) (surj_zmod_iff_lem hn) (χ := IsSurjZmodLePred hj)
    (surj_zmod_iff_lem hj) (μ := AddMonoidHom.mulLeft (p : ZMod (p ^ n)))
    (fun x hx => (zmod_iff_lem_14 hn _).2 ?_) (fun y hy => ?_) hE c
    ((hG.convex_measure_eq_lem_1910.eqv.smul ϱ).polynomial_rings_exists_lem (convex_measure_le_lem_882 hj hE.snd))).trans ?_
  · rw [pow_succ']; exact mul_dvd_mul_left _ ((zmod_iff_lem_14 hj x).1 hx)
  · obtain ⟨k, hk⟩ := (zmod_iff_lem_14 hn y).1 hy
    exact ⟨_ * k, (zmod_iff_lem_14 hj _).2 (dvd_mul_right _ _), by simp [hk, pow_succ', mul_assoc]⟩
  · convert hG.convex_measure_eq_of_zmod_lem_64 h h_lt_hyp_82 (zmod_le_lem_34 hn hj hE) using 5
    · rfl
    · funext ω
      show zmodZmodDef p (j + 1) (E ω + (p : ZMod (p ^ n)) * E' ω) = _
      rw [Function.comp_apply, Function.comp_apply, ← zmod_iff_lem_56 (Nat.le_succ j) hn (E' ω), sum_zmod_exists_lem,
        zmod_le_lem_42 hn, zmod_le_lem_74 hn, zmod_eq_lem_114 hn]
    · rfl

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1282
