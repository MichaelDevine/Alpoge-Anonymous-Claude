import Proofs.PolynomialRings.EffectiveAbcEnginePrimeZmodExists
import Proofs.ConvexMeasure.ConvexMeasureNs1770ModMeasurableDisjointIff
import Proofs.MatrixLinear.MatrixLinearPolyNs4PolyMatrixLinear668
import Proofs.CoreArithmetic.ConvexMeasureNs2020ElementsCoreArithmeticLe
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrix76
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart27

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.EffectiveAbcEngine
open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs826 PlacedTensorLiouville.CoreArithmeticNs170 PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {Ω : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)} {κ : ℝ}

private theorem matrix_linear_le_of_matrix_det_lem_30 (X : CoreArithmeticNs1034 p Ω j κ) {E F : Set (ConvexMeasureSitesNs B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : E ⊆ F) : X.C.cell E ≤ X.C.cell F :=
  X.C.convex_measure_le_of_measurable_lem_48 hE hF h.eventuallyLE

private theorem convex_measure_le_of_measurable_lem_54 (X : CoreArithmeticNs1034 p Ω j κ) (P : ConvexMeasureNs1122) {E F : Set (ConvexMeasureSitesNs B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : E ∩ P.PolynomialRingsNs1660 ⊆ F) : X.mvpoly_poly_eq_lem_4 P (X.C.cell E) ≤ X.mvpoly_poly_eq_lem_4 P (X.C.cell F) := by
  have hM : MeasurableSet (P.CoreArithmeticNs918 : Set (ConvexMeasureSitesNs B)) := P.measurable_eq_lem_112
  have hK := hM.diff P.measurable_abs_lt_lem
  rw [MatrixLinearPolyNs4.matrix_linear_iff_lem_606, CoreArithmeticNs1034.M, CoreArithmeticNs1034.CoreArithmeticNs98, ← X.C.measurable_eq_fld _ _ hE hM,
    ← X.C.measurable_eq_fld _ _ hF hM, ← X.C.measurable_eq_fld_2 _ _ (hF.inter hM) hK]
  refine matrix_linear_le_of_matrix_det_lem_30 X (hE.inter hM) ((hF.inter hM).union hK) fun ω hω => ?_
  by_cases hR : ω ∈ P.PolynomialRingsNs1660
  exacts [Or.inl ⟨h ⟨hω.1, hR⟩, hω.2⟩, Or.inr ⟨hω.2, hR⟩]

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem measurable_abs_exists_lem_2 [Finite B] (P : ConvexMeasureNs1122) (D : ℕ) (H : Set (B → ℕ)) :
    MeasurableSet {ω : ConvexMeasureSitesNs B | ∃ h ∈ H, ∀ β, CoreArithmeticNs1034.matrix_linear_eq_of_finrank_lem (p := p) P D ω β = h β} := by
  have m : Measurable (CoreArithmeticNs1034.matrix_linear_eq_of_finrank_lem (p := p) P D : ConvexMeasureSitesNs B → B → ℤ) :=
    Measurable.of_eval fun β => (((measurable_pi_apply β).fst).mul_const _).floor.const_sub _
  exact m (MeasurableSet.of_discrete (s := {k | ∃ h ∈ H, ∀ β, k β = (h β : ℤ)}))

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem convex_measure_prop_lem_1444 (P : ConvexMeasureNs1122) (D : ℕ) {ω : ConvexMeasureSitesNs B} (hω : ω ∈ P.PolynomialRingsNs1660) :
    ∃ h : B → ℕ, ∀ β, CoreArithmeticNs1034.matrix_linear_eq_of_finrank_lem (p := p) P D ω β = h β := by
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ D := by positivity
  refine ⟨fun β => (CoreArithmeticNs1034.matrix_linear_eq_of_finrank_lem (p := p) P D ω β).toNat, fun β => ?_⟩
  have core_arithmetic_eq_lem_15176 := hω.1 β
  have hx := hω.2 β
  simp only [polynomial_rings_eq_lem_2610] at core_arithmetic_eq_lem_15176
  have : ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [core_arithmetic_eq_lem_15176.2, hx.1]) hq)
  simp only [CoreArithmeticNs1034.matrix_linear_eq_of_finrank_lem]
  omega

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem convex_measure_prop_lem_210 (P : ConvexMeasureNs1122) (D : ℕ) {ω : ConvexMeasureSitesNs B} {β : B} {h : ℕ}
    (e : CoreArithmeticNs1034.matrix_linear_eq_of_finrank_lem (p := p) P D ω β = h) : |P.y ω β * (p : ℝ) ^ D - h| < 1 := by
  have e' : ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ : ℝ) - ⌊(ω β).1 * (p : ℝ) ^ D⌋) = h := by
    simpa only [CoreArithmeticNs1034.matrix_linear_eq_of_finrank_lem, Int.cast_sub, Int.cast_natCast] using congrArg ((↑) : ℤ → ℝ) e
  rw [← e', ConvexMeasureNs1122.y, sub_mul, abs_lt]
  constructor <;> linarith [Int.floor_le ((P.A + P.Δ) * (p : ℝ) ^ D),
    Int.lt_floor_add_one ((P.A + P.Δ) * (p : ℝ) ^ D), Int.floor_le ((ω β).1 * (p : ℝ) ^ D),
    Int.lt_floor_add_one ((ω β).1 * (p : ℝ) ^ D)]

omit [Fintype B] [DecidableEq B] in
private theorem convex_measure_le_lem_4154 (D : ℕ) {d : B → ℕ} {β : B} {h c : ℕ}
    (l : h * p ^ j β ≤ d β + c * p ^ j β) :
    (h : ℝ) ≤ MatrixLinearNs1650.ConvexMeasureNs1770.IsConvexMeasureLePred102 p j D d β * (p : ℝ) ^ D + c := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e : (MatrixLinearNs1650.ConvexMeasureNs1770.IsConvexMeasureLePred102 p j D d β * (p : ℝ) ^ D + c) * (p : ℝ) ^ j β =
      d β + c * (p : ℝ) ^ j β := by
    rw [MatrixLinearNs1650.ConvexMeasureNs1770.IsConvexMeasureLePred102, pow_add]
    field_simp
  refine le_of_mul_le_mul_right ?_ (pow_pos hp (j β))
  rw [e]
  exact_mod_cast l

omit [Fintype B] [DecidableEq B] in
private theorem convex_measure_prop_lem_1278 (P : ConvexMeasureNs1122) {D s : ℕ} (hs : s ≤ p ^ D) {ω : ConvexMeasureSitesNs B} {β : B} {h : ℕ}
    {d : B → ℕ} (e : CoreArithmeticNs1034.matrix_linear_eq_of_finrank_lem (p := p) P D ω β = h)
    (l : h * p ^ j β ≤ d β + s ∧ d β ≤ h * p ^ j β + s) :
    |P.y ω β - MatrixLinearNs1650.ConvexMeasureNs1770.IsConvexMeasureLePred102 p j D d β| ≤ 2 := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have hq : (1 : ℝ) ≤ (p : ℝ) ^ D := one_le_pow₀ hp
  have hj : (0 : ℝ) < (p : ℝ) ^ j β := by positivity
  have hs' : (s : ℝ) ≤ (p : ℝ) ^ D := by exact_mod_cast hs
  have low : (h : ℝ) ≤ MatrixLinearNs1650.ConvexMeasureNs1770.IsConvexMeasureLePred102 p j D d β * (p : ℝ) ^ D + s :=
    convex_measure_le_lem_4154 D (l.1.trans (Nat.add_le_add_left
      (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _)) _))
  have high : MatrixLinearNs1650.ConvexMeasureNs1770.IsConvexMeasureLePred102 p j D d β * (p : ℝ) ^ D ≤ h + (p : ℝ) ^ D := by
    have e : MatrixLinearNs1650.ConvexMeasureNs1770.IsConvexMeasureLePred102 p j D d β * (p : ℝ) ^ D * (p : ℝ) ^ j β = d β := by
      rw [MatrixLinearNs1650.ConvexMeasureNs1770.IsConvexMeasureLePred102, pow_add]
      field_simp
    refine le_of_mul_le_mul_right ?_ hj
    rw [e]
    have : d β ≤ (h + p ^ D) * p ^ j β :=
      l.2.trans (add_mul h _ _ ▸ Nat.add_le_add_left
        (hs.trans (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _))) _)
    exact_mod_cast this
  have := abs_lt.1 (convex_measure_prop_lem_210 P D e)
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le hq) <;>
    nlinarith [this.1, this.2]

namespace ConvexMeasureModuleNs
variable {M : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)} {c s : ℕ} {w : CoreArithmeticNs106 M j c} {η : ℝ} (g : ConvexMeasureModuleNs w s η)

omit [Fintype B] in
private theorem mono_eq_lem_2 : Monotone g.lift := fun S S' h => by
  rw [← inf_eq_left, ← g.lift_inf, inf_eq_left.2 h]

omit [Fintype B] in
private theorem convex_measure_eq_lem_102 : g.lift ⊥ = ⊥ :=
  CoreArithmeticExtendNs4.convex_measure_le_lem_4276 (L := g.N.Sub Unit) (((g.length ⊥).2).trans_eq (by rw [convex_measure_eq_zero_lem_754, mul_zero]))
end ConvexMeasureModuleNs

private theorem convex_measure_le_lem_1382 (X : CoreArithmeticNs1034 p Ω j κ) (P : ConvexMeasureNs1122) (S : Ω.Sub Unit) : matrixLinearDef_900 (X.mvpoly_poly_eq_lem_4 P S) ≤ 1 := by
  have top : matrixLinearDef_900 (⊤ : Ω.Sub Unit) = 1 := by
    rw [← X.C.prop_fld_1436, ← convex_measure_eq_lem_1920, X.C.measurable_eq_fld_4 _ .univ, X.law, probReal_univ]
  have h₁ : matrixLinearDef_900 (S ⊓ X.M P) ≤ matrixLinearDef_900 (⊤ : Ω.Sub Unit) := tendsto_mono_exists_lem_2.monotone le_top
  have h₂ : 0 ≤ matrixLinearDef_900 (S ⊓ X.CoreArithmeticNs98 P) := ENNReal.toReal_nonneg
  rw [MatrixLinearPolyNs4.tensor_liouville_eq_lem_782]
  linarith

private theorem abs_sum_exists_lem_8 (T : Finset B) (ω : ConvexMeasureSitesNs B) : matrix_linear_prop_of_mvpoly_poly_lem_16 (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0 ω = ∑ β ∈ T, (ω β).1 := by
  simp [matrix_linear_prop_of_mvpoly_poly_lem_16, polynomial_rings_prop_of_mvpoly_poly_lem_412, apply_ite ((↑) : ℝ≥0 → ℝ), ite_mul]

section Module
variable {X : CoreArithmeticNs1034 p Ω j κ} {P : ConvexMeasureNs1122} {D c s : ℕ} {η : ℝ} {w : CoreArithmeticNs106 (X.CoreArithmeticNs1920 P) j (c + 1)}
  (g : ConvexMeasureModuleNs w s η)
  (hw : ∀ H : Set (B → ℕ),
    w.G.core_arithmetic_prop_lem_12 H = X.mvpoly_poly_eq_lem_4 P (X.C.cell {ω | ∃ h ∈ H, ∀ β, CoreArithmeticNs1034.matrix_linear_eq_of_finrank_lem (p := p) P D ω β = h β}))

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem measurable_abs_le_lem_4 [Finite B] (d : B → ℕ) :
    MeasurableSet (P.PolynomialRingsNs1660 ∩ {ω : ConvexMeasureSitesNs B | ∀ β, |P.y ω β - MatrixLinearNs1650.ConvexMeasureNs1770.IsConvexMeasureLePred102 p j D d β| ≤ 2}) := by
  have := Fintype.ofFinite B
  refine P.measurable_abs_lt_lem.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β =>
    measurableSet_le (((measurable_pi_apply β).comp P.measurable_eq_lem_226).sub_const _).abs
      measurable_const

include hw

private theorem convex_measure_prop_of_measurable_abs_lem_4 {H : Set (B → ℕ)} {F : Set (ConvexMeasureSitesNs B)} (hF : MeasurableSet F)
    (h : {ω | ∃ h ∈ H, ∀ β, CoreArithmeticNs1034.matrix_linear_eq_of_finrank_lem (p := p) P D ω β = h β} ∩ P.PolynomialRingsNs1660 ⊆ F) :
    w.G.core_arithmetic_prop_lem_12 H ≤ X.mvpoly_poly_eq_lem_4 P (X.C.cell F) :=
  (hw H).trans_le (convex_measure_le_of_measurable_lem_54 X P (measurable_abs_exists_lem_2 P D H) hF h)

private theorem abs_le_lem_46 (hs : s ≤ p ^ D) (d : B → ℕ) :
    g.a.G.core_arithmetic_prop_lem_12 {d} ≤
      g.lift (X.mvpoly_poly_eq_lem_4 P (X.C.cell
        (P.PolynomialRingsNs1660 ∩ {ω | ∀ β, |P.y ω β - MatrixLinearNs1650.ConvexMeasureNs1770.IsConvexMeasureLePred102 p j D d β| ≤ 2}))) := by
  refine (g.le_lift d).trans (g.mono_eq_lem_2 (convex_measure_prop_of_measurable_abs_lem_4 hw (measurable_abs_le_lem_4 d) ?_))
  rintro ω ⟨⟨h, hh, e⟩, hω⟩
  exact ⟨hω, fun β => convex_measure_prop_lem_1278 P hs (e β) (hh β)⟩

private theorem abs_exists_of_measurable_lem_2 (hs : s ≤ p ^ D) (E : Set (ConvexMeasureSitesNs B)) (hE : MeasurableSet E) :
    g.lift (X.mvpoly_poly_eq_lem_4 P (X.C.cell E)) ≤
      g.a.G.core_arithmetic_prop_lem_12 {d | ∃ ω ∈ E ∩ P.PolynomialRingsNs1660, ∀ β, |P.y ω β - MatrixLinearNs1650.ConvexMeasureNs1770.IsConvexMeasureLePred102 p j D d β| ≤ 2} := by
  have cover : X.mvpoly_poly_eq_lem_4 P (X.C.cell E) ≤
      w.G.core_arithmetic_prop_lem_12 {h | ∃ ω ∈ E ∩ P.PolynomialRingsNs1660, ∀ β, CoreArithmeticNs1034.matrix_linear_eq_of_finrank_lem (p := p) P D ω β = h β} := by
    rw [hw]
    refine convex_measure_le_of_measurable_lem_54 X P hE (measurable_abs_exists_lem_2 P D _) fun ω hω => ?_
    obtain ⟨h, e⟩ := convex_measure_prop_lem_1444 (p := p) P D hω.2
    exact ⟨h, ⟨ω, hω, e⟩, e⟩
  refine (g.mono_eq_lem_2 cover).trans ((g.lift_le _).trans (g.a.G.matrix_linear_eq_zero_lem_30 ?_))
  rintro d ⟨h, ⟨ω, hω, e⟩, hd⟩ -
  exact ⟨ω, hω, fun β => convex_measure_prop_lem_1278 P hs (e β) (hd β)⟩

private theorem convex_measure_le_lem_3562 (hs : s ≤ p ^ D) (d : B → ℕ) (hd : g.a.G.π d ≠ 0) (β : B) :
    MatrixLinearNs1650.ConvexMeasureNs1770.IsConvexMeasureLePred102 p j D d β ≤ P.R + P.Δ + 2 := by
  by_contra! hβ
  have empty : P.PolynomialRingsNs1660 ∩ {ω : ConvexMeasureSitesNs B | ∀ β, |P.y ω β - MatrixLinearNs1650.ConvexMeasureNs1770.IsConvexMeasureLePred102 p j D d β| ≤ 2} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω ⟨hω, sum_ne_zero_of_abs_lem⟩ => ?_
    have h₁ := (abs_le.1 (sum_ne_zero_of_abs_lem β)).1
    have h₂ := (hω.1 β).1
    simp only [ConvexMeasureNs1122.y, polynomial_rings_eq_lem_2610] at h₁ h₂
    linarith [(hω.2 β).2]
  have := abs_le_lem_46 g hw hs d
  rw [empty, X.C.measurable_le_lem_26, CoreArithmeticNs1034.mvpoly_poly_eq_lem_4, convex_measure_eq_lem_3434, ConvexMeasureModuleNs.convex_measure_eq_lem_102, le_bot_iff, MatrixLinearNs1280.core_arithmetic_prop_lem_12,
    MatrixLinearNs1280.supp_eq_lem_60, ConvexMeasureNs2020.core_arithmetic_iff_lem_976] at this
  exact hd this

private theorem convex_measure_le_of_sum_lem_38 (u : ConvexMeasureModNs2 X D c) (hs : s + 1 ≤ p ^ D) (hc : c ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.mvpoly_poly_eq_lem_4 P S).matrixLinearDef_58 (w.U ξ).1 = X.mvpoly_poly_eq_lem_4 P (S.matrixLinearDef_58 (u.U ξ).1))
    (z : B → ℤ) (T : Finset B) (d : B → ℕ) (a : ℝ)
    (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - MatrixLinearNs1650.ConvexMeasureNs1770.IsConvexMeasureLePred102 p j D d β)) :
    (g.a.G.core_arithmetic_prop_lem_12 {d}).matrixLinearDef_58 (coreArithmeticDef_584 g.a.T (MatrixLinearNs1650.WittSubspaceNs1048.wittDef_82 p (CoreArithmeticNs2718 p) z)) ≤
      g.lift (X.mvpoly_poly_eq_lem_4 P (X.Y z (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0 a)) := by
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have hs' : (s : ℝ) + 1 ≤ (p : ℝ) ^ D := by exact_mod_cast hs
  have hc' : (c : ℝ) ≤ (p : ℝ) ^ D := by exact_mod_cast hc
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have : X.Y z (polynomial_rings_prop_of_mvpoly_poly_lem_412 ∅) 0 a = ⊤ := by
      rw [X.fix z _ _ a fun β => by simp [polynomial_rings_prop_of_mvpoly_poly_lem_412], X.matrix_lt_lem_96, ← X.C.prop_fld_1436]
      exact congrArg _ (Set.eq_univ_of_forall fun ω => by simpa [abs_sum_exists_lem_8] using ha)
    rw [this, CoreArithmeticNs1034.mvpoly_poly_eq_lem_4, convex_measure_eq_lem_5424, g.lift_top]
    exact le_top
  have hM : MeasurableSet (P.CoreArithmeticNs918 : Set (ConvexMeasureSitesNs B)) := P.measurable_eq_lem_112
  have hL : MeasurableSet {ω : ConvexMeasureSitesNs B | a + c / (p : ℝ) ^ D ≤ matrix_linear_prop_of_mvpoly_poly_lem_16 (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0 ω} :=
    measurableSet_le measurable_const (measurable_eq_lem_82 _ _)
  have cover : w.G.core_arithmetic_prop_lem_12 {h | ∀ β, h β * p ^ j β ≤ d β + s} ≤
      X.mvpoly_poly_eq_lem_4 P (X.M P ⊓ X.Y 0 (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0 (a + c / (p : ℝ) ^ D)) := by
    have cut : X.M P ⊓ X.Y 0 (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0 (a + c / (p : ℝ) ^ D) =
        X.C.cell (P.CoreArithmeticNs918 ∩ {ω | a + c / (p : ℝ) ^ D ≤ matrix_linear_prop_of_mvpoly_poly_lem_16 (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0 ω}) := by
      rw [X.matrix_lt_lem_96]
      exact (X.C.measurable_eq_fld _ _ hM hL).symm
    rw [cut]
    refine convex_measure_prop_of_measurable_abs_lem_4 hw (hM.inter hL) ?_
    rintro ω ⟨⟨h, hh, e⟩, hω⟩
    refine ⟨fun β => ⟨(hω.1 β).1, (hω.2 β).1⟩, ?_⟩
    have hz : ∀ β, P.A + P.Δ - 3 - MatrixLinearNs1650.ConvexMeasureNs1770.IsConvexMeasureLePred102 p j D d β + 1 ≤ (ω β).1 := fun β => by
      have h₁ := (abs_lt.1 (convex_measure_prop_lem_210 P D (e β))).2
      have h₂ : (h β : ℝ) ≤ MatrixLinearNs1650.ConvexMeasureNs1770.IsConvexMeasureLePred102 p j D d β * (p : ℝ) ^ D + s :=
        convex_measure_le_lem_4154 D ((hh β).trans (Nat.add_le_add_left
          (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _)) _))
      have h₃ : P.y ω β ≤ MatrixLinearNs1650.ConvexMeasureNs1770.IsConvexMeasureLePred102 p j D d β + 1 :=
        le_of_mul_le_mul_right (by nlinarith) hq
      simp only [ConvexMeasureNs1122.y] at h₃
      linarith
    have sum := Finset.sum_le_sum fun β (_ : β ∈ T) => hz β
    have card : (1 : ℝ) ≤ T.card := Nat.one_le_cast.2 hT.card_pos
    have small : (c : ℝ) / (p : ℝ) ^ D ≤ 1 := (div_le_one hq).2 hc'
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at sum
    rw [Set.mem_ofPred_eq, abs_sum_exists_lem_8]
    linarith
  refine (g.move _ d).trans (g.mono_eq_lem_2 ((ConvexMeasureNs2020.core_arithmetic_le_lem_2282 _ cover).trans ?_))
  rw [hU _ _ inf_le_left]
  refine (convexMeasureDef_906 _ Unit).mono
    ((ConvexMeasureNs2020.core_arithmetic_le_lem_2282 _ inf_le_right).trans ((u.pt z T _).trans_eq ?_))
  rw [add_sub_cancel_right]
end Module

theorem convex_measure_eq_lem_6394 : IsPolynomialRingsEqPred766 := by
  intro coreArithmeticDef_804 trace p _ B _ _ j Ω κ X P c η hη
  obtain ⟨s, hs⟩ := coreArithmeticDef_804 p B j (c + 1) η hη
  filter_upwards [eventually_ge_atTop (s + c + 1)] with D hD u
  have pow : D ≤ p ^ D := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  have hs1 : s + 1 ≤ p ^ D := by omega
  have hs0 : s ≤ p ^ D := by omega
  have hc : c ≤ p ^ D := by omega
  obtain ⟨w, hw, hU⟩ := tensor_liouville_eq_lem_190 u P
  obtain ⟨g⟩ := hs _ w
  have IsMatrixLinearIffPred80 := trace p B j Ω κ X P D w.G hw
  exact ⟨{
    N := g.N
    a := g.a
    L := {
      lift S := g.lift (X.mvpoly_poly_eq_lem_4 P S)
      mono := g.mono_eq_lem_2.comp (convexMeasureDef_906 (X.convex_measure_le_lem_2610 P) Unit).mono
      lift_inf S S' h := by
        rw [← g.lift_inf, CoreArithmeticNs1034.mvpoly_poly_eq_lem_4, convex_measure_eq_lem_7474 _ ((Sub.matrix_mem_lem_262 _).trans_le h)]
      prop_fld_2162 S := congrArg g.lift (MatrixLinearPolyNs4.matrix_linear_eq_lem_5164 _ S)
      length S := by
        rw [← MatrixLinearPolyNs4.tensor_liouville_eq_lem_782 (X.convex_measure_le_lem_2610 P)]
        have h₁ := g.length (X.mvpoly_poly_eq_lem_4 P S)
        have h₂ := convex_measure_le_lem_1382 X P S
        have h₃ : 0 ≤ matrixLinearDef_900 (X.mvpoly_poly_eq_lem_4 P S) := ENNReal.toReal_nonneg
        constructor <;> nlinarith
      IsMatrixLinearIffPred80 S hS := g.IsMatrixLinearIffPred80 _ (IsMatrixLinearIffPred80 S hS)
      top := convex_measure_le_lem_3562 g hw hs0
      le_lift := abs_le_lem_46 g hw hs0
      lift_le := abs_exists_of_measurable_lem_2 g hw hs0 }
    move := convex_measure_le_of_sum_lem_38 g hw u hs1 hc hU }⟩

end Arithmetic2.EffectiveAbcEngine
