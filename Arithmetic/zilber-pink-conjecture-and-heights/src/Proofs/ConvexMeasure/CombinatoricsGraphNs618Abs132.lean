module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ZmodNe
public import Proofs.CombinatoricsGraph.FieldSumExists184
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618AbsZmod8

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace MatrixLinearNs30

def absDef_132 {q q' : σ → ℕ} (Z : towerBound → (α : σ) → convexMeasureDef_696 D (q α)) (X' : towerBound → (α : σ) → convexMeasureDef_696 D (q' α)) :
    (β : σ ⊕ σ) → towerBound → convexMeasureDef_696 D (Sum.elim q q' β)
  | Sum.inl α => fun o => Z o α
  | Sum.inr α => fun o => X' o α

variable {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

private theorem convex_measure_prop_lem_1438 {Γ Δ : Type} {A : towerBound → Γ} {B : towerBound → Δ} (h : Setoid.ker A = Setoid.ker B) :
    IsConvexMeasureEqPred184 B A := fun ω ω' e => by
  have e' : (Setoid.ker A) ω ω' := e
  rw [h] at e'
  exact e'

private theorem convex_measure_le_lem_3246 {A B : towerBound → Prop} (h : ∀ o, A o → B o) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B :=
  measureReal_mono fun o ho => h o ho

private theorem abs_sum_exists_lem_24 (A B : towerBound → Prop) : card_abs_prod_le_lem (fun o => A o ∨ B o) ≤ card_abs_prod_le_lem A + card_abs_prod_le_lem B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

private theorem sum_exists_lem_190 {ι : Type} [Fintype ι] (A : ι → towerBound → Prop) :
    card_abs_prod_le_lem (fun o => ∃ i, A i o) ≤ ∑ i, card_abs_prod_le_lem (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold card_abs_prod_le_lem
  rw [e]
  exact measureReal_biUnion_finset_le _ _

private theorem convex_measure_eq_lem_3902 (b : Module.Basis D ℤ O) {n : ℕ} (x : convexMeasureDef_696 D n) (j : D) :
    b.repr (core_arithmetic_iff_lem_206 b x) j = ((x j).val : ℤ) := by
  unfold core_arithmetic_iff_lem_206
  rw [map_sum, Finsupp.finset_sum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp

private theorem convex_measure_le_lem_752 (b : Module.Basis D ℤ O) {n : ℕ} [NeZero n] (x : convexMeasureDef_696 D n) :
    coreArithmeticDef_548 b (core_arithmetic_iff_lem_206 b x) ≤ n := by
  unfold coreArithmeticDef_548
  refine Finset.sup_le fun j _ => ?_
  rw [convex_measure_eq_lem_3902, Int.natAbs_natCast]
  exact (ZMod.val_lt (x j)).le

theorem disjoint_exists_lem_26 (q q' : σ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] :
    ∃ (Z : towerBound → (α : σ) → convexMeasureDef_696 D (q α)) (X' : towerBound → (α : σ) → convexMeasureDef_696 D (q' α)) (I I' : Finset CombinatoricsGraphNs16),
      Disjoint I I' ∧ MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Z X') ∧ IsConvexMeasureEqPred184 Z (IsPrimeLePred116 I) ∧ IsConvexMeasureEqPred184 (IsPrimeLePred116 I) Z ∧ IsConvexMeasureEqPred184 X' (IsPrimeLePred116 I') ∧
        IsConvexMeasureEqPred184 (IsPrimeLePred116 I') X' := by
  obtain ⟨Z, I, -, h_step_hyp_21332, h_le_hyp_1566⟩ := disjoint_exists_lem_62 ((α : σ) → convexMeasureDef_696 D (q α)) ∅
  obtain ⟨X', I', hd, h_det_hyp_82, h_le_hyp_13642⟩ := disjoint_exists_lem_62 ((α : σ) → convexMeasureDef_696 D (q' α)) I
  have h_step_hyp_4956 : Setoid.ker Z = Setoid.ker (IsPrimeLePred116 I) := by rw [convex_measure_iff_lem_304]; exact CombinatoricsGraphNs104.convex_measure_iff_lem_158.1 h_le_hyp_1566
  have kX : Setoid.ker X' = Setoid.ker (IsPrimeLePred116 I') := by rw [convex_measure_iff_lem_304]; exact CombinatoricsGraphNs104.convex_measure_iff_lem_158.1 h_le_hyp_13642
  exact ⟨Z, X', I, I', hd, convex_measure_iff_lem_102.2 ⟨h_step_hyp_21332, h_det_hyp_82, convex_measure_prop_of_disjoint_lem_2 (CombinatoricsGraphNs104.card_eq_lem_652 h_le_hyp_1566)
    (CombinatoricsGraphNs104.card_eq_lem_652 h_le_hyp_13642) hd⟩, convex_measure_prop_lem_1438 h_step_hyp_4956.symm, convex_measure_prop_lem_1438 h_step_hyp_4956,
    convex_measure_prop_lem_1438 kX.symm, convex_measure_prop_lem_1438 kX⟩

theorem convex_measure_eq_lem_4756 {Z : towerBound → (α : σ) → convexMeasureDef_696 D (q α)} {X' : towerBound → (α : σ) → convexMeasureDef_696 D (q' α)}
    (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Z X')) : MatrixLinearNs1134 fun o β => absDef_132 Z X' β o := by
  convert CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h (Equiv.sumPiEquivProdPi fun β => convexMeasureDef_696 D (Sum.elim q q' β)).symm using 1
  funext o β
  cases β <;> rfl

theorem convex_measure_eq_lem_4724 (b : Module.Basis D ℤ O) {Z : towerBound → (α : σ) → convexMeasureDef_696 D (q α)}
    {X' : towerBound → (α : σ) → convexMeasureDef_696 D (q' α)} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Z X')) :
    MatrixLinearNs1134 fun o α => coreArithmeticDef_818 b (Z o α) (core_arithmetic_iff_lem_206 b (X' o α)) := by
  obtain ⟨IsConvexMeasureExistsPred82, -, hI⟩ := convex_measure_iff_lem_102.1 h
  convert (Indep.wittSubspaceDef_454 IsConvexMeasureExistsPred82 hI fun x : (α : σ) → convexMeasureDef_696 D (q' α) =>
    Equiv.addRight fun α => zmodDef_370 b (q α) (core_arithmetic_iff_lem_206 b (x α))).1 using 1
  funext o α
  rfl

private def zmodDef_212 (m : ℕ) (Θ : σ ⊕ σ → Type) :
    ((β : σ ⊕ σ) → ZMod m × Θ β) ≃
      ((σ → ZMod m) × ((α : σ) → Θ (Sum.inl α))) × ((σ → ZMod m) × ((α : σ) → Θ (Sum.inr α))) where
  toFun g := ((fun α => (g (Sum.inl α)).1, fun α => (g (Sum.inl α)).2),
    (fun α => (g (Sum.inr α)).1, fun α => (g (Sum.inr α)).2))
  invFun p
    | Sum.inl α => (p.1.1 α, p.1.2 α)
    | Sum.inr α => (p.2.1 α, p.2.2 α)
  left_inv g := by funext β; cases β <;> rfl
  right_inv p := rfl

theorem convex_measure_exists_of_zmod_lem (b : Module.Basis D ℤ O) {m : ℕ} [NeZero m] (ρ : O →+* ZMod m)
    (hρ : ∃ j, IsUnit (ρ (b j))) {Z : towerBound → (α : σ) → convexMeasureDef_696 D (q α)} {X' : towerBound → (α : σ) → convexMeasureDef_696 D (q' α)}
    (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Z X')) (hm : ∀ α, m ≤ q α) (hm' : ∀ α, m ≤ q' α) :
    ∃ (Θ witt_fld : σ → Type) (_ : ∀ α, Fintype (Θ α)) (_ : ∀ α, DecidableEq (Θ α)) (_ : ∀ α, Nonempty (Θ α))
      (_ : ∀ α, Fintype (witt_fld α)) (_ : ∀ α, DecidableEq (witt_fld α)) (_ : ∀ α, Nonempty (witt_fld α))
      (dec : (α : σ) → ZMod m × Θ α → convexMeasureDef_696 D (q α)) (matrix_linear_eq_zero_lem_1628 : (α : σ) → ZMod m × witt_fld α → convexMeasureDef_696 D (q' α))
      (F F' : towerBound → σ → ZMod m) (Q : towerBound → (α : σ) → Θ α) (Q' : towerBound → (α : σ) → witt_fld α),
      (∀ α, Function.Injective (dec α)) ∧ (∀ α, Function.Injective (matrix_linear_eq_zero_lem_1628 α)) ∧
        (∀ α e θ, ρ (core_arithmetic_iff_lem_206 b (dec α (e, θ))) = e) ∧ (∀ α e θ, ρ (core_arithmetic_iff_lem_206 b (matrix_linear_eq_zero_lem_1628 α (e, θ))) = e) ∧
        MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 F Q) (mvpoly_poly_eq_lem_28 F' Q')) ∧
        (∀ α, card_abs_prod_le_lem (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ (m : ℝ) / q α) ∧
        ∀ α, card_abs_prod_le_lem (fun o => X' o α ≠ matrix_linear_eq_zero_lem_1628 α (F' o α, Q' o α)) ≤ (m : ℝ) / q' α := by
  have matrix_eq_zero_lem_168 := convex_measure_eq_lem_4756 hU
  obtain ⟨I, hI⟩ := matrix_eq_zero_lem_168.1
  have hind : Indep (fun o β => absDef_132 Z X' β o) (fun _ : towerBound => ()) :=
    convex_measure_prop_of_disjoint_lem_2 (I := I) (I' := ∅) hI (fun _ _ _ => rfl) (Finset.disjoint_empty_right I)
  obtain ⟨h_step_hyp_24188, _, _, _, E, Q, dec, hinj, h_exists_hyp_268, h_le_hyp_1350, -, hb⟩ := ZmodZmodStruct2 b ρ hρ (q := Sum.elim q q')
    (X := fun β => absDef_132 Z X' β) matrix_eq_zero_lem_168 (Z := fun _ : towerBound => ()) ⟨∅, fun _ _ _ => rfl⟩ hind
    (fun β => by cases β <;> simp [hm, hm'])
  exact ⟨fun α => h_step_hyp_24188 (Sum.inl α), fun α => h_step_hyp_24188 (Sum.inr α), fun α => inferInstance, fun α => inferInstance,
    fun α => inferInstance, fun α => inferInstance, fun α => inferInstance, fun α => inferInstance,
    fun α => dec (Sum.inl α), fun α => dec (Sum.inr α), fun o α => E (Sum.inl α) o, fun o α => E (Sum.inr α) o,
    fun o α => Q (Sum.inl α) o, fun o α => Q (Sum.inr α) o, fun α => hinj _, fun α => hinj _,
    fun α => h_exists_hyp_268 _, fun α => h_exists_hyp_268 _, CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_le_hyp_1350 (zmodDef_212 m h_step_hyp_24188),
    fun α => hb (Sum.inl α), fun α => hb (Sum.inr α)⟩

private theorem convex_measure_ne_of_zmod_lem_4 (b : Module.Basis D ℤ O) {m : ℕ} (ρ : O →+* ZMod m) {n : σ → ℕ} {Θ : σ → Type}
    {dec : (α : σ) → ZMod m × Θ α → convexMeasureDef_696 D (n α)} (h_exists_hyp_268 : ∀ α e θ, ρ (core_arithmetic_iff_lem_206 b (dec α (e, θ))) = e)
    {Z : towerBound → (α : σ) → convexMeasureDef_696 D (n α)} {F : towerBound → σ → ZMod m} {Q : towerBound → (α : σ) → Θ α}
    (IsConvexMeasureExistsPred82 : ∀ α, card_abs_prod_le_lem (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ (m : ℝ) / n α) (α : σ) :
    card_abs_prod_le_lem (fun o => F o α ≠ ρ (core_arithmetic_iff_lem_206 b (Z o α))) ≤ (m : ℝ) / n α := by
  refine (convex_measure_le_lem_3246 ?_).trans (IsConvexMeasureExistsPred82 α)
  intro o ho he
  apply ho
  rw [he, h_exists_hyp_268]

section CoreArithmeticNs518

variable {m : ℕ} [NeZero m] {Θ witt_fld : σ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)]
  [∀ α, Fintype (witt_fld α)] [∀ α, DecidableEq (witt_fld α)]

theorem convex_measure_prop_of_zmod_lem_56 (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) {dec : (α : σ) → ZMod m × Θ α → convexMeasureDef_696 D (q α)}
    {matrix_linear_eq_zero_lem_1628 : (α : σ) → ZMod m × witt_fld α → convexMeasureDef_696 D (q' α)} (h_exists_hyp_268 : ∀ α e θ, ρ (core_arithmetic_iff_lem_206 b (dec α (e, θ))) = e)
    (h_step_hyp_51786 : ∀ α e θ, ρ (core_arithmetic_iff_lem_206 b (matrix_linear_eq_zero_lem_1628 α (e, θ))) = e) {Z : towerBound → (α : σ) → convexMeasureDef_696 D (q α)}
    {X' : towerBound → (α : σ) → convexMeasureDef_696 D (q' α)} {F F' : towerBound → σ → ZMod m} {Q : towerBound → (α : σ) → Θ α}
    {Q' : towerBound → (α : σ) → witt_fld α} (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 F Q) (mvpoly_poly_eq_lem_28 F' Q')))
    (IsConvexMeasureExistsPred82 : ∀ α, card_abs_prod_le_lem (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ (m : ℝ) / q α)
    (hX : ∀ α, card_abs_prod_le_lem (fun o => X' o α ≠ matrix_linear_eq_zero_lem_1628 α (F' o α, Q' o α)) ≤ (m : ℝ) / q' α)
    {t : ℝ} (ht : ∀ α, (m : ℝ) / q α ≤ t) (ht' : ∀ α, (m : ℝ) / q' α ≤ t) :
    IsZmodNePred ρ t (fun β => Sum.elim (fun α o => F o α) (fun α o => F' o α) β)
      (fun β o => core_arithmetic_iff_lem_206 b (absDef_132 Z X' β o)) := by
  obtain ⟨h_eq_hyp_1298, h_step_hyp_20852, hI⟩ := convex_measure_iff_lem_102.1 hU
  have hP : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 F F') := convex_measure_iff_lem_102.2 ⟨CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_eq_hyp_1298, CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_step_hyp_20852,
    hI.mono (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 F Q) (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 F' Q')⟩
  refine ⟨?_, ?_⟩
  · convert CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hP (Equiv.sumArrowEquivProdArrow σ σ (ZMod m)).symm using 1
    funext o β
    cases β <;> rfl
  · rintro (α | α)
    · exact (convex_measure_ne_of_zmod_lem_4 b ρ h_exists_hyp_268 IsConvexMeasureExistsPred82 α).trans (ht α)
    · exact (convex_measure_ne_of_zmod_lem_4 b ρ h_step_hyp_51786 hX α).trans (ht' α)

theorem convex_measure_ne_of_zmod_lem_8 (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m)
    {dec : (α : σ) → ZMod m × Θ α → convexMeasureDef_696 D (q α)} (h_exists_hyp_268 : ∀ α e θ, ρ (core_arithmetic_iff_lem_206 b (dec α (e, θ))) = e)
    {Z : towerBound → (α : σ) → convexMeasureDef_696 D (q α)} {F : towerBound → σ → ZMod m} {Q : towerBound → (α : σ) → Θ α}
    (IsConvexMeasureExistsPred82 : ∀ α, card_abs_prod_le_lem (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ (m : ℝ) / q α) (α : σ) :
    card_abs_prod_le_lem (fun o => F o α ≠ ρ (core_arithmetic_iff_lem_206 b (Z o α))) ≤ (m : ℝ) / q α :=
  convex_measure_ne_of_zmod_lem_4 b ρ h_exists_hyp_268 IsConvexMeasureExistsPred82 α

theorem sum_le_of_inj_lem_16 {K : Type} [Field K] (W : ConvexMeasureNs210 K) {Z : towerBound → (α : σ) → convexMeasureDef_696 D (q α)}
    (h_step_hyp_21332 : MatrixLinearNs1134 Z) {dec : (α : σ) → ZMod m × Θ α → convexMeasureDef_696 D (q α)} (hinj : ∀ α, Function.Injective (dec α))
    {F : towerBound → σ → ZMod m} {Q : towerBound → (α : σ) → Θ α} (h_eq_hyp_1298 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 F Q))
    (IsConvexMeasureExistsPred82 : ∀ α, card_abs_prod_le_lem (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ (m : ℝ) / q α) (h₁ : ∑ α, (m : ℝ) / q α ≤ 1) :
    dist (IsMvpolyPolyIdealEqZeroPred12 W Z) (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 F Q)) ≤
      2 * artinGaloisDef_72 (∑ α, (m : ℝ) / q α) (Real.log (Fintype.card ((α : σ) → convexMeasureDef_696 D (q α)))) := by
  set G : towerBound → (α : σ) → convexMeasureDef_696 D (q α) := fun o α => dec α (F o α, Q o α) with hG
  have det_exists_lem_30 : Setoid.ker (mvpoly_poly_eq_lem_28 F Q) = Setoid.ker G := by
    ext a c
    show (F a, Q a) = (F c, Q c) ↔ G a = G c
    constructor
    · intro e
      simp only [Prod.mk.injEq] at e
      simp only [G, e.1, e.2]
    · intro e
      have e' : ∀ α, (F a α, Q a α) = (F c α, Q c α) := fun α => hinj α (congrFun e α)
      rw [Prod.mk.injEq]
      exact ⟨funext fun α => (Prod.mk.inj (e' α)).1, funext fun α => (Prod.mk.inj (e' α)).2⟩
  have h_step_hyp_45158 : IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 F Q) = IsMvpolyPolyIdealEqZeroPred12 W G := by unfold IsMvpolyPolyIdealEqZeroPred12; rw [det_exists_lem_30]
  rw [h_step_hyp_45158]
  have h_eq_hyp_4060 : Loc G := h_eq_hyp_1298.1.comp fun x : (σ → ZMod m) × ((α : σ) → Θ α) => fun α => dec α (x.1 α, x.2 α)
  have hr : ∀ Y : towerBound → (α : σ) → convexMeasureDef_696 D (q α), (Set.range Y).ncard ≤ Fintype.card ((α : σ) → convexMeasureDef_696 D (q α)) :=
    fun Y => (Set.ncard_le_card _).trans Nat.card_eq_fintype_card.le
  have hs0 : 0 ≤ ∑ α, (m : ℝ) / q α := Finset.sum_nonneg fun _ _ => by positivity
  refine log_le_of_ncard_lem W h_step_hyp_21332.1 h_eq_hyp_4060 (hr Z) (hr G) hs0 h₁ ?_
  refine le_trans (convex_measure_le_lem_3246 (B := fun o => ∃ α, Z o α ≠ dec α (F o α, Q o α)) fun o ho => ?_)
    ((sum_exists_lem_190 _).trans (Finset.sum_le_sum fun α _ => IsConvexMeasureExistsPred82 α))
  by_contra hc
  push Not at hc
  exact ho (funext fun α => hc α)

theorem convex_measure_prop_of_zmod_lem_104 (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) {dec : (α : σ) → ZMod m × Θ α → convexMeasureDef_696 D (q α)}
    {matrix_linear_eq_zero_lem_1628 : (α : σ) → ZMod m × witt_fld α → convexMeasureDef_696 D (q' α)} (h_exists_hyp_268 : ∀ α e θ, ρ (core_arithmetic_iff_lem_206 b (dec α (e, θ))) = e)
    (h_step_hyp_51786 : ∀ α e θ, ρ (core_arithmetic_iff_lem_206 b (matrix_linear_eq_zero_lem_1628 α (e, θ))) = e) {Z : towerBound → (α : σ) → convexMeasureDef_696 D (q α)}
    {X' : towerBound → (α : σ) → convexMeasureDef_696 D (q' α)} (h_eq_hyp_4346 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Z X')) {F F' : towerBound → σ → ZMod m}
    {Q : towerBound → (α : σ) → Θ α} {Q' : towerBound → (α : σ) → witt_fld α} (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 F Q) (mvpoly_poly_eq_lem_28 F' Q')))
    (IsConvexMeasureExistsPred82 : ∀ α, card_abs_prod_le_lem (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ (m : ℝ) / q α)
    (hX : ∀ α, card_abs_prod_le_lem (fun o => X' o α ≠ matrix_linear_eq_zero_lem_1628 α (F' o α, Q' o α)) ≤ (m : ℝ) / q' α) :
    (MatrixLinearNs1134 fun o α => F o α + F' o α) ∧
      ∀ α, card_abs_prod_le_lem (fun o => F o α + F' o α ≠ ρ (core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (Z o α) (core_arithmetic_iff_lem_206 b (X' o α))))) ≤
        (m : ℝ) / q α + (m : ℝ) / q' α + (Fintype.card D : ℝ) * q' α / q α := by
  obtain ⟨h_eq_hyp_1298, h_step_hyp_20852, hI⟩ := convex_measure_iff_lem_102.1 hU
  have h_finite_hyp_74 : Indep F' F :=
    (hI.mono (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 F Q) (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 F' Q')).symm
  refine ⟨?_, fun α => ?_⟩
  · convert (Indep.wittSubspaceDef_454 (CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_step_hyp_20852) h_finite_hyp_74 fun x => Equiv.addLeft x).1 using 1
    funext o
    rfl
  obtain ⟨h_diff_hyp, -, h_step_hyp_3226⟩ := convex_measure_iff_lem_102.1 h_eq_hyp_4346
  have h_step_hyp_42240 : MatrixLinearNs1134 fun o => Z o α := ((convex_measure_iff_lem_316 (E := fun α o => Z o α)).1 h_diff_hyp).1 α
  have h_step_hyp_26658 : Indep (fun o => Z o α) (fun o => core_arithmetic_iff_lem_206 b (X' o α)) :=
    h_step_hyp_3226.mono (fun o o' e => congrFun e α) fun o o' e => by rw [e]
  have hw := card_ne_lem_10 b h_step_hyp_42240 h_step_hyp_26658 (B := q' α) fun o => convex_measure_le_lem_752 b (X' o α)
  have key : ∀ o, Z o α = dec α (F o α, Q o α) → X' o α = matrix_linear_eq_zero_lem_1628 α (F' o α, Q' o α) →
      core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (Z o α) (core_arithmetic_iff_lem_206 b (X' o α))) = core_arithmetic_iff_lem_206 b (Z o α) + core_arithmetic_iff_lem_206 b (X' o α) →
      F o α + F' o α = ρ (core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (Z o α) (core_arithmetic_iff_lem_206 b (X' o α)))) := by
    intro o h1 h2 h3
    rw [h3, map_add, h1, h2, h_exists_hyp_268, h_step_hyp_51786]
  calc card_abs_prod_le_lem (fun o => F o α + F' o α ≠ ρ (core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (Z o α) (core_arithmetic_iff_lem_206 b (X' o α)))))
      ≤ card_abs_prod_le_lem (fun o => (Z o α ≠ dec α (F o α, Q o α) ∨ X' o α ≠ matrix_linear_eq_zero_lem_1628 α (F' o α, Q' o α)) ∨
          core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (Z o α) (core_arithmetic_iff_lem_206 b (X' o α))) ≠ core_arithmetic_iff_lem_206 b (Z o α) + core_arithmetic_iff_lem_206 b (X' o α)) :=
        convex_measure_le_lem_3246 fun o ho => by
          by_contra hc
          push Not at hc
          exact ho (key o hc.1.1 hc.1.2 hc.2)
    _ ≤ _ := abs_sum_exists_lem_24 _ _
    _ ≤ _ := add_le_add (abs_sum_exists_lem_24 _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add (IsConvexMeasureExistsPred82 α) (hX α)) hw

end CoreArithmeticNs518

theorem log_card_le_lem_30 {Z : towerBound → (α : σ) → convexMeasureDef_696 D (q α)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {S : ℝ} (hS : 0 ≤ S)
    (hq : ∀ α, (Fintype.card D : ℝ) * Real.log (q α) ≤ S) (hσ : (Fintype.card σ : ℝ) ≤ S) :
    H Z ≤ S ^ 2 ∧ Real.log (Fintype.card ((α : σ) → convexMeasureDef_696 D (q α))) ≤ S ^ 2 := by
  have diff_on_diff_exists_lem_8 : Real.log (Fintype.card ((α : σ) → convexMeasureDef_696 D (q α))) ≤ S ^ 2 := by
    rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun α _ => Nat.cast_ne_zero.2 Fintype.card_ne_zero]
    calc ∑ α, Real.log ((Fintype.card (convexMeasureDef_696 D (q α)) : ℕ) : ℝ) ≤ ∑ _α : σ, S :=
          Finset.sum_le_sum fun α _ => by
            rw [show Fintype.card (convexMeasureDef_696 D (q α)) = q α ^ Fintype.card D by
              simp [convexMeasureDef_696, Fintype.card_fun, ZMod.card], Nat.cast_pow, Real.log_pow]
            exact hq α
      _ = Fintype.card σ * S := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ S * S := mul_le_mul_of_nonneg_right hσ hS
      _ = S ^ 2 := (sq S).symm
  exact ⟨IsConvexMeasureExistsPred82.H ▸ diff_on_diff_exists_lem_8, diff_on_diff_exists_lem_8⟩

end MatrixLinearNs30
end AnalyticZeroFree.Field
