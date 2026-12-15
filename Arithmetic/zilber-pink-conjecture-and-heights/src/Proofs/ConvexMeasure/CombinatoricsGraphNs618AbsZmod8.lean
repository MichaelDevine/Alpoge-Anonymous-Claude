module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FamilyArtinGalois72
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FamilyAbsLe1040
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SplitZmodZmodLt

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace MatrixLinearNs30

def absZmodDef_8 {q q' : σ → ℕ} (Z : towerBound → (α : σ) → ZMod (q α)) (X' : towerBound → (α : σ) → ZMod (q' α)) :
    (β : σ ⊕ σ) → towerBound → ZMod (Sum.elim q q' β)
  | Sum.inl α => fun o => Z o α
  | Sum.inr α => fun o => X' o α

variable {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

private theorem convex_measure_prop_lem_102 {Γ Δ : Type} {A : towerBound → Γ} {B : towerBound → Δ} (h : Setoid.ker A = Setoid.ker B) :
    IsConvexMeasureEqPred184 B A := fun ω ω' e => by
  have e' : (Setoid.ker A) ω ω' := e
  rw [h] at e'
  exact e'

private theorem convex_measure_iff_lem_124 {A B : towerBound → Prop} (h : ∀ o, A o → B o) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B :=
  measureReal_mono fun o ho => h o ho

private theorem convex_measure_ne_lem_36 (A B : towerBound → Prop) : card_abs_prod_le_lem (fun o => A o ∨ B o) ≤ card_abs_prod_le_lem A + card_abs_prod_le_lem B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

private theorem sum_exists_lem_184 {ι : Type} [Fintype ι] (A : ι → towerBound → Prop) :
    card_abs_prod_le_lem (fun o => ∃ i, A i o) ≤ ∑ i, card_abs_prod_le_lem (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold card_abs_prod_le_lem
  rw [e]
  exact measureReal_biUnion_finset_le _ _

private theorem zmod_eq_lem_34 {n m : ℕ} [NeZero m] {z : ZMod n} {f : ZMod m} {k : ℕ}
    (h : ((z.val : ℕ) : ℤ) = ((f.val : ℕ) : ℤ) + (m : ℤ) * (k : ℤ)) : f = ((z.val : ℕ) : ZMod m) := by
  have h' : z.val = f.val + m * k := by exact_mod_cast h
  rw [h']
  push_cast
  simp

private theorem zmod_eq_lem_144 {n m : ℕ} [NeZero n] {z : ZMod n} {f : ZMod m} {k : ℕ}
    (h : ((z.val : ℕ) : ℤ) = ((f.val : ℕ) : ℤ) + (m : ℤ) * (k : ℤ)) : z = ((f.val + m * k : ℕ) : ZMod n) := by
  have h' : z.val = f.val + m * k := by exact_mod_cast h
  rw [← h', ZMod.natCast_zmod_val]

private theorem convex_measure_lt_of_zmod_lem_12 {n m : ℕ} [NeZero m] (f : ZMod m) (k : Fin (n / m)) : f.val + m * (k : ℕ) < n := by
  have h1 := ZMod.val_lt f
  have h2 : (k : ℕ) + 1 ≤ n / m := k.isLt
  calc f.val + m * (k : ℕ) < m * ((k : ℕ) + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    _ ≤ m * (n / m) := Nat.mul_le_mul_left _ h2
    _ ≤ n := Nat.mul_div_le n m

private theorem convex_measure_eq_of_zmod_lem_376 {n m : ℕ} [NeZero m] {f f' : ZMod m} {k k' : Fin (n / m)}
    (h : ((f.val + m * (k : ℕ) : ℕ) : ZMod n) = ((f'.val + m * (k' : ℕ) : ℕ) : ZMod n)) : f = f' ∧ k = k' := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (convex_measure_lt_of_zmod_lem_12 f k),
    Nat.mod_eq_of_lt (convex_measure_lt_of_zmod_lem_12 f' k')] at h
  have hm : 0 < m := Nat.pos_of_neZero m
  have e1 : f.val = f'.val := by
    have := congrArg (· % m) h
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt f), Nat.mod_eq_of_lt (ZMod.val_lt f')] using this
  refine ⟨ZMod.val_injective _ e1, Fin.ext ?_⟩
  rw [e1] at h
  exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel h)

private def wittSubspaceDef_102 (q q' : σ → ℕ) (m : ℕ) :
    ((β : σ ⊕ σ) → ZMod m × Fin (Sum.elim q q' β / m)) ≃
      ((σ → ZMod m) × ((α : σ) → Fin (q α / m))) × ((σ → ZMod m) × ((α : σ) → Fin (q' α / m))) where
  toFun g := ((fun α => (g (Sum.inl α)).1, fun α => (g (Sum.inl α)).2),
    (fun α => (g (Sum.inr α)).1, fun α => (g (Sum.inr α)).2))
  invFun p
    | Sum.inl α => (p.1.1 α, p.1.2 α)
    | Sum.inr α => (p.2.1 α, p.2.2 α)
  left_inv g := by funext β; cases β <;> rfl
  right_inv p := rfl

theorem disjoint_exists_lem_48 (q q' : σ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] :
    ∃ (Z : towerBound → (α : σ) → ZMod (q α)) (X' : towerBound → (α : σ) → ZMod (q' α)) (I I' : Finset CombinatoricsGraphNs16),
      Disjoint I I' ∧ MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Z X') ∧ IsConvexMeasureEqPred184 Z (IsPrimeLePred116 I) ∧ IsConvexMeasureEqPred184 (IsPrimeLePred116 I) Z ∧ IsConvexMeasureEqPred184 X' (IsPrimeLePred116 I') ∧ IsConvexMeasureEqPred184 (IsPrimeLePred116 I') X' := by
  obtain ⟨Z, I, -, h_step_hyp_21332, h_le_hyp_1566⟩ := disjoint_exists_lem_62 ((α : σ) → ZMod (q α)) ∅
  obtain ⟨X', I', hd, h_det_hyp_82, h_le_hyp_13642⟩ := disjoint_exists_lem_62 ((α : σ) → ZMod (q' α)) I
  have h_step_hyp_4956 : Setoid.ker Z = Setoid.ker (IsPrimeLePred116 I) := by rw [convex_measure_iff_lem_304]; exact CombinatoricsGraphNs104.convex_measure_iff_lem_158.1 h_le_hyp_1566
  have kX : Setoid.ker X' = Setoid.ker (IsPrimeLePred116 I') := by rw [convex_measure_iff_lem_304]; exact CombinatoricsGraphNs104.convex_measure_iff_lem_158.1 h_le_hyp_13642
  exact ⟨Z, X', I, I', hd, convex_measure_iff_lem_102.2 ⟨h_step_hyp_21332, h_det_hyp_82, convex_measure_prop_of_disjoint_lem_2 (CombinatoricsGraphNs104.card_eq_lem_652 h_le_hyp_1566)
    (CombinatoricsGraphNs104.card_eq_lem_652 h_le_hyp_13642) hd⟩, convex_measure_prop_lem_102 h_step_hyp_4956.symm, convex_measure_prop_lem_102 h_step_hyp_4956, convex_measure_prop_lem_102 kX.symm,
    convex_measure_prop_lem_102 kX⟩

theorem convex_measure_eq_of_zmod_lem_178 {Z : towerBound → (α : σ) → ZMod (q α)} {X' : towerBound → (α : σ) → ZMod (q' α)} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Z X')) :
    MatrixLinearNs1134 fun o β => absZmodDef_8 Z X' β o := by
  convert CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h (Equiv.sumPiEquivProdPi fun β => ZMod (Sum.elim q q' β)).symm using 1
  funext o β
  cases β <;> rfl

theorem core_arithmetic_eq_lem_11714 {Z : towerBound → (α : σ) → ZMod (q α)} {X' : towerBound → (α : σ) → ZMod (q' α)} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Z X')) :
    MatrixLinearNs1134 fun o α => mvpolyPolyDef_12 (fun o => Z o α) (core_arithmetic_iff_lem_206 fun o => X' o α) o := by
  obtain ⟨IsConvexMeasureExistsPred82, -, hI⟩ := convex_measure_iff_lem_102.1 h
  convert (Indep.wittSubspaceDef_454 IsConvexMeasureExistsPred82 hI fun x : (α : σ) → ZMod (q' α) =>
    Equiv.addRight fun α => (((x α).val : ℤ) : ZMod (q α))).1 using 1
  funext o α
  rfl

theorem zmod_exists_lem_58 {Z : towerBound → (α : σ) → ZMod (q α)} {X' : towerBound → (α : σ) → ZMod (q' α)}
    (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Z X')) {m : ℕ} [NeZero m] (hm : ∀ α, m ≤ q α) (hm' : ∀ α, m ≤ q' α) :
    ∃ (F F' : towerBound → σ → ZMod m) (Q : towerBound → (α : σ) → Fin (q α / m)) (Q' : towerBound → (α : σ) → Fin (q' α / m)),
      MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 F Q) (mvpoly_poly_eq_lem_28 F' Q')) ∧
        (∀ α, card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 (fun o => Z o α) o ≠ core_arithmetic_iff_lem_206 (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ)) ≤
          (m : ℝ) / q α) ∧
        ∀ α, card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 (fun o => X' o α) o ≠ core_arithmetic_iff_lem_206 (fun o => F' o α) o + (m : ℤ) * ((Q' o α : ℕ) : ℤ)) ≤
          (m : ℝ) / q' α := by
  have matrix_eq_zero_lem_168 := convex_measure_eq_of_zmod_lem_178 hU
  obtain ⟨I, hI⟩ := matrix_eq_zero_lem_168.1
  have hind : Indep (fun o β => absZmodDef_8 Z X' β o) (fun _ : towerBound => ()) :=
    convex_measure_prop_of_disjoint_lem_2 (I := I) (I' := ∅) hI (fun _ _ _ => rfl) (Finset.disjoint_empty_right I)
  obtain ⟨E, Q, h_le_hyp_1350, -, hb⟩ := zmod_exists_lem_30 (q := Sum.elim q q') (X := fun β => absZmodDef_8 Z X' β) matrix_eq_zero_lem_168
    (Z := fun _ : towerBound => ()) ⟨∅, fun _ _ _ => rfl⟩ hind (m := m) (fun β => by cases β <;> simp [hm, hm'])
  exact ⟨fun o α => (E (Sum.inl α) o), fun o α => (E (Sum.inr α) o), fun o α => Q (Sum.inl α) o,
    fun o α => Q (Sum.inr α) o, CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_le_hyp_1350 (wittSubspaceDef_102 q q' m), fun α => hb (Sum.inl α),
    fun α => hb (Sum.inr α)⟩

theorem convex_measure_prop_of_zmod_lem_174 {Z : towerBound → (α : σ) → ZMod (q α)} {X' : towerBound → (α : σ) → ZMod (q' α)} {m : ℕ} [NeZero m]
    {F F' : towerBound → σ → ZMod m} {Q : towerBound → (α : σ) → Fin (q α / m)} {Q' : towerBound → (α : σ) → Fin (q' α / m)}
    (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 F Q) (mvpoly_poly_eq_lem_28 F' Q')))
    (IsConvexMeasureExistsPred82 : ∀ α, card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 (fun o => Z o α) o ≠ core_arithmetic_iff_lem_206 (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q α)
    (hX : ∀ α, card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 (fun o => X' o α) o ≠ core_arithmetic_iff_lem_206 (fun o => F' o α) o + (m : ℤ) * ((Q' o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q' α)
    {t : ℝ} (ht : ∀ α, (m : ℝ) / q α ≤ t) (ht' : ∀ α, (m : ℝ) / q' α ≤ t) :
    CombinatoricsGraphNs150 t (fun β => Sum.elim (fun α o => F o α) (fun α o => F' o α) β) (fun β => core_arithmetic_iff_lem_206 (absZmodDef_8 Z X' β)) := by
  obtain ⟨h_eq_hyp_1298, h_step_hyp_20852, hI⟩ := convex_measure_iff_lem_102.1 hU
  have hP : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 F F') := convex_measure_iff_lem_102.2 ⟨CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_eq_hyp_1298, CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_step_hyp_20852,
    hI.mono (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 F Q) (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 F' Q')⟩
  refine ⟨?_, ?_⟩
  · convert CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hP (Equiv.sumArrowEquivProdArrow σ σ (ZMod m)).symm using 1
    funext o β
    cases β <;> rfl
  · rintro (α | α)
    · refine (convex_measure_iff_lem_124 ?_).trans ((IsConvexMeasureExistsPred82 α).trans (ht α))
      intro o ho he
      apply ho
      show F o α = ((((Z o α).val : ℕ) : ℤ) : ZMod m)
      rw [Int.cast_natCast]
      exact zmod_eq_lem_34 he
    · refine (convex_measure_iff_lem_124 ?_).trans ((hX α).trans (ht' α))
      intro o ho he
      apply ho
      show F' o α = ((((X' o α).val : ℕ) : ℤ) : ZMod m)
      rw [Int.cast_natCast]
      exact zmod_eq_lem_34 he

theorem zmod_ne_lem_86 {Z : towerBound → (α : σ) → ZMod (q α)} {m : ℕ} [NeZero m] {F : towerBound → σ → ZMod m}
    {Q : towerBound → (α : σ) → Fin (q α / m)}
    (IsConvexMeasureExistsPred82 : ∀ α, card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 (fun o => Z o α) o ≠ core_arithmetic_iff_lem_206 (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q α) (α : σ) :
    card_abs_prod_le_lem (fun o => F o α ≠ (fun (β : σ) (z : (α : σ) → ZMod (q α)) => (((z β).val : ℕ) : ZMod m)) α (Z o)) ≤
      (m : ℝ) / q α := by
  refine (convex_measure_iff_lem_124 ?_).trans (IsConvexMeasureExistsPred82 α)
  intro o ho he
  exact ho (zmod_eq_lem_34 he)

theorem log_card_le_of_zmod_lem {K : Type} [Field K] (W : ConvexMeasureNs210 K) {Z : towerBound → (α : σ) → ZMod (q α)} (h_step_hyp_21332 : MatrixLinearNs1134 Z)
    {m : ℕ} [NeZero m] {F : towerBound → σ → ZMod m} {Q : towerBound → (α : σ) → Fin (q α / m)} (h_eq_hyp_1298 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 F Q))
    (IsConvexMeasureExistsPred82 : ∀ α, card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 (fun o => Z o α) o ≠ core_arithmetic_iff_lem_206 (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q α) (h₁ : ∑ α, (m : ℝ) / q α ≤ 1) :
    dist (IsMvpolyPolyIdealEqZeroPred12 W Z) (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 F Q)) ≤
      2 * artinGaloisDef_72 (∑ α, (m : ℝ) / q α) (Real.log (Fintype.card ((α : σ) → ZMod (q α)))) := by
  set G : towerBound → (α : σ) → ZMod (q α) := fun o α => (((F o α).val + m * (Q o α : ℕ) : ℕ) : ZMod (q α)) with hG
  have det_exists_lem_30 : Setoid.ker (mvpoly_poly_eq_lem_28 F Q) = Setoid.ker G := by
    ext a b
    show (F a, Q a) = (F b, Q b) ↔ G a = G b
    constructor
    · intro e
      simp only [Prod.mk.injEq] at e
      simp only [G, e.1, e.2]
    · intro e
      have e' := fun α => convex_measure_eq_of_zmod_lem_376 (congrFun e α)
      rw [Prod.mk.injEq]
      exact ⟨funext fun α => (e' α).1, funext fun α => (e' α).2⟩
  have h_step_hyp_45158 : IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 F Q) = IsMvpolyPolyIdealEqZeroPred12 W G := by unfold IsMvpolyPolyIdealEqZeroPred12; rw [det_exists_lem_30]
  rw [h_step_hyp_45158]
  have h_eq_hyp_4060 : Loc G := h_eq_hyp_1298.1.comp fun x : (σ → ZMod m) × ((α : σ) → Fin (q α / m)) =>
    fun α => (((x.1 α).val + m * (x.2 α : ℕ) : ℕ) : ZMod (q α))
  have hr : ∀ Y : towerBound → (α : σ) → ZMod (q α), (Set.range Y).ncard ≤ Fintype.card ((α : σ) → ZMod (q α)) :=
    fun Y => (Set.ncard_le_card _).trans Nat.card_eq_fintype_card.le
  have hs0 : 0 ≤ ∑ α, (m : ℝ) / q α := Finset.sum_nonneg fun _ _ => by positivity
  refine log_le_of_ncard_lem W h_step_hyp_21332.1 h_eq_hyp_4060 (hr Z) (hr G) hs0 h₁ ?_
  refine le_trans (convex_measure_iff_lem_124 (B := fun o => ∃ α, core_arithmetic_iff_lem_206 (fun o => Z o α) o ≠
    core_arithmetic_iff_lem_206 (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ)) fun o ho => ?_)
    ((sum_exists_lem_184 _).trans (Finset.sum_le_sum fun α _ => IsConvexMeasureExistsPred82 α))
  by_contra hc
  push Not at hc
  exact ho (funext fun α => zmod_eq_lem_144 (hc α))

theorem convex_measure_prop_of_zmod_lem_180 {Z : towerBound → (α : σ) → ZMod (q α)} {X' : towerBound → (α : σ) → ZMod (q' α)} (h_eq_hyp_4346 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Z X'))
    {m : ℕ} [NeZero m] {F F' : towerBound → σ → ZMod m} {Q : towerBound → (α : σ) → Fin (q α / m)}
    {Q' : towerBound → (α : σ) → Fin (q' α / m)} (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 F Q) (mvpoly_poly_eq_lem_28 F' Q')))
    (IsConvexMeasureExistsPred82 : ∀ α, card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 (fun o => Z o α) o ≠ core_arithmetic_iff_lem_206 (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q α)
    (hX : ∀ α, card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 (fun o => X' o α) o ≠ core_arithmetic_iff_lem_206 (fun o => F' o α) o + (m : ℤ) * ((Q' o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q' α) :
    (MatrixLinearNs1134 fun o α => F o α + F' o α) ∧
      ∀ α, card_abs_prod_le_lem (fun o => F o α + F' o α ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 (fun o => Z o α) (core_arithmetic_iff_lem_206 fun o => X' o α))) o) ≤
        (m : ℝ) / q α + (m : ℝ) / q' α + (q' α : ℝ) / q α := by
  obtain ⟨h_eq_hyp_1298, h_step_hyp_20852, hI⟩ := convex_measure_iff_lem_102.1 hU
  have h_finite_hyp_74 : Indep F' F :=
    (hI.mono (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 F Q) (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 F' Q')).symm
  refine ⟨?_, fun α => ?_⟩
  · convert (Indep.wittSubspaceDef_454 (CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_step_hyp_20852) h_finite_hyp_74 fun x => Equiv.addLeft x).1 using 1
    funext o
    rfl
  obtain ⟨h_diff_hyp, -, h_step_hyp_3226⟩ := convex_measure_iff_lem_102.1 h_eq_hyp_4346
  have h_step_hyp_42240 : MatrixLinearNs1134 fun o => Z o α := ((convex_measure_iff_lem_316 (E := fun α o => Z o α)).1 h_diff_hyp).1 α
  have h_step_hyp_26658 : Indep (fun o => Z o α) (core_arithmetic_iff_lem_206 fun o => X' o α) :=
    h_step_hyp_3226.mono (fun o o' e => congrFun e α) fun o o' e => by
      show (((X' o α).val : ℕ) : ℤ) = (((X' o' α).val : ℕ) : ℤ)
      rw [e]
  have hw := convex_measure_ne_lem_50 h_step_hyp_42240 h_step_hyp_26658 (m := (q' α : ℝ)) fun o => by
    show |(((((X' o α).val : ℕ) : ℤ) : ℝ))| ≤ (q' α : ℝ)
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (ZMod.val_lt (X' o α)).le
  have key : ∀ o, core_arithmetic_iff_lem_206 (fun o => Z o α) o = core_arithmetic_iff_lem_206 (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ) →
      core_arithmetic_iff_lem_206 (fun o => X' o α) o = core_arithmetic_iff_lem_206 (fun o => F' o α) o + (m : ℤ) * ((Q' o α : ℕ) : ℤ) →
      core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 (fun o => Z o α) (core_arithmetic_iff_lem_206 fun o => X' o α)) o = core_arithmetic_iff_lem_206 (fun o => Z o α) o + core_arithmetic_iff_lem_206 (fun o => X' o α) o →
      F o α + F' o α = matrixLinearDef_666 m (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 (fun o => Z o α) (core_arithmetic_iff_lem_206 fun o => X' o α))) o := by
    intro o h1 h2 h3
    simp only [matrixLinearDef_666]
    rw [h3, h1, h2]
    simp only [core_arithmetic_iff_lem_206]
    push_cast
    simp
  calc card_abs_prod_le_lem (fun o => F o α + F' o α ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 (fun o => Z o α) (core_arithmetic_iff_lem_206 fun o => X' o α))) o)
      ≤ card_abs_prod_le_lem (fun o => (core_arithmetic_iff_lem_206 (fun o => Z o α) o ≠ core_arithmetic_iff_lem_206 (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ) ∨
          core_arithmetic_iff_lem_206 (fun o => X' o α) o ≠ core_arithmetic_iff_lem_206 (fun o => F' o α) o + (m : ℤ) * ((Q' o α : ℕ) : ℤ)) ∨
          core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 (fun o => Z o α) (core_arithmetic_iff_lem_206 fun o => X' o α)) o ≠ core_arithmetic_iff_lem_206 (fun o => Z o α) o + core_arithmetic_iff_lem_206 (fun o => X' o α) o) :=
        convex_measure_iff_lem_124 fun o ho => by
          by_contra hc
          push Not at hc
          exact ho (key o hc.1.1 hc.1.2 hc.2)
    _ ≤ _ := convex_measure_ne_lem_36 _ _
    _ ≤ _ := add_le_add (convex_measure_ne_lem_36 _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add (IsConvexMeasureExistsPred82 α) (hX α)) hw

theorem convex_measure_ne_lem_72 {Γ : Type} (A B C : towerBound → Γ) :
    card_abs_prod_le_lem (fun o => A o ≠ C o) ≤ card_abs_prod_le_lem (fun o => A o ≠ B o) + card_abs_prod_le_lem (fun o => C o ≠ B o) := by
  refine le_trans (convex_measure_iff_lem_124 (B := fun o => A o ≠ B o ∨ C o ≠ B o) fun o ho => ?_) (convex_measure_ne_lem_36 _ _)
  by_contra hc
  push Not at hc
  exact ho (hc.1.trans hc.2.symm)

theorem log_card_zmod_le_lem_2 {Z : towerBound → (α : σ) → ZMod (q α)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {S : ℝ} (hS : 0 ≤ S)
    (hq : ∀ α, Real.log (q α) ≤ S) (hσ : (Fintype.card σ : ℝ) ≤ S) :
    H Z ≤ S ^ 2 ∧ Real.log (Fintype.card ((α : σ) → ZMod (q α))) ≤ S ^ 2 := by
  have diff_on_diff_exists_lem_8 : Real.log (Fintype.card ((α : σ) → ZMod (q α))) ≤ S ^ 2 := by
    rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun α _ => by simp [ZMod.card, NeZero.ne]]
    calc ∑ α, Real.log ((Fintype.card (ZMod (q α)) : ℕ) : ℝ) ≤ ∑ _α : σ, S :=
          Finset.sum_le_sum fun α _ => by rw [ZMod.card]; exact hq α
      _ = Fintype.card σ * S := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ S * S := mul_le_mul_of_nonneg_right hσ hS
      _ = S ^ 2 := (sq S).symm
  exact ⟨IsConvexMeasureExistsPred82.H ▸ diff_on_diff_exists_lem_8, diff_on_diff_exists_lem_8⟩

end MatrixLinearNs30
end AnalyticZeroFree
