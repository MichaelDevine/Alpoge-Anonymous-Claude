module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart44

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72

variable {Γ Δ Θ : Type}

theorem convex_measure_le_lem_3616 (A : towerBound → Prop) : 0 ≤ card_abs_prod_le_lem A := measureReal_nonneg
theorem convex_measure_le_lem_142 (A : towerBound → Prop) : card_abs_prod_le_lem A ≤ 1 := measureReal_le_one
theorem convex_measure_iff_lem_124 {A B : towerBound → Prop} (h : ∀ ω, A ω → B ω) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B := measureReal_mono h
theorem convex_measure_eq_zero_lem_322 {A B : towerBound → Prop} (h : ∀ ω, A ω ↔ B ω) : card_abs_prod_le_lem A = card_abs_prod_le_lem B := congrArg card_abs_prod_le_lem (funext fun ω => propext (h ω))
theorem abs_eq_zero_lem_78 {A : towerBound → Prop} (h : ∀ ω, ¬A ω) : card_abs_prod_le_lem A = 0 := by
  rw [card_abs_prod_le_lem, show {ω | A ω} = ∅ from Set.eq_empty_of_forall_notMem h, measureReal_empty]
theorem convex_measure_le_lem_2948 : card_abs_prod_le_lem (fun _ => True) = 1 := by simp [card_abs_prod_le_lem]
theorem convex_measure_le_lem_1426 {A B : towerBound → Prop} {τ : ℝ} (hB : card_abs_prod_le_lem (fun ω => ¬B ω) ≤ τ) (h : ∀ ω, B ω → A ω) :
    card_abs_prod_le_lem (fun ω => ¬A ω) ≤ τ := (convex_measure_iff_lem_124 fun ω => mt (h ω)).trans hB
theorem convex_measure_le_lem_1206 {A B C : towerBound → Prop} (h : ∀ ω, ¬B ω → ¬C ω → ¬A ω) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B + card_abs_prod_le_lem C :=
  calc card_abs_prod_le_lem A ≤ card_abs_prod_le_lem fun ω => B ω ∨ C ω := convex_measure_iff_lem_124 fun ω hA => by_contra fun hn => h ω (hn ∘ .inl) (hn ∘ .inr) hA
    _ ≤ card_abs_prod_le_lem B + card_abs_prod_le_lem C := measureReal_union_le {ω | B ω} {ω | C ω}
theorem convex_measure_ne_lem_24 (Z Z' : towerBound → Γ) (P : Γ → Prop) :
    card_abs_prod_le_lem (fun ω => P (Z ω)) ≤ card_abs_prod_le_lem (fun ω => P (Z' ω)) + card_abs_prod_le_lem fun ω => Z ω ≠ Z' ω :=
  convex_measure_le_lem_1206 fun _ h h' => not_not.1 h' ▸ h
theorem abs_ne_lem_44 (Z Z' : towerBound → Γ) (P : Γ → Prop) :
    |card_abs_prod_le_lem (fun ω => P (Z ω)) - card_abs_prod_le_lem fun ω => P (Z' ω)| ≤ card_abs_prod_le_lem fun ω => Z ω ≠ Z' ω := by
  have h := convex_measure_ne_lem_24 Z' Z P
  rw [convex_measure_eq_zero_lem_322 (A := fun ω => Z' ω ≠ Z ω) fun _ => ne_comm] at h
  exact abs_sub_le_iff.2 ⟨by linarith [convex_measure_ne_lem_24 Z Z' P], by linarith⟩

theorem convex_measure_eq_lem_6678 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Loc Z) (h' : Loc Z') (f : Γ → Δ → Θ) :
    Loc fun ω => f (Z ω) (Z' ω) := (h.mvpoly_poly_eq_lem_28 h').comp fun c => f c.1 c.2
theorem measurable_abs_eq_lem_2 (c : Γ) : Loc fun _ : towerBound => c := ⟨∅, fun _ _ _ => rfl⟩
theorem measurable_abs_eq_lem_6 {A : towerBound → Prop} (h : Loc A) : MeasurableSet {ω | A ω} := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, rfl⟩ := dependsOn_iff_exists_comp.1 hI
  exact (Measurable.of_eval fun n => measurable_pi_apply n.1) (MeasurableSet.of_discrete (s := {x | g x}))
theorem convex_measure_eq_lem_2982 (A : towerBound → Prop) {B : towerBound → Prop} (hB : Loc B) :
    card_abs_prod_le_lem A = card_abs_prod_le_lem (fun ω => A ω ∧ B ω) + card_abs_prod_le_lem fun ω => A ω ∧ ¬B ω :=
  (measureReal_inter_add_sdiff (s := {ω | A ω}) (measurable_abs_eq_lem_6 hB)).symm
theorem sum_mem_lem_1402 {A : towerBound → Prop} {W : towerBound → Γ} (hA : Loc A) (hW : Loc W) {s : Finset Γ} (hs : ∀ ω, W ω ∈ s) :
    card_abs_prod_le_lem A = ∑ w ∈ s, card_abs_prod_le_lem fun ω => A ω ∧ W ω = w := by
  have e : {ω | A ω} = ⋃ w ∈ s, {ω | A ω ∧ W ω = w} := by
    ext ω
    simp [hs ω]
  rw [card_abs_prod_le_lem, e, measureReal_biUnion_finset]
  · rfl
  · exact fun w _ w' _ coeff_ne_zero_of_val_lem => Set.disjoint_left.2 fun ω h h' => coeff_ne_zero_of_val_lem (h.2.symm.trans h'.2)
  · exact fun w _ => measurable_abs_eq_lem_6 (convex_measure_eq_lem_6678 hA hW fun a b => a ∧ b = w)
theorem CoreArithmeticStruct82 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I : Finset CombinatoricsGraphNs16, DependsOn Z (I : Set CombinatoricsGraphNs16) ∧ DependsOn Z' (I : Set CombinatoricsGraphNs16) :=
  let ⟨I, hI⟩ := h.mvpoly_poly_eq_lem_28 h'
  ⟨I, fun _ _ e => congrArg Prod.fst (hI e), fun _ _ e => congrArg Prod.snd (hI e)⟩

theorem convex_measure_eq_lem_6748 {Z : towerBound → Γ} (h : Loc Z) : Indep Z fun _ => () :=
  ⟨h, measurable_abs_eq_lem_2 _, fun _ _ => by simp [card_abs_prod_le_lem]⟩
theorem convex_measure_eq_lem_6492 {Z : towerBound → Γ} {Z' : towerBound → Δ} {Y : towerBound → Θ} (h : Indep Z Z') (hY : IsConvexMeasureEqPred184 Y Z) : Indep Y Z' :=
  h.mono hY fun _ _ e => e
theorem convex_measure_eq_lem_5114 {Z : towerBound → Γ} {Z' : towerBound → Δ} {Y : towerBound → Θ} (h : Indep Z Z') (hY : IsConvexMeasureEqPred184 Y Z') : Indep Z Y :=
  h.mono (fun _ _ e => e) hY
theorem convex_measure_eq_lem_6438 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Indep Z Z') (P : Γ → Prop) (z : Δ) :
    card_abs_prod_le_lem (fun ω => P (Z ω) ∧ Z' ω = z) = card_abs_prod_le_lem (fun ω => P (Z ω)) * card_abs_prod_le_lem fun ω => Z' ω = z := by
  simpa using (convex_measure_eq_lem_6492 h (Y := fun ω => P (Z ω)) fun _ _ e => congrArg P e).2.2 True z
theorem convex_measure_eq_lem_6512 [Fintype Γ] {E : towerBound → Γ} {Z : towerBound → Δ} (hE : MatrixLinearNs1134 E) (h : Indep E Z) (P : Δ → Γ → Prop) :
    card_abs_prod_le_lem (fun ω => P (Z ω) (E ω)) = 𝔼 c, card_abs_prod_le_lem fun ω => P (Z ω) c := by
  rw [sum_mem_lem_1402 (convex_measure_eq_lem_6678 h.2.1 h.1 P) h.1 fun ω => Finset.mem_univ (E ω), Fintype.expect_eq_sum_div_card,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [convex_measure_eq_zero_lem_322 (B := fun ω => P (Z ω) c ∧ E ω = c) fun ω => and_congr_left fun e => by rw [e],
    convex_measure_eq_lem_6438 h.symm (P · c) c, hE.2, mul_one_div]
open Classical in
theorem convex_measure_eq_lem_3454 [Fintype Γ] {E : towerBound → Γ} (hE : MatrixLinearNs1134 E) (P : Γ → Prop) :
    card_abs_prod_le_lem (fun ω => P (E ω)) = 𝔼 c, if P c then (1 : ℝ) else 0 := by
  rw [convex_measure_eq_lem_6512 hE (convex_measure_eq_lem_6748 hE.1) fun _ c => P c]
  refine Finset.expect_congr rfl fun c _ => ?_
  by_cases hc : P c <;> simp [card_abs_prod_le_lem, hc]
open Classical in
theorem card_le_lem_1186 [Fintype Γ] {E : towerBound → Γ} {Z : towerBound → Δ} (hE : MatrixLinearNs1134 E) (h : Indep E Z) (P : Δ → Γ → Prop)
    {m : ℝ} (hm : ∀ ω, ((Finset.univ.filter (P (Z ω))).card : ℝ) ≤ m) :
    card_abs_prod_le_lem (fun ω => P (Z ω) (E ω)) ≤ m / Fintype.card Γ := by
  have hs : ∀ ω, Z ω ∈ h.2.1.convex_measure_eq_lem_52.toFinset := fun ω => by simp
  have matrix_linear_le_lem_796 := sum_mem_lem_1402 (measurable_abs_eq_lem_2 True) h.2.1 hs
  rw [convex_measure_le_lem_2948] at matrix_linear_le_lem_796
  rw [sum_mem_lem_1402 (convex_measure_eq_lem_6678 h.2.1 h.1 P) h.2.1 hs, ← mul_one (m / _), matrix_linear_le_lem_796, Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  obtain ⟨h_step_hyp_41136, rfl⟩ : z ∈ Set.range Z := by simpa using hz
  rw [convex_measure_eq_zero_lem_322 (B := fun ω => P (Z h_step_hyp_41136) (E ω) ∧ Z ω = Z h_step_hyp_41136) fun ω => and_congr_left fun e => by rw [e],
    convex_measure_eq_lem_6438 h, convex_measure_eq_lem_3454 hE, Fintype.expect_eq_sum_div_card, Finset.sum_boole]
  simp only [true_and]
  gcongr
  · exact convex_measure_le_lem_3616 _
  · exact hm h_step_hyp_41136

open Classical in
theorem convex_measure_ne_lem_110 {Z : towerBound → Δ} {V V' : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) (hV : Loc V) (hV' : Loc V') {τ : ℝ}
    (h : ∀ A : Set (Δ × Γ), card_abs_prod_le_lem (fun ω => (Z ω, V ω) ∈ A) - card_abs_prod_le_lem (fun ω => (Z ω, V' ω) ∈ A) ≤ τ) :
    ∃ k : convexMeasureDef_312, convex_measure_eq_lem_1760 k Z = Z ∧ card_abs_prod_le_lem (fun ω => convex_measure_eq_lem_1760 k V' ω ≠ V ω) ≤ τ := by
  obtain ⟨I, hI, hI'⟩ := CoreArithmeticStruct82 (IsConvexMeasureExistsPred82.mvpoly_poly_eq_lem_28 hV) (IsConvexMeasureExistsPred82.mvpoly_poly_eq_lem_28 hV')
  obtain ⟨g, -, hg⟩ := combinatorics_graph_ne_lem_72 hI hI' h
  obtain ⟨good, h_step_hyp_58940⟩ : ∃ good : towerBound → Prop, good = fun ω => convex_measure_eq_lem_1760 g (mvpoly_poly_eq_lem_28 Z V) ω = mvpoly_poly_eq_lem_28 Z V' ω := ⟨_, rfl⟩
  have h_step_hyp_31632 : Loc good := h_step_hyp_58940 ▸ convex_measure_eq_lem_6678 ((IsConvexMeasureExistsPred82.mvpoly_poly_eq_lem_28 hV).convex_measure_eq_lem_1760 g) (IsConvexMeasureExistsPred82.mvpoly_poly_eq_lem_28 hV') Eq
  set h_step_hyp_1364 : towerBound → Prop := convex_measure_eq_lem_1760 g⁻¹ good
  have h_step_hyp_30990 : Loc h_step_hyp_1364 := h_step_hyp_31632.convex_measure_eq_lem_1760 g⁻¹
  have move : ∀ P : Δ × Γ → Prop, card_abs_prod_le_lem (fun ω => P (Z ω, V' ω) ∧ good ω) = card_abs_prod_le_lem fun ω => P (Z ω, V ω) ∧ h_step_hyp_1364 ω := by
    intro P
    rw [← convex_measure_eq_lem_3330 g⁻¹ (convex_measure_eq_lem_6678 (IsConvexMeasureExistsPred82.mvpoly_poly_eq_lem_28 hV') h_step_hyp_31632 fun c b => P c ∧ b)]
    refine convex_measure_eq_zero_lem_322 fun ω => and_congr_left fun e => ?_
    have e' : mvpoly_poly_eq_lem_28 Z V (g.1.symm (g.1 ω)) = mvpoly_poly_eq_lem_28 Z V' (g.1 ω) := by
      rw [h_step_hyp_58940] at e
      exact e
    rw [Equiv.symm_apply_apply] at e'
    exact (iff_of_eq (congrArg P e')).symm
  have law : ConvexMeasureNs752 (fun ω => (Z ω, if good ω then some (V' ω) else none))
      fun ω => (Z ω, if h_step_hyp_1364 ω then some (V ω) else none) := by
    rintro ⟨z, _ | c⟩
    · have h₁ := convex_measure_eq_lem_2982 (fun ω => Z ω = z) h_step_hyp_31632
      have h₂ := convex_measure_eq_lem_2982 (fun ω => Z ω = z) h_step_hyp_30990
      have h₃ := move fun c => c.1 = z
      simp only [Prod.mk.injEq, ite_eq_right_iff, reduceCtorEq, imp_false]
      linarith
    · simpa [and_assoc, and_comm, and_left_comm] using move fun c' => c' = (z, c)
  obtain ⟨k, hk⟩ := conj' (convex_measure_eq_lem_6678 (IsConvexMeasureExistsPred82.mvpoly_poly_eq_lem_28 hV') h_step_hyp_31632 fun c b => (c.1, if b then some c.2 else none))
    (convex_measure_eq_lem_6678 (IsConvexMeasureExistsPred82.mvpoly_poly_eq_lem_28 hV) h_step_hyp_30990 fun c b => (c.1, if b then some c.2 else none)) law
  refine ⟨k, funext fun ω => congrArg Prod.fst (congrFun hk ω), ?_⟩
  have h_step_hyp_23802 : card_abs_prod_le_lem (fun ω => ¬h_step_hyp_1364 ω) ≤ τ := (convex_measure_eq_lem_3330 g⁻¹ (h_step_hyp_31632.comp Not)).trans_le (h_step_hyp_58940 ▸ hg)
  refine convex_measure_le_lem_1426 h_step_hyp_23802 fun ω hω => ?_
  have e := congrArg Prod.snd (congrFun hk ω)
  simp only [Function.comp, ite_eq_left (show h_step_hyp_1364 ω from hω), Option.ite_none_right_eq_some, Option.some.injEq] at e
  exact e.2

theorem convex_measure_ne_lem_80 [Fintype Γ] [Nonempty Γ] {Z : towerBound → Δ} {V : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) (hV : Loc V) {τ : ℝ}
    (h : ∀ A : Set (Δ × Γ), card_abs_prod_le_lem (fun ω => (Z ω, V ω) ∈ A) ≤ (𝔼 c : Γ, card_abs_prod_le_lem fun ω => (Z ω, c) ∈ A) + τ) :
    ∃ E : towerBound → Γ, MatrixLinearNs1134 E ∧ Indep E Z ∧ card_abs_prod_le_lem (fun ω => E ω ≠ V ω) ≤ τ := by
  obtain ⟨E, hE, hi⟩ := sum_eq_zero_of_submodule_card_lem Γ IsConvexMeasureExistsPred82
  obtain ⟨k, hk, hτ⟩ := convex_measure_ne_lem_110 IsConvexMeasureExistsPred82 hV hE.1 (τ := τ) fun A => by
    rw [convex_measure_eq_lem_6512 hE hi fun z c => (z, c) ∈ A]
    linarith [h A]
  exact ⟨convex_measure_eq_lem_1760 k E, hE.convex_measure_eq_lem_1760 k, hk ▸ hi.convex_measure_eq_lem_1760 k, hτ⟩

theorem convex_measure_ne_lem_104 [Fintype Γ] [Nonempty Γ] {L L' : towerBound → Δ} {V E : towerBound → Γ} (hL : Loc L) (hV : Loc V)
    (hE : MatrixLinearNs1134 E) (hi : Indep E L') : ∃ E' : towerBound → Γ, MatrixLinearNs1134 E' ∧ Indep E' L ∧
      card_abs_prod_le_lem (fun ω => E' ω ≠ V ω) ≤ card_abs_prod_le_lem (fun ω => E ω ≠ V ω) + 2 * card_abs_prod_le_lem fun ω => L ω ≠ L' ω := by
  refine convex_measure_ne_lem_80 hL hV fun A => ?_
  have h₁ : card_abs_prod_le_lem (fun ω => (L ω, V ω) ∈ A) ≤ card_abs_prod_le_lem (fun ω => (L' ω, V ω) ∈ A) + card_abs_prod_le_lem fun ω => L ω ≠ L' ω :=
    convex_measure_le_lem_1206 fun _ h h' => not_not.1 h' ▸ h
  have h₂ : card_abs_prod_le_lem (fun ω => (L' ω, V ω) ∈ A) ≤ card_abs_prod_le_lem (fun ω => (L' ω, E ω) ∈ A) + card_abs_prod_le_lem fun ω => E ω ≠ V ω :=
    convex_measure_le_lem_1206 fun _ h h' => not_not.1 h' ▸ h
  have h₃ : (𝔼 c : Γ, card_abs_prod_le_lem fun ω => (L' ω, c) ∈ A) ≤
      𝔼 c : Γ, ((card_abs_prod_le_lem fun ω => (L ω, c) ∈ A) + card_abs_prod_le_lem fun ω => L ω ≠ L' ω) :=
    Finset.expect_le_expect fun c _ => convex_measure_le_lem_1206 fun _ h h' => not_not.1 h' ▸ h
  rw [Finset.expect_add_distrib, Fintype.expect_const] at h₃
  rw [convex_measure_eq_lem_6512 hE hi fun z c => (z, c) ∈ A] at h₂
  linarith

theorem disjoint_exists_lem_30 [Fintype Γ] {Z : towerBound → Δ} {V E₀ : towerBound → Γ} (hV : Loc V) (h₀ : MatrixLinearNs1134 E₀) (hi : Indep E₀ Z)
    (I : Finset CombinatoricsGraphNs16) : ∃ (E : towerBound → Γ) (U : Finset CombinatoricsGraphNs16), Disjoint I U ∧ MatrixLinearNs1134 E ∧ Indep E Z ∧
      card_abs_prod_le_lem (fun ω => E ω ≠ V ω) ≤ card_abs_prod_le_lem (fun ω => E₀ ω ≠ V ω) ∧ IsConvexMeasureEqPred184 E (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 Z V) (IsPrimeLePred116 U)) := by
  have hW := hi.2.1.mvpoly_poly_eq_lem_28 hV
  have hc : ConvexMeasureNs2060 (mvpoly_poly_eq_lem_28 Z V) E₀ (mvpoly_poly_eq_lem_28 Z V) := by
    refine ⟨hW, h₀.1, hW, fun c z e => ?_⟩
    rcases eq_or_ne c e with rfl | coeff_ne_zero_of_val_lem
    · rw [convex_measure_eq_zero_lem_322 (B := fun ω => E₀ ω = z ∧ mvpoly_poly_eq_lem_28 Z V ω = c) (by tauto), mul_comm]
      simp only [and_self]
    · rw [abs_eq_zero_lem_78 fun ω h => coeff_ne_zero_of_val_lem (h.1.symm.trans h.2.2),
        abs_eq_zero_lem_78 (A := fun ω => mvpoly_poly_eq_lem_28 Z V ω = c ∧ mvpoly_poly_eq_lem_28 Z V ω = e) fun ω h => coeff_ne_zero_of_val_lem (h.1.symm.trans h.2),
        zero_mul, zero_mul]
  obtain ⟨I', hI'⟩ := hW
  obtain ⟨g, U, hU, hg, hf⟩ := hc.convex_measure_eq_lem_6604 (fun _ _ e => e) (I := I ∪ I') (hI'.mono (by simp))
  have IsConvexMeasureExistsPred82 : convex_measure_eq_lem_1760 g Z = Z := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  have h_step_hyp_8528 : convex_measure_eq_lem_1760 g V = V := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  refine ⟨convex_measure_eq_lem_1760 g E₀, U, hU.mono_left Finset.subset_union_left, h₀.convex_measure_eq_lem_1760 g, IsConvexMeasureExistsPred82 ▸ hi.convex_measure_eq_lem_1760 g, ?_, hf⟩
  rw [← convex_measure_eq_lem_3330 g (convex_measure_eq_lem_6678 h₀.1 hV Ne)]
  exact convex_measure_iff_lem_124 fun ω h e => h (e.trans (congrFun h_step_hyp_8528 ω))

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72
