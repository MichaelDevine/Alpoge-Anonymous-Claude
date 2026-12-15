module

public import Proofs.CombinatoricsGraph.HeightTransferConvexMeasureReduction

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.HeightTransfer
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J : Type} [Fintype J] {π : Equiv.Perm J} {R L : Type} [Fintype R] [Fintype L] {k τ w D i : ℕ} {p : TensorLiouvilleNs32}
  {γ : ℝ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w) (e₃ : Bool ⊕ R ↪ Fin w)
  {A : Bool → (ConvexMeasureNs1100 (Bool ⊕ R) w ⊕ Bool × L → F) → ConvexMeasureNs1494} {c : J → Option (Bool × Fin τ) → F}

def CombinatoricsGraphNs194.MatrixLinearNs298 (C : CombinatoricsGraphNs194 π) (α : J × PolynomialRingsNs1906 (Bool ⊕ R) → F) (r : J × Bool) (μ : ConvexMeasureNs1100 (Bool ⊕ R) w → F) : Prop :=
  ∀ o : Option (Bool ⊕ R), propIndicator (C.σ r.2 r.1 ≠ r.1) * o.elim 1 (fun j => μ (.inl j)) = α (r.1, .inr (r.2, o))
def CombinatoricsGraphNs194.combinatoricsGraphDef_112 (C : CombinatoricsGraphNs194 π) (A : Bool → (ConvexMeasureNs1100 (Bool ⊕ R) w ⊕ Bool × L → F) → ConvexMeasureNs1494) (α : J × PolynomialRingsNs1906 (Bool ⊕ R) → F)
    (X : J × Bool → Bool × L → F) (r : J × Bool) : ConvexMeasureNs1494 :=
  ∑ μ, (propIndicator (C.MatrixLinearNs298 α r μ) * if C.coreArithmeticDef_2282 r = r then 1 else propIndicator (C.MatrixLinearNs298 α (C.coreArithmeticDef_2282 r) μ)) * C.IsConvexMeasureExistsPred2 A X r μ
def sumDef_256 (c : J → Option (Bool × Fin τ) → F) (l w : ℕ) (γ : ℝ) (α : J × PolynomialRingsNs1906 (Bool ⊕ R) → F) (r : J × Bool) : ℝ :=
  (if c r.1 none = 1 then 1 else 0 : ℝ) * (l + 5 / 2 * w) - wt (fun o => α (r.1, .inr (r.2, o))) * w / 2 +
    γ * wt fun b => α (r.1, .inr (r.2, some (.inl b)))

lemma combinatorics_graph_prop_of_sum_prod_lem (hk : card J ≤ 2 ^ k) (h2 : IsCombinatoricsGraphNeZeroPred10 A) (h : WittSubspaceNs1054 c π) (C : CombinatoricsGraphNs194 π) (α : J × PolynomialRingsNs1906 (Bool ⊕ R) → F) (x) :
    ∑ y, propIndicator (∀ j, y (j, .inl (.inl true)) = α j) * (core_arithmetic_eq_lem_23790 e₁ e₂ e₃ A c x y * CoreArithmeticInjNs2 y) =
      propIndicator (∀ j b, c j none = α (j, .inl b)) * ∑ v, ∏ r : C.CoreArithmeticNs42, C.combinatoricsGraphDef_112 A α (matrixLinearDef_28 x v) r := by
  rw [combinatorics_graph_prop_of_sum_prod_lem_8 e₁ e₂ e₃ hk h2 h C, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [CombinatoricsGraphNs194.combinatoricsGraphDef_112, ← sum_prod_eq_lem_138, mul_sum]
  refine sum_congr rfl fun μ _ => ?_
  rw [prod_mul_distrib, ← mul_assoc]
  congr 1
  have split : (∀ j, C.idealIdealDef e₁ e₂ e₃ c (fun p => μ (C.rep p)) (j, .inl (.inl true)) = α j) ↔
      (∀ j b, c j none = α (j, .inl b)) ∧ ∀ p, C.MatrixLinearNs298 α p (μ (C.rep p)) := by
    simp only [Prod.forall, Sum.forall, forall_and, CombinatoricsGraphNs194.idealIdealDef, combinatorics_graph_eq_lem_5906, combinatorics_graph_ne_lem_12 e₁ e₂ e₃ hk, CombinatoricsGraphNs194.MatrixLinearNs298]
  rw [core_arithmetic_eq_lem_7614 split, prod_eq_lem_524, ← prod_eq_lem_438 fun p => C.MatrixLinearNs298 α p (μ (C.rep p)), prod_pair C.derivDef_2]
  exact congrArg _ (prod_congr (by ext; simp) fun r _ => by rw [C.combinatorics_graph_eq_lem_3770, C.combinatorics_graph_eq_lem_5870]; congr)

lemma combinatorics_graph_eq_lem_6160 (h : WittSubspaceNs1054 c π) (C : CombinatoricsGraphNs194 π) {r : J × Bool} (n : C.coreArithmeticDef_2282 r ≠ r) (b : Bool) :
    c (cond b (C.coreArithmeticDef_2282 r) r).1 none = 1 := by
  refine by_contra fun t => n ((C.combinatorics_graph_iff_lem_442 r).2 ?_)
  cases b
  exacts [C.fix _ _ (h.idle _ t), (C.fix r.2 _ (h.idle _ t)).symm.trans (C.inv ..)]

section
variable {Λ : Type} {sd : Λ → Bool} {vr : J × Bool → Bool × L → Λ} {α : J × PolynomialRingsNs1906 (Bool ⊕ R) → F} {r : J × Bool}

lemma combinatorics_graph_eq_lem_1594 (C : CombinatoricsGraphNs194 π) {t : Bool} (h0 : ∀ q, sd (vr r q) = t) (h1 : ∀ q, sd (vr (C.coreArithmeticDef_2282 r) q) = t) :
    CutOutInWeight sd 0 fun z => C.combinatoricsGraphDef_112 A α (fun p q => z (vr p q)) r := by
  refine .core_arithmetic_eq_lem_236 t fun z z' e => ?_
  have : ∀ b q, z (vr (cond b (C.coreArithmeticDef_2282 r) r) q) = z' (vr (cond b (C.coreArithmeticDef_2282 r) r) q) := by
    rintro (_ | _) q; exacts [e _ (h0 q), e _ (h1 q)]
  simp only [CombinatoricsGraphNs194.combinatoricsGraphDef_112, CombinatoricsGraphNs194.IsConvexMeasureExistsPred2, this, fun q => e _ (h0 q)]

lemma combinatorics_graph_eq_lem_5708 (h_det_ne_zero_hyp_26 : 0 ≤ γ) (C : CombinatoricsGraphNs194 π) (n : C.coreArithmeticDef_2282 r = r)
    (h0 : ∀ q, sd (vr r q) = (decide (c r.1 none = 1) && q.1)) :
    CutOutInWeight sd (sumDef_256 c (card L) w γ α r) fun z => C.combinatoricsGraphDef_112 A α (fun p q => z (vr p q)) r := by
  have n' := (C.combinatorics_graph_iff_lem_442 r).1 n
  by_cases t : ∀ o, 0 = α (r.1, .inr (r.2, o))
  swap
  · exact CutOutInWeight.mvpoly_poly_eq_lem_20.congr fun z => by simp [CombinatoricsGraphNs194.combinatoricsGraphDef_112, CombinatoricsGraphNs194.MatrixLinearNs298, n', t]
  refine ((CutOutInWeight.sum_prod_mem_of_mvpoly_poly_lem fun i => CutOutInWeight.core_arithmetic_eq_lem_10314 (vr r (false, i)) (vr r (true, i))).mono ?_).congr fun z => ?_
  · by_cases u : c r.1 none = 1 <;> simp [sumDef_256, h0, ← t, wt, u]
  · simp [CombinatoricsGraphNs194.combinatoricsGraphDef_112, CombinatoricsGraphNs194.MatrixLinearNs298, CombinatoricsGraphNs194.IsConvexMeasureExistsPred2, n, n', ← t, prod_eq_lem_524, prod_eq_lem_438]

lemma combinatorics_graph_eq_lem_3394 (h : ConvexMeasureReductionNs D i p γ A) (hc : WittSubspaceNs1054 c π) (C : CombinatoricsGraphNs194 π) (n : C.coreArithmeticDef_2282 r ≠ r)
    (h0 : ∀ b q, sd (vr (cond b (C.coreArithmeticDef_2282 r) r) q) = q.1) :
    CutOutInWeight sd (sumDef_256 c (card L) w γ α r + sumDef_256 c (card L) w γ α (C.coreArithmeticDef_2282 r))
      fun z => C.combinatoricsGraphDef_112 A α (fun p q => z (vr p q)) r := by
  have n0 : C.σ r.2 r.1 ≠ r.1 := mt (C.combinatorics_graph_iff_lem_442 r).2 n
  have n1 : C.σ (C.coreArithmeticDef_2282 r).2 (C.coreArithmeticDef_2282 r).1 ≠ (C.coreArithmeticDef_2282 r).1 := mt (C.combinatorics_graph_iff_lem_442 _).2 (by rw [C.combinatorics_graph_iff_lem_420]; exact n.symm)
  let a : Bool ⊕ R → F := fun j => α (r.1, .inr (r.2, some j))
  by_cases t : (∀ o : Option _, α (r.1, .inr (r.2, o)) = o.elim 1 a) ∧
    ∀ o : Option _, α ((C.coreArithmeticDef_2282 r).1, .inr ((C.coreArithmeticDef_2282 r).2, o)) = o.elim 1 a
  swap
  · refine CutOutInWeight.mvpoly_poly_eq_lem_20.congr fun z => sum_eq_zero fun μ _ => mul_eq_zero_of_left (by_contra fun e => t ?_) _
    rw [if_neg n, tensor_liouville_eq_zero_lem_10] at e
    obtain ⟨a0, a1⟩ := prod_eq_lem_388 e
    simp only [CombinatoricsGraphNs194.MatrixLinearNs298, core_arithmetic_eq_zero_lem_194 n0, core_arithmetic_eq_zero_lem_194 n1, one_mul] at a0 a1
    simp only [a, ← a0, ← a1, Option.elim_some, implies_true, and_self]
  have am : ∀ μ : ConvexMeasureNs1100 (Bool ⊕ R) w → F, C.MatrixLinearNs298 α r μ ∧ C.MatrixLinearNs298 α (C.coreArithmeticDef_2282 r) μ ↔ (fun j => μ (.inl j)) = a := fun μ => by
    simp only [CombinatoricsGraphNs194.MatrixLinearNs298, core_arithmetic_eq_zero_lem_194 n0, core_arithmetic_eq_zero_lem_194 n1, one_mul, t.1, t.2, and_self, Option.forall, Option.elim, true_and,
      funext_iff]
  refine (((h.cut a).core_arithmetic_eq_lem_22754 (fun q => vr (cond q.1 (C.coreArithmeticDef_2282 r) r) q.2) fun q => h0 _ _).mono (le_of_eq ?_)).congr
    fun z => ?_
  · have u0 := combinatorics_graph_eq_lem_6160 hc C n false
    have u1 := combinatorics_graph_eq_lem_6160 hc C n true
    have wo : wt (fun o : Option _ => o.elim 1 a) = 1 + wt a := by
      rw [wt, wt, card_filter, card_filter, Fintype.sum_option]; rfl
    simp only [Bool.cond_true, Bool.cond_false] at u0 u1
    simp only [sumDef_256, u0, u1, t.1, t.2, wo, ite_true, Option.elim_some, core_arithmetic_eq_lem_15176]
    push_cast; ring
  · simp only [CombinatoricsGraphNs194.combinatoricsGraphDef_112, CombinatoricsGraphNs194.IsConvexMeasureExistsPred2, if_neg n, tensor_liouville_eq_zero_lem_10, am, sum_eq_lem_2580 (U := Bool ⊕ R), Sum.elim_inl, ← mul_sum, sum_exists_lem_338]
end

lemma combinatorics_graph_prop_of_sum_prod_lem_4 (hk : card J ≤ 2 ^ k) (h_det_ne_zero_hyp_26 : 0 ≤ γ) (h : ConvexMeasureReductionNs D i p γ A) (hc : WittSubspaceNs1054 c π) (C : CombinatoricsGraphNs194 π)
    (α : J × PolynomialRingsNs1906 (Bool ⊕ R) → F) (s : Bool) :
    CutOutInWeight (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1) (∑ j, sumDef_256 c (card L) w γ α (j, s))
      fun x => ∑ v, ∏ r : C.CoreArithmeticNs42, C.combinatoricsGraphDef_112 A α (matrixLinearDef_28 x v) r := by
  let sd := Sum.elim (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
    fun q : J × L => decide (c q.1 none = 1) && !s
  let vr := fun (p : J × Bool) (q : Bool × L) =>
    (if q.1 = p.2 then .inl (p.1, q) else .inr (p.1, q.2) : J × Bool × L ⊕ J × L)
  let cs := fun p : J × Bool => if p.2 = s then sumDef_256 c (card L) w γ α p else 0
  have side : ∀ p q, sd (vr p q) = (decide (c p.1 none = 1) && if p.2 = s then q.1 else p.2) := by
    rintro ⟨j, _ | _⟩ ⟨_ | _, i⟩ <;> cases s <;> simp [sd, vr]
  have artin_galois_eq_lem_548 : ∀ r : C.CoreArithmeticNs42, CutOutInWeight sd (cs r + if C.coreArithmeticDef_2282 r = r then 0 else cs (C.coreArithmeticDef_2282 r))
      fun z => C.combinatoricsGraphDef_112 A α (fun p q => z (vr p q)) r := fun ⟨r, _⟩ => by
    have log_sum_prod_exists_lem : (C.coreArithmeticDef_2282 r).2 = r.2 := rfl
    by_cases e : r.2 = s <;> by_cases n : C.coreArithmeticDef_2282 r = r <;> simp only [cs, log_sum_prod_exists_lem, e, n, ite_true, ite_false, add_zero]
    · exact combinatorics_graph_eq_lem_5708 h_det_ne_zero_hyp_26 C n fun q => by simp [side, e]
    · refine combinatorics_graph_eq_lem_3394 h hc C n fun b q => ?_
      rw [side, combinatorics_graph_eq_lem_6160 hc C n b]; cases b <;> simp [log_sum_prod_exists_lem, e]
    · exact combinatorics_graph_eq_lem_1594 C (t := decide (c r.1 none = 1) && r.2) (fun q => by simp [side, e]) fun q => by simp [side, e, n]
    · have u0 := combinatorics_graph_eq_lem_6160 hc C n false
      have u1 := combinatorics_graph_eq_lem_6160 hc C n true
      simp only [Bool.cond_true, Bool.cond_false] at u0 u1
      exact combinatorics_graph_eq_lem_1594 C (t := r.2) (fun q => by simp [side, e, u0]) fun q => by simp [side, e, u1, log_sum_prod_exists_lem]
  refine ((CutOutInWeight.core_arithmetic_prop_lem_8 _ (CutOutInWeight.sum_prod_mem_of_mvpoly_poly_lem artin_galois_eq_lem_548)).mono (le_of_eq ?_)).congr fun x => ?_
  · have : ∑ p, cs p = ∑ j, sumDef_256 c (card L) w γ α (j, s) := by simp [cs, Fintype.sum_prod_type]
    rw [← this, sum_pair C.derivDef_2 cs]
    exact sum_congr (by ext; simp) fun _ _ => by congr
  · simp only [vr, apply_ite (Sum.elim x _), Sum.elim_inl, Sum.elim_inr]
    rfl

theorem sum_eq_lem_2316 (hk : card J ≤ 2 ^ k) (h_det_ne_zero_hyp_26 : 0 ≤ γ) (h : ConvexMeasureReductionNs D i p γ A) (hc : WittSubspaceNs1054 c π)
    (α : J × PolynomialRingsNs1906 (Bool ⊕ R) → F) :
    CutOutInWeight (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
      (wt (c · none) * (card L + 3 * w) - wt α * w / 4 +
        γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))))
      fun x => ∑ y, propIndicator (∀ j, y (j, .inl (.inl true)) = α j) * (core_arithmetic_eq_lem_23790 e₁ e₂ e₃ A c x y * CoreArithmeticInjNs2 y) := by
  obtain ⟨C⟩ := combinatorics_graph_eq_lem_3694 π
  by_cases q : ∀ j b, c j none = α (j, .inl b)
  swap
  · exact CutOutInWeight.mvpoly_poly_eq_lem_20.congr fun x => by rw [combinatorics_graph_prop_of_sum_prod_lem e₁ e₂ e₃ hk h.mask hc C, core_arithmetic_eq_zero_lem_742 q, zero_mul]
  have total : ∑ j, sumDef_256 c (card L) w γ α (j, false) + ∑ j, sumDef_256 c (card L) w γ α (j, true) =
      2 * (wt (c · none) * (card L + 3 * w) - wt α * w / 4) +
        γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))) := by
    simp only [sumDef_256, wt, card_filter, Fintype.sum_prod_type, Fintype.sum_sum_type, ← q, Nat.cast_sum,
      Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Fintype.sum_bool, sum_add_distrib, sum_sub_distrib,
      ← sum_mul, ← mul_sum, ← sum_div]
    ring
  have pos : 0 ≤ γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))) := by positivity
  obtain ⟨s, hs⟩ : ∃ s, ∑ j, sumDef_256 c (card L) w γ α (j, s) ≤ wt (c · none) * (card L + 3 * w) - wt α * w / 4 +
      γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))) := by
    by_contra! H
    linarith [H false, H true]
  exact ((combinatorics_graph_prop_of_sum_prod_lem_4 hk h_det_ne_zero_hyp_26 h hc C α s).mono hs).congr fun x => by
    rw [combinatorics_graph_prop_of_sum_prod_lem e₁ e₂ e₃ hk h.mask hc C, core_arithmetic_eq_zero_lem_194 q, one_mul]

end
end PlacedTensorLiouville.PlaquetteModels.HeightTransfer
