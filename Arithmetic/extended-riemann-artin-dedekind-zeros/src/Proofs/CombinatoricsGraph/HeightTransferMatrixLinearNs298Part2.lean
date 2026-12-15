module

public import Proofs.CombinatoricsGraph.HeightTransferConvexMeasureReductionPart2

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
variable {J : Type} [Fintype J] {π : Equiv.Perm J} {R L : Type} [Fintype R] [Fintype L]
  {k τ w D i : ℕ} {p : TensorLiouvilleNs32} {γ : ℝ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w)
  (e₃ : Bool ⊕ R ↪ Fin w) {A : Bool → (ConvexMeasureNs1100 (Bool ⊕ R) w ⊕ Bool × L → F) → ConvexMeasureNs1494}
  {c : J → Option (Bool × Fin τ) → F}

def CombinatoricsGraphNs194.MatrixLinearNs298 (C : CombinatoricsGraphNs194 π) (α : J × PolynomialRingsNs1906 (Bool ⊕ R) → F) (r : J × Bool) (μ : ConvexMeasureNs1100 (Bool ⊕ R) w → F) :
    Prop :=
  ∀ o : Option (Bool ⊕ R),
    propIndicator (C.σ r.2 r.1 ≠ r.1) * o.elim 1 (fun j => μ (.inl j)) = α (r.1, .inr (r.2, o))
def CombinatoricsGraphNs194.combinatoricsGraphDef_112 (C : CombinatoricsGraphNs194 π) (A : Bool → (ConvexMeasureNs1100 (Bool ⊕ R) w ⊕ Bool × L → F) → ConvexMeasureNs1494)
    (α : J × PolynomialRingsNs1906 (Bool ⊕ R) → F) (X : J × Bool → Bool × L → F) (r : J × Bool) : ConvexMeasureNs1494 :=
  ∑ μ, (propIndicator (C.MatrixLinearNs298 α r μ) * if C.coreArithmeticDef_2282 r = r then 1 else propIndicator (C.MatrixLinearNs298 α (C.coreArithmeticDef_2282 r) μ)) *
    C.IsConvexMeasureExistsPred2 A X r μ
def sumDef_256 (c : J → Option (Bool × Fin τ) → F) (l w : ℕ) (γ : ℝ) (α : J × PolynomialRingsNs1906 (Bool ⊕ R) → F)
    (r : J × Bool) : ℝ :=
  (if c r.1 none = 1 then 1 else 0 : ℝ) * (l + 5 / 2 * w) -
      wt (fun o => α (r.1, .inr (r.2, o))) * w / 2 +
    γ * wt fun b => α (r.1, .inr (r.2, some (.inl b)))

lemma combinatorics_graph_prop_of_sum_prod_lem (hk : card J ≤ 2 ^ k) (h2 : IsCombinatoricsGraphNeZeroPred10 A) (h : WittSubspaceNs1054 c π) (C : CombinatoricsGraphNs194 π)
    (α : J × PolynomialRingsNs1906 (Bool ⊕ R) → F) (x) :
    ∑ y, propIndicator (∀ j, y (j, .inl (.inl true)) = α j) * (core_arithmetic_eq_lem_23790 e₁ e₂ e₃ A c x y * CoreArithmeticInjNs2 y) =
      propIndicator (∀ j b, c j none = α (j, .inl b)) * ∑ v, ∏ r : C.CoreArithmeticNs42, C.combinatoricsGraphDef_112 A α (matrixLinearDef_28 x v) r := by
  refine (combinatorics_graph_prop_of_sum_prod_lem_8 e₁ e₂ e₃ hk h2 h C x fun y => propIndicator (∀ j, y (j, .inl (.inl true)) = α j)).trans ?_
  have hc : ∀ μ : C.CoreArithmeticNs42 → ConvexMeasureNs1100 (Bool ⊕ R) w → F,
      (propIndicator (∀ j, C.idealIdealDef e₁ e₂ e₃ c (fun p => μ (C.rep p)) (j, .inl (.inl true)) = α j) : ConvexMeasureNs1494) =
        propIndicator (∀ j b, c j none = α (j, .inl b)) * propIndicator (∀ p, C.MatrixLinearNs298 α p (μ (C.rep p))) := fun μ => by
    rw [tensor_liouville_eq_zero_lem_10]
    exact core_arithmetic_eq_lem_7614 (by
      simp only [CombinatoricsGraphNs194.MatrixLinearNs298, CombinatoricsGraphNs194.idealIdealDef, Prod.forall, Sum.forall, combinatorics_graph_eq_lem_5906, combinatorics_graph_ne_lem_12 e₁ e₂ e₃ hk C,
        forall_and])
  have e : ∀ μ : C.CoreArithmeticNs42 → ConvexMeasureNs1100 (Bool ⊕ R) w → F, (propIndicator (∀ p, C.MatrixLinearNs298 α p (μ (C.rep p))) : ConvexMeasureNs1494) =
      ∏ r : C.CoreArithmeticNs42, (propIndicator (C.MatrixLinearNs298 α r (μ r)) *
        if C.coreArithmeticDef_2282 r = r then 1 else propIndicator (C.MatrixLinearNs298 α (C.coreArithmeticDef_2282 r) (μ r))) :=
    fun μ => by
      rw [← prod_eq_lem_438, prod_pair C.derivDef_2]
      exact prod_congr (by ext; simp) fun r _ => by simp only [C.combinatorics_graph_eq_lem_3770, C.combinatorics_graph_eq_lem_5870]
  simp only [hc, e, mul_assoc, ← mul_sum, ← prod_mul_distrib, CombinatoricsGraphNs194.combinatoricsGraphDef_112]
  refine congrArg (propIndicator (∀ j b, c j none = α (j, .inl b)) * ·) (sum_congr rfl fun v _ => ?_)
  exact sum_prod_eq_lem_138 fun (r : C.CoreArithmeticNs42) μ => propIndicator (C.MatrixLinearNs298 α r μ) *
    ((if C.coreArithmeticDef_2282 r = r then 1 else propIndicator (C.MatrixLinearNs298 α (C.coreArithmeticDef_2282 r) μ)) * C.IsConvexMeasureExistsPred2 A (matrixLinearDef_28 x v) r μ)

lemma combinatorics_graph_eq_lem_6160 (h : WittSubspaceNs1054 c π) (C : CombinatoricsGraphNs194 π) {r : J × Bool} (n : C.coreArithmeticDef_2282 r ≠ r) (b : Bool) :
    c (cond b (C.coreArithmeticDef_2282 r) r).1 none = 1 := by
  have n' : C.σ r.2 r.1 ≠ r.1 := mt (C.combinatorics_graph_iff_lem_442 r).2 n
  by_contra t
  cases b
  · exact n' (C.fix _ _ (h.idle _ t))
  · have e := C.fix r.2 _ (h.idle _ t)
    simp only [cond_true, CombinatoricsGraphNs194.coreArithmeticDef_2282, C.inv] at e
    exact n' e.symm

section
variable {Λ : Type} {sd : Λ → Bool} {vr : J × Bool → Bool × L → Λ} {α : J × PolynomialRingsNs1906 (Bool ⊕ R) → F}
  {r : J × Bool}

lemma combinatorics_graph_eq_lem_1594 (C : CombinatoricsGraphNs194 π) {t : Bool} (h0 : ∀ q, sd (vr r q) = t)
    (h1 : ∀ q, sd (vr (C.coreArithmeticDef_2282 r) q) = t) :
    CutOutInWeight sd 0 fun z => C.combinatoricsGraphDef_112 A α (fun p q => z (vr p q)) r := by
  refine CutOutInWeight.core_arithmetic_eq_lem_236 t fun z z' H => ?_
  have e0 : ∀ q, z (vr r q) = z' (vr r q) := fun q => H _ (h0 q)
  have e1 : ∀ q, z (vr (C.coreArithmeticDef_2282 r) q) = z' (vr (C.coreArithmeticDef_2282 r) q) := fun q => H _ (h1 q)
  simp only [CombinatoricsGraphNs194.combinatoricsGraphDef_112, CombinatoricsGraphNs194.IsConvexMeasureExistsPred2, Fintype.prod_bool, cond_true, cond_false, e0, e1]

lemma combinatorics_graph_eq_lem_5708 (h_det_ne_zero_hyp_26 : 0 ≤ γ) (C : CombinatoricsGraphNs194 π) (n : C.coreArithmeticDef_2282 r = r)
    (h0 : ∀ q, sd (vr r q) = (decide (c r.1 none = 1) && q.1)) :
    CutOutInWeight sd (sumDef_256 c (card L) w γ α r) fun z => C.combinatoricsGraphDef_112 A α (fun p q => z (vr p q)) r := by
  have hs : C.σ r.2 r.1 = r.1 := (C.combinatorics_graph_iff_lem_442 r).1 n
  by_cases ha : ∀ o, α (r.1, .inr (r.2, o)) = 0
  · have core_arithmetic_eq_lem_15176 : ∀ z : Λ → F, C.combinatoricsGraphDef_112 A α (fun p q => z (vr p q)) r =
        propIndicator (∀ i, z (vr r (false, i)) = z (vr r (true, i))) := fun z => by
      simp [CombinatoricsGraphNs194.combinatoricsGraphDef_112, CombinatoricsGraphNs194.IsConvexMeasureExistsPred2, CombinatoricsGraphNs194.MatrixLinearNs298, n, hs, ha, ← tensor_liouville_eq_zero_lem_10]
    have polynomial_rings_lt_lem_158 : wt (fun o => α (r.1, .inr (r.2, o))) = 0 :=
      card_eq_zero.2 (filter_eq_empty_iff.2 fun o _ => by simp only [ha]; decide)
    have abelianHeightsDef_260 : wt (fun b => α (r.1, .inr (r.2, some (.inl b)))) = 0 :=
      card_eq_zero.2 (filter_eq_empty_iff.2 fun o _ => by simp only [ha]; decide)
    refine ((CutOutInWeight.sum_prod_mem_of_mvpoly_poly_lem fun i => CutOutInWeight.core_arithmetic_eq_lem_10314 (sd := sd) (vr r (false, i)) (vr r (true, i))).mono
      ?_).congr fun z => by rw [core_arithmetic_eq_lem_15176, ← prod_eq_lem_438]
    by_cases hc : c r.1 none = 1 <;> simp [sumDef_256, polynomial_rings_lt_lem_158, abelianHeightsDef_260, h0, hc] <;> positivity
  · push_neg at ha
    obtain ⟨o, ho⟩ := ha
    refine CutOutInWeight.mvpoly_poly_eq_lem_20.congr fun z => sum_eq_zero fun μ _ => ?_
    rw [core_arithmetic_eq_zero_lem_742 (fun hA => ho (by simpa [hs] using (hA o).symm)), zero_mul, zero_mul]

lemma combinatorics_graph_eq_lem_3394 (h : ConvexMeasureReductionNs D i p γ A) (hc : WittSubspaceNs1054 c π) (C : CombinatoricsGraphNs194 π) (n : C.coreArithmeticDef_2282 r ≠ r)
    (h0 : ∀ b q, sd (vr (cond b (C.coreArithmeticDef_2282 r) r) q) = q.1) :
    CutOutInWeight sd (sumDef_256 c (card L) w γ α r + sumDef_256 c (card L) w γ α (C.coreArithmeticDef_2282 r))
      fun z => C.combinatoricsGraphDef_112 A α (fun p q => z (vr p q)) r := by
  obtain ⟨a, ha⟩ : ∃ a : Bool ⊕ R → F, a = fun j => α (r.1, .inr (r.2, some j)) := ⟨_, rfl⟩
  have n' : C.σ r.2 r.1 ≠ r.1 := mt (C.combinatorics_graph_iff_lem_442 r).2 n
  have n'' : C.σ r.2 (C.σ r.2 r.1) ≠ C.σ r.2 r.1 := by rw [C.inv]; exact n'.symm
  by_cases hQ : (∀ o, α (r.1, .inr (r.2, o)) = o.elim 1 a) ∧
      ∀ o, α (C.σ r.2 r.1, .inr (r.2, o)) = o.elim 1 a
  · obtain ⟨q0, witt_subspace_eq_lem_336⟩ := hQ
    have h_measurable_hyp_14 : ∀ μ : ConvexMeasureNs1100 (Bool ⊕ R) w → F,
        (C.MatrixLinearNs298 α r μ ∧ C.MatrixLinearNs298 α (C.coreArithmeticDef_2282 r) μ) ↔ (fun j => μ (.inl j)) = a := fun μ => by
      simp only [CombinatoricsGraphNs194.MatrixLinearNs298, CombinatoricsGraphNs194.coreArithmeticDef_2282, n', n'', ne_eq, not_false_eq_true, core_arithmetic_eq_zero_lem_910, one_mul, q0, witt_subspace_eq_lem_336,
        and_self]
      exact ⟨fun H => funext fun j => H (some j), fun e o => by rw [e]⟩
    have zmodDef_48 : ∀ X : J × Bool → Bool × L → F, C.combinatoricsGraphDef_112 A α X r =
        ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) (X (cond b (C.coreArithmeticDef_2282 r) r))) := fun X => by
      simp only [CombinatoricsGraphNs194.combinatoricsGraphDef_112, CombinatoricsGraphNs194.IsConvexMeasureExistsPred2, n, ↓reduceIte, tensor_liouville_eq_zero_lem_10, h_measurable_hyp_14]
      rw [sum_eq_lem_2580]
      simp only [Sum.elim_inl, ← mul_sum]
      exact sum_exists_lem_338 _ _
    have c0 : c r.1 none = 1 := combinatorics_graph_eq_lem_6160 hc C n false
    have c1 : c (C.σ r.2 r.1) none = 1 := combinatorics_graph_eq_lem_6160 hc C n true
    have wo : wt (fun o : Option (Bool ⊕ R) => o.elim 1 a) = 1 + wt a := by
      rw [wt, wt, card_filter, card_filter, Fintype.sum_option]
      exact congrArg (· + _) (if_pos rfl)
    refine (((h.cut a).core_arithmetic_eq_lem_22754 (h_step_hyp_1342 := sd) (fun q => vr (cond q.1 (C.coreArithmeticDef_2282 r) r) q.2)
      fun q => h0 _ _).mono (le_of_eq ?_)).congr fun z => zmodDef_48 fun p q => z (vr p q)
    simp [sumDef_256, CombinatoricsGraphNs194.coreArithmeticDef_2282, c0, c1, q0, witt_subspace_eq_lem_336, wo, core_arithmetic_eq_lem_15176]
    ring
  · refine CutOutInWeight.mvpoly_poly_eq_lem_20.congr fun z => ?_
    simp only [CombinatoricsGraphNs194.combinatoricsGraphDef_112, n, ↓reduceIte]
    refine sum_eq_zero fun μ _ => ?_
    rw [tensor_liouville_eq_zero_lem_10, core_arithmetic_eq_zero_lem_742, zero_mul]
    rintro ⟨h1, h2⟩
    have matrixLinearDef_936 : ∀ o, α (r.1, .inr (r.2, o)) = o.elim 1 fun j => μ (.inl j) := fun o => by
      simpa [n'] using (h1 o).symm
    have g1 : ∀ o, α (C.σ r.2 r.1, .inr (r.2, o)) = o.elim 1 fun j => μ (.inl j) := fun o => by
      simpa [n'', CombinatoricsGraphNs194.coreArithmeticDef_2282] using (h2 o).symm
    have matrix_linear_eq_lem_13958 : a = fun j => μ (.inl j) := by rw [ha]; exact funext fun j => matrixLinearDef_936 (some j)
    exact hQ ⟨fun o => (matrixLinearDef_936 o).trans (by rw [matrix_linear_eq_lem_13958]), fun o => (g1 o).trans (by rw [matrix_linear_eq_lem_13958])⟩
end

lemma combinatorics_graph_prop_of_sum_prod_lem_4 (hk : card J ≤ 2 ^ k) (h_det_ne_zero_hyp_26 : 0 ≤ γ) (h : ConvexMeasureReductionNs D i p γ A) (hc : WittSubspaceNs1054 c π)
    (C : CombinatoricsGraphNs194 π) (α : J × PolynomialRingsNs1906 (Bool ⊕ R) → F) (s : Bool) :
    CutOutInWeight (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
      (∑ j, sumDef_256 c (card L) w γ α (j, s))
      fun x => ∑ v, ∏ r : C.CoreArithmeticNs42, C.combinatoricsGraphDef_112 A α (matrixLinearDef_28 x v) r := by
  obtain ⟨vr, h_step_hyp_868⟩ : ∃ vr : J × Bool → Bool × L → (J × Bool × L) ⊕ (J × L),
      ∀ p q, vr p q = if q.1 = p.2 then .inl (p.1, q) else .inr (p.1, q.2) := ⟨_, fun _ _ => rfl⟩
  have artin_galois_eq_lem_3870 : ∀ p q, Sum.elim (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
      (fun q : J × L => decide (c q.1 none = 1) && !s) (vr p q) =
        (decide (c p.1 none = 1) && if p.2 = s then q.1 else p.2) := by
    rintro ⟨j, t⟩ ⟨b, l⟩
    rw [h_step_hyp_868]
    cases b <;> cases t <;> cases s <;> simp
  have h_le_hyp_2316 : ∀ x v, matrixLinearDef_28 x v = fun p q => Sum.elim x v (vr p q) := by
    intro x v; funext p q; simp only [matrixLinearDef_28, h_step_hyp_868]; split_ifs <;> rfl
  have hb : ∀ r : C.CoreArithmeticNs42, CutOutInWeight (Sum.elim (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
      (fun q : J × L => decide (c q.1 none = 1) && !s))
      (if r.1.2 = s then sumDef_256 c (card L) w γ α r +
        (if C.coreArithmeticDef_2282 r = r then 0 else sumDef_256 c (card L) w γ α (C.coreArithmeticDef_2282 r)) else 0)
      fun z => C.combinatoricsGraphDef_112 A α (fun p q => z (vr p q)) r := by
    intro r
    by_cases n : C.coreArithmeticDef_2282 r = r
    · by_cases ht : r.1.2 = s
      · rw [if_pos ht, if_pos n, add_zero]
        exact combinatorics_graph_eq_lem_5708 h_det_ne_zero_hyp_26 C n fun q => by rw [artin_galois_eq_lem_3870, if_pos ht]
      · rw [if_neg ht]
        exact combinatorics_graph_eq_lem_1594 C (t := decide (c r.1.1 none = 1) && r.1.2)
          (fun q => by rw [artin_galois_eq_lem_3870, if_neg ht]) fun q => by rw [n, artin_galois_eq_lem_3870, if_neg ht]
    · have a0 : c r.1.1 none = 1 := combinatorics_graph_eq_lem_6160 hc C n false
      have a1 : c (C.σ r.1.2 r.1.1) none = 1 := combinatorics_graph_eq_lem_6160 hc C n true
      by_cases ht : r.1.2 = s
      · rw [if_pos ht, if_neg n]
        refine combinatorics_graph_eq_lem_3394 h hc C n fun b q => ?_
        subst ht
        cases b <;> simp [artin_galois_eq_lem_3870, CombinatoricsGraphNs194.coreArithmeticDef_2282, a0, a1]
      · rw [if_neg ht]
        exact combinatorics_graph_eq_lem_1594 C (t := r.1.2) (fun q => by simp [artin_galois_eq_lem_3870, ht, a0])
          fun q => by simp [artin_galois_eq_lem_3870, CombinatoricsGraphNs194.coreArithmeticDef_2282, ht, a1]
  refine ((CutOutInWeight.core_arithmetic_prop_lem_8 (fun q : J × L => decide (c q.1 none = 1) && !s) (CutOutInWeight.sum_prod_mem_of_mvpoly_poly_lem hb)).mono
    (le_of_eq ?_)).congr fun x => by simp only [h_le_hyp_2316]
  have hsum : ∑ j, sumDef_256 c (card L) w γ α (j, s) =
      ∑ p : J × Bool, if p.2 = s then sumDef_256 c (card L) w γ α p else 0 := by
    rw [Fintype.sum_prod_type]; simp
  rw [hsum, sum_pair C.derivDef_2]
  refine sum_congr (by ext; simp) fun r _ => ?_
  have hm : (C.coreArithmeticDef_2282 r).2 = r.1.2 := rfl
  by_cases ht : r.1.2 = s <;> by_cases n : C.coreArithmeticDef_2282 r = r <;> simp [ht, n, hm]

theorem sum_eq_lem_2316 (hk : card J ≤ 2 ^ k) (h_det_ne_zero_hyp_26 : 0 ≤ γ) (h : ConvexMeasureReductionNs D i p γ A) (hc : WittSubspaceNs1054 c π)
    (α : J × PolynomialRingsNs1906 (Bool ⊕ R) → F) :
    CutOutInWeight (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
      (wt (c · none) * (card L + 3 * w) - wt α * w / 4 +
        γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))))
      fun x => ∑ y, propIndicator (∀ j, y (j, .inl (.inl true)) = α j) * (core_arithmetic_eq_lem_23790 e₁ e₂ e₃ A c x y * CoreArithmeticInjNs2 y) := by
  obtain ⟨C⟩ := combinatorics_graph_eq_lem_3694 π
  refine CutOutInWeight.congr ?_ fun x => combinatorics_graph_prop_of_sum_prod_lem e₁ e₂ e₃ hk h.mask hc C α x
  by_cases hl : ∀ j b, c j none = α (j, .inl b)
  · simp only [core_arithmetic_eq_zero_lem_194 hl, one_mul]
    have card_le_of_mvpoly_poly_lem_20 : ∀ {X : Type} [Fintype X] (f : X → F),
        (wt f : ℝ) = ∑ x, if f x = 1 then (1 : ℝ) else 0 := by
      intro X _ f
      rw [wt, card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    have complexAnalyticDef_38 : (wt α : ℝ) = ∑ j, (2 * (if c j none = 1 then 1 else 0 : ℝ) +
        wt (fun o => α (j, .inr (false, o))) + wt (fun o => α (j, .inr (true, o)))) := by
      simp only [card_le_of_mvpoly_poly_lem_20, Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_bool, ← hl]
      exact sum_congr rfl fun j _ => by ring
    have complexAnalyticDef_128 : (wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))) : ℝ) =
        ∑ j, ((wt fun b => α (j, .inr (false, some (.inl b))) : ℝ) +
          wt fun b => α (j, .inr (true, some (.inl b)))) := by
      simp only [card_le_of_mvpoly_poly_lem_20, Fintype.sum_prod_type, Fintype.sum_bool]
      exact sum_congr rfl fun j _ => by ring
    have hS : ∑ j, sumDef_256 c (card L) w γ α (j, false) + ∑ j, sumDef_256 c (card L) w γ α (j, true) =
        2 * (wt (c · none) * (card L + 3 * w) - wt α * w / 4) +
          γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))) := by
      rw [card_le_of_mvpoly_poly_lem_20 (c · none), complexAnalyticDef_38, complexAnalyticDef_128, ← sum_add_distrib, sum_mul, sum_mul, sum_div, ← sum_sub_distrib,
        mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by simp only [sumDef_256]; ring
    have := mul_nonneg h_det_ne_zero_hyp_26 (Nat.cast_nonneg (α := ℝ)
      (wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2)))))
    by_cases hs : ∑ j, sumDef_256 c (card L) w γ α (j, false) ≤ ∑ j, sumDef_256 c (card L) w γ α (j, true)
    · exact (combinatorics_graph_prop_of_sum_prod_lem_4 hk h_det_ne_zero_hyp_26 h hc C α false).mono (by linarith)
    · exact (combinatorics_graph_prop_of_sum_prod_lem_4 hk h_det_ne_zero_hyp_26 h hc C α true).mono (by linarith)
  · simp only [core_arithmetic_eq_zero_lem_742 hl, zero_mul]
    exact CutOutInWeight.mvpoly_poly_eq_lem_20
end
end PlacedTensorLiouville.PlaquetteModels.HeightTransfer
