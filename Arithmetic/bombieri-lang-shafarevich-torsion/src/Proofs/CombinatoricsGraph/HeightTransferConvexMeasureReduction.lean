module

public import Proofs.CombinatoricsGraph.HeightTransferCoreArithmetic2282
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmetic166
public import Proofs.CoreArithmetic.PlaquetteModelsConvexMeasureNs88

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

structure ConvexMeasureReductionNs (D i : ℕ) (p : TensorLiouvilleNs32) (γ : ℝ) (A : Bool → (ConvexMeasureNs1100 (Bool ⊕ R) w ⊕ Bool × L → F) → ConvexMeasureNs1494) : Prop where
  mask : IsCombinatoricsGraphNeZeroPred10 A
  IsCoreArithmeticLePred502 : ∀ b a θ y, A b (Sum.elim (Sum.elim a θ) y) ≠ 0 → core_arithmetic_eq_lem_15176 a ≤ 1
  det_eq_lem_342 : ∀ y : Bool × Bool × L → F, CoreArithmeticNs1322 D i p (∀ b k, y (b, false, k) = y (!b, true, k)) fun t =>
    ∑ a, propIndicator (IsCoreArithmeticEqPred2872 a t) * ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))
  cut : ∀ a, CutOutInWeight (fun q : Bool × Bool × L => q.2.1) (2 * card L + 4 * w - wt a * w + 2 * γ * core_arithmetic_eq_lem_15176 a)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))

def card_le_of_mvpoly_poly_lem_20 {T : Type} (y : (J × PolynomialRingsNs1906 (Bool ⊕ R)) × ((Bool ⊕ T) ⊕ Fin w) → F) (b : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, .inr (p.2, some (.inl b))), .inl (.inl true)) = 1 ∧
    y ((p.1, .inr (p.2, some (.inl b))), .inl (.inl false)) = 1}

lemma combinatorics_graph_iff_lem_94 {a : Bool ⊕ R → F} (h : core_arithmetic_eq_lem_15176 a ≤ 1) : ∃ t, ∀ t', IsCoreArithmeticEqPred2872 a t' ↔ t' = t := by
  have two : ¬ (a (.inl false) = 1 ∧ a (.inl true) = 1) := fun ⟨h0, h1⟩ => by
    have : core_arithmetic_eq_lem_15176 a = 2 := by simp [core_arithmetic_eq_lem_15176, wt, card_filter, -sum_boole, h0, h1]
    omega
  rcases core_arithmetic_eq_zero_lem_560 (a (.inl false)) with h0 | h0 <;> rcases core_arithmetic_eq_zero_lem_560 (a (.inl true)) with h1 | h1
  · exact ⟨none, by rintro (_ | _ | _) <;> simp [IsCoreArithmeticEqPred2872, h0, h1]⟩
  · exact ⟨some true, by rintro (_ | _ | _) <;> simp [IsCoreArithmeticEqPred2872, h0, h1]⟩
  · exact ⟨some false, by rintro (_ | _ | _) <;> simp [IsCoreArithmeticEqPred2872, h0, h1]⟩
  · exact absurd ⟨h0, h1⟩ two

lemma ConvexMeasureReductionNs.exp (h : ConvexMeasureReductionNs D i p γ A) : ConvexMeasureNs88 D i p 1 0
    (fun y : Bool × Bool × L → F => propIndicator (∀ b k, y (b, false, k) = y (!b, true, k)))
    (fun y (μ : ConvexMeasureNs1100 (Bool ⊕ R) w → F) => ∏ b, A b (Sum.elim μ fun q => y (b, q)))
    fun _ μ b => if μ (.inl (.inl b)) = 1 then 1 else 0 := by
  refine (ConvexMeasureNs88.mvpoly_poly_eq_lem h.det_eq_lem_342).congr (fun _ => rfl) fun y n => ?_
  simp only [sum_eq_lem_2580 (U := Bool ⊕ R), Sum.elim_inl]
  have swap : ∀ (S : (Bool ⊕ R → F) → ConvexMeasureNs1494) (I : tensorLiouvilleDef_140 → ConvexMeasureNs1494),
      ∑ t, I t * ∑ a, propIndicator (IsCoreArithmeticEqPred2872 a t) * S a = ∑ a, (∑ t, I t * propIndicator (IsCoreArithmeticEqPred2872 a t)) * S a := fun S I => by
    simp only [mul_sum, sum_mul, mul_assoc]; exact sum_comm
  rw [swap]
  refine sum_congr rfl fun a _ => ?_
  refine (mul_sum _ _ (propIndicator ((fun b => if a (.inl b) = 1 then 1 else 0) = n))).symm.trans ?_
  refine mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun z => ?_)
  obtain ⟨θ, -, z⟩ := exists_ne_zero_of_sum_ne_zero z
  obtain ⟨t, ht⟩ := combinatorics_graph_iff_lem_94 (h.IsCoreArithmeticLePred502 _ _ _ _ (prod_ne_zero_iff.1 z true (mem_univ _)))
  simp only [ht, mul_comm _ (propIndicator (_ = t)), sum_exists_lem_338]
  simp only [(ht t).2 rfl _, core_arithmetic_iff_lem_890]

lemma core_arithmetic_eq_lem_5392 {X X' B : Type} [Fintype B] {u m : ℕ} {f : X → ConvexMeasureNs1494} {f' : X → B → ConvexMeasureNs1494} {n : X → B → Bool → ℕ}
    (h : ConvexMeasureNs88 D i p u m f f' n) (r : X' → X) :
    ConvexMeasureNs88 D i p u m (fun x => f (r x)) (fun x => f' (r x)) fun x => n (r x) := fun x => h (r x)

lemma combinatorics_graph_ne_lem_68 (h : ConvexMeasureReductionNs D i p γ A) (C : CombinatoricsGraphNs194 π) (r : J × Bool) : ConvexMeasureNs88 D i p 1 0
    (fun X : J × Bool → Bool × L → F =>
      propIndicator (∀ b k, X (cond b (C.coreArithmeticDef_2282 r) r) (false, k) = X (cond (!b) (C.coreArithmeticDef_2282 r) r) (true, k)))
    (fun X μ => C.IsConvexMeasureExistsPred2 A X r μ) fun _ μ b => if C.coreArithmeticDef_2282 r ≠ r ∧ μ (.inl (.inl b)) = 1 then 1 else 0 := by
  by_cases n : C.coreArithmeticDef_2282 r = r
  · refine ((ConvexMeasureNs88.const (m := 0) (f := fun X : J × Bool → Bool × L → F => propIndicator (∀ k, X r (false, k) = X r (true, k)))
      (fun _ => (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem) fun _ => convex_measure_le_lem_1518 _ |>.trans_eq (pow_zero _).symm).mono zero_le_one le_rfl).congr
      (fun X => by simp [n]) fun X k => ?_
    simp [CombinatoricsGraphNs194.IsConvexMeasureExistsPred2, n, ← mul_sum, prod_eq_lem_524]
  · refine (core_arithmetic_eq_lem_5392 h.exp fun X q => X (cond q.1 (C.coreArithmeticDef_2282 r) r) q.2).congr (fun _ => rfl) fun X k => ?_
    simp only [CombinatoricsGraphNs194.IsConvexMeasureExistsPred2, n, ite_false, Ne, not_false_eq_true, true_and]

lemma combinatorics_graph_iff_lem_378 (C : CombinatoricsGraphNs194 π) (X : J × Bool → Bool × L → F) :
    (∀ (r : C.CoreArithmeticNs42) b k, X (cond b (C.coreArithmeticDef_2282 r) r) (false, k) = X (cond (!b) (C.coreArithmeticDef_2282 r) r) (true, k)) ↔
      ∀ p k, X p (false, k) = X (C.coreArithmeticDef_2282 p) (true, k) := by
  refine ⟨fun h p => ?_, fun h r b => ?_⟩
  · rcases C.sum_lt_lem_92 p with t | t
    · simpa [t] using h (C.rep p) false
    · simpa [t, C.combinatorics_graph_iff_lem_420] using h (C.rep p) true
  · cases b
    exacts [h r, by simpa [C.combinatorics_graph_iff_lem_420] using h (C.coreArithmeticDef_2282 r)]

lemma abs_eq_lem_946 (hk : card J ≤ 2 ^ k) (C : CombinatoricsGraphNs194 π) (m : J × Bool → ConvexMeasureNs1100 (Bool ⊕ R) w → F) (b) :
    card_le_of_mvpoly_poly_lem_20 (C.idealIdealDef e₁ e₂ e₃ c m) b = #{p : J × Bool | C.convexMeasureDef_652 p.2 p.1 ∧ m p (.inl (.inl b)) = 1} := by
  refine congrArg _ (filter_congr fun p _ => ?_)
  simp only [CombinatoricsGraphNs194.idealIdealDef, combinatorics_graph_ne_lem_12 e₁ e₂ e₃ hk, combinatorics_graph_eq_lem_2638 e₁ e₂ e₃ hk, core_arithmetic_iff_lem_890, Option.elim]
  exact and_comm.trans (and_congr_right fun t => by simp [C.combinatorics_graph_iff_lem_166 t])

lemma combinatorics_graph_ne_of_sum_lem (hk : card J ≤ 2 ^ k) (C : CombinatoricsGraphNs194 π) (μ : C.CoreArithmeticNs42 → ConvexMeasureNs1100 (Bool ⊕ R) w → F) (b) :
    card_le_of_mvpoly_poly_lem_20 (C.idealIdealDef e₁ e₂ e₃ c fun p => μ (C.rep p)) b =
      ∑ r : C.CoreArithmeticNs42, if C.coreArithmeticDef_2282 r ≠ r ∧ μ r (.inl (.inl b)) = 1 then 1 else 0 := by
  rw [abs_eq_lem_946 e₁ e₂ e₃ hk, card_filter, sum_pair C.derivDef_2]
  refine sum_congr (by ext; simp) fun r _ => ?_
  rw [C.combinatorics_graph_eq_lem_3770, C.combinatorics_graph_eq_lem_5870]
  by_cases n : C.coreArithmeticDef_2282 r = r
  · simp [n, r.2]
  · have := (C.combinatorics_graph_iff_lem_338 (mt (C.combinatorics_graph_iff_lem_442 _).2 n)).2 r.2
    simp only [n, r.2, Ne]
    simp [CombinatoricsGraphNs194.coreArithmeticDef_2282, this]

theorem combinatorics_graph_eq_lem_6276 (hk : card J ≤ 2 ^ k) (h : ConvexMeasureReductionNs D i p γ A) (hc : WittSubspaceNs1054 c π) :
    ConvexMeasureNs88 D i p (2 * card J) (card J * card L)
      (fun x : J × Bool × L → F => propIndicator (∀ y i, x (y, false, i) = x (π y, true, i)))
      (fun x y => core_arithmetic_eq_lem_23790 e₁ e₂ e₃ A c x y * CoreArithmeticInjNs2 y) fun _ y => card_le_of_mvpoly_poly_lem_20 y := by
  obtain ⟨C⟩ := combinatorics_graph_eq_lem_3694 π
  refine (((ConvexMeasureNs88.sum_prod_mem_of_mvpoly_poly_lem fun r : C.CoreArithmeticNs42 => combinatorics_graph_ne_lem_68 h C r).sum_eq_lem_44 (m' := card J * card L) (fun _ _ => 1) matrixLinearDef_28
    (fun _ _ => TensorLiouvilleNs178.mvpoly_poly_eq_lem.tensor_liouville_eq_lem) fun _ => by simp).mono ?_ (by simp)).congr (fun x => ?_) fun x n => ?_
  · exact (mul_one _).trans_le ((Fintype.card_subtype_le _).trans_eq (by simp [mul_comm]))
  · simp only [one_mul, prod_eq_lem_438, combinatorics_graph_iff_lem_378, sum_eq_lem_1820 C]
  · simp only [combinatorics_graph_prop_of_sum_prod_lem_8 e₁ e₂ e₃ hk h.mask hc C, Fintype.sum_prod_type, one_mul, funext (combinatorics_graph_ne_of_sum_lem e₁ e₂ e₃ hk C _)]

theorem combinatorics_graph_le_lem_1170 (hk : card J ≤ 2 ^ k) (h : IsCombinatoricsGraphNeZeroPred10 A) (hc : WittSubspaceNs1054 c π) {x y}
    (n : core_arithmetic_eq_lem_23790 e₁ e₂ e₃ A c x y * CoreArithmeticInjNs2 y ≠ 0) (b) :
    wt (fun r : J × Bool => y ((r.1, .inr (r.2, some (.inl b))), .inl (.inl true))) ≤ 2 * card_le_of_mvpoly_poly_lem_20 y b := by
  obtain ⟨C⟩ := combinatorics_graph_eq_lem_3694 π
  obtain ⟨m, hm, rfl⟩ := combinatorics_graph_eq_lem_2732 e₁ e₂ e₃ hk h hc C n
  rw [abs_eq_lem_946 e₁ e₂ e₃ hk, two_mul]
  refine (card_le_card (t := _ ∪ image C.coreArithmeticDef_2282 _) fun r hr => ?_).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  simp only [mem_filter, mem_univ, true_and, CombinatoricsGraphNs194.idealIdealDef, combinatorics_graph_ne_lem_12 e₁ e₂ e₃ hk, Option.elim] at hr
  have ne : C.σ r.2 r.1 ≠ r.1 := prod_eq_lem_388 (left_ne_zero_of_mul_eq_one hr)
  rw [core_arithmetic_eq_zero_lem_194 ne, one_mul] at hr
  simp only [mem_union, mem_image, mem_filter, mem_univ, true_and]
  by_cases t : C.convexMeasureDef_652 r.2 r.1
  · exact .inl ⟨t, hr⟩
  · exact .inr ⟨C.coreArithmeticDef_2282 r, ⟨(C.combinatorics_graph_iff_lem_338 ne).2 t, by rw [← hm]; exact hr⟩, C.combinatorics_graph_iff_lem_420 r⟩

theorem combinatorics_graph_ne_zero_lem_32 (hk : card J ≤ 2 ^ k) (h : IsCombinatoricsGraphNeZeroPred10 A) (hc : WittSubspaceNs1054 c π) : ∃ ρ : J → Bool → F, ∀ x y,
    core_arithmetic_eq_lem_23790 e₁ e₂ e₃ A c x y * CoreArithmeticInjNs2 y ≠ 0 → ∀ j s o, y ((j, .inr (s, o)), .inl (.inl false)) = ρ j s := by
  obtain ⟨C⟩ := combinatorics_graph_eq_lem_3694 π
  refine ⟨fun j s => propIndicator (C.convexMeasureDef_652 s j), fun x y n j s o => ?_⟩
  obtain ⟨m, -, rfl⟩ := combinatorics_graph_eq_lem_2732 e₁ e₂ e₃ hk h hc C n
  exact combinatorics_graph_eq_lem_2638 e₁ e₂ e₃ hk C ..

end
end PlacedTensorLiouville.PlaquetteModels.HeightTransfer
