module
public import Proofs.CombinatoricsGraph.HeightTransferCoreArithmetic2282Part2
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmetic166Part2
public import Proofs.CoreArithmetic.PlaquetteModelsConvexMeasureNs88Part2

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
  rcases core_arithmetic_eq_zero_lem_560 (a (.inl true)) with h1 | h1 <;> rcases core_arithmetic_eq_zero_lem_560 (a (.inl false)) with h0 | h0
  · exact ⟨none, fun t' => by rcases t' with _ | _ | _ <;> simp [IsCoreArithmeticEqPred2872, Bool.forall_bool, h0, h1, propIndicator]⟩
  · exact ⟨some false, fun t' => by rcases t' with _ | _ | _ <;> simp [IsCoreArithmeticEqPred2872, Bool.forall_bool, h0, h1, propIndicator]⟩
  · exact ⟨some true, fun t' => by rcases t' with _ | _ | _ <;> simp [IsCoreArithmeticEqPred2872, Bool.forall_bool, h0, h1, propIndicator]⟩
  · have e : (Finset.univ.filter fun c : Bool => a (.inl c) = 1) = Finset.univ := by
      ext c; cases c <;> simp [h0, h1]
    simp [core_arithmetic_eq_lem_15176, wt, e] at h

lemma ConvexMeasureReductionNs.exp (h : ConvexMeasureReductionNs D i p γ A) : ConvexMeasureNs88 D i p 1 0
    (fun y : Bool × Bool × L → F => propIndicator (∀ b k, y (b, false, k) = y (!b, true, k)))
    (fun y (μ : ConvexMeasureNs1100 (Bool ⊕ R) w → F) => ∏ b, A b (Sum.elim μ fun q => y (b, q)))
    fun _ μ b => if μ (.inl (.inl b)) = 1 then 1 else 0 := by
  refine (ConvexMeasureNs88.mvpoly_poly_eq_lem h.det_eq_lem_342).congr (fun _ => rfl) fun y k => ?_
  rw [sum_eq_lem_2580]
  conv_rhs => enter [2, t]; rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hl : core_arithmetic_eq_lem_15176 a ≤ 1
  · obtain ⟨t0, matrix_linear_exists_lem_1318⟩ := combinatorics_graph_iff_lem_94 hl
    have e1 : ∀ t, (propIndicator (IsCoreArithmeticEqPred2872 a t) : ConvexMeasureNs1494) = propIndicator (t = t0) := fun t => core_arithmetic_eq_lem_7614 (matrix_linear_exists_lem_1318 t)
    have hn : (fun c => if a (.inl c) = 1 then 1 else 0 : Bool → ℕ) = fun c => if t0 = some c then 1 else 0 := by
      funext c
      have := (matrix_linear_exists_lem_1318 t0).2 rfl c
      rw [this]
      by_cases e : t0 = some c <;> simp [propIndicator, e]
    conv_rhs => rw [Finset.sum_eq_single t0 (fun t _ ht => by simp [e1, core_arithmetic_eq_zero_lem_742 ht]) (by simp)]
    rw [e1, core_arithmetic_eq_zero_lem_194 rfl, one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun θ _ => ?_
    exact congrArg (fun f : Bool → ℕ => (propIndicator (f = k) : ConvexMeasureNs1494) * ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))) hn
  · have hz : ∀ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q)) = 0 := fun θ =>
      Finset.prod_eq_zero (Finset.mem_univ true) (by
        by_contra coeff_ne_zero_of_val_lem
        exact hl (h.IsCoreArithmeticLePred502 true a θ _ coeff_ne_zero_of_val_lem))
    simp only [hz, mul_zero, Finset.sum_const_zero]

lemma core_arithmetic_eq_lem_5392 {X X' B : Type} [Fintype B] {u m : ℕ} {f : X → ConvexMeasureNs1494} {f' : X → B → ConvexMeasureNs1494} {n : X → B → Bool → ℕ}
    (h : ConvexMeasureNs88 D i p u m f f' n) (r : X' → X) :
    ConvexMeasureNs88 D i p u m (fun x => f (r x)) (fun x => f' (r x)) fun x => n (r x) := by
  exact fun x => h (r x)

lemma combinatorics_graph_ne_lem_68 (h : ConvexMeasureReductionNs D i p γ A) (C : CombinatoricsGraphNs194 π) (r : J × Bool) : ConvexMeasureNs88 D i p 1 0
    (fun X : J × Bool → Bool × L → F =>
      propIndicator (∀ b k, X (cond b (C.coreArithmeticDef_2282 r) r) (false, k) = X (cond (!b) (C.coreArithmeticDef_2282 r) r) (true, k)))
    (fun X μ => C.IsConvexMeasureExistsPred2 A X r μ) fun _ μ b => if C.coreArithmeticDef_2282 r ≠ r ∧ μ (.inl (.inl b)) = 1 then 1 else 0 := by
  by_cases hr : C.coreArithmeticDef_2282 r = r
  · have hc : ConvexMeasureNs88 D i p 0 0 (fun X : J × Bool → Bool × L → F =>
        propIndicator (∀ b k, X (cond b (C.coreArithmeticDef_2282 r) r) (false, k) = X (cond (!b) (C.coreArithmeticDef_2282 r) r) (true, k)))
        (fun X (_ : Unit) => propIndicator (∀ b k, X (cond b (C.coreArithmeticDef_2282 r) r) (false, k) = X (cond (!b) (C.coreArithmeticDef_2282 r) r) (true, k)))
        fun _ _ _ => 0 :=
      ConvexMeasureNs88.const (fun _ => (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem) fun _ => by simpa using convex_measure_le_lem_1518 (D := D) _
    refine (hc.mono zero_le_one le_rfl).congr (fun _ => rfl) fun X k => ?_
    have hw : ∀ μ : ConvexMeasureNs1100 (Bool ⊕ R) w → F,
        C.IsConvexMeasureExistsPred2 A X r μ = propIndicator (μ = 0) * propIndicator (∀ i, X r (false, i) = X r (true, i)) := fun μ => by
      simp only [CombinatoricsGraphNs194.IsConvexMeasureExistsPred2, hr, ↓reduceIte, tensor_liouville_eq_zero_lem_10]
    simp only [hw, hr, ne_eq, not_true_eq_false, false_and, ite_false]
    rw [Finset.sum_eq_single 0 (fun μ _ hμ => by rw [core_arithmetic_eq_zero_lem_742 hμ]; ring) (by simp)]
    simp
  · refine (core_arithmetic_eq_lem_5392 h.exp fun (X : J × Bool → Bool × L → F) (q : Bool × Bool × L) =>
      X (cond q.1 (C.coreArithmeticDef_2282 r) r) q.2).congr (fun X => rfl) fun X k => ?_
    simp only [CombinatoricsGraphNs194.IsConvexMeasureExistsPred2, ne_eq, hr, not_false_eq_true, true_and, ↓reduceIte]

lemma combinatorics_graph_iff_lem_378 (C : CombinatoricsGraphNs194 π) (X : J × Bool → Bool × L → F) :
    (∀ (r : C.CoreArithmeticNs42) b k, X (cond b (C.coreArithmeticDef_2282 r) r) (false, k) = X (cond (!b) (C.coreArithmeticDef_2282 r) r) (true, k)) ↔
      ∀ p k, X p (false, k) = X (C.coreArithmeticDef_2282 p) (true, k) := by
  constructor
  · intro H p k
    rcases C.sum_lt_lem_92 p with hp | hp
    · simpa [hp] using H (C.rep p) false k
    · simpa [hp, C.combinatorics_graph_iff_lem_420] using H (C.rep p) true k
  · intro H r b k
    cases b
    · exact H r k
    · simpa [C.combinatorics_graph_iff_lem_420] using H (C.coreArithmeticDef_2282 r) k

lemma abs_eq_lem_946 (hk : card J ≤ 2 ^ k) (C : CombinatoricsGraphNs194 π) (m : J × Bool → ConvexMeasureNs1100 (Bool ⊕ R) w → F) (b) :
    card_le_of_mvpoly_poly_lem_20 (C.idealIdealDef e₁ e₂ e₃ c m) b = #{p : J × Bool | C.convexMeasureDef_652 p.2 p.1 ∧ m p (.inl (.inl b)) = 1} := by
  unfold card_le_of_mvpoly_poly_lem_20
  congr 1
  refine Finset.filter_congr fun q _ => ?_
  simp only [CombinatoricsGraphNs194.idealIdealDef, combinatorics_graph_ne_lem_12 e₁ e₂ e₃ hk, combinatorics_graph_eq_lem_2638 e₁ e₂ e₃ hk, Option.elim_some]
  constructor
  · rintro ⟨h1, h2⟩
    have hq : C.convexMeasureDef_652 q.2 q.1 := by
      by_contra hq
      simp [core_arithmetic_eq_zero_lem_742 hq] at h2
    refine ⟨hq, ?_⟩
    simpa [core_arithmetic_eq_zero_lem_194 (C.combinatorics_graph_iff_lem_166 hq)] using h1
  · rintro ⟨hq, h1⟩
    simp [core_arithmetic_eq_zero_lem_194 hq, core_arithmetic_eq_zero_lem_194 (C.combinatorics_graph_iff_lem_166 hq), h1]

lemma combinatorics_graph_ne_of_sum_lem (hk : card J ≤ 2 ^ k) (C : CombinatoricsGraphNs194 π) (μ : C.CoreArithmeticNs42 → ConvexMeasureNs1100 (Bool ⊕ R) w → F) (b) :
    card_le_of_mvpoly_poly_lem_20 (C.idealIdealDef e₁ e₂ e₃ c fun p => μ (C.rep p)) b =
      ∑ r : C.CoreArithmeticNs42, if C.coreArithmeticDef_2282 r ≠ r ∧ μ r (.inl (.inl b)) = 1 then 1 else 0 := by
  have hrep : ∀ q : J × Bool, C.convexMeasureDef_652 q.2 q.1 → (C.rep q).1 = C.coreArithmeticDef_2282 q := fun q hq => by
    simp [CombinatoricsGraphNs194.rep, hq]
  have coeff_ne_zero_of_val_lem : ∀ q : J × Bool, C.convexMeasureDef_652 q.2 q.1 → C.coreArithmeticDef_2282 q ≠ q := fun q hq e =>
    C.combinatorics_graph_iff_lem_166 hq ((C.combinatorics_graph_iff_lem_442 q).1 e)
  rw [abs_eq_lem_946 e₁ e₂ e₃ hk, Finset.sum_boole, Nat.cast_id]
  refine Finset.card_nbij' C.rep (fun r => C.coreArithmeticDef_2282 r) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hq ⊢
    rw [hrep q hq.1, C.combinatorics_graph_iff_lem_420]
    exact ⟨fun e => coeff_ne_zero_of_val_lem q hq.1 e.symm, hq.2⟩
  · intro r hr
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hr ⊢
    have hs : C.σ r.1.2 r.1.1 ≠ r.1.1 := fun e => hr.1 ((C.combinatorics_graph_iff_lem_442 r.1).2 e)
    refine ⟨(C.combinatorics_graph_iff_lem_338 hs).2 r.2, ?_⟩
    rw [C.combinatorics_graph_eq_lem_3770, C.combinatorics_graph_eq_lem_5870]
    exact hr.2
  · intro q hq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hq
    show C.coreArithmeticDef_2282 (C.rep q).1 = q
    rw [hrep q hq.1, C.combinatorics_graph_iff_lem_420]
  · intro r _
    rw [C.combinatorics_graph_eq_lem_3770, C.combinatorics_graph_eq_lem_5870]

theorem combinatorics_graph_eq_lem_6276 (hk : card J ≤ 2 ^ k) (h : ConvexMeasureReductionNs D i p γ A) (hc : WittSubspaceNs1054 c π) :
    ConvexMeasureNs88 D i p (2 * card J) (card J * card L)
      (fun x : J × Bool × L → F => propIndicator (∀ y i, x (y, false, i) = x (π y, true, i)))
      (fun x y => core_arithmetic_eq_lem_23790 e₁ e₂ e₃ A c x y * CoreArithmeticInjNs2 y) fun _ y => card_le_of_mvpoly_poly_lem_20 y := by
  obtain ⟨C⟩ := combinatorics_graph_eq_lem_3694 π
  have H := (ConvexMeasureNs88.sum_prod_mem_of_mvpoly_poly_lem fun r : C.CoreArithmeticNs42 => combinatorics_graph_ne_lem_68 h C r.1).sum_eq_lem_44 (fun _ (_ : J × L → F) => (1 : ConvexMeasureNs1494))
    (fun x v => matrixLinearDef_28 x v) (fun _ _ => TensorLiouvilleNs178.mvpoly_poly_eq_lem.tensor_liouville_eq_lem) (m' := card J * card L) fun _ => by
      simp [Fintype.card_prod, ZMod.card]
  refine (H.mono ?_ (by simp)).congr (fun x => ?_) fun x k => ?_
  · have := Fintype.card_le_of_injective (fun r : C.CoreArithmeticNs42 => r.1) Subtype.val_injective
    simp only [Fintype.card_prod, Fintype.card_bool] at this
    omega
  · rw [sum_eq_lem_1820 C x]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [one_mul, prod_eq_lem_438, core_arithmetic_eq_lem_7614 (combinatorics_graph_iff_lem_378 C (matrixLinearDef_28 x v))]
  · rw [combinatorics_graph_prop_of_sum_prod_lem_8 e₁ e₂ e₃ hk h.mask hc C x (fun y => propIndicator (card_le_of_mvpoly_poly_lem_20 y = k)), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun μ _ => ?_
    rw [one_mul, show (card_le_of_mvpoly_poly_lem_20 (C.idealIdealDef e₁ e₂ e₃ c fun q => μ (C.rep q)) : Bool → ℕ) = _ from
      funext (combinatorics_graph_ne_of_sum_lem e₁ e₂ e₃ hk C μ)]

theorem combinatorics_graph_le_lem_1170 (hk : card J ≤ 2 ^ k) (h : IsCombinatoricsGraphNeZeroPred10 A) (hc : WittSubspaceNs1054 c π) {x y}
    (n : core_arithmetic_eq_lem_23790 e₁ e₂ e₃ A c x y * CoreArithmeticInjNs2 y ≠ 0) (b) :
    wt (fun r : J × Bool => y ((r.1, .inr (r.2, some (.inl b))), .inl (.inl true))) ≤ 2 * card_le_of_mvpoly_poly_lem_20 y b := by
  obtain ⟨C⟩ := combinatorics_graph_eq_lem_3694 π
  obtain ⟨m, hm, rfl⟩ := combinatorics_graph_eq_lem_2732 e₁ e₂ e₃ hk h hc C n
  rw [abs_eq_lem_946 e₁ e₂ e₃ hk, wt]
  set S : Finset (J × Bool) := {q | C.convexMeasureDef_652 q.2 q.1 ∧ m q (.inl (.inl b)) = 1} with hS
  calc _ ≤ #(S ∪ S.image C.coreArithmeticDef_2282) := Finset.card_le_card fun r hr => ?_
    _ ≤ #S + #(S.image C.coreArithmeticDef_2282) := Finset.card_union_le _ _
    _ ≤ #S + #S := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * #S := by ring
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, CombinatoricsGraphNs194.idealIdealDef, combinatorics_graph_ne_lem_12 e₁ e₂ e₃ hk,
    Option.elim_some] at hr
  have hs : C.σ r.2 r.1 ≠ r.1 := fun e => by simp [e] at hr
  have hm1 : m r (.inl (.inl b)) = 1 := by simpa [core_arithmetic_eq_zero_lem_194 hs] using hr
  rw [Finset.mem_union, Finset.mem_image]
  by_cases hro : C.convexMeasureDef_652 r.2 r.1
  · exact Or.inl (by simp [hS, hro, hm1])
  · refine Or.inr ⟨C.coreArithmeticDef_2282 r, ?_, C.combinatorics_graph_iff_lem_420 r⟩
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(C.combinatorics_graph_iff_lem_338 hs).2 hro, by rw [← hm r]; exact hm1⟩

theorem combinatorics_graph_ne_zero_lem_32 (hk : card J ≤ 2 ^ k) (h : IsCombinatoricsGraphNeZeroPred10 A) (hc : WittSubspaceNs1054 c π) : ∃ ρ : J → Bool → F, ∀ x y,
    core_arithmetic_eq_lem_23790 e₁ e₂ e₃ A c x y * CoreArithmeticInjNs2 y ≠ 0 → ∀ j s o, y ((j, .inr (s, o)), .inl (.inl false)) = ρ j s := by
  obtain ⟨C⟩ := combinatorics_graph_eq_lem_3694 π
  refine ⟨fun j s => propIndicator (C.convexMeasureDef_652 s j), fun x y n j s o => ?_⟩
  obtain ⟨m, -, rfl⟩ := combinatorics_graph_eq_lem_2732 e₁ e₂ e₃ hk h hc C n
  exact combinatorics_graph_eq_lem_2638 e₁ e₂ e₃ hk C _ j s o

end
end PlacedTensorLiouville.PlaquetteModels.HeightTransfer
