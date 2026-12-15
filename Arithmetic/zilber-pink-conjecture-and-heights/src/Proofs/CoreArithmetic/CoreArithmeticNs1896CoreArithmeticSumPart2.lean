module

public import Proofs.CoreArithmetic.CoreArithmeticNs1896SumExists116Part2
public import Proofs.TensorLiouville.CoreArithmeticNs144FiniteIntegrableIntegralEqPart2

@[expose] public section

open Finset

namespace PlacedTensorLiouville.CoreArithmeticNs1896
open CoreArithmeticNs144

theorem core_arithmetic_prop_of_sum_lem_78 {ι M : Type} [Fintype ι] [AddCommMonoid M]
    (p : ι → Prop) [DecidablePred p] {f : ι → M}
    (h : ∀ j, f j ≠ 0 → p j) : ∑ j, f j = ∑ j : {j // p j}, f j :=
  (sum_filter_of_ne fun j _ => h j).symm.trans (sum_subtype _ (fun j => by simp) f)

structure ConvexMeasureNs30 (P Z Ω : Type) [Fintype Ω] where
  O : TensorLiouvilleNs156
  F : LogPlacedTensorCost P
  w : Ω → ℝ
  σ : Ω → Z → P
  mod : F.TensorLiouvilleNs16 O
  nonneg : ∀ ω, 0 ≤ w ω
  total : ∑ ω, w ω = 1

namespace ConvexMeasureNs30
variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω]
  (D : ConvexMeasureNs30 P Z Ω) {X X' : P → Type} {Y Y' Y'' : P ⊕ Z → Type} [∀ p, Fintype (X p)]
  [∀ p, Fintype (X' p)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Y' v)] [∀ v, Fintype (Y'' v)]

noncomputable def G : ℝ := D.F.g (id : P → P) + 1

noncomputable def φ (B : (∀ p, X p) → ℚ) : ℝ := Real.exp (D.F.val (core_arithmetic_eq_lem_4396 B id) / D.G)

open Classical in
noncomputable def u (T : (∀ v, Y v) → ℚ) : ℝ := if T = 0 then 0 else
  Real.exp (integrable_integral_eq_of_tendsto_lem D.F D.w D.σ (core_arithmetic_eq_lem_4396 T id) / D.G)

omit [Fintype Z] [DecidableEq Z] in
theorem core_arithmetic_lt_lem_90 : 0 < D.G :=
  add_pos_of_nonneg_of_pos (D.F.log_le_lem_16 _) one_pos

omit [Fintype Z] [DecidableEq Z] in
theorem exp_ne_zero_lem_12 (B : (∀ p, X p) → ℚ) : 0 < D.φ B :=
  Real.exp_pos _

omit [Fintype Z] [DecidableEq Z] in
theorem core_arithmetic_eq_lem_19504 {B : (∀ p, X p) → ℚ} {B' : (∀ p, X' p) → ℚ} (h : B ≠ 0) (h' : B' ≠ 0) :
    D.φ (tensorKronecker B B') = D.φ B * D.φ B' := by
  simp only [φ, D.F.mul _ _ _ h h', add_div, Real.exp_add]

theorem convex_measure_eq_lem_6856 : D.u (0 : (∀ v, Y v) → ℚ) = 0 :=
  if_pos rfl

theorem exp_le_lem_568 {T : (∀ v, Y v) → ℚ} (h : T ≠ 0) :
    D.u T = Real.exp (integrable_integral_eq_of_tendsto_lem D.F D.w D.σ (core_arithmetic_eq_lem_4396 T id) / D.G) :=
  if_neg h

theorem exp_le_lem (T : (∀ v, Y v) → ℚ) : 0 ≤ D.u T := by
  unfold u; split_ifs <;> positivity

theorem exp_abs_le_lem_38 {S : (∀ v, Y v) → ℚ} {T : (∀ v, Y' v) → ℚ} (h : TensorRestricts S T) : D.u S ≤ D.u T := by
  rcases eq_or_ne S 0 with rfl | hS
  · exact D.convex_measure_eq_lem_6856.trans_le (D.exp_le_lem T)
  rw [D.exp_le_lem_568 hS, D.exp_le_lem_568 (h.matrix_linear_ne_zero_lem_18 hS), Real.exp_le_exp, div_le_div_iff_of_pos_right D.core_arithmetic_lt_lem_90]
  exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ((D.F.tensorLiouvilleDef_10 _).tensor_liouville_le_lem_2 h id) (D.nonneg ω)

theorem exp_abs_eq_zero_lem_4 (S : (∀ v, Y v) → ℚ) (T : (∀ v, Y' v) → ℚ) : D.u (tensorKronecker S T) = D.u S * D.u T := by
  rcases eq_or_ne S 0 with rfl | hS
  · simp [show tensorKronecker (0 : (∀ v, Y v) → ℚ) T = 0 from funext fun _ => zero_mul _, convex_measure_eq_lem_6856]
  rcases eq_or_ne T 0 with rfl | hT
  · simp [show tensorKronecker S (0 : (∀ v, Y' v) → ℚ) = 0 from funext fun _ => mul_zero _, convex_measure_eq_lem_6856]
  rw [D.exp_le_lem_568 (core_arithmetic_ne_zero_lem_108 hS hT), D.exp_le_lem_568 hS, D.exp_le_lem_568 hT, tensor_liouville_eq_lem_408 _ _ hS hT, add_div,
    Real.exp_add]

omit [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] in
theorem core_arithmetic_ne_zero_lem_340 (x : CoreArithmeticNs444 P) : integrable_integral_eq_of_tendsto_lem D.F D.w D.σ (core_arithmetic_eq_lem_4396 x.T (Sum.inl ∘ x.y)) = D.F.val x := by
  show ∑ ω, D.w ω * D.F.val x = _
  rw [← sum_mul, D.total, one_mul]

theorem core_arithmetic_eq_lem_22872 {B : (∀ p, X p) → ℚ} (h : B ≠ 0) : D.u (push Sum.inl B) = D.φ B := by
  rw [D.exp_le_lem_568 (core_arithmetic_ne_zero_lem_100 h _)]
  exact congrArg (fun a => Real.exp (a / D.G))
    ((tensor_liouville_ne_zero_lem_22 D.F D.σ (core_arithmetic_eq_lem_4396 B Sum.inl)).trans (D.core_arithmetic_ne_zero_lem_340 (core_arithmetic_eq_lem_4396 B id)))

def CoreArithmeticNs928 (T : (∀ v, Y v) → ℚ) (r : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (S : ι → (∀ v, Y v) → ℚ), T = ∑ j, S j ∧
    (∀ j, Integral (S j)) ∧ ∑ j, D.u (S j) ≤ r

variable {D} {T T' : (∀ v, Y v) → ℚ} {W : (∀ v, Y' v) → ℚ} {r r' : ℝ}

theorem CoreArithmeticNs928.self (h : Integral T) : D.CoreArithmeticNs928 T (D.u T) :=
  ⟨Unit, inferInstance, fun _ => T, by simp, fun _ => h, by simp⟩

theorem CoreArithmeticNs928.mono (h : D.CoreArithmeticNs928 T r) (hr : r ≤ r') : D.CoreArithmeticNs928 T r' := by
  obtain ⟨ι, _, S, e, hi, hs⟩ := h
  exact ⟨ι, _, S, e, hi, hs.trans hr⟩

theorem CoreArithmeticNs928.tensor_liouville_le_lem_6 (h : D.CoreArithmeticNs928 T r) : 0 ≤ r := by
  obtain ⟨_, _, _, -, -, hs⟩ := h
  exact (sum_nonneg fun _ _ => D.exp_le_lem _).trans hs

theorem CoreArithmeticNs928.witt_subspace_eq_lem_48 (h : D.CoreArithmeticNs928 T r) : Integral T := by
  obtain ⟨ι, _, S, rfl, hi, -⟩ := h
  choose n hn using hi
  exact fun x => ⟨∑ j, n j x, by simp [hn]⟩

theorem CoreArithmeticNs928.add (h : D.CoreArithmeticNs928 T r) (h' : D.CoreArithmeticNs928 T' r') : D.CoreArithmeticNs928 (T + T') (r + r') := by
  obtain ⟨ι, _, S, rfl, hi, hs⟩ := h
  obtain ⟨ι', _, S', rfl, hi', hs'⟩ := h'
  exact ⟨ι ⊕ ι', inferInstance, Sum.elim S S', by simp [Fintype.sum_sum_type], Sum.rec hi hi',
    by simpa [Fintype.sum_sum_type] using add_le_add hs hs'⟩

theorem CoreArithmeticNs928.witt_subspace_eq_lem_3330 (h : D.CoreArithmeticNs928 T r) (hW : CoreArithmeticNs1646 W T) : D.CoreArithmeticNs928 W r := by
  obtain ⟨ι, _, S, rfl, hi, hs⟩ := h
  obtain ⟨A, hA⟩ := hW
  refine ⟨ι, inferInstance, fun j => tensorLiouvilleDef_120 (fun v a b => (A v a b : ℚ)) (S j), ?_,
    fun j => CoreArithmeticNs1646.witt_subspace_eq_lem_48 ⟨A, fun _ => rfl⟩ (hi j),
    (sum_le_sum fun j _ => D.exp_abs_le_lem_38 ⟨_, fun _ => rfl⟩).trans hs⟩
  funext x
  rw [hA x, sum_mem_lem_1684]

protected theorem CoreArithmeticNs928.tensorKronecker (h : D.CoreArithmeticNs928 T r) (hW : Integral W) :
    D.CoreArithmeticNs928 (tensorKronecker T W) (r * D.u W) := by
  obtain ⟨ι, _, S, rfl, hi, hs⟩ := h
  refine ⟨ι, inferInstance, fun j => tensorKronecker (S j) W, funext fun z => ?_, fun j => (hi j).tensorKronecker hW, ?_⟩
  · simp [tensorKronecker, sum_mul]
  · simpa [exp_abs_eq_zero_lem_4, ← sum_mul] using mul_le_mul_of_nonneg_right hs (D.exp_le_lem W)

variable [Nonempty P]

theorem CoreArithmeticNs928.le {B : (∀ p, X p) → ℚ} (h : D.CoreArithmeticNs928 T r) (hB : B ≠ 0)
    (hle : CoreArithmeticNs2010 D.O (push Sum.inl B) T) : D.φ B ≤ r := by
  classical
  obtain ⟨ι, _, S, rfl, hi, hs⟩ := h
  rw [core_arithmetic_prop_of_sum_lem_78 _ fun j (hj : S j ≠ 0) => hj] at hle
  rw [core_arithmetic_prop_of_sum_lem_78 (fun j => S j ≠ 0) (f := fun j => D.u (S j))
    fun j hj h0 => hj (h0 ▸ D.convex_measure_eq_lem_6856)] at hs
  refine (exp_sum_le_lem_8 (σ := D.σ) D.mod D.nonneg D.total hB
    (fun j : {j // S j ≠ 0} => ⟨hi j, j.2⟩) hle
    (lt_add_one _).le D.core_arithmetic_lt_lem_90).trans (Eq.trans_le ?_ hs)
  exact sum_congr rfl fun j _ => (D.exp_le_lem_568 j.2).symm

theorem CoreArithmeticNs928.core_arithmetic_prop_lem_1092 {S S' : (∀ v, Y'' v) → ℚ} (h : D.CoreArithmeticNs928 T r) (h' : D.CoreArithmeticNs928 W r')
    (hT : T ≠ 0) (hW : W ≠ 0)
    (hS : CoreArithmeticNs2010 D.O S T) (hS' : CoreArithmeticNs2010 D.O S' W) :
    ∃ U : (∀ v, Σ _ : Bool, Y v × Y' v) → ℚ, CoreArithmeticNs2010 D.O (S + S') U ∧ D.CoreArithmeticNs928 U (r + r') := by
  classical
  obtain ⟨t₀, -⟩ := Function.ne_iff.1 hT
  obtain ⟨w₀, -⟩ := Function.ne_iff.1 hW
  obtain ⟨T₁, hT₁, h_le_hyp_4554⟩ : ∃ T₁ : (∀ v, Y v × Y' v) → ℚ, CoreArithmeticNs1646 T₁ T ∧ TensorRestricts T T₁ :=
    ⟨_, CoreArithmeticNs1646.core_arithmetic_prop_lem_12 (fun v z => if z.2 = w₀ v then 1 else 0) (fun _ => Prod.fst) fun _ => rfl,
      (CoreArithmeticNs1646.sub' (fun v y => (y, w₀ v)) fun y => by simp).tensor_liouville_le_lem_2⟩
  obtain ⟨W₁, hW₁, convexMeasureDef_68⟩ : ∃ W₁ : (∀ v, Y v × Y' v) → ℚ, CoreArithmeticNs1646 W₁ W ∧ TensorRestricts W W₁ :=
    ⟨_, CoreArithmeticNs1646.core_arithmetic_prop_lem_12 (fun v z => if z.1 = t₀ v then 1 else 0) (fun _ => Prod.snd) fun _ => rfl,
      (CoreArithmeticNs1646.sub' (fun v y => (t₀ v, y)) fun y => by simp).tensor_liouville_le_lem_2⟩
  have h_step_hyp_49034 := hT₁.witt_subspace_eq_lem_48 h.witt_subspace_eq_lem_48
  have IsPolynomialRingsLtPred158 := hW₁.witt_subspace_eq_lem_48 h'.witt_subspace_eq_lem_48
  obtain ⟨R, hR, h_norm_le_hyp_36⟩ := sum_eq_lem_1062 fun b => cond b T₁ W₁
  refine ⟨sum_eq_of_has_deriv_lem fun b => cond b T₁ W₁, ?_, ?_⟩
  · simpa using CoreArithmeticNs2010.sum_prop_lem_48 (S := fun b => cond b S S') (T := fun b => cond b T₁ W₁)
      (Bool.forall_bool.2 ⟨⟨IsPolynomialRingsLtPred158, convexMeasureDef_68.matrix_linear_ne_zero_lem_18 hW⟩, h_step_hyp_49034, h_le_hyp_4554.matrix_linear_ne_zero_lem_18 hT⟩)
      (Bool.forall_bool.2 ⟨hS'.tensor_liouville_eq_lem_550 IsPolynomialRingsLtPred158 convexMeasureDef_68, hS.tensor_liouville_eq_lem_550 h_step_hyp_49034 h_le_hyp_4554⟩)
  · rw [hR, Fintype.sum_bool]
    exact (h.witt_subspace_eq_lem_3330 ((h_norm_le_hyp_36 true).trans hT₁)).add (h'.witt_subspace_eq_lem_3330 ((h_norm_le_hyp_36 false).trans hW₁))

end ConvexMeasureNs30

end PlacedTensorLiouville.CoreArithmeticNs1896
