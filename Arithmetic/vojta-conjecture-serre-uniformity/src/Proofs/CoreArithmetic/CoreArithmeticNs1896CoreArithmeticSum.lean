module

public import Proofs.CoreArithmetic.CoreArithmeticNs1896SumExists116
public import Proofs.TensorLiouville.CoreArithmeticNs144FiniteIntegrableIntegralEq

@[expose] public section

open Finset

namespace PlacedTensorLiouville.CoreArithmeticNs1896
open CoreArithmeticNs144

theorem core_arithmetic_prop_of_sum_lem_78 {ι M : Type} [Fintype ι] [AddCommMonoid M] (p : ι → Prop) [DecidablePred p] {f : ι → M}
    (h : ∀ j, f j ≠ 0 → p j) : ∑ j, f j = ∑ j : {j // p j}, f j := by
  rw [← sum_subtype (univ.filter p) (by simp) f, sum_filter_of_ne fun j _ => h j]

structure ConvexMeasureNs30 (P Z Ω : Type) [Fintype Ω] where
  O : TensorLiouvilleNs156
  F : LogPlacedTensorCost P
  w : Ω → ℝ
  σ : Ω → Z → P
  mod : F.TensorLiouvilleNs16 O
  nonneg : ∀ ω, 0 ≤ w ω
  total : ∑ ω, w ω = 1

namespace ConvexMeasureNs30
variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω] (D : ConvexMeasureNs30 P Z Ω)
  {X X' : P → Type} {Y Y' Y'' : P ⊕ Z → Type} [∀ p, Fintype (X p)] [∀ p, Fintype (X' p)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Y' v)] [∀ v, Fintype (Y'' v)]

noncomputable def G : ℝ := D.F.g (id : P → P) + 1

noncomputable def φ (B : (∀ p, X p) → ℚ) : ℝ := Real.exp (D.F.val (core_arithmetic_eq_lem_4396 B id) / D.G)

open Classical in
noncomputable def u (T : (∀ v, Y v) → ℚ) : ℝ := if T = 0 then 0 else Real.exp (integrable_integral_eq_of_tendsto_lem D.F D.w D.σ (core_arithmetic_eq_lem_4396 T id) / D.G)

omit [Fintype Z] [DecidableEq Z] in
theorem core_arithmetic_lt_lem_90 : 0 < D.G := by linarith [D.F.log_le_lem_16 (id : P → P), show D.G = D.F.g (id : P → P) + 1 from rfl]

omit [Fintype Z] [DecidableEq Z] in
theorem exp_ne_zero_lem_12 (B : (∀ p, X p) → ℚ) : 0 < D.φ B := Real.exp_pos _

omit [Fintype Z] [DecidableEq Z] in
theorem core_arithmetic_eq_lem_19504 {B : (∀ p, X p) → ℚ} {B' : (∀ p, X' p) → ℚ} (h : B ≠ 0) (h' : B' ≠ 0) :
    D.φ (tensorKronecker B B') = D.φ B * D.φ B' := by
  rw [φ, D.F.mul B B' id h h', add_div, Real.exp_add]
  rfl

theorem convex_measure_eq_lem_6856 : D.u (0 : (∀ v, Y v) → ℚ) = 0 := by simp [u]

theorem exp_le_lem_568 {T : (∀ v, Y v) → ℚ} (h : T ≠ 0) : D.u T = Real.exp (integrable_integral_eq_of_tendsto_lem D.F D.w D.σ (core_arithmetic_eq_lem_4396 T id) / D.G) := by
  simp [u, h]

theorem exp_le_lem (T : (∀ v, Y v) → ℚ) : 0 ≤ D.u T := by
  unfold u
  split_ifs
  exacts [le_rfl, (Real.exp_pos _).le]

theorem exp_abs_le_lem_38 {S : (∀ v, Y v) → ℚ} {T : (∀ v, Y' v) → ℚ} (h : TensorRestricts S T) : D.u S ≤ D.u T := by
  rcases eq_or_ne S 0 with rfl | hS
  · exact D.convex_measure_eq_lem_6856.trans_le (D.exp_le_lem T)
  rw [D.exp_le_lem_568 hS, D.exp_le_lem_568 (h.matrix_linear_ne_zero_lem_18 hS), Real.exp_le_exp]
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (LogPlacedTensorCost.tensor_liouville_le_lem_2 _ h id) (D.nonneg ω)) D.core_arithmetic_lt_lem_90.le

theorem exp_abs_eq_zero_lem_4 (S : (∀ v, Y v) → ℚ) (T : (∀ v, Y' v) → ℚ) : D.u (tensorKronecker S T) = D.u S * D.u T := by
  rcases eq_or_ne S 0 with rfl | hS
  · rw [show tensorKronecker (0 : (∀ v, Y v) → ℚ) T = 0 from funext fun _ => zero_mul _, convex_measure_eq_lem_6856, convex_measure_eq_lem_6856, zero_mul]
  rcases eq_or_ne T 0 with rfl | hT
  · rw [show tensorKronecker S (0 : (∀ v, Y' v) → ℚ) = 0 from funext fun _ => mul_zero _, convex_measure_eq_lem_6856, convex_measure_eq_lem_6856, mul_zero]
  rw [D.exp_le_lem_568 (core_arithmetic_ne_zero_lem_108 hS hT), D.exp_le_lem_568 hS, D.exp_le_lem_568 hT, tensor_liouville_eq_lem_408 _ _ hS hT, add_div, Real.exp_add]

omit [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] in
theorem core_arithmetic_ne_zero_lem_340 (x : CoreArithmeticNs444 P) : integrable_integral_eq_of_tendsto_lem D.F D.w D.σ (core_arithmetic_eq_lem_4396 x.T (Sum.inl ∘ x.y)) = D.F.val x := by
  rw [← one_mul (D.F.val x), ← D.total, sum_mul]
  rfl

theorem core_arithmetic_eq_lem_22872 {B : (∀ p, X p) → ℚ} (h : B ≠ 0) : D.u (push Sum.inl B) = D.φ B := by
  rw [D.exp_le_lem_568 (core_arithmetic_ne_zero_lem_100 h _), tensor_liouville_ne_zero_lem_22 D.F D.σ (core_arithmetic_eq_lem_4396 B Sum.inl), φ, ← D.core_arithmetic_ne_zero_lem_340 (core_arithmetic_eq_lem_4396 B id)]
  rfl

def CoreArithmeticNs928 (T : (∀ v, Y v) → ℚ) (r : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (S : ι → (∀ v, Y v) → ℚ), T = ∑ j, S j ∧ (∀ j, Integral (S j)) ∧ ∑ j, D.u (S j) ≤ r

variable {D} {T T' : (∀ v, Y v) → ℚ} {W : (∀ v, Y' v) → ℚ} {r r' : ℝ}

theorem CoreArithmeticNs928.self (h : Integral T) : D.CoreArithmeticNs928 T (D.u T) :=
  ⟨Unit, inferInstance, fun _ => T, by simp, fun _ => h, by simp⟩

theorem CoreArithmeticNs928.mono (h : D.CoreArithmeticNs928 T r) (hr : r ≤ r') : D.CoreArithmeticNs928 T r' :=
  let ⟨ι, _, S, hT, hS, hu⟩ := h
  ⟨ι, _, S, hT, hS, hu.trans hr⟩

theorem CoreArithmeticNs928.tensor_liouville_le_lem_6 (h : D.CoreArithmeticNs928 T r) : 0 ≤ r :=
  let ⟨_, _, _, _, _, hu⟩ := h
  (sum_nonneg fun _ _ => D.exp_le_lem _).trans hu

theorem CoreArithmeticNs928.witt_subspace_eq_lem_48 (h : D.CoreArithmeticNs928 T r) : Integral T := by
  obtain ⟨ι, _, S, rfl, hS, -⟩ := h
  intro x
  choose n hn using fun j => hS j x
  exact ⟨∑ j, n j, by simp [hn]⟩

theorem CoreArithmeticNs928.add (h : D.CoreArithmeticNs928 T r) (h' : D.CoreArithmeticNs928 T' r') : D.CoreArithmeticNs928 (T + T') (r + r') := by
  obtain ⟨ι, _, S, rfl, hS, hu⟩ := h
  obtain ⟨ι', _, S', rfl, hS', hu'⟩ := h'
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim S S', by simp, Sum.forall.2 ⟨hS, hS'⟩, ?_⟩
  simpa using add_le_add hu hu'

theorem CoreArithmeticNs928.witt_subspace_eq_lem_3330 (h : D.CoreArithmeticNs928 T r) (hW : CoreArithmeticNs1646 W T) : D.CoreArithmeticNs928 W r := by
  obtain ⟨ι, _, S, rfl, hS, hu⟩ := h
  obtain ⟨C, hC⟩ := hW
  have hres : ∀ j, CoreArithmeticNs1646 (tensorLiouvilleDef_120 (fun v a b => (C v a b : ℚ)) (S j)) (S j) := fun j => ⟨C, fun _ => rfl⟩
  exact ⟨ι, _, _, (funext hC).trans (sum_mem_lem_1684 ..), fun j => (hres j).witt_subspace_eq_lem_48 (hS j),
    (sum_le_sum fun j _ => D.exp_abs_le_lem_38 (hres j).tensor_liouville_le_lem_2).trans hu⟩

protected theorem CoreArithmeticNs928.tensorKronecker (h : D.CoreArithmeticNs928 T r) (hW : Integral W) : D.CoreArithmeticNs928 (tensorKronecker T W) (r * D.u W) := by
  obtain ⟨ι, _, S, rfl, hS, hu⟩ := h
  refine ⟨ι, inferInstance, fun j => tensorKronecker (S j) W, funext fun z => by simp [tensorKronecker, sum_mul], fun j => (hS j).tensorKronecker hW, ?_⟩
  simp only [exp_abs_eq_zero_lem_4, ← sum_mul]
  exact mul_le_mul_of_nonneg_right hu (D.exp_le_lem W)

variable [Nonempty P]

theorem CoreArithmeticNs928.le {B : (∀ p, X p) → ℚ} (h : D.CoreArithmeticNs928 T r) (hB : B ≠ 0) (hle : CoreArithmeticNs2010 D.O (push Sum.inl B) T) :
    D.φ B ≤ r := by
  classical
  obtain ⟨ι, _, S, rfl, hS, hu⟩ := h
  rw [core_arithmetic_prop_of_sum_lem_78 (fun j => S j ≠ 0) fun _ h => h] at hle
  rw [core_arithmetic_prop_of_sum_lem_78 (fun j => S j ≠ 0) fun _ h h0 => h (by rw [h0, convex_measure_eq_lem_6856])] at hu
  have hsum := exp_sum_le_lem_8 D.mod D.nonneg D.total (σ := D.σ) hB (S := fun j : {j // S j ≠ 0} => S j)
    (fun j => ⟨hS j.1, j.2⟩) hle (G := D.G) (le_add_of_nonneg_right zero_le_one) D.core_arithmetic_lt_lem_90
  refine hsum.trans (le_trans (sum_le_sum fun j _ => ?_) hu)
  rw [D.exp_le_lem_568 j.2]
  rfl

theorem CoreArithmeticNs928.core_arithmetic_prop_lem_1092 {S S' : (∀ v, Y'' v) → ℚ} (h : D.CoreArithmeticNs928 T r) (h' : D.CoreArithmeticNs928 W r') (hT : T ≠ 0) (hW : W ≠ 0)
    (hS : CoreArithmeticNs2010 D.O S T) (hS' : CoreArithmeticNs2010 D.O S' W) :
    ∃ U : (∀ v, Σ _ : Bool, Y v × Y' v) → ℚ, CoreArithmeticNs2010 D.O (S + S') U ∧ D.CoreArithmeticNs928 U (r + r') := by
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hT
  obtain ⟨y', hy'⟩ := Function.ne_iff.1 hW
  let R : Bool → (∀ v, Y v × Y' v) → ℚ := fun b z => cond b (T fun v => (z v).1) (W fun v => (z v).2)
  have h₁ : D.CoreArithmeticNs928 (R true) r := h.witt_subspace_eq_lem_3330 (CoreArithmeticNs1646.sub' (fun _ => Prod.fst) fun _ => rfl)
  have h₂ : D.CoreArithmeticNs928 (R false) r' := h'.witt_subspace_eq_lem_3330 (CoreArithmeticNs1646.sub' (fun _ => Prod.snd) fun _ => rfl)
  have r₁ : TensorRestricts T (R true) := TensorRestricts.sub' (fun v a => (a, y' v)) fun _ => rfl
  have r₂ : TensorRestricts W (R false) := TensorRestricts.sub' (fun v a => (y v, a)) fun _ => rfl
  have hsum := CoreArithmeticNs2010.sum_prop_lem_48 (O := D.O) (S := fun b => cond b S S') (T := R)
    (Bool.forall_bool.2 ⟨⟨h₂.witt_subspace_eq_lem_48, r₂.matrix_linear_ne_zero_lem_18 hW⟩, h₁.witt_subspace_eq_lem_48, r₁.matrix_linear_ne_zero_lem_18 hT⟩)
    (Bool.forall_bool.2 ⟨hS'.tensor_liouville_eq_lem_550 h₂.witt_subspace_eq_lem_48 r₂, hS.tensor_liouville_eq_lem_550 h₁.witt_subspace_eq_lem_48 r₁⟩)
  obtain ⟨R', hR', hres⟩ := sum_eq_lem_1062 (W := fun _ : Bool => fun v => Y v × Y' v) R
  rw [Fintype.sum_bool] at hsum hR'
  exact ⟨_, hsum, hR' ▸ (h₁.witt_subspace_eq_lem_3330 (hres true)).add (h₂.witt_subspace_eq_lem_3330 (hres false))⟩

end ConvexMeasureNs30

end PlacedTensorLiouville.CoreArithmeticNs1896
