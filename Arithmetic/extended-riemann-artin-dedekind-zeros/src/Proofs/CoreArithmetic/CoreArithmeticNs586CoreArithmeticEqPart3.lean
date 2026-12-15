module
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs3738Part2
public import Proofs.CoreArithmetic.PlaquetteModelsAbsLe2132Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs586
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.witt_subspace_exists_lem_2

variable {ι κ A G Q J J' WittSubspaceNs754 h_step_hyp_14048 Kv : Type} {T s : ℕ}

lemma core_arithmetic_eq_of_inj_lem_86 {e : J → J'} (he : e.Injective) {y : J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kv) → F} {y' : J' × ((Bool ⊕ h_step_hyp_14048) ⊕ Kv) → F}
    (h0 : ∀ j, y' (j, .inl (.inl true)) = 1 → ∃ i, e i = j)
    (h1 : ∀ j b, y' (e j, .inl (.inl b)) = y (j, .inl (.inl b))) (h2 : ∀ j k, y' (e j, .inr k) = y (j, .inr k))
    (h3 : ∀ i j, (∀ k, y' (e i, .inl (.inr k)) = y' (e j, .inl (.inr k))) ↔
      ∀ k, y (i, .inl (.inr k)) = y (j, .inl (.inr k))) : CoreArithmeticInjNs2 y' = CoreArithmeticInjNs2 y := by
  have := core_arithmetic_prop_lem_2592 (K := Unit) (fun _ => y) y' (fun _ => e)
    (fun j hj => by obtain ⟨i, rfl⟩ := h0 j hj; exact ⟨(), i, (h1 i true).symm.trans hj, rfl⟩)
    (fun _ i _ => ⟨h1 i, h2 i, fun _ _ _ => Subsingleton.elim _ _, fun j _ => ⟨fun h => he h, h3 i j⟩⟩)
  simpa using this

def injDef_118 (e : J → J') (e' : WittSubspaceNs754 → h_step_hyp_14048) (y : J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kv) → F) : J' × ((Bool ⊕ h_step_hyp_14048) ⊕ Kv) → F :=
  Function.extend (Prod.map e (Sum.map (Sum.map id e') id)) y 0

section
variable {e : J → J'} {e' : WittSubspaceNs754 → h_step_hyp_14048} {y y' : J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kv) → F}
lemma core_arithmetic_eq_of_inj_lem_26 (he : e.Injective) (matrix_linear_eq_zero_lem_1192 : e'.Injective) (j t) :
    injDef_118 e e' y (e j, Sum.map (Sum.map id e') id t) = y (j, t) :=
  (he.prodMap ((Function.injective_id.sumMap matrix_linear_eq_zero_lem_1192).sumMap Function.injective_id)).extend_apply y 0 (j, t)
lemma inj_iff_lem_24 {j} (h : injDef_118 e e' y (j, .inl (.inl true)) = 1) : ∃ i, e i = j := by
  by_contra hn
  rw [injDef_118, Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hn ⟨a.1, congrArg Prod.fst ha⟩] at h
  exact zero_ne_one h
private lemma inj_abs_iff_lem {j} {k : h_step_hyp_14048} (hk : ¬ ∃ a, e' a = k) : injDef_118 e e' y (j, .inl (.inr k)) = 0 := by
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨⟨i, (b | a) | v⟩, h⟩ <;> simp [Prod.map] at h
  exact hk ⟨a, h.2⟩
lemma core_arithmetic_iff_of_inj_lem_2 (he : e.Injective) (matrix_linear_eq_zero_lem_1192 : e'.Injective) (i j) :
    (∀ k, injDef_118 e e' y (e i, .inl (.inr k)) = injDef_118 e e' y' (e j, .inl (.inr k))) ↔
      ∀ k, y (i, .inl (.inr k)) = y' (j, .inl (.inr k)) := by
  refine ⟨fun h k => (core_arithmetic_eq_of_inj_lem_26 he matrix_linear_eq_zero_lem_1192 i (.inl (.inr k))).symm.trans ((h (e' k)).trans
    (core_arithmetic_eq_of_inj_lem_26 he matrix_linear_eq_zero_lem_1192 j (.inl (.inr k)))), fun h k => ?_⟩
  by_cases hk : ∃ a, e' a = k
  · obtain ⟨a, rfl⟩ := hk
    exact (core_arithmetic_eq_of_inj_lem_26 he matrix_linear_eq_zero_lem_1192 i (.inl (.inr a))).trans ((h a).trans (core_arithmetic_eq_of_inj_lem_26 he matrix_linear_eq_zero_lem_1192 j (.inl (.inr a))).symm)
  · rw [inj_abs_iff_lem hk, inj_abs_iff_lem hk]
private lemma core_arithmetic_eq_of_inj_lem_38 (he : e.Injective) (matrix_linear_eq_zero_lem_1192 : e'.Injective) : CoreArithmeticInjNs2 (injDef_118 e e' y) = CoreArithmeticInjNs2 y :=
  core_arithmetic_eq_of_inj_lem_86 he (fun _ h => inj_iff_lem_24 h) (fun j b => core_arithmetic_eq_of_inj_lem_26 he matrix_linear_eq_zero_lem_1192 j (.inl (.inl b)))
    (fun j k => core_arithmetic_eq_of_inj_lem_26 he matrix_linear_eq_zero_lem_1192 j (.inr k)) (core_arithmetic_iff_of_inj_lem_2 he matrix_linear_eq_zero_lem_1192)
end

lemma core_arithmetic_prop_lem_864 {f : (BitHypercube T → ι → F) → ConvexMeasureNs1494} {g : (BitHypercube T → κ → F) → ConvexMeasureNs1494} (r : (ι ⊕ Unit → F) → κ → F)
    (hr : ∀ k, LinearRecurrenceNs152 (r · k)) (h : ∀ x, f x = g fun h => r (Sum.elim (x h) 0)) : CoreArithmeticNs3216 1 0 1 f g := by
  have hl : LinearRecurrenceNs152 fun z : ι ⊕ Unit → F => z (.inr ()) := ⟨_, id, fun _ => rfl⟩
  refine ⟨Unit, inferInstance, fun x => ∏ c, propIndicator (x c (.inr ()) = 0), r, by simp,
    CoreArithmeticNs1730.core_arithmetic_eq_lem_236 (tensor_liouville_eq_lem_718 hl hl hl fun a _ _ => a = 0), fun x => TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun _ => TensorLiouvilleNs178.propIndicator _, hr, fun x => ?_⟩
  have e : ∀ u : BitHypercube T → Unit → F, (∏ c, propIndicator (u c () = 0) : ConvexMeasureNs1494) = propIndicator (u = 0) := fun u => by
    rw [prod_eq_lem_438]
    exact core_arithmetic_eq_lem_7614 ⟨fun h => funext fun c => funext fun _ => h c, fun h c => by simp [h]⟩
  simp only [Sum.elim_inr, e, sum_exists_lem_338, h]
  rfl

variable [Fintype Q] [Fintype J] [Fintype J'] [Fintype WittSubspaceNs754] [Fintype h_step_hyp_14048]

lemma core_arithmetic_prop_lem_2296 (matrix_eq_zero_lem_168 : card J ≤ card J') (hK : card WittSubspaceNs754 ≤ card h_step_hyp_14048) :
    CoreArithmeticNs3216 1 0 1 (prodDef_10 (T := T) (Q := Q) (J := J) (WittSubspaceNs754 := WittSubspaceNs754) (Kv := Kv))
      (prodDef_10 (Q := Q) (J := J') (WittSubspaceNs754 := h_step_hyp_14048) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le matrix_eq_zero_lem_168
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le hK
  refine core_arithmetic_prop_lem_864 (fun z (qp : Q × J' × ((Bool ⊕ h_step_hyp_14048) ⊕ Kv)) => injDef_118 e e' (fun p => z (.inl (qp.1, p))) qp.2)
    (fun _ => core_arithmetic_eq_lem_1482 _ _ _) fun x => ?_
  simp only [prodDef_10, Sum.elim_inl]
  exact prod_congr rfl fun c _ => prod_congr rfl fun q _ => (core_arithmetic_eq_of_inj_lem_38 e.injective e'.injective).symm

lemma core_arithmetic_prop_lem_2572 (matrix_eq_zero_lem_168 : card J ≤ card J') :
    CoreArithmeticNs3216 1 0 1 (coreArithmeticDef_1132 (T := T) (J := J) (WittSubspaceNs754 := WittSubspaceNs754) (Kv := Kv)) (coreArithmeticDef_1132 (J := J') (WittSubspaceNs754 := WittSubspaceNs754) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le matrix_eq_zero_lem_168
  refine core_arithmetic_prop_lem_864 (fun z (p : J' × ((Bool ⊕ WittSubspaceNs754) ⊕ Kv)) => injDef_118 e id (fun p => z (.inl p)) p)
    (fun _ => core_arithmetic_eq_lem_1482 _ _ _) fun x => ?_
  simp only [coreArithmeticDef_1132, Sum.elim_inl]
  symm
  refine core_arithmetic_eq_of_inj_lem_86 (e := Prod.map id e) (Function.injective_id.prodMap e.injective) (fun j h => ?_)
    (fun j b => core_arithmetic_eq_of_inj_lem_26 (y := x j.1) e.injective Function.injective_id j.2 (.inl (.inl b)))
    (fun j k => core_arithmetic_eq_of_inj_lem_26 (y := x j.1) e.injective Function.injective_id j.2 (.inr k))
    (fun i j => core_arithmetic_iff_of_inj_lem_2 (y := x i.1) (y' := x j.1) e.injective Function.injective_id i.2 j.2)
  obtain ⟨i, hi⟩ := inj_iff_lem_24 (e' := id) (y := x j.1) h
  exact ⟨(j.1, i), Prod.ext rfl hi⟩

private def matrixLinearDef_666 (q : Q) (w : (Q × ι) ⊕ (Q × A) → F) : ι ⊕ A → F :=
  Sum.elim (fun p => w (.inl (q, p))) fun b => w (.inr (q, b))

lemma prod_eq_of_sum_lem_58 [Fintype A] [Fintype G] {f : (ι → F) → ConvexMeasureNs1494} {g : (κ → F) → ConvexMeasureNs1494} {L : (ι ⊕ A → F) → ConvexMeasureNs1494}
    (r : (ι ⊕ A → F) → G → κ → F) (hL : TensorLiouvilleNs122 s L) (sg : ∀ x, TensorLiouvilleNs178 (L x)) (hr : ∀ n k, LinearRecurrenceNs152 (r · n k))
    (h : ∀ x, f x = ∑ a, L (Sum.elim x a) * ∏ n, g (r (Sum.elim x a) n)) :
    CoreArithmeticNs3216 (card Q * s) 0 (card Q * card A) (fun x : BitHypercube T → Q × ι → F => ∏ h, ∏ q, f fun p => x h (q, p))
      fun y : BitHypercube T → (Q × G) × κ → F => ∏ h, ∏ q, g fun p => y h (q, p) := by
  refine ⟨Q × A, inferInstance, fun z => ∏ c, ∏ q, L (matrixLinearDef_666 q (z c)), fun w core_arithmetic_eq_lem_20068 => r (matrixLinearDef_666 core_arithmetic_eq_lem_20068.1.1 w) core_arithmetic_eq_lem_20068.1.2 core_arithmetic_eq_lem_20068.2,
    by simp, CoreArithmeticNs1730.core_arithmetic_eq_lem_236 (card_prod_eq_lem_10 (Φ := fun q w => L (matrixLinearDef_666 q w)) fun q => tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_614 hL (Sum.map (q, ·) (q, ·))) fun w => ?_),
    fun z => TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun _ => TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun _ => sg _, fun ⟨⟨q, n⟩, k⟩ => ?_, fun x => ?_⟩
  · congr 1; funext t; cases t <;> rfl
  · obtain ⟨i, φ, hφ⟩ := hr n k
    exact ⟨Sum.map (q, ·) (q, ·) i, φ, fun w => by rw [hφ]; cases i <;> rfl⟩
  · simp only [h]
    rw [prod_congr rfl fun c _ => (sum_prod_eq_lem_138 (X := fun _ : Q => A → F) fun q a =>
      L (Sum.elim (fun p => x c (q, p)) a) * ∏ n, g (r (Sum.elim (fun p => x c (q, p)) a) n)).symm]
    rw [prod_congr rfl fun c _ => (sum_eq_lem_208 fun a : Q → A → F => ∏ q,
      L (Sum.elim (fun p => x c (q, p)) (a q)) * ∏ n, g (r (Sum.elim (fun p => x c (q, p)) (a q)) n)).symm]
    rw [← sum_prod_eq_lem_138]
    refine sum_congr rfl fun u _ => ?_
    simp only [matrixLinearDef_666, Sum.elim_inl, Sum.elim_inr, Fintype.prod_prod_type, prod_mul_distrib]

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs586
