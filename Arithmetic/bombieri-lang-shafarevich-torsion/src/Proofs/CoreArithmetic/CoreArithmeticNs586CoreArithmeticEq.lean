module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs3738
public import Proofs.CoreArithmetic.PlaquetteModelsAbsLe2132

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
  refine (core_arithmetic_prop_lem_2592 (K := Unit) (I := fun _ => J) (fun _ => y) y' (fun _ => e) (fun j a => ?_) fun _ i _ =>
    ⟨h1 i, h2 i, fun _ _ _ => rfl, fun j _ => ⟨fun h => he h, h3 i j⟩⟩).trans (by simp)
  obtain ⟨i, rfl⟩ := h0 j a
  exact ⟨(), i, (h1 i _).symm.trans a, rfl⟩

def injDef_118 (e : J → J') (e' : WittSubspaceNs754 → h_step_hyp_14048) (y : J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kv) → F) : J' × ((Bool ⊕ h_step_hyp_14048) ⊕ Kv) → F :=
  Function.extend (Prod.map e (Sum.map (Sum.map id e') id)) y 0

section
variable {e : J → J'} {e' : WittSubspaceNs754 → h_step_hyp_14048} {y y' : J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kv) → F}
lemma core_arithmetic_eq_of_inj_lem_26 (he : e.Injective) (matrix_linear_eq_zero_lem_1192 : e'.Injective) (j t) :
    injDef_118 e e' y (e j, Sum.map (Sum.map id e') id t) = y (j, t) :=
  (he.prodMap ((Function.injective_id.sumMap matrix_linear_eq_zero_lem_1192).sumMap Function.injective_id)).extend_apply y 0 (j, t)
lemma inj_iff_lem_24 {j} (h : injDef_118 e e' y (j, .inl (.inl true)) = 1) : ∃ i, e i = j := by
  by_contra n
  rw [injDef_118, Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => n ⟨p.1, congrArg Prod.fst hp⟩] at h
  exact zero_ne_one h
lemma core_arithmetic_iff_of_inj_lem_2 (he : e.Injective) (matrix_linear_eq_zero_lem_1192 : e'.Injective) (i j) :
    (∀ k, injDef_118 e e' y (e i, .inl (.inr k)) = injDef_118 e e' y' (e j, .inl (.inr k))) ↔
      ∀ k, y (i, .inl (.inr k)) = y' (j, .inl (.inr k)) := by
  refine ⟨fun h k => (core_arithmetic_eq_of_inj_lem_26 he matrix_linear_eq_zero_lem_1192 i (.inl (.inr k))).symm.trans ((h _).trans (core_arithmetic_eq_of_inj_lem_26 he matrix_linear_eq_zero_lem_1192 j (.inl (.inr k)))),
    fun h k => ?_⟩
  by_cases q : ∃ t, e' t = k
  · obtain ⟨t, rfl⟩ := q
    exact (core_arithmetic_eq_of_inj_lem_26 he matrix_linear_eq_zero_lem_1192 i (.inl (.inr t))).trans ((h _).trans (core_arithmetic_eq_of_inj_lem_26 he matrix_linear_eq_zero_lem_1192 j (.inl (.inr t))).symm)
  · have z : ∀ (y : J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kv) → F) i, injDef_118 e e' y (i, .inl (.inr k)) = 0 := fun y i =>
      Function.extend_apply' _ _ _ (by
        rintro ⟨⟨j, (b | t) | t⟩, h⟩ <;> simp at h
        exact q ⟨t, h.2⟩)
    rw [z, z]
end

lemma core_arithmetic_prop_lem_864 {f : (BitHypercube T → ι → F) → ConvexMeasureNs1494} {g : (BitHypercube T → κ → F) → ConvexMeasureNs1494} (r : (ι ⊕ Unit → F) → κ → F)
    (hr : ∀ k, LinearRecurrenceNs152 (r · k)) (h : ∀ x, f x = g fun h => r (Sum.elim (x h) 0)) : CoreArithmeticNs3216 1 0 1 f g := by
  have z : LinearRecurrenceNs152 fun x : ι ⊕ Unit → F => x (.inr ()) := .polynomialRingsDef_42 _
  refine ⟨Unit, inferInstance, _, r, by simp, CoreArithmeticNs1730.core_arithmetic_eq_lem_236 (tensor_liouville_eq_lem_718 z z z fun a _ _ => a = 0),
    fun x => TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun _ => TensorLiouvilleNs178.propIndicator _, hr, fun x => ?_⟩
  refine (h x).trans ((sum_exists_lem_338 (0 : BitHypercube T → Unit → F) fun u => g fun h => r (Sum.elim (x h) (u h))).symm.trans ?_)
  refine sum_congr rfl fun u _ => ?_
  rw [prod_eq_lem_438]
  exact congrArg (· * _) (core_arithmetic_eq_lem_7614 (by simp [funext_iff, Unique.forall_iff]))

variable [Fintype Q] [Fintype J] [Fintype J'] [Fintype WittSubspaceNs754] [Fintype h_step_hyp_14048]

lemma core_arithmetic_prop_lem_2296 (matrix_eq_zero_lem_168 : card J ≤ card J') (hK : card WittSubspaceNs754 ≤ card h_step_hyp_14048) :
    CoreArithmeticNs3216 1 0 1 (prodDef_10 (T := T) (Q := Q) (J := J) (WittSubspaceNs754 := WittSubspaceNs754) (Kv := Kv))
      (prodDef_10 (Q := Q) (J := J') (WittSubspaceNs754 := h_step_hyp_14048) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le matrix_eq_zero_lem_168
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le hK
  refine core_arithmetic_prop_lem_864 (fun x p => injDef_118 e e' (fun o => x (.inl (p.1, o))) p.2) (fun p => core_arithmetic_eq_lem_1482 _ _ _) fun x => ?_
  refine prod_congr rfl fun g _ => prod_congr rfl fun q _ =>
    (core_arithmetic_eq_of_inj_lem_86 (y' := injDef_118 e e' fun o => x g (q, o)) e.injective (fun j => inj_iff_lem_24) ?_ ?_ ?_).symm
  · exact fun j b => core_arithmetic_eq_of_inj_lem_26 e.injective e'.injective j (.inl (.inl b))
  · exact fun j k => core_arithmetic_eq_of_inj_lem_26 e.injective e'.injective j (.inr k)
  · exact core_arithmetic_iff_of_inj_lem_2 e.injective e'.injective

lemma core_arithmetic_prop_lem_2572 (matrix_eq_zero_lem_168 : card J ≤ card J') :
    CoreArithmeticNs3216 1 0 1 (coreArithmeticDef_1132 (T := T) (J := J) (WittSubspaceNs754 := WittSubspaceNs754) (Kv := Kv)) (coreArithmeticDef_1132 (J := J') (WittSubspaceNs754 := WittSubspaceNs754) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le matrix_eq_zero_lem_168
  have he := e.injective
  have hi : Function.Injective (id : WittSubspaceNs754 → WittSubspaceNs754) := Function.injective_id
  refine core_arithmetic_prop_lem_864 (fun x => injDef_118 e id fun o => x (.inl o)) (fun p => core_arithmetic_eq_lem_1482 _ _ _) fun x => ?_
  refine (core_arithmetic_eq_of_inj_lem_86 (e := Prod.map id e) (Function.injective_id.prodMap he) (fun j a => ?_) ?_ ?_ ?_).symm
  · obtain ⟨i, h⟩ := inj_iff_lem_24 a
    exact ⟨(j.1, i), Prod.ext rfl h⟩
  · exact fun j b => core_arithmetic_eq_of_inj_lem_26 he hi j.2 (.inl (.inl b))
  · exact fun j k => core_arithmetic_eq_of_inj_lem_26 he hi j.2 (.inr k)
  · exact fun i j => core_arithmetic_iff_of_inj_lem_2 (y := x i.1) (y' := x j.1) he hi i.2 j.2

lemma prod_eq_of_sum_lem_58 [Fintype A] [Fintype G] {f : (ι → F) → ConvexMeasureNs1494} {g : (κ → F) → ConvexMeasureNs1494} {L : (ι ⊕ A → F) → ConvexMeasureNs1494}
    (r : (ι ⊕ A → F) → G → κ → F) (hL : TensorLiouvilleNs122 s L) (sg : ∀ x, TensorLiouvilleNs178 (L x)) (hr : ∀ n k, LinearRecurrenceNs152 (r · n k))
    (h : ∀ x, f x = ∑ a, L (Sum.elim x a) * ∏ n, g (r (Sum.elim x a) n)) :
    CoreArithmeticNs3216 (card Q * s) 0 (card Q * card A) (fun x : BitHypercube T → Q × ι → F => ∏ h, ∏ q, f fun p => x h (q, p))
      fun y : BitHypercube T → (Q × G) × κ → F => ∏ h, ∏ q, g fun p => y h (q, p) := by
  let res : Q → ι ⊕ A → Q × ι ⊕ Q × A := fun q => Sum.map (q, ·) (q, ·)
  have e : ∀ (x : Q × ι → F) (u : Q × A → F) q, (fun i => Sum.elim x u (res q i)) =
      Sum.elim (fun p => x (q, p)) fun p => u (q, p) := fun x u q => funext (by rintro (i | i) <;> rfl)
  refine ⟨Q × A, inferInstance, _, fun x p => r (fun i => x (res p.1.1 i)) p.1.2 p.2, by simp,
    CoreArithmeticNs1730.core_arithmetic_eq_lem_236 (card_prod_eq_lem_10 fun q => tensor_liouville_eq_lem_614 hL (res q)), fun x => TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun _ => TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun _ => sg _,
    fun p => (hr _ _).core_arithmetic_eq_lem_22754 _, fun x => ?_⟩
  simp only [e, h, Fintype.prod_prod_type, ← prod_mul_distrib]
  let Ψ : BitHypercube T → Q → (A → F) → ConvexMeasureNs1494 := fun h q a =>
    L (Sum.elim (fun p => x h (q, p)) a) * ∏ n, g (r (Sum.elim (fun p => x h (q, p)) a) n)
  refine (prod_congr rfl fun h _ => ?_).trans (sum_prod_eq_lem_138 fun h (u : Q × A → F) => ∏ q, Ψ h q fun p => u (q, p)).symm
  exact (sum_prod_eq_lem_138 (Ψ h)).symm.trans (sum_eq_lem_208 fun u => ∏ q, Ψ h q (u q)).symm

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs586
