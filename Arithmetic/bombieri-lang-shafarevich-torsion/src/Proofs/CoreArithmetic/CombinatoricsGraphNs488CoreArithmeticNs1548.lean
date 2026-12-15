module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs3738

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CombinatoricsGraphNs488
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.witt_subspace_exists_lem_2

variable {ι ι' κ κ' μ : Type} {s s' a a' : ℕ}

def CoreArithmeticNs1548 (s a : ℕ) (f : (ι → F) → ConvexMeasureNs1494) (g : (κ → F) → ConvexMeasureNs1494) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (ι ⊕ A → F) → ConvexMeasureNs1494) (r : (ι ⊕ A → F) → κ → F), card A ≤ a ∧ IsTensorLiouvilleEqPred58 s L ∧
    (∀ x, TensorLiouvilleNs178 (L x)) ∧ (∀ k, LinearRecurrenceNs152 (r · k)) ∧ ∀ x, f x = ∑ u : A → F, L (Sum.elim x u) * g (r (Sum.elim x u))

def CoreArithmeticNs3448 (s a : ℕ) (φ : (ι → F) → μ → F) (g : (κ → F) → ConvexMeasureNs1494) : Prop :=
  CoreArithmeticNs1548 s a (fun x : ι ⊕ μ → F => propIndicator ((fun k => x (.inr k)) = φ fun i => x (.inl i))) g

def mvpoly_poly_eq_lem_28 (f : (ι → F) → ConvexMeasureNs1494) (g : (κ → F) → ConvexMeasureNs1494) (x : ι ⊕ κ → F) : ConvexMeasureNs1494 :=
  f (fun i => x (.inl i)) * g fun i => x (.inr i)

def core_arithmetic_exists_lem_400 (Q : Type) [Fintype Q] (f : (ι → F) → ConvexMeasureNs1494) (x : Q × ι → F) : ConvexMeasureNs1494 := ∏ q, f fun i => x (q, i)

lemma core_arithmetic_eq_lem_23030 {f : (κ → F) → F} (hf : LinearRecurrenceNs152 f) {r : (ι → F) → κ → F} (hr : ∀ k, LinearRecurrenceNs152 (r · k)) :
    LinearRecurrenceNs152 fun x => f (r x) := by
  obtain ⟨k, φ, e⟩ := hf
  simpa only [e] using (hr k).map φ

namespace CoreArithmeticNs1548
variable {f f' : (ι → F) → ConvexMeasureNs1494} {g : (κ → F) → ConvexMeasureNs1494} {g' : (κ' → F) → ConvexMeasureNs1494}

lemma mono (H : CoreArithmeticNs1548 s a f g) (h1 : s ≤ s') (h2 : a ≤ a') : CoreArithmeticNs1548 s' a' f g :=
  let ⟨A, i, L, r, c, p, o⟩ := H
  ⟨A, i, L, r, c.trans h2, tensor_liouville_eq_lem_548 p h1, o⟩

lemma congr (H : CoreArithmeticNs1548 s a f g) (e : ∀ x, f' x = f x) : CoreArithmeticNs1548 s a f' g := by rwa [funext e]

lemma convexMeasureDef_16 [IsEmpty κ] (H : IsTensorLiouvilleEqPred58 s f) (hf : ∀ x, TensorLiouvilleNs178 (f x)) (hg : ∀ y, g y = 1) : CoreArithmeticNs1548 s 0 f g := by
  refine ⟨Empty, inferInstance, _, fun _ => isEmptyElim, by simp, tensor_liouville_eq_lem_614 H .inl, fun _ => hf _, isEmptyElim,
    fun x => ?_⟩
  simp [hg]

lemma comp (H : CoreArithmeticNs1548 s a f g) (ρ : (ι' → F) → ι → F) (hρ : ∀ i, LinearRecurrenceNs152 (ρ · i)) :
    CoreArithmeticNs1548 s a (fun x => f (ρ x)) g := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  have hl : ∀ i, LinearRecurrenceNs152 fun x : ι' ⊕ A → F => Sum.elim (ρ fun j => x (.inl j)) (fun j => x (.inr j)) i := by
    rintro (i | i)
    exacts [(hρ i).core_arithmetic_eq_lem_22754 Sum.inl, .polynomialRingsDef_42 _]
  exact ⟨A, _, _, _, c, p.comp hl, fun _ => sg _, fun k => core_arithmetic_eq_lem_23030 (l k) hl, fun x => e _⟩

lemma target (H : CoreArithmeticNs1548 s a f g) (ρ : (κ → F) → κ' → F) (hρ : ∀ k, LinearRecurrenceNs152 (ρ · k)) (e' : ∀ y, g y = g' (ρ y)) :
    CoreArithmeticNs1548 s a f g' := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  exact ⟨A, _, L, fun x => ρ (r x), c, p, sg, fun k => core_arithmetic_eq_lem_23030 (hρ k) l, fun x => by simp only [e, e']⟩

lemma mul (H : CoreArithmeticNs1548 s a f g) (H' : CoreArithmeticNs1548 s' a' f' g') :
    CoreArithmeticNs1548 (s + s') (a + a') (fun x => f x * f' x) (mvpoly_poly_eq_lem_28 g g') := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  obtain ⟨A', _, L', r', c', p', h_eq_hyp_4306, l', e'⟩ := H'
  refine ⟨A ⊕ A', inferInstance, _, fun x => Sum.elim (r fun i => x (i.map id .inl)) (r' fun i => x (i.map id .inr)),
    by rw [Fintype.card_sum]; omega, (tensor_liouville_eq_lem_614 p (Sum.map id .inl)).mul (tensor_liouville_eq_lem_614 p' (Sum.map id .inr)),
    fun _ => (sg _).mul (h_eq_hyp_4306 _), ?_, fun x => ?_⟩
  · rintro (k | k)
    exacts [(l k).core_arithmetic_eq_lem_22754 _, (l' k).core_arithmetic_eq_lem_22754 _]
  have e1 : ∀ u v, (fun i => Sum.elim x (Sum.elim u v) (Sum.map id .inl i : ι ⊕ A ⊕ A')) = Sum.elim x u :=
    fun u v => by ext (_ | _) <;> rfl
  have e2 : ∀ u v, (fun i => Sum.elim x (Sum.elim u v) (Sum.map id .inr i : ι ⊕ A ⊕ A')) = Sum.elim x v :=
    fun u v => by ext (_ | _) <;> rfl
  rw [sum_eq_lem_2580]
  simp only [e x, e' x, sum_mul_sum, e1, e2, mvpoly_poly_eq_lem_28, Sum.elim_inl, Sum.elim_inr]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => mul_mul_mul_comm ..

lemma core_arithmetic_prop_lem_8 [Fintype μ] {f : (ι ⊕ μ → F) → ConvexMeasureNs1494} (H : CoreArithmeticNs1548 s a f g) :
    CoreArithmeticNs1548 s (card μ + a) (fun x => ∑ b, f (Sum.elim x b)) g := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  refine ⟨μ ⊕ A, inferInstance, _, fun x => r fun i => x (Equiv.sumAssoc _ _ _ i), by rw [Fintype.card_sum]; omega,
    tensor_liouville_eq_lem_614 p (Equiv.sumAssoc _ _ _), fun _ => sg _, fun k => (l k).core_arithmetic_eq_lem_22754 _, fun x => ?_⟩
  have e1 : ∀ u v, (fun i => Sum.elim x (Sum.elim u v) (Equiv.sumAssoc ι μ A i)) = Sum.elim (Sum.elim x u) v :=
    fun u v => by ext ((_ | _) | _) <;> rfl
  rw [sum_eq_lem_2580]
  simp only [e1, e]

lemma sum_prod_mem_of_mvpoly_poly_lem (Q : Type) [Fintype Q] (H : CoreArithmeticNs1548 s a f g) : CoreArithmeticNs1548 (card Q * s) (card Q * a) (core_arithmetic_exists_lem_400 Q f) (core_arithmetic_exists_lem_400 Q g) := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  refine ⟨Q × A, inferInstance, _, fun x k => r (fun i => x (i.map (k.1, ·) (k.1, ·))) k.2,
    by rw [Fintype.card_prod]; gcongr, card_prod_eq_lem_10 fun q : Q => tensor_liouville_eq_lem_614 p (Sum.map (q, ·) (q, ·)),
    fun _ => TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun _ => sg _, fun k => (l k.2).core_arithmetic_eq_lem_22754 _, fun x => ?_⟩
  have e1 : ∀ (u : Q × A → F) q, (fun i => Sum.elim x u (Sum.map (q, ·) (q, ·) i)) =
      Sum.elim (fun i => x (q, i)) fun i => u (q, i) := fun u q => by ext (_ | _) <;> rfl
  simp only [core_arithmetic_exists_lem_400, e, e1, ← prod_mul_distrib, ← sum_prod_eq_lem_138, ← sum_eq_lem_208]

lemma prod_eq_lem_62 (T : ℕ) (H : CoreArithmeticNs1548 s a f g) :
    CoreArithmeticNs3216 s 0 a (fun x : BitHypercube T → ι → F => ∏ c, f (x c)) fun y => ∏ c, g (y c) := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  refine ⟨A, _, _, r, c, CoreArithmeticNs1730.core_arithmetic_eq_lem_236 p, fun _ => TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun _ => sg _, l, fun x => ?_⟩
  simp only [e, ← prod_mul_distrib, ← sum_prod_eq_lem_138]

lemma mvpoly_poly_coeff_eq_lem (H : CoreArithmeticNs1548 s a f g) (ρ : (ι' ⊕ Unit → F) → ι → F) (hρ : ∀ i, LinearRecurrenceNs152 (ρ · i)) :
    CoreArithmeticNs1548 (1 + s) (1 + a) (fun x => f (ρ (Sum.elim x 0))) g := by
  have v : LinearRecurrenceNs152 fun x : ι' ⊕ Unit → F => x (.inr ()) := .polynomialRingsDef_42 _
  have Z : CoreArithmeticNs1548 1 0 (fun x : ι' ⊕ Unit → F => propIndicator (x (.inr ()) = 0)) fun _ : Empty → F => 1 :=
    convexMeasureDef_16 (tensor_liouville_eq_lem_718 v v v fun a _ _ => a = 0) (fun _ => TensorLiouvilleNs178.propIndicator _) fun _ => rfl
  refine (((Z.mul (H.comp ρ hρ)).core_arithmetic_prop_lem_8.target (fun y k => y (.inr k)) (fun _ => .polynomialRingsDef_42 _) fun y => one_mul _).mono
    le_rfl (by simp)).congr fun x => ?_
  have e : ∀ b : Unit → F, b () = 0 ↔ b = 0 := fun b => ⟨fun h => funext fun _ => h, fun h => h ▸ rfl⟩
  simp only [Sum.elim_inr, e, sum_exists_lem_338]

lemma convex_measure_eq_lem_18 {h_step_hyp_61990 : Type} {g'' : (h_step_hyp_61990 → F) → ConvexMeasureNs1494} (H : CoreArithmeticNs1548 s a f (mvpoly_poly_eq_lem_28 g (mvpoly_poly_eq_lem_28 g' g''))) :
    CoreArithmeticNs1548 s a f (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 g g') g'') :=
  H.target (fun y k => y (Equiv.sumAssoc _ _ _ k)) (fun _ => .polynomialRingsDef_42 _) fun _ => (mul_assoc ..).symm

lemma computable_eq_lem_6 {r : ℕ} (H : CoreArithmeticNs1548 s a f (mvpoly_poly_eq_lem_28 g (core_arithmetic_exists_lem_400 (Fin r) g))) : CoreArithmeticNs1548 s a f (core_arithmetic_exists_lem_400 (Fin (r + 1)) g) :=
  H.target (fun y k => y (Fin.cases (.inl k.2) (fun q => .inr (q, k.2)) k.1)) (fun _ => .polynomialRingsDef_42 _) fun y => by
    simp only [mvpoly_poly_eq_lem_28, core_arithmetic_exists_lem_400, Fin.prod_univ_succ, Fin.cases_zero, Fin.cases_succ]
end CoreArithmeticNs1548

lemma CoreArithmeticNs3448.use [Fintype μ] {φ : (ι → F) → μ → F} {f : (μ → F) → ConvexMeasureNs1494} {g : (κ → F) → ConvexMeasureNs1494} {g' : (κ' → F) → ConvexMeasureNs1494}
    (H : CoreArithmeticNs3448 s a φ g) (H' : CoreArithmeticNs1548 s' a' f g') :
    CoreArithmeticNs1548 (s + s') (card μ + (a + a')) (fun x => f (φ x)) (mvpoly_poly_eq_lem_28 g g') :=
  (CoreArithmeticNs1548.mul H (H'.comp (fun (x : ι ⊕ μ → F) k => x (.inr k)) fun _ => .polynomialRingsDef_42 _)).core_arithmetic_prop_lem_8.congr
    fun x => (sum_exists_lem_338 (φ x) f).symm

end
end PlacedTensorLiouville.PlaquetteModels.CombinatoricsGraphNs488
