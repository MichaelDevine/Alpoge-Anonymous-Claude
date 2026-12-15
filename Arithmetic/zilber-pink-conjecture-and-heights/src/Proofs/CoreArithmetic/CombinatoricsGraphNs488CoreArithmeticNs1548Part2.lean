module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs3738Part2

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
  ∃ (A : Type) (_ : Fintype A) (L : (ι ⊕ A → F) → ConvexMeasureNs1494) (r : (ι ⊕ A → F) → κ → F), card A ≤ a ∧
    IsTensorLiouvilleEqPred58 s L ∧ (∀ x, TensorLiouvilleNs178 (L x)) ∧ (∀ k, LinearRecurrenceNs152 (r · k)) ∧
    ∀ x, f x = ∑ u : A → F, L (Sum.elim x u) * g (r (Sum.elim x u))

def CoreArithmeticNs3448 (s a : ℕ) (φ : (ι → F) → μ → F) (g : (κ → F) → ConvexMeasureNs1494) : Prop :=
  CoreArithmeticNs1548 s a (fun x : ι ⊕ μ → F => propIndicator ((fun k => x (.inr k)) = φ fun i => x (.inl i))) g

def mvpoly_poly_eq_lem_28 (f : (ι → F) → ConvexMeasureNs1494) (g : (κ → F) → ConvexMeasureNs1494) (x : ι ⊕ κ → F) : ConvexMeasureNs1494 :=
  f (fun i => x (.inl i)) * g fun i => x (.inr i)

def core_arithmetic_exists_lem_400 (Q : Type) [Fintype Q] (f : (ι → F) → ConvexMeasureNs1494) (x : Q × ι → F) : ConvexMeasureNs1494 := ∏ q, f fun i => x (q, i)

lemma core_arithmetic_eq_lem_23030 {f : (κ → F) → F} (hf : LinearRecurrenceNs152 f) {r : (ι → F) → κ → F} (hr : ∀ k, LinearRecurrenceNs152 (r · k)) :
    LinearRecurrenceNs152 fun x => f (r x) :=
  let ⟨k, φ, e⟩ := hf; let ⟨i, ψ, e'⟩ := (hr k).map φ; ⟨i, ψ, fun x => (e _).trans (e' x)⟩

namespace CoreArithmeticNs1548
variable {f f' : (ι → F) → ConvexMeasureNs1494} {g : (κ → F) → ConvexMeasureNs1494} {g' : (κ' → F) → ConvexMeasureNs1494}

lemma mono (H : CoreArithmeticNs1548 s a f g) (h1 : s ≤ s') (h2 : a ≤ a') : CoreArithmeticNs1548 s' a' f g :=
  let ⟨A, i, L, r, hA, hL, R⟩ := H; ⟨A, i, L, r, hA.trans h2, tensor_liouville_eq_lem_548 hL h1, R⟩

lemma congr (H : CoreArithmeticNs1548 s a f g) (e : ∀ x, f' x = f x) : CoreArithmeticNs1548 s a f' g :=
  let ⟨A, i, L, r, hA, hL, hs, hr, h⟩ := H; ⟨A, i, L, r, hA, hL, hs, hr, fun x => (e x).trans (h x)⟩

lemma convexMeasureDef_16 [IsEmpty κ] (H : IsTensorLiouvilleEqPred58 s f) (hf : ∀ x, TensorLiouvilleNs178 (f x)) (hg : ∀ y, g y = 1) : CoreArithmeticNs1548 s 0 f g := by
  refine ⟨Empty, inferInstance, fun x => f fun i => x (.inl i), fun _ => isEmptyElim, by simp,
    tensor_liouville_eq_lem_614 H Sum.inl, fun _ => hf _, isEmptyElim, fun x => ?_⟩
  simp [hg]

lemma comp (H : CoreArithmeticNs1548 s a f g) (ρ : (ι' → F) → ι → F) (hρ : ∀ i, LinearRecurrenceNs152 (ρ · i)) :
    CoreArithmeticNs1548 s a (fun x => f (ρ x)) g :=
  let ⟨A, i, L, r, hA, hL, hs, hr, e⟩ := H
  have hσ : ∀ j, LinearRecurrenceNs152 fun y : ι' ⊕ A → F => Sum.elim (ρ (y ∘ .inl)) (y ∘ .inr) j := by
    rintro (i | b)
    exacts [(hρ i).core_arithmetic_eq_lem_22754 _, .polynomialRingsDef_42 _]
  ⟨A, _, fun y => L (Sum.elim (ρ (y ∘ .inl)) (y ∘ .inr)),
    fun y => r (Sum.elim (ρ (y ∘ .inl)) (y ∘ .inr)), hA, TensorLiouvilleNs122.comp hL hσ,
    fun _ => hs _, fun k => core_arithmetic_eq_lem_23030 (hr k) hσ, fun x => e (ρ x)⟩

lemma target (H : CoreArithmeticNs1548 s a f g) (ρ : (κ → F) → κ' → F) (hρ : ∀ k, LinearRecurrenceNs152 (ρ · k))
    (e' : ∀ y, g y = g' (ρ y)) :
    CoreArithmeticNs1548 s a f g' :=
  let ⟨A, i, L, r, hA, hL, hs, hr, e⟩ := H
  ⟨A, i, L, fun x => ρ (r x), hA, hL, hs, fun k => core_arithmetic_eq_lem_23030 (hρ k) hr,
    fun x => by simp [e, e']⟩

lemma mul (H : CoreArithmeticNs1548 s a f g) (H' : CoreArithmeticNs1548 s' a' f' g') :
    CoreArithmeticNs1548 (s + s') (a + a') (fun x => f x * f' x) (mvpoly_poly_eq_lem_28 g g') := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hs', hr', e'⟩ := H'
  refine ⟨A ⊕ A', inferInstance, fun y => L (y ∘ Sum.map id .inl) * L' (y ∘ Sum.map id .inr),
    fun y => Sum.elim (r (y ∘ Sum.map id .inl)) (r' (y ∘ Sum.map id .inr)),
    by simp; omega, TensorLiouvilleNs122.mul (tensor_liouville_eq_lem_614 hL _) (tensor_liouville_eq_lem_614 hL' _),
    fun y => (hs _).mul (hs' _), ?_, fun x => ?_⟩
  · rintro (k | k)
    exacts [(hr k).core_arithmetic_eq_lem_22754 _, (hr' k).core_arithmetic_eq_lem_22754 _]
  · dsimp only
    rw [e, e', sum_mul_sum, sum_eq_lem_2580]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    simp [Sum.elim_comp_map, mvpoly_poly_eq_lem_28]
    ring

lemma core_arithmetic_prop_lem_8 [Fintype μ] {f : (ι ⊕ μ → F) → ConvexMeasureNs1494} (H : CoreArithmeticNs1548 s a f g) :
    CoreArithmeticNs1548 s (card μ + a) (fun x => ∑ b, f (Sum.elim x b)) g := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  have h (x : ι → F) b u : (fun j => Sum.elim x (Sum.elim b u) (Equiv.sumAssoc ι μ A j))
      = Sum.elim (Sum.elim x b) u := by
    funext j; rcases j with (_ | _) | _ <;> rfl
  refine ⟨μ ⊕ A, inferInstance, fun y => L fun j => y (Equiv.sumAssoc ι μ A j),
    fun y => r fun j => y (Equiv.sumAssoc ι μ A j), by simp; omega,
    tensor_liouville_eq_lem_614 hL (Equiv.sumAssoc ι μ A), fun _ => hs _, fun k => (hr k).core_arithmetic_eq_lem_22754 (Equiv.sumAssoc ι μ A),
    fun x => ?_⟩
  simp only [e, sum_eq_lem_2580, h]

lemma sum_prod_mem_of_mvpoly_poly_lem (Q : Type) [Fintype Q] (H : CoreArithmeticNs1548 s a f g) :
    CoreArithmeticNs1548 (card Q * s) (card Q * a) (core_arithmetic_exists_lem_400 Q f) (core_arithmetic_exists_lem_400 Q g) := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  refine ⟨Q × A, inferInstance, fun y => ∏ q, L (y ∘ Sum.map (q, ·) (q, ·)),
    fun y p => r (y ∘ Sum.map (p.1, ·) (p.1, ·)) p.2,
    by simpa using Nat.mul_le_mul_left _ hA,
    card_prod_eq_lem_10 fun q => tensor_liouville_eq_lem_614 hL (Sum.map (q, ·) (q, ·)), fun _ => TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun _ => hs _,
    fun p => (hr p.2).core_arithmetic_eq_lem_22754 (Sum.map (p.1, ·) (p.1, ·)), fun x => ?_⟩
  simp only [core_arithmetic_exists_lem_400, e, Sum.elim_comp_map, ← prod_mul_distrib]
  rw [← sum_prod_eq_lem_138, ← sum_eq_lem_208]
  rfl

lemma prod_eq_lem_62 (T : ℕ) (H : CoreArithmeticNs1548 s a f g) :
    CoreArithmeticNs3216 s 0 a (fun x : BitHypercube T → ι → F => ∏ c, f (x c)) fun y => ∏ c, g (y c) := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  refine ⟨A, _, fun x => ∏ c, L (x c), r, hA, CoreArithmeticNs1730.core_arithmetic_eq_lem_236 hL, fun _ => TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun _ => hs _, hr,
    fun x => ?_⟩
  simp only [e, ← sum_prod_eq_lem_138, prod_mul_distrib]

lemma mvpoly_poly_coeff_eq_lem (H : CoreArithmeticNs1548 s a f g) (ρ : (ι' ⊕ Unit → F) → ι → F) (hρ : ∀ i, LinearRecurrenceNs152 (ρ · i)) :
    CoreArithmeticNs1548 (1 + s) (1 + a) (fun x => f (ρ (Sum.elim x 0))) g := by
  have v : LinearRecurrenceNs152 fun y : ι' ⊕ Unit → F => y (.inr ()) := .polynomialRingsDef_42 _
  have Z : CoreArithmeticNs1548 1 0 (fun y : ι' ⊕ Unit → F => propIndicator (y (.inr ()) = 0))
      fun _ : Empty → F => (1 : ConvexMeasureNs1494) :=
    convexMeasureDef_16 (tensor_liouville_eq_lem_718 v v v fun b _ _ => b = 0) (fun _ => TensorLiouvilleNs178.propIndicator _) fun _ => rfl
  refine ((((Z.mul (H.comp ρ hρ)).core_arithmetic_prop_lem_8).target (fun y k => y (.inr k)) (fun k => .polynomialRingsDef_42 _)
    fun y => by simp [mvpoly_poly_eq_lem_28]).mono le_rfl (by simp)).congr fun x => (sum_exists_lem_338 (0 : Unit → F)
    fun b => f (ρ (Sum.elim x b))).symm.trans
    (sum_congr rfl fun b _ => ?_)
  rw [funext_iff, Unique.forall_iff]
  rfl

lemma convex_measure_eq_lem_18 {h_step_hyp_61990 : Type} {g'' : (h_step_hyp_61990 → F) → ConvexMeasureNs1494} (H : CoreArithmeticNs1548 s a f (mvpoly_poly_eq_lem_28 g (mvpoly_poly_eq_lem_28 g' g''))) :
    CoreArithmeticNs1548 s a f (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 g g') g'') :=
  H.target (fun y j => y (Equiv.sumAssoc κ κ' h_step_hyp_61990 j)) (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) fun y => by
    simp [mvpoly_poly_eq_lem_28, mul_assoc]

lemma computable_eq_lem_6 {r : ℕ} (H : CoreArithmeticNs1548 s a f (mvpoly_poly_eq_lem_28 g (core_arithmetic_exists_lem_400 (Fin r) g))) :
    CoreArithmeticNs1548 s a f (core_arithmetic_exists_lem_400 (Fin (r + 1)) g) :=
  H.target (fun y p => y (if h : p.1 = 0 then .inl p.2 else .inr (p.1.pred h, p.2)))
    (fun _ => .polynomialRingsDef_42 _) fun y => by simp [mvpoly_poly_eq_lem_28, core_arithmetic_exists_lem_400, Fin.prod_univ_succ]
end CoreArithmeticNs1548

lemma CoreArithmeticNs3448.use [Fintype μ] {φ : (ι → F) → μ → F} {f : (μ → F) → ConvexMeasureNs1494} {g : (κ → F) → ConvexMeasureNs1494}
    {g' : (κ' → F) → ConvexMeasureNs1494} (H : CoreArithmeticNs3448 s a φ g) (H' : CoreArithmeticNs1548 s' a' f g') :
    CoreArithmeticNs1548 (s + s') (card μ + (a + a')) (fun x => f (φ x)) (mvpoly_poly_eq_lem_28 g g') :=
  (CoreArithmeticNs1548.core_arithmetic_prop_lem_8 (CoreArithmeticNs1548.mul H (H'.comp (fun x k => x (Sum.inr k)) fun k => .polynomialRingsDef_42 _))).congr
    fun x => (sum_exists_lem_338 (φ x) f).symm

end
end PlacedTensorLiouville.PlaquetteModels.CombinatoricsGraphNs488
