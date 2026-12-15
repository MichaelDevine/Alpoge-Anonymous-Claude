module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs2664
import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs310

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open Fintype (card)
noncomputable section

def ConvexMeasureNs88 (D i : ℕ) (p : TensorLiouvilleNs32) (u m : ℕ) {X A : Type} [Fintype A] (f : X → ConvexMeasureNs1494) (f' : X → A → ConvexMeasureNs1494)
    (n : X → A → Bool → ℕ) : Prop :=
  ∀ x, ∃ (Y U : Type) (_ : Fintype Y) (_ : Fintype U) (L : Y → ConvexMeasureNs1494) (I : Y → U → Prop) (g : Y → U → tensorLiouvilleDef_140 → ConvexMeasureNs1494),
    card U ≤ u ∧ (∀ y, WittSubspaceNs1200 0 i (L y)) ∧ ∑ y, norm_integral_eq_of_measurable_lem D (L y) ≤ 2 ^ m ∧ (∀ y v, CoreArithmeticNs1322 D i p (I y v) (g y v)) ∧
    f x = ∑ y, L y * ∏ v, propIndicator (I y v) ∧
    ∀ k : Bool → ℕ, ∑ y, L y * ∑ st : U → tensorLiouvilleDef_140, propIndicator (∀ c, #{v | st v = some c} = k c) * ∏ v, g y v (st v) =
      ∑ a, propIndicator (n x a = k) * f' x a

namespace ConvexMeasureNs88
variable {D i u u' m m' : ℕ} {p : TensorLiouvilleNs32} {X X' A A' B J : Type} [Fintype A] [Fintype A'] [Fintype B] [Fintype J]
  {f : X → ConvexMeasureNs1494} {f' : X → A → ConvexMeasureNs1494} {n : X → A → Bool → ℕ}

private lemma mvpoly_poly_abs_eq_lem (h : ConvexMeasureNs88 D i p u m f f' n) (x : X) : CoreArithmeticNs2704 D i p (Fin u) m (f x) (f' x) (n x) := by
  obtain ⟨Y, U, iY, iU, L, I, g, hU, hL, hn, hg, hf, hk⟩ := h x
  refine CoreArithmeticNs2704.fin (U := U) ⟨Y, iY, L, I, g, hL, hn, hg, hf, fun G => ?_⟩ hU
  have h_prod_eq_hyp_4 : CoreArithmeticNs310 (fun t : Y × (U → tensorLiouvilleDef_140) => absDef_506 t.2) (fun t => L t.1 * ∏ v, g t.1 v (t.2 v))
      (n x) (f' x) := by
    intro k
    rw [← hk, ← prod_prop_of_sum_lem_36 L g fun c => propIndicator (c = k)]
    simp only [funext_iff, absDef_506]
  rw [prod_prop_of_sum_lem_36, h_prod_eq_hyp_4.mvpolyPolyIdealDef G]
private lemma core_arithmetic_prop_lem_2840 {U : Type} [Fintype U] (hU : card U ≤ u) (h : ∀ x, CoreArithmeticNs2704 D i p U m (f x) (f' x) (n x)) :
    ConvexMeasureNs88 D i p u m f f' n := by
  intro x
  obtain ⟨Y, iY, L, I, g, hL, hn, hg, hf, hG⟩ := h x
  refine ⟨Y, U, iY, inferInstance, L, I, g, hU, hL, hn, hg, hf, fun k => ?_⟩
  rw [← hG fun c => propIndicator (c = k)]
  simp only [funext_iff, absDef_506]

lemma mono (h : ConvexMeasureNs88 D i p u m f f' n) (h1 : u ≤ u') (h2 : m ≤ m') : ConvexMeasureNs88 D i p u' m' f f' n := by
  intro x
  obtain ⟨Y, U, iY, iU, L, I, g, hU, hL, hn, IsCombinatoricsGraphLtPred14⟩ := h x
  exact ⟨Y, U, iY, iU, L, I, g, hU.trans h1, hL, hn.trans (pow_le_pow_right₀ one_le_two h2), IsCombinatoricsGraphLtPred14⟩
lemma congr (h : ConvexMeasureNs88 D i p u m f f' n) {g : X → ConvexMeasureNs1494} {g' : X → A' → ConvexMeasureNs1494} {n'} (e : ∀ x, g x = f x)
    (e' : ∀ x k, ∑ a, propIndicator (n' x a = k) * g' x a = ∑ a, propIndicator (n x a = k) * f' x a) : ConvexMeasureNs88 D i p u m g g' n' := by
  intro x
  obtain ⟨Y, U, iY, iU, L, I, t, hU, hL, hn, ht, hf, hk⟩ := h x
  exact ⟨Y, U, iY, iU, L, I, t, hU, hL, hn, ht, (e x).trans hf, fun k => (hk k).trans (e' x k).symm⟩
lemma mvpoly_poly_eq_lem {I : X → Prop} {g : X → tensorLiouvilleDef_140 → ConvexMeasureNs1494} (h : ∀ x, CoreArithmeticNs1322 D i p (I x) (g x)) :
    ConvexMeasureNs88 D i p 1 0 (fun x => propIndicator (I x)) g fun _ s c => if s = some c then 1 else 0 := by
  refine core_arithmetic_prop_lem_2840 (U := Unit) (by simp) fun x => ⟨Unit, inferInstance, fun _ => 1, fun _ _ => I x, fun _ _ => g x,
    fun _ => TensorLiouvilleNs178.mvpoly_poly_eq_lem.tensor_liouville_eq_lem, by simp, fun _ _ => h x, by simp, fun G => ?_⟩
  rw [Fintype.sum_unique, one_mul]
  refine Fintype.sum_equiv (Equiv.funUnique Unit tensorLiouvilleDef_140) _ _ fun st => ?_
  have count : absDef_506 st = fun c => if st default = some c then 1 else 0 :=
    funext fun c => by rw [absDef_506, card_filter, Fintype.sum_unique]
  rw [Fintype.prod_unique, count]
  rfl
lemma const (he : ∀ x, WittSubspaceNs1200 0 i (f x)) (hn : ∀ x, norm_integral_eq_of_measurable_lem D (f x) ≤ 2 ^ m) :
    ConvexMeasureNs88 D i p 0 m f (fun x (_ : Unit) => f x) fun _ _ _ => 0 := by
  refine core_arithmetic_prop_lem_2840 (U := Empty) (by simp) fun x => ⟨Unit, inferInstance, fun _ => f x, nofun, nofun,
    fun _ => he x, by simpa using hn x, nofun, by simp, fun G => ?_⟩
  have none (st : Empty → tensorLiouvilleDef_140) : absDef_506 st = fun _ => 0 := funext fun c => by simp [absDef_506]
  simp [none, mul_comm]
lemma sum_prod_mem_of_mvpoly_poly_lem {f : J → X → ConvexMeasureNs1494} {f' : J → X → A → ConvexMeasureNs1494} {n : J → X → A → Bool → ℕ}
    (h : ∀ j, ConvexMeasureNs88 D i p u m (f j) (f' j) (n j)) :
    ConvexMeasureNs88 D i p (card J * u) (card J * m) (fun x => ∏ j, f j x) (fun x (a : J → A) => ∏ j, f' j x (a j))
      fun x a c => ∑ j, n j x (a j) c := by
  refine core_arithmetic_prop_lem_2840 (U := J × Fin u) (by simp) fun x => ?_
  convert CoreArithmeticNs2704.sum_prod_mem_of_mvpoly_poly_lem fun j => (h j).mvpoly_poly_abs_eq_lem x using 2
  funext c
  rw [Finset.sum_apply]
lemma sum_eq_lem_44 (h : ConvexMeasureNs88 D i p u m f f' n) (M : X' → B → ConvexMeasureNs1494) (r : X' → B → X) (he : ∀ x b, WittSubspaceNs1200 0 i (M x b))
    (hn : ∀ x, ∑ b, norm_integral_eq_of_measurable_lem D (M x b) ≤ 2 ^ m') : ConvexMeasureNs88 D i p u (m' + m) (fun x => ∑ b, M x b * f (r x b))
      (fun x (a : B × A) => M x a.1 * f' (r x a.1) a.2) fun x a => n (r x a.1) a.2 :=
  core_arithmetic_prop_lem_2840 (U := Fin u) (by simp) fun x => CoreArithmeticNs2704.sum_eq_lem_44 (fun b => h.mvpoly_poly_abs_eq_lem (r x b)) (M x) (he x) (hn x)
theorem rw {MatrixLinearNs718 : Frame} {Z T : Type} [Fintype Z] [Fintype T] {h h' c σ : ℕ} {f : Z × T × T → ConvexMeasureNs1494}
    {f' : Z × T × T → A → ConvexMeasureNs1494} {n} (H : ConvexMeasureNs88 MatrixLinearNs718.D i p u m f f' n) (hF : MatrixLinearNs718.Flat i (i + 1) h')
    (hc : c + m + u * (p.m + 2) + MatrixLinearNs718.s ≤ h') (hp : p.MatrixLinearNs364 h' u σ) :
    CoreArithmeticNs1732 MatrixLinearNs718 h i 1 c (fun z a b => f (z, a, b))
      fun z a b => ∑ y, propIndicator (∀ c, n (z, a, b) y c ≤ σ) * f' (z, a, b) y := by
  choose Y iY L I g hL hn hg hf hG using H.mvpoly_poly_abs_eq_lem
  have fibre {K : Type} [AddCommMonoid K] (x : Z × T × T) (Φ : (Σ x, Y x) → K) (h0 : ∀ y, y.1 ≠ x → Φ y = 0) :
      ∑ y, Φ y = ∑ y, Φ ⟨x, y⟩ := by
    rw [Fintype.sum_sigma]
    exact Fintype.sum_eq_single x fun x' e => sum_eq_zero fun y _ => h0 ⟨x', y⟩ e
  refine (CoreArithmeticNs1732.sum_exists_lem_8 (Y := Σ x, Y x) (U := Fin u) (m := m) hF (fun z a b y => propIndicator (y.1 = (z, a, b)) * L y.1 y.2)
    (fun _ _ _ y => I y.1 y.2) (fun _ _ _ y => g y.1 y.2) (fun z a b y => (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem.mul (hL _ _))
    (fun z a b => ?_) (fun z a b y v => hg _ _ _) (by simp) hc hp).congr (fun z a b => ?_) fun z a b => ?_
  · rw [fibre (z, a, b) _ fun y e => by rw [core_arithmetic_eq_zero_lem_742 e, zero_mul, convex_measure_iff_lem_362]]
    simpa using hn (z, a, b)
  · rw [fibre (z, a, b) _ fun y e => by rw [core_arithmetic_eq_zero_lem_742 e, zero_mul, zero_mul]]
    simpa using hf (z, a, b)
  · rw [fibre (z, a, b) _ fun y e => by rw [core_arithmetic_eq_zero_lem_742 e, zero_mul, zero_mul],
      ← hG (z, a, b) fun k => propIndicator (∀ c, k c ≤ σ)]
    simp only [core_arithmetic_eq_zero_lem_910, one_mul, IsAbsSumLePred26, absDef_506]
end ConvexMeasureNs88

end
end PlacedTensorLiouville.PlaquetteModels
