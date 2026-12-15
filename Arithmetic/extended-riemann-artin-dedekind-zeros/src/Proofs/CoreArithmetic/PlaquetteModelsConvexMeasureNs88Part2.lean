module
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs2664Part2
import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs310Part2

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

private lemma abs_eq_lem_762 {U : Type} [Fintype U] (st : U → tensorLiouvilleDef_140) (k : Bool → ℕ) :
    (propIndicator (absDef_506 st = k) : ConvexMeasureNs1494) = propIndicator (∀ c, #{v | st v = some c} = k c) :=
  core_arithmetic_eq_lem_7614 funext_iff

private lemma sum_eq_lem_1358 {K Q : Type} [CommRing K] [Fintype Q] {Y : Q → Type} [∀ q, Fintype (Y q)] (q : Q)
    (F : ∀ q, Y q → K) : ∑ y : (Σ q, Y q), propIndicator (y.1 = q) * F y.1 y.2 = ∑ y, F q y := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single q]
  · simp
  · intro q' _ hq; simp [core_arithmetic_eq_zero_lem_742 hq]
  · simp

private lemma core_arithmetic_le_lem_2902 (P : Prop) (w : ConvexMeasureNs1494) : norm_integral_eq_of_measurable_lem D (propIndicator P * w) = propIndicator P * norm_integral_eq_of_measurable_lem D w := by
  by_cases hP : P <;> simp [core_arithmetic_eq_zero_lem_194, core_arithmetic_eq_zero_lem_742, hP]

private lemma mvpoly_poly_abs_eq_lem (h : ConvexMeasureNs88 D i p u m f f' n) (x : X) : CoreArithmeticNs2704 D i p (Fin u) m (f x) (f' x) (n x) := by
  obtain ⟨Y, U, _, _, L, I, g, hU, h1, h2, h3, h4, h5⟩ := h x
  refine CoreArithmeticNs2704.fin ⟨Y, inferInstance, L, I, g, h1, h2, h3, h4, fun G => ?_⟩ hU
  have hT : CoreArithmeticNs310 (fun t : Y × (U → tensorLiouvilleDef_140) => absDef_506 t.2) (fun t => L t.1 * ∏ v, g t.1 v (t.2 v)) (n x) (f' x) := by
    intro k
    have e := prod_prop_of_sum_lem_36 L g fun h => propIndicator (h = k)
    beta_reduce at e
    rw [← h5 k, ← e]
    simp only [abs_eq_lem_762]
  rw [prod_prop_of_sum_lem_36, hT.mvpolyPolyIdealDef]
private lemma core_arithmetic_prop_lem_2840 {U : Type} [Fintype U] (hU : card U ≤ u) (h : ∀ x, CoreArithmeticNs2704 D i p U m (f x) (f' x) (n x)) :
    ConvexMeasureNs88 D i p u m f f' n := by
  intro x
  obtain ⟨Y, _, L, I, g, h1, h2, h3, h4, h5⟩ := h x
  refine ⟨Y, U, inferInstance, inferInstance, L, I, g, hU, h1, h2, h3, h4, fun k => ?_⟩
  simpa only [abs_eq_lem_762] using h5 fun h => propIndicator (h = k)

lemma mono (h : ConvexMeasureNs88 D i p u m f f' n) (h1 : u ≤ u') (h2 : m ≤ m') : ConvexMeasureNs88 D i p u' m' f f' n := by
  intro x
  obtain ⟨Y, U, _, _, L, I, g, hU, hL, hn, hg, he, hk⟩ := h x
  exact ⟨Y, U, _, _, L, I, g, hU.trans h1, hL, hn.trans (pow_le_pow_right₀ one_le_two h2), hg, he, hk⟩
lemma congr (h : ConvexMeasureNs88 D i p u m f f' n) {g : X → ConvexMeasureNs1494} {g' : X → A' → ConvexMeasureNs1494} {n'} (e : ∀ x, g x = f x)
    (e' : ∀ x k, ∑ a, propIndicator (n' x a = k) * g' x a = ∑ a, propIndicator (n x a = k) * f' x a) : ConvexMeasureNs88 D i p u m g g' n' := by
  intro x
  obtain ⟨Y, U, _, _, L, I, g, hU, hL, hn, hg, he, hk⟩ := h x
  exact ⟨Y, U, _, _, L, I, g, hU, hL, hn, hg, (e x).trans he, fun k => (hk k).trans (e' x k).symm⟩
lemma mvpoly_poly_eq_lem {I : X → Prop} {g : X → tensorLiouvilleDef_140 → ConvexMeasureNs1494} (h : ∀ x, CoreArithmeticNs1322 D i p (I x) (g x)) :
    ConvexMeasureNs88 D i p 1 0 (fun x => propIndicator (I x)) g fun _ s c => if s = some c then 1 else 0 := by
  refine core_arithmetic_prop_lem_2840 (U := Unit) (by simp) fun x => ⟨Unit, inferInstance, fun _ => 1, fun _ _ => I x, fun _ _ => g x,
    fun _ => by simpa using WittSubspaceNs1200.combinatorics_graph_eq_lem_22 (lo := 0) (hi := i) 1, by simp, fun _ _ => h x, by simp, fun G => ?_⟩
  rw [Fintype.sum_unique, one_mul]
  refine Fintype.sum_equiv (Equiv.funUnique Unit tensorLiouvilleDef_140) _ _ fun st => ?_
  simp only [Fintype.prod_unique, Equiv.funUnique_apply]
  congr 2
  funext c
  simp only [absDef_506, Finset.univ_unique, PUnit.default_eq_unit, Finset.filter_singleton]
  split_ifs <;> rfl
lemma const (he : ∀ x, WittSubspaceNs1200 0 i (f x)) (hn : ∀ x, norm_integral_eq_of_measurable_lem D (f x) ≤ 2 ^ m) :
    ConvexMeasureNs88 D i p 0 m f (fun x (_ : Unit) => f x) fun _ _ _ => 0 := by
  refine core_arithmetic_prop_lem_2840 (U := Empty) (by simp) fun x => ⟨Unit, inferInstance, fun _ => f x, fun _ v => v.elim,
    fun _ v => v.elim, fun _ => he x, by simpa using hn x, fun _ v => v.elim, by simp, fun G => ?_⟩
  have e : ∀ st : Empty → tensorLiouvilleDef_140, absDef_506 st = fun _ => 0 := fun st => funext fun c => by simp [absDef_506]
  simp [e, mul_comm]
lemma sum_prod_mem_of_mvpoly_poly_lem {f : J → X → ConvexMeasureNs1494} {f' : J → X → A → ConvexMeasureNs1494} {n : J → X → A → Bool → ℕ}
    (h : ∀ j, ConvexMeasureNs88 D i p u m (f j) (f' j) (n j)) :
    ConvexMeasureNs88 D i p (card J * u) (card J * m) (fun x => ∏ j, f j x) (fun x (a : J → A) => ∏ j, f' j x (a j))
      fun x a c => ∑ j, n j x (a j) c := by
  have e : (fun x (a : J → A) (c : Bool) => ∑ j, n j x (a j) c) = fun x a => ∑ j, n j x (a j) := by
    funext x a c; simp [Finset.sum_apply]
  rw [e]
  exact core_arithmetic_prop_lem_2840 (U := J × Fin u) (by simp) fun x => CoreArithmeticNs2704.sum_prod_mem_of_mvpoly_poly_lem fun j => mvpoly_poly_abs_eq_lem (h j) x
lemma sum_eq_lem_44 (h : ConvexMeasureNs88 D i p u m f f' n) (M : X' → B → ConvexMeasureNs1494) (r : X' → B → X) (he : ∀ x b, WittSubspaceNs1200 0 i (M x b))
    (hn : ∀ x, ∑ b, norm_integral_eq_of_measurable_lem D (M x b) ≤ 2 ^ m') : ConvexMeasureNs88 D i p u (m' + m) (fun x => ∑ b, M x b * f (r x b))
      (fun x (a : B × A) => M x a.1 * f' (r x a.1) a.2) fun x a => n (r x a.1) a.2 :=
  core_arithmetic_prop_lem_2840 (U := Fin u) (by simp) fun x => CoreArithmeticNs2704.sum_eq_lem_44 (fun b => mvpoly_poly_abs_eq_lem h (r x b)) (M x) (he x) (hn x)
theorem rw {MatrixLinearNs718 : Frame} {Z T : Type} [Fintype Z] [Fintype T] {h h' c σ : ℕ} {f : Z × T × T → ConvexMeasureNs1494}
    {f' : Z × T × T → A → ConvexMeasureNs1494} {n} (H : ConvexMeasureNs88 MatrixLinearNs718.D i p u m f f' n) (hF : MatrixLinearNs718.Flat i (i + 1) h')
    (hc : c + m + u * (p.m + 2) + MatrixLinearNs718.s ≤ h') (hp : p.MatrixLinearNs364 h' u σ) :
    CoreArithmeticNs1732 MatrixLinearNs718 h i 1 c (fun z a b => f (z, a, b))
      fun z a b => ∑ y, propIndicator (∀ c, n (z, a, b) y c ≤ σ) * f' (z, a, b) y := by
  have hN := fun q => mvpoly_poly_abs_eq_lem H q
  unfold CoreArithmeticNs2704 at hN
  choose Y iY L I g hL hn hg he hG using hN
  refine (CoreArithmeticNs1732.sum_exists_lem_8 (Y := Σ q, Y q) (U := Fin u) hF (fun z a b y => propIndicator (y.1 = (z, a, b)) * L y.1 y.2)
    (fun _ _ _ y => I y.1 y.2) (fun _ _ _ y => g y.1 y.2) (fun z a b y => ?_) (fun z a b => ?_)
    (fun _ _ _ y v => hg y.1 y.2 v) (by simp) hc hp).congr (fun z a b => ?_) fun z a b => ?_
  · by_cases hy : y.1 = (z, a, b)
    · simpa [core_arithmetic_eq_zero_lem_194 hy] using hL y.1 y.2
    · simpa [core_arithmetic_eq_zero_lem_742 hy] using (WittSubspaceNs1200.mvpoly_poly_eq_lem_20 : WittSubspaceNs1200 0 i 0)
  · simp only [core_arithmetic_le_lem_2902]
    exact (sum_eq_lem_1358 (z, a, b) fun q y => norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (L q y)).trans_le (hn _)
  · simp only [mul_assoc]
    exact (he _).trans (sum_eq_lem_1358 (z, a, b) fun q y => L q y * ∏ v, propIndicator (I q y v)).symm
  · have h1 := hG (z, a, b) fun k => propIndicator (∀ c, k c ≤ σ)
    have h2 := sum_eq_lem_1358 (z, a, b) fun q y => L q y * ∑ st : Fin u → tensorLiouvilleDef_140, propIndicator (IsAbsSumLePred26 σ st) * ∏ v, g q y v (st v)
    simp only [mul_assoc]
    exact h1.symm.trans h2.symm
end ConvexMeasureNs88

end
end PlacedTensorLiouville.PlaquetteModels
