import Proofs.SchemesCurves.CoreArithmeticNs50ConvexMeasureNs48

noncomputable section

namespace Arithmetic2.Parshin.CoreArithmeticNs50

open ValuationSubring (mem_nonunits_iff_or nonunits_le_nonunits nonunits_subset)
open Submodule (span span_induction subset_span prod_span)
open Polynomial
open scoped Classical Pointwise

variable {E K : Type} [Field E] [Field K] [Algebra E K] {Q : ValuationSubring E} {V V' W R : ValuationSubring K}
  {x y : K}

theorem coeff_exists_lem_14 (hx : x ∈ V) (hy : y ∈ V.nonunits) : x * y ∈ V.nonunits := by
  rw [V.mem_nonunits_iff, map_mul, mul_comm]
  exact mul_lt_one_of_lt_of_le (V.mem_nonunits_iff.1 hy) ((V.valuation_le_one_iff _).2 hx)

theorem schemes_curves_ne_zero_lem_118 (hx : x ∉ V.nonunits) : x ≠ 0 ∧ x⁻¹ ∈ V := by simpa [mem_nonunits_iff_or] using hx

theorem schemes_curves_eq_lem_2942 : (1 : K) ∉ V.nonunits := by simp [V.mem_nonunits_iff]

theorem schemes_curves_mem_lem_232 (hx : x ∉ V.nonunits) (hy : y ∉ V.nonunits) : x * y ∉ V.nonunits := fun h =>
  hy (inv_mul_cancel_left₀ (schemes_curves_ne_zero_lem_118 hx).1 y ▸ coeff_exists_lem_14 (schemes_curves_ne_zero_lem_118 hx).2 h)

theorem polynomial_rings_eq_lem_18 (hx : x ∉ V.nonunits) (h : y * x ∈ V) : y ∈ V :=
  mul_inv_cancel_right₀ (schemes_curves_ne_zero_lem_118 hx).1 y ▸ mul_mem h (schemes_curves_ne_zero_lem_118 hx).2

theorem matrix_linear_eventually_of_submodule_lem (h : V ≤ W) (hx : x ∈ W.nonunits) : x ∈ V.nonunits := nonunits_le_nonunits.2 h hx

theorem schemes_curves_iff_of_scheme_lem_2 (h : Scheme.WittSubspaceWeightNs2 Q V) {a : E} : algebraMap E K a ∈ V.nonunits ↔ a ∈ Q.nonunits := by
  rw [mem_nonunits_iff_or, mem_nonunits_iff_or, ← map_inv₀, h, _root_.map_eq_zero]

theorem schemes_curves_iff_lem_200 (h : x - y ∈ V.nonunits) : x ∈ V.nonunits ↔ y ∈ V.nonunits :=
  ⟨fun k => sub_sub_cancel x y ▸ sub_mem k h, fun k => sub_add_cancel x y ▸ add_mem h k⟩

theorem core_arithmetic_eq_zero_lem_372 (h : x - y ∈ V.nonunits) : x ∈ V ↔ y ∈ V :=
  ⟨fun k => sub_sub_cancel x y ▸ sub_mem k (nonunits_subset h),
    fun k => sub_add_cancel x y ▸ add_mem (nonunits_subset h) k⟩

theorem schemes_curves_mem_lem_252 {a b : K} (hx : x ∈ V) (hy : y ∈ V) (h : x - a ∈ V.nonunits) (h' : y - b ∈ V.nonunits) :
    x * y - a * b ∈ V.nonunits := by
  convert add_mem (coeff_exists_lem_14 hx h') (coeff_exists_lem_14 ((core_arithmetic_eq_zero_lem_372 h').1 hy) h) using 1
  ring

theorem matrix_linear_eq_zero_of_nat_deg_lem_2 (hx : x ∉ V.nonunits) (h : x - y ∈ V.nonunits) : x⁻¹ - y⁻¹ ∈ V.nonunits := by
  obtain ⟨⟨a, b⟩, c, d⟩ := And.intro (schemes_curves_ne_zero_lem_118 hx) (schemes_curves_ne_zero_lem_118 (mt (schemes_curves_iff_lem_200 h).2 hx))
  convert neg_mem (coeff_exists_lem_14 (mul_mem b d) h) using 1
  field_simp
  ring

variable (Q V V') in
def sum_ne_zero_of_abs_lem : Subring K where
  carrier := {a | a ∈ V ∧ a ∈ V' ∧ ∃ c ∈ Q, a - algebraMap E K c ∈ V.nonunits ∧ a - algebraMap E K c ∈ V'.nonunits}
  mul_mem' := fun ⟨a, a', c, hc, h, h'⟩ ⟨b, b', d, hd, k, k'⟩ => ⟨mul_mem a b, mul_mem a' b', c * d, mul_mem hc hd,
    map_mul (algebraMap E K) c d ▸ ⟨schemes_curves_mem_lem_252 a b h k, schemes_curves_mem_lem_252 a' b' h' k'⟩⟩
  one_mem' := ⟨one_mem _, one_mem _, 1, one_mem _, by simp⟩
  add_mem' := fun ⟨a, a', c, hc, h, h'⟩ ⟨b, b', d, hd, k, k'⟩ => ⟨add_mem a b, add_mem a' b', c + d, add_mem hc hd, by
    rw [map_add, add_sub_add_comm]; exact ⟨add_mem h k, add_mem h' k'⟩⟩
  zero_mem' := ⟨zero_mem _, zero_mem _, 0, zero_mem _, by simp⟩
  neg_mem' := fun ⟨a, a', c, hc, h, h'⟩ => ⟨neg_mem a, neg_mem a', -c, neg_mem hc, by
    rw [map_neg, ← neg_sub']; exact ⟨neg_mem h, neg_mem h'⟩⟩

def IsSaturated (V : ValuationSubring K) (S : Subring K) : Prop := ∀ s ∈ S, s ∉ V.nonunits → s⁻¹ ∈ S

theorem schemes_curves_eq_of_scheme_lem_964 (h : Scheme.WittSubspaceWeightNs2 Q V) (h' : Scheme.WittSubspaceWeightNs2 Q V') : IsSaturated V (sum_ne_zero_of_abs_lem Q V V') := fun _ ⟨_, _, c, _, k, k'⟩ hs =>
  have hc := mt ((schemes_curves_iff_lem_200 k).trans (schemes_curves_iff_of_scheme_lem_2 h)).2 hs
  have hs' := mt ((schemes_curves_iff_lem_200 k').trans (schemes_curves_iff_of_scheme_lem_2 h')).1 hc
  ⟨(schemes_curves_ne_zero_lem_118 hs).2, (schemes_curves_ne_zero_lem_118 hs').2, c⁻¹, (schemes_curves_ne_zero_lem_118 hc).2, map_inv₀ (algebraMap E K) c ▸ ⟨matrix_linear_eq_zero_of_nat_deg_lem_2 hs k, matrix_linear_eq_zero_of_nat_deg_lem_2 hs' k'⟩⟩

theorem move (h : Scheme.WittSubspaceWeightNs2 Q V) (h' : Scheme.WittSubspaceWeightNs2 Q V') {c d : E} (k : x - algebraMap E K c ∈ V.nonunits)
    (l : x - algebraMap E K d ∈ V.nonunits) (l' : y - algebraMap E K d ∈ V'.nonunits) :
    y - algebraMap E K c ∈ V'.nonunits := by
  have := sub_mem k l
  rw [sub_sub_sub_cancel_left, ← map_sub, schemes_curves_iff_of_scheme_lem_2 h, ← schemes_curves_iff_of_scheme_lem_2 h', map_sub] at this
  exact sub_add_sub_cancel y _ _ ▸ add_mem l' this

theorem convex_measure_eq_lem_3854 (h : Scheme.WittSubspaceWeightNs2 Q W) (h' : Scheme.WittSubspaceWeightNs2 Q V') (a : x ∈ sum_ne_zero_of_abs_lem Q W V) (b : x ∈ sum_ne_zero_of_abs_lem Q W V') : x ∈ sum_ne_zero_of_abs_lem Q V V' :=
  have ⟨_, a, c, hc, k, k'⟩ := a
  have ⟨_, b, _, _, l, l'⟩ := b
  ⟨a, b, c, hc, k', move h h' k l l'⟩

theorem const [IsAlgClosed E] (h : Scheme.WittSubspaceWeightNs2 Q W) (hx : ∀ V ≤ W, Scheme.WittSubspaceWeightNs2 Q V → x ∈ V) : x ∈ sum_ne_zero_of_abs_lem Q W W := by
  have hW := hx W le_rfl h
  have hi : x ∈ (integralClosure (Subring.closure (sum_ne_zero_of_abs_lem Q W W : Set K)) K).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    rintro ⟨V, hV⟩
    by_cases c : V ≤ W
    · exact hx V c fun a => ⟨fun k => (h a).1 (c k), fun k => hV ⟨(h a).2 k, (h a).2 k, a, k, by simp⟩⟩
    obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := SetLike.not_le_iff_exists.1 c
    have k := coeff_exists_lem_14 hW (W.inv_mem_nonunits_iff.2 (.inr matrix_linear_ne_zero_lem_38))
    exact inv_mul_cancel_right₀ (a := x) (fun e : z = 0 => matrix_linear_ne_zero_lem_38 (e ▸ zero_mem W)) ▸
      mul_mem (hV ⟨nonunits_subset k, nonunits_subset k, 0, zero_mem _, by simpa using k⟩) matrix_linear_mem_lem_1776
  obtain ⟨p, p1, p2⟩ := hi
  choose c _ hc _ using fun i => ((Subring.closure_eq (sum_ne_zero_of_abs_lem Q W W)).le (p.coeff i).2).2.2
  have m := monic_X_pow_add (degree_sum_fin_lt fun i : Fin p.natDegree => c i)
  have e := congrArg (aeval x) ((IsAlgClosed.splits _).eq_prod_roots_of_monic m)
  by_contra n
  refine Multiset.prod_induction (aeval x · ∉ W.nonunits) _ (fun a b k l => map_mul (aeval x) a b ▸ schemes_curves_mem_lem_232 k l)
    (map_one (aeval (R := E) x) ▸ schemes_curves_eq_lem_2942) (fun a ha k => ?_) (Eq.subst (motive := (· ∈ W.nonunits)) e ?_)
  · obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 ha
    rw [map_sub, aeval_X, aeval_C] at k
    exact n ⟨hW, hW, a, (h a).1 ((core_arithmetic_eq_zero_lem_372 k).1 hW), k, k⟩
  · rw [p1.as_sum, ← aeval_def, Finset.sum_range] at p2
    rw [← sub_zero (aeval x _), ← p2]
    simp only [map_add, map_sum, map_mul, map_pow, aeval_X, aeval_C, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
      ← sub_mul]
    exact sum_mem fun i _ => mul_comm (x ^ (i : ℕ)) _ ▸ coeff_exists_lem_14 (pow_mem hW _) (sub_mem_comm_iff.1 (hc i))

structure SchemesCurvesNs958 (Q : ValuationSubring E) (R V : ValuationSubring K) : Prop where
  base : ∀ c, algebraMap E K c ∈ R
  val : ∀ a ∈ R, ∃ c, a - algebraMap E K c ∈ R.nonunits
  mem : ∀ a, a ∈ V ↔ ∃ c ∈ Q, a - algebraMap E K c ∈ R.nonunits

theorem polynomial_rings_eq_zero_lem_8 (h : ∀ c, algebraMap E K c ∈ R) {c : E} (k : algebraMap E K c ∈ R.nonunits) : c = 0 :=
  (_root_.map_eq_zero _).1 ((R.mem_nonunits_iff_or.1 k).resolve_right (not_not.2 (map_inv₀ (algebraMap E K) c ▸ h _)))

variable (Q) in
theorem schemes_curves_eq_lem_1230 (h : ∀ c, algebraMap E K c ∈ R) (h' : ∀ a ∈ R, ∃ c, a - algebraMap E K c ∈ R.nonunits) :
    ∃ V, SchemesCurvesNs958 Q R V := by
  have m : ∀ a, a ∈ sum_ne_zero_of_abs_lem Q R R ↔ ∃ c ∈ Q, a - algebraMap E K c ∈ R.nonunits := fun a =>
    ⟨fun ⟨_, _, c, k, l, _⟩ => ⟨c, k, l⟩, fun ⟨c, k, l⟩ => ⟨(core_arithmetic_eq_zero_lem_372 l).2 (h c), (core_arithmetic_eq_zero_lem_372 l).2 (h c), c, k, l, l⟩⟩
  refine ⟨⟨sum_ne_zero_of_abs_lem Q R R, fun a => or_iff_not_imp_left.2 fun n => (m _).2 ?_⟩, h, h', m⟩
  by_cases ha : a ∈ R
  · obtain ⟨c, k⟩ := h' a ha
    exact ⟨c⁻¹, (Q.mem_or_inv_mem c).resolve_left fun l => n ((m a).2 ⟨c, l, k⟩), map_inv₀ (algebraMap E K) c ▸
      matrix_linear_eq_zero_of_nat_deg_lem_2 (fun l => n ((m a).2 ⟨0, zero_mem _, by simpa using l⟩)) k⟩
  · exact ⟨0, zero_mem _, by simpa using R.inv_mem_nonunits_iff.2 (.inr ha)⟩

theorem SchemesCurvesNs958.le (h : SchemesCurvesNs958 Q R V) : V ≤ R := fun a ha => have ⟨c, _, k⟩ := (h.mem a).1 ha; (core_arithmetic_eq_zero_lem_372 k).2 (h.base c)

theorem SchemesCurvesNs958.InjSurjStruct (h : SchemesCurvesNs958 Q R V) : Scheme.WittSubspaceWeightNs2 Q V := fun a => (h.mem _).trans
  ⟨fun ⟨c, k, l⟩ => sub_eq_zero.1 (polynomial_rings_eq_zero_lem_8 h.base (map_sub (algebraMap E K) a c ▸ l)) ▸ k, fun k => ⟨a, k, by simp⟩⟩

theorem SchemesCurvesNs958.sum_ne_zero_of_abs_lem (h : SchemesCurvesNs958 Q R V) (hx : x ∈ V) : x ∈ sum_ne_zero_of_abs_lem Q V V :=
  have ⟨c, k, l⟩ := (h.mem x).1 hx
  ⟨hx, hx, c, k, matrix_linear_eventually_of_submodule_lem h.le l, matrix_linear_eventually_of_submodule_lem h.le l⟩

variable {A : Subring K} {Y : Set K}

theorem schemes_curves_mem_lem_70 {T : Type} [SetLike T K] [AddSubmonoidClass T K] (S : T) (g : K) (m : ∀ a ∈ A, ∀ y ∈ S, a * y ∈ S)
    (h : ∀ y ∈ Y, g * y ∈ S) (hx : x ∈ span A Y) : g * x ∈ S := by
  induction hx using span_induction with
  | mem y k => exact h y k
  | zero => exact (mul_zero g).symm ▸ zero_mem S
  | add a b _ _ k l => exact mul_add g a b ▸ add_mem k l
  | smul a b _ k => exact mul_left_comm (a : K) g b ▸ m a a.2 _ k

theorem schemes_curves_mem_lem_196 (hA : (A : Set K) ⊆ R) (h : Y ⊆ R.nonunits) (hx : x ∈ span A Y) : x ∈ R.nonunits :=
  one_mul x ▸ schemes_curves_mem_lem_70 R.nonunits 1 (fun _ a _ => coeff_exists_lem_14 (hA a)) (fun y k => (one_mul y).symm ▸ h k) hx

theorem prod_mem_lem_76 (h : Y ⊆ A) (hx : x ∈ span A Y) : x ∈ A :=
  one_mul x ▸ schemes_curves_mem_lem_70 A 1 (fun _ a _ => mul_mem a) (fun y k => (one_mul y).symm ▸ h k) hx

theorem matrix_linear_eq_zero_lem_420 {ι : Type} [Fintype ι] {Y : ι → Set K} (h : ∀ y : ι → K, (∀ q, y q ∈ Y q) → x * ∏ q, y q ∈ A)
    (y : ι → K) (hy : ∀ q, y q ∈ span A (Y q)) : x * ∏ q, y q ∈ A := by
  refine schemes_curves_mem_lem_70 (Y := ∏ q, Y q) A x (fun _ a _ => mul_mem a) (fun z k => ?_) ?_
  · obtain ⟨g, l, rfl⟩ := (Set.mem_fintype_prod _ _).1 k
    exact h g l
  rw [← prod_span]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert q s k l => simpa only [Finset.prod_insert k] using Submodule.mul_mem_mul (hy q) l

theorem complex_analytic_eq_lem_98 (hA : ∃ X : Set K, X.Finite ∧ A = .closure (X ∪ algebraMap E K '' Q)) (h : SchemesCurvesNs958 Q R V) : ∃ Y : Set K,
    Y.Finite ∧ Y ⊆ A ∧ ((A : Set K) ⊆ R → Y ⊆ R.nonunits) ∧
    ((A : Set K) ⊆ V → ∀ a ∈ A, a ∈ R.nonunits → a ∈ span A Y) ∧
    (¬(A : Set K) ⊆ V → ∃ y ∈ Y, ∀ W : ValuationSubring K, Scheme.WittSubspaceWeightNs2 Q W → (A : Set K) ⊆ W → y ∉ W.nonunits) := by
  obtain ⟨X, hX, e⟩ := hA
  have m : ∀ c ∈ Q, algebraMap E K c ∈ A := fun c k => e ▸ Subring.subset_closure (.inr ⟨c, k, rfl⟩)
  have m' : X ⊆ A := fun c k => e ▸ Subring.subset_closure (.inl k)
  by_cases hV : (A : Set K) ⊆ V
  · choose! c c1 c2 using fun x (k : x ∈ X) => (h.mem x).1 (hV (m' k))
    have s : (fun x => x - algebraMap E K (c x)) '' X ⊆ R.nonunits := fun _ ⟨x, k, e⟩ => e ▸ c2 x k
    refine ⟨_, hX.image _, fun _ ⟨x, k, e⟩ => e ▸ sub_mem (m' k) (m _ (c1 x k)), fun _ => s, fun _ a ha k => ?_,
      (absurd hV ·)⟩
    obtain ⟨d, -, l⟩ : ∃ d ∈ Q, a - algebraMap E K d ∈ span A ((fun x => x - algebraMap E K (c x)) '' X) := by
      clear k
      induction e.le ha using Subring.closure_induction with
      | mem x k => exact k.elim (fun k => ⟨_, c1 x k, subset_span ⟨x, k, rfl⟩⟩) fun ⟨d, k, e⟩ => ⟨d, k, by simp [e]⟩
      | zero => exact ⟨0, zero_mem _, by simp⟩
      | one => exact ⟨1, one_mem _, by simp⟩
      | add x y a b k l =>
        obtain ⟨⟨c, c1, c2⟩, d, d1, d2⟩ := And.intro (k (e.ge a)) (l (e.ge b))
        exact ⟨c + d, add_mem c1 d1, by rw [map_add, add_sub_add_comm]; exact add_mem c2 d2⟩
      | neg x a k =>
        obtain ⟨c, c1, c2⟩ := k (e.ge a)
        exact ⟨-c, neg_mem c1, by rw [map_neg, ← neg_sub']; exact neg_mem c2⟩
      | mul x y a b k l =>
        obtain ⟨⟨c, c1, c2⟩, d, d1, d2⟩ := And.intro (k (e.ge a)) (l (e.ge b))
        refine ⟨c * d, mul_mem c1 d1, ?_⟩
        convert add_mem (Submodule.smul_mem _ (⟨x, e.ge a⟩ : A) d2) (Submodule.smul_mem _ (⟨_, m d d1⟩ : A) c2) using 1
        change _ = x * _ + algebraMap E K d * _
        rw [map_mul]
        ring
    simpa [polynomial_rings_eq_zero_lem_8 h.base ((schemes_curves_iff_lem_200 (schemes_curves_mem_lem_196 (hV.trans h.le) s l)).1 k)] using l
  by_cases hR : (A : Set K) ⊆ R
  · obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := Set.not_subset.1 hV
    obtain ⟨c, k⟩ := h.val b (hR mvpoly_poly_eq_lem_1986)
    have n : c ∉ Q := fun l => polynomial_rings_eq_lem_4406 ((h.mem b).2 ⟨c, l, k⟩)
    have n' := Q.inv_mem_nonunits_iff.2 (.inr n)
    refine ⟨{b * algebraMap E K c⁻¹ - 1}, Set.finite_singleton _, Set.singleton_subset_iff.2
      (sub_mem (mul_mem mvpoly_poly_eq_lem_1986 (m _ (nonunits_subset n'))) (one_mem A)), fun _ => Set.singleton_subset_iff.2 ?_,
      (absurd · hV), fun _ => ⟨_, rfl, fun W a l k => schemes_curves_eq_lem_2942 ((schemes_curves_iff_lem_200 k).1 (coeff_exists_lem_14 (l mvpoly_poly_eq_lem_1986) ((schemes_curves_iff_of_scheme_lem_2 a).2 n')))⟩⟩
    have := coeff_exists_lem_14 (h.base c⁻¹) k
    rwa [mul_sub, ← map_mul, inv_mul_cancel₀ fun e : c = 0 => n (e ▸ zero_mem Q), map_one, mul_comm] at this
  · exact ⟨{1}, Set.finite_singleton _, Set.singleton_subset_iff.2 (one_mem A), (absurd · hR), (absurd · hV),
      fun _ => ⟨_, rfl, fun _ _ _ => schemes_curves_eq_lem_2942⟩⟩

theorem matrix_linear_prop_of_mvpoly_poly_lem_14 [IsAlgClosed E] (hQ : Q ≠ ⊤) {n : ℕ} (A : Fin n → Subring K) (t : Fin n → K) (f : K) {ι : Type}
    [Fintype ι] (R V : ι → ValuationSubring K) (q₀ : ι) (i₀ : Fin n) (ht : ∀ j, t j ≠ 0)
    (hA : ∀ j, ∃ X : Set K, X.Finite ∧ A j = .closure (X ∪ algebraMap E K '' Q)) (hs : ∀ q, SchemesCurvesNs958 Q (R q) (V q))
    (h₀ : (A i₀ : Set K) ⊆ V q₀) (IsMatrixLePred24 : ∀ j q q', A j ≤ sum_ne_zero_of_abs_lem Q (V q) (V q') → q = q')
    (cover : ∀ W : ValuationSubring K, Scheme.WittSubspaceWeightNs2 Q W → ∃ j, (A j : Set K) ⊆ W)
    (IsAbsExistsPred210 : ∀ i j (W : ValuationSubring K) S, (A i : Set K) ⊆ W → (A j : Set K) ⊆ W → IsSaturated W S → A j ≤ S → A i ≤ S)
    (core_arithmetic_eq_lem_17060 : ∀ i (W : ValuationSubring K), Scheme.WittSubspaceWeightNs2 Q W → (A i : Set K) ⊆ W → ∃ (w : ℕ) (s : K) (Z : Set K),
      (∀ j, s / t j ^ w ∈ A j) ∧ s / t i ^ w ∉ W.nonunits ∧ (Z ⊆ sum_ne_zero_of_abs_lem Q W W → A i ≤ sum_ne_zero_of_abs_lem Q W W) ∧
        ∀ j (U : ValuationSubring K), (A j : Set K) ⊆ U → s / t j ^ w ∉ U.nonunits → Z ⊆ U)
    (scale : ∀ j, (∃ W : ValuationSubring K, Scheme.WittSubspaceWeightNs2 Q W ∧ (A j : Set K) ⊆ W) → ∀ z ∈ A j,
      (∀ q, (A j : Set K) ⊆ R q → z ∈ (R q).nonunits) → f * t j * z ≠ 0 → ∃ κ, algebraMap E K κ * (f * t j) * z ∈ A j ∧
        ∃ W : ValuationSubring K, Scheme.WittSubspaceWeightNs2 Q W ∧ (A j : Set K) ⊆ W ∧
          algebraMap E K κ * (f * t j) * z ∉ W.nonunits ∧ ¬A j ≤ sum_ne_zero_of_abs_lem Q W W)
    (small : ∀ j q, (A j : Set K) ⊆ V q → ∀ z ∈ A j, z ∈ (R q).nonunits → f * t j * z ∈ (V q).nonunits)
    (bound : ∀ κ, ∀ s ∈ A i₀, s ∉ (V q₀).nonunits →
      (∀ z ∈ A i₀, z ∈ (R q₀).nonunits → algebraMap E K κ * (f * t i₀) * (z * s) ∈ A i₀) → κ ∈ Q) : False := by
  choose Y core_arithmetic_le_lem_1694 y2 h_val_hyp_172 IsWittSubspaceLtPred50 h_eventually_hyp_96 using fun j q => complex_analytic_eq_lem_98 (hA j) (hs q)
  have m : ∀ j, ∀ c ∈ Q, algebraMap E K c ∈ A j := fun j c k =>
    have ⟨_, _, e⟩ := hA j; e ▸ Subring.subset_closure (.inr ⟨c, k, rfl⟩)
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ (W : ValuationSubring K) (s : Finset ι) (y : ι → K), (∀ q ∈ s, y q ∉ W.nonunits) →
      ∏ q ∈ s, y q ∉ W.nonunits := fun W s y => s.prod_induction y (· ∉ W.nonunits) (fun _ _ => schemes_curves_mem_lem_232) schemes_curves_eq_lem_2942
  have polynomial_rings_ne_of_card_lem : ∀ j q (W : ValuationSubring K), Scheme.WittSubspaceWeightNs2 Q W → (A j : Set K) ⊆ W → ¬A j ≤ sum_ne_zero_of_abs_lem Q W (V q) →
      ∃ y ∈ span (A j) (Y j q), y ∉ W.nonunits := fun j q W a b c => by
    by_cases k : (A j : Set K) ⊆ V q
    · by_contra! l
      refine c fun x hx => ?_
      obtain ⟨d, d1, d2⟩ := ((hs q).mem x).1 (k hx)
      exact ⟨b hx, k hx, d, d1, l _ (IsWittSubspaceLtPred50 j q k _ (sub_mem hx (m j d d1)) d2), matrix_linear_eventually_of_submodule_lem (hs q).le d2⟩
    · exact (h_eventually_hyp_96 j q k).imp fun y l => ⟨subset_span l.1, l.2 W a b⟩
  let CoreArithmeticNs3170 (κ : E) : Prop := ∀ j, (∃ W : ValuationSubring K, Scheme.WittSubspaceWeightNs2 Q W ∧ (A j : Set K) ⊆ W) → ∀ y : ι → K,
    (∀ q, y q ∈ span (A j) (Y j q)) → algebraMap E K κ * (f * t j) * ∏ q, y q ∈ A j
  have one : ∀ κ j q (W : ValuationSubring K), CoreArithmeticNs3170 κ → Scheme.WittSubspaceWeightNs2 Q W → A j ≤ sum_ne_zero_of_abs_lem Q W (V q) → ∃ s ∈ A j,
      s ∉ W.nonunits ∧ ∀ z ∈ A j, z ∈ (R q).nonunits → algebraMap E K κ * (f * t j) * (z * s) ∈ A j := by
    intro κ j q W g a b
    have b' : (A j : Set K) ⊆ W := fun x k => (b k).1
    choose! y linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 using fun q' (k : q' ≠ q) => polynomial_rings_ne_of_card_lem j q' W a b' fun c => k (IsMatrixLePred24 j _ _ fun x l =>
      convex_measure_eq_lem_3854 a (hs q).InjSurjStruct (c l) (b l))
    have e : ∀ q' ∈ Finset.univ \ {q}, q' ≠ q := by simp
    refine ⟨_, prod_mem fun q' k => prod_mem_lem_76 (y2 j q') (linear_recurrence_eq_lem_486 q' (e q' k)), matrix_linear_mem_of_mvpoly_poly_lem_134 W _ y fun q' k => linear_recurrence_eq_lem_500 q' (e q' k),
      fun z matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 => ?_⟩
    rw [← Finset.prod_update_of_mem (Finset.mem_univ q)]
    exact g j ⟨W, a, b'⟩ _ ((Function.forall_update_iff y fun q y => y ∈ span (A j) (Y j q)).2
      ⟨IsWittSubspaceLtPred50 j q (fun x k => (b k).2.1) z matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38, linear_recurrence_eq_lem_486⟩)
  have int : ∀ κ, CoreArithmeticNs3170 κ → κ ∈ Q := fun κ g =>
    have ⟨s, s1, s2, witt_subspace_eq_lem_2272⟩ := one κ i₀ q₀ _ g (hs q₀).InjSurjStruct fun x k => (hs q₀).sum_ne_zero_of_abs_lem (h₀ k)
    bound κ s s1 s2 witt_subspace_eq_lem_2272
  have := fun j q => (core_arithmetic_le_lem_1694 j q).to_subtype
  let T := {p : Σ j, ∀ q, Y j q // (∃ W : ValuationSubring K, Scheme.WittSubspaceWeightNs2 Q W ∧ (A p.1 : Set K) ⊆ W) ∧
    f * t p.1 * ∏ q, (p.2 q : K) ≠ 0}
  have matrix_linear_mem_lem_1776 : ∀ (p : T) s, ∏ q ∈ s, (p.1.2 q : K) ∈ A p.1.1 := fun p s => prod_mem fun q _ => y2 _ q (p.1.2 q).2
  choose κ linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 using fun p : T => scale p.1.1 p.2.1 _ (matrix_linear_mem_lem_1776 p _) (fun q k => by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ q)]
    exact coeff_exists_lem_14 (k (matrix_linear_mem_lem_1776 p _)) (h_val_hyp_172 _ q k (p.1.2 q).2)) p.2.2
  have good : ∀ k, (∀ p, Q.valuation k ≤ Q.valuation (κ p)) → CoreArithmeticNs3170 k := fun k h j a => matrix_linear_eq_zero_lem_420 fun y hy => by
    by_cases c : f * t j * ∏ q, y q = 0
    · rw [mul_assoc, c, mul_zero]
      exact zero_mem _
    obtain ⟨d, rfl⟩ := (Q.valuation_le_iff _ _).1 (h ⟨⟨j, fun q => ⟨_, hy q⟩⟩, a, c⟩)
    rw [map_mul, mul_assoc _ _ (f * t j), mul_assoc]
    exact mul_mem (m j d d.2) (linear_recurrence_eq_lem_486 ⟨⟨j, fun q => ⟨_, hy q⟩⟩, a, c⟩)
  rcases isEmpty_or_nonempty T with c | c
  · exact hQ (eq_top_iff.2 fun k _ => int k (good k c.elim))
  obtain ⟨p, hp⟩ := Finite.exists_min fun p => Q.valuation (κ p)
  obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, complexAnalyticDef_66⟩ := linear_recurrence_eq_lem_500 p
  have g := good _ hp
  have hκ := int _ g
  replace complexAnalyticDef_128 : algebraMap E K (κ p) * (f * t p.1.1) ∉ W.nonunits := fun k =>
    complexAnalyticDef_128 (by rw [mul_comm]; exact coeff_exists_lem_14 (complexAnalyticDef_38 (matrix_linear_mem_lem_1776 p _)) k)
  generalize κ p = k, p.1.1 = i at *
  have reg : ∀ U ≤ W, Scheme.WittSubspaceWeightNs2 Q U → ∀ j, (A j : Set K) ⊆ U → algebraMap E K k * (f * t j) ∈ U := by
    intro U u1 core_arithmetic_eq_lem_20322 j wittMvpolyPolyDef_84
    by_cases c : ∃ q, A j ≤ sum_ne_zero_of_abs_lem Q U (V q)
    swap
    · choose y a b using fun q => polynomial_rings_ne_of_card_lem j q U core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84 fun k => c ⟨q, k⟩
      exact polynomial_rings_eq_lem_18 (matrix_linear_mem_of_mvpoly_poly_lem_134 U _ y fun q _ => b q) (wittMvpolyPolyDef_84 (g j ⟨U, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ y a))
    obtain ⟨q, c⟩ := c
    obtain ⟨s, s1, s2, witt_subspace_eq_lem_2272⟩ := one k j q U g core_arithmetic_eq_lem_20322 c
    have hV : (A j : Set K) ⊆ V q := fun x k => (c k).2.1
    have hR := hV.trans (hs q).le
    obtain ⟨y, a, b⟩ := polynomial_rings_ne_of_card_lem j q W abelianHeightsDef_260 (wittMvpolyPolyDef_84.trans u1) fun l => complexAnalyticDef_66 (IsAbsExistsPred210 i j W _ complexAnalyticDef_38 (wittMvpolyPolyDef_84.trans u1) (schemes_curves_eq_of_scheme_lem_964 abelianHeightsDef_260 abelianHeightsDef_260)
      fun x k => have ⟨a, _, c, d, e, _⟩ := l k; ⟨a, a, c, d, e, e⟩)
    obtain ⟨z, a', b'⟩ := Set.exists_max_image _ U.valuation ((core_arithmetic_le_lem_1694 j q).insert y) (Set.insert_nonempty _ _)
    replace a' : z ∈ span (A j) (Y j q) := a'.elim (· ▸ a) (subset_span ·)
    have z0 : z ∉ W.nonunits := fun l => by
      obtain ⟨d, e⟩ := (U.valuation_le_iff _ _).1 (b' y (.inl rfl))
      exact b (e ▸ coeff_exists_lem_14 (u1 d.2) l)
    obtain ⟨matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := And.intro (prod_mem_lem_76 (y2 j q) a') (schemes_curves_mem_lem_196 hR (h_val_hyp_172 j q hR) a')
    obtain ⟨d, d1, d2⟩ := ((hs q).mem _).1 (hV (witt_subspace_eq_lem_2272 z matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_616))
    have d3 := (schemes_curves_iff_of_scheme_lem_2 abelianHeightsDef_260).2 ((schemes_curves_iff_of_scheme_lem_2 (hs q).InjSurjStruct).1 ((schemes_curves_iff_lem_200 (matrix_linear_eventually_of_submodule_lem (hs q).le d2)).1 (mul_assoc _ (f * t j) _ ▸
      coeff_exists_lem_14 (hV (m j k hκ)) (small j q hV _ (mul_mem matrix_linear_ne_zero_lem_38 s1) (mul_comm s z ▸ coeff_exists_lem_14 (hR s1) matrix_linear_mem_lem_616)))))
    have := add_mem (schemes_curves_mem_lem_70 U z⁻¹ (fun _ a _ => mul_mem (wittMvpolyPolyDef_84 a)) (fun x l => ?_)
      (IsWittSubspaceLtPred50 j q hV _ (sub_mem (witt_subspace_eq_lem_2272 z matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_616) (m j d d1)) d2)) (nonunits_subset (matrix_linear_eventually_of_submodule_lem u1 (coeff_exists_lem_14 (schemes_curves_ne_zero_lem_118 z0).2 d3)))
    · rw [← mul_add, sub_add_cancel, mul_left_comm, inv_mul_cancel_left₀ (schemes_curves_ne_zero_lem_118 z0).1] at this
      exact polynomial_rings_eq_lem_18 s2 this
    obtain ⟨d, rfl⟩ := (U.valuation_le_iff _ _).1 (b' x (.inr l))
    rw [mul_comm, mul_inv_cancel_right₀ (schemes_curves_ne_zero_lem_118 z0).1]
    exact d.2
  obtain ⟨w, s, Z, s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ := core_arithmetic_eq_lem_17060 i W abelianHeightsDef_260 complexAnalyticDef_38
  have e : ∀ j, (algebraMap E K k * f) ^ w * s = (algebraMap E K k * (f * t j)) ^ w * (s / t j ^ w) := fun j => by
    have := ht j
    rw [← mul_assoc, mul_pow _ (t j)]
    field_simp
  obtain ⟨-, -, c, -, c1, -⟩ := const (x := (algebraMap E K k * f) ^ w * s) abelianHeightsDef_260 fun U u1 core_arithmetic_eq_lem_20322 =>
    have ⟨j, wittMvpolyPolyDef_84⟩ := cover U core_arithmetic_eq_lem_20322
    e j ▸ mul_mem (pow_mem (reg U u1 core_arithmetic_eq_lem_20322 j wittMvpolyPolyDef_84) w) (wittMvpolyPolyDef_84 (s1 j))
  refine complexAnalyticDef_66 (witt_subspace_eq_lem_2272 fun x hx => const abelianHeightsDef_260 fun U u1 core_arithmetic_eq_lem_20322 => ?_)
  obtain ⟨j, wittMvpolyPolyDef_84⟩ := cover U core_arithmetic_eq_lem_20322
  refine witt_subspace_eq_lem_3180 j U wittMvpolyPolyDef_84 (fun l => schemes_curves_mem_lem_232 ?_ s2 (e i ▸ (schemes_curves_iff_lem_200 c1).2 ((schemes_curves_iff_of_scheme_lem_2 abelianHeightsDef_260).2 ((schemes_curves_iff_of_scheme_lem_2 core_arithmetic_eq_lem_20322).1
    ((schemes_curves_iff_lem_200 (matrix_linear_eventually_of_submodule_lem u1 c1)).1 (e j ▸ coeff_exists_lem_14 (pow_mem (reg U u1 core_arithmetic_eq_lem_20322 j wittMvpolyPolyDef_84) w) l)))))) hx
  rw [W.mem_nonunits_iff, not_lt] at complexAnalyticDef_128 ⊢
  exact map_pow W.valuation _ w ▸ one_le_pow_of_one_le' complexAnalyticDef_128 w

end Arithmetic2.Parshin.CoreArithmeticNs50
