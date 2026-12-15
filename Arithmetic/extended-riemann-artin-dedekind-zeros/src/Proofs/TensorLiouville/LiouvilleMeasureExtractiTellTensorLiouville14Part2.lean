module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiMatrixLinearExistsPart2
public import Proofs.TensorLiouville.LiouvilleMeasureExtractiNormLe1004Part2
import Proofs.CoreArithmetic.LiouvilleMeasureExtractiLogExpCardPart2
import Proofs.CoreArithmetic.TensorLiouvilleTellNsCoreArithmeticNs2844Part2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction

variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat)

open Classical in
def TensorLiouvilleTellNs.tensorLiouvilleDef_14 (e : TensorLiouvilleTellNs A) {Q : Type} [Fintype Q] (M : Q → Type) [∀ p, Fintype (M p)]
    (convexMeasureDef_462 : ∀ p, A → M p)
    (q : Q → EuclideanPlaneR2) : TensorLiouvilleTellNs A where
  L := e.L ⊕ Q
  X := Sum.rec e.X M
  prop_fld_1054 := Sum.rec e.prop_fld_1054 inferInstance
  T ω z := if ∀ p, z (.inr p) = convexMeasureDef_462 p ω then e.T ω fun l => z (.inl l) else 0
  d := Sum.elim e.d q
  wt := Sum.rec e.wt fun _ _ => 0
  polynomial_rings_lt_lem_158 := e.polynomial_rings_lt_lem_158

def TensorLiouvilleTellNs.TensorLiouvilleTellNs2 (e' e : TensorLiouvilleTellNs A) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (M : Q → Type) (_ : ∀ p, Fintype (M p)) (convexMeasureDef_462 : ∀ p, A → M p)
      (q : Q → EuclideanPlaneR2),
    e'.TensorLiouvilleNs146 (e.tensorLiouvilleDef_14 M convexMeasureDef_462 q) ∧ ∀ p, ∃ (S : Set e.L) (r : ∀ l, e.X l → M p), q p ∈ convexHull ℝ
        (e.d '' S) ∧
      ∀ ω x, e.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = convexMeasureDef_462 p ω

def TensorLiouvilleTellNs.TensorLiouvilleTellNs4 (R : ℝ) (e' e : TensorLiouvilleTellNs A) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (q : Q → EuclideanPlaneR2), (∀ p, ‖q p‖ ≤ R) ∧ e'.TensorLiouvilleNs146 (e.tensorLiouvilleDef_14 (fun _ => Unit)
      (fun _ _ => ()) q)

namespace TensorLiouvilleTellNs
section tell
variable {A B : Type} {Q : Type} [Fintype Q] {M : Q → Type} [∀ p, Fintype (M p)]

private theorem tensor_liouville_eq_lem_312 (e : TensorLiouvilleTellNs A) (convexMeasureDef_462 : ∀ p, A → M p) (q : Q → EuclideanPlaneR2) (ω z) :
    (e.tensorLiouvilleDef_14 M convexMeasureDef_462 q).T ω z = polynomial_rings_prop_of_mvpoly_poly_lem_412 (∀ p, z (.inr p) = convexMeasureDef_462 p ω) * e.T ω fun l => z (.inl l) :=
  core_arithmetic_lt_lem_154 _

private theorem tensor_liouville_eq_lem_886 (e : TensorLiouvilleTellNs A) (convexMeasureDef_462 : ∀ p, A → M p) (q : Q → EuclideanPlaneR2) (z) :
    (e.tensorLiouvilleDef_14 M convexMeasureDef_462 q).witt_subspace_eq_lem_40 z = e.witt_subspace_eq_lem_40 fun l => z (.inl l) := by
  show ∑ l : e.L ⊕ Q, _ + _ = _
  rw [Fintype.sum_sum_type]
  simp [witt_subspace_eq_lem_40, TensorLiouvilleTellNs.tensorLiouvilleDef_14]

private def IsTensorLiouvillePropPred4 (e : TensorLiouvilleTellNs A) (convexMeasureDef_462 : ∀ p, A → M p) (q : Q → EuclideanPlaneR2) (ω : A) (y : ∀ l, e.X l) :
    ∀ l, (e.tensorLiouvilleDef_14 M convexMeasureDef_462 q).X l := Sum.rec y fun p => convexMeasureDef_462 p ω

private theorem sum_eq_lem_1594 (e : TensorLiouvilleTellNs A) (convexMeasureDef_462 : ∀ p, A → M p) (q : Q → EuclideanPlaneR2) (ω y) :
    (e.tensorLiouvilleDef_14 M convexMeasureDef_462 q).witt_subspace_eq_lem_40 (IsTensorLiouvillePropPred4 e convexMeasureDef_462 q ω y) = e.witt_subspace_eq_lem_40 y :=
  tensor_liouville_eq_lem_886 e convexMeasureDef_462 q _

private theorem CoreArithmeticNs2844.tensorLiouvilleDef_14 {P : A → Type} [∀ ω, Fintype (P ω)] {e : TensorLiouvilleTellNs A} {n c} (h : e.CoreArithmeticNs2844
    (P := P) n c)
    (convexMeasureDef_462 : ∀ p, A → M p) (q : Q → EuclideanPlaneR2) :
    (e.tensorLiouvilleDef_14 M convexMeasureDef_462 q).CoreArithmeticNs2844 (fun ω y => IsTensorLiouvillePropPred4 e convexMeasureDef_462 q ω (n ω y)) c := by
  intro ω z
  refine (tensor_liouville_eq_lem_312 e convexMeasureDef_462 q ω z).trans ((congrArg _ (h ω _)).trans ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← mul_assoc, ← prod_lt_lem_8]
  congr 1
  refine congrArg polynomial_rings_prop_of_mvpoly_poly_lem_412 (propext ⟨fun ⟨h₁, h₂⟩ => funext fun l => ?_, ?_⟩)
  · rcases l with l | p'
    exacts [congrFun h₂ l, h₁ p']
  · rintro rfl
    exact ⟨fun _ => rfl, rfl⟩

private theorem tensor_liouville_eq_lem_380 (e : TensorLiouvilleTellNs A) (convexMeasureDef_462 : ∀ p, A → M p) (q : Q → EuclideanPlaneR2) : e.TensorLiouvilleNs146 (e.tensorLiouvilleDef_14 M convexMeasureDef_462 q) :=
  ((CoreArithmeticNs2844.self e).core_arithmetic_eq_lem_236 ((CoreArithmeticNs2844.self e).tensorLiouvilleDef_14 convexMeasureDef_462 q) (fun l _ _ _ _ h => h (.inl l) rfl)
    fun ω y => (sum_eq_lem_1594 e convexMeasureDef_462 q ω y).ge).IsAbsExistsPred156 fun l => .inr ⟨.inl l, rfl⟩

private theorem tensor_liouville_prop_lem_196 {Q' : Type} [Fintype Q'] {M' : Q' → Type} [∀ p, Fintype (M' p)]
    (e : TensorLiouvilleTellNs A) (f : TensorLiouvilleTellNs B)
    (convexMeasureDef_462 : ∀ p, A → M p) (q : Q → EuclideanPlaneR2) (IsCombinatoricsGraphLtPred34 : ∀ p, B → M' p) (q' : Q' → EuclideanPlaneR2) {N : Q ⊕ Q' → Type}
        {_ : ∀ p, Fintype (N p)}
    (lb : ∀ p, A × B → N p) (h : ∀ p ω ω', lb (.inl p) ω = lb (.inl p) ω' → convexMeasureDef_462 p ω.1 = convexMeasureDef_462 p ω'.1)
    (h' : ∀ p ω ω', lb (.inr p) ω = lb (.inr p) ω' → IsCombinatoricsGraphLtPred34 p ω.2 = IsCombinatoricsGraphLtPred34 p ω'.2) :
    ((e.tensorLiouvilleDef_14 M convexMeasureDef_462 q).mul (f.tensorLiouvilleDef_14 M' IsCombinatoricsGraphLtPred34 q')).TensorLiouvilleNs146 ((e.mul f).tensorLiouvilleDef_14 N lb (Sum.elim q q')) := by
  refine ((((CoreArithmeticNs2844.self e).tensorLiouvilleDef_14 convexMeasureDef_462 q).mul ((CoreArithmeticNs2844.self f).tensorLiouvilleDef_14 IsCombinatoricsGraphLtPred34 q')).core_arithmetic_eq_lem_236
    (((CoreArithmeticNs2844.self e).mul (CoreArithmeticNs2844.self f)).tensorLiouvilleDef_14 lb _) ?_ fun ω y => le_of_eq ?_).IsAbsExistsPred156 ?_
  · rintro ((l | p) | (l | p)) ω y ω' y' hd
    exacts [hd (.inl (.inl l)) rfl, h p ω ω' (hd (.inr (.inl p)) rfl), hd (.inl (.inr l)) rfl,
      h' p ω ω' (hd (.inr (.inr p)) rfl)]
  · simp only [core_arithmetic_eq_lem_3156, sum_eq_lem_1594]
  · rintro ((l | p) | (l | p))
    exacts [.inr ⟨.inl (.inl l), rfl⟩, .inr ⟨.inr (.inl p), rfl⟩, .inr ⟨.inl (.inr l), rfl⟩,
      .inr ⟨.inr (.inr p), rfl⟩]

private theorem tensor_liouville_eq_lem_664 (a : ι → TensorLiouvilleTellNs A) {Q : ι → Type} [∀ i, Fintype (Q i)]
    {M : ∀ i, Q i → Type}
    [∀ i p, Fintype (M i p)] (convexMeasureDef_462 : ∀ i p, A → M i p) (q : ∀ i, Q i → EuclideanPlaneR2) {N : (Σ i, Q i) → Type}
    [∀ p, Fintype (N p)] (lb : ∀ p, ι × A → N p)
    (h : ∀ i p ω ω', lb ⟨i, p⟩ ω = lb ⟨i, p⟩ ω' → ω.1 = i → ω'.1 = i ∧ convexMeasureDef_462 i p ω.2 = convexMeasureDef_462 i p ω'.2) :
    (core_arithmetic_eq_lem_17920 fun i => (a i).tensorLiouvilleDef_14 (M i) (convexMeasureDef_462 i) (q i)).TensorLiouvilleNs146 ((core_arithmetic_eq_lem_17920 a).tensorLiouvilleDef_14 N lb fun p => q p.1 p.2) := by
  refine ((CoreArithmeticNs2844.core_arithmetic_eq_lem_17920 fun i => (CoreArithmeticNs2844.self (a i)).tensorLiouvilleDef_14 (convexMeasureDef_462 i) (q i)).core_arithmetic_eq_lem_236
    ((CoreArithmeticNs2844.core_arithmetic_eq_lem_17920 fun i => CoreArithmeticNs2844.self (a i)).tensorLiouvilleDef_14 lb _) ?_ fun ω y => le_of_eq ?_).IsAbsExistsPred156 ?_
  · let T i := (a i).tensorLiouvilleDef_14 (M i) (convexMeasureDef_462 i) (q i)
    rintro (_ | ⟨j, l | p⟩) ⟨i, ω⟩ y ⟨i', ω'⟩ y' hd
    · exact hd (.inl none) rfl
    · have key i y ω : IsCoreArithmeticEqPred10 T i (IsTensorLiouvillePropPred4 (a i) (convexMeasureDef_462 i) (q i) ω y) (some ⟨j, .inl l⟩) = IsCoreArithmeticEqPred10 a i y (some
        ⟨j, l⟩) := by
        by_cases hj : j = i
        · subst hj
          exact (core_arithmetic_eq_lem_18616 (a := T) _ (.inl l : (T j).L)).trans (core_arithmetic_eq_lem_18616 _ l).symm
        · exact (core_arithmetic_eq_lem_22044 (a := T) _ hj (.inl l : (T j).L)).trans (core_arithmetic_eq_lem_22044 _ hj l).symm
      exact (key i y ω).trans ((hd (.inl (some ⟨j, l⟩)) rfl).trans (key i' y' ω').symm)
    · have he := hd (.inr ⟨j, p⟩) rfl
      by_cases hj : j = i
      · subst hj
        obtain ⟨rfl, h₂⟩ := h j p (j, ω) (i', ω') he rfl
        exact (core_arithmetic_eq_lem_18616 (a := T) _ (.inr p : (T _).L)).trans ((congrArg some h₂).trans
          (core_arithmetic_eq_lem_18616 (a := T) (IsTensorLiouvillePropPred4 (a _) (convexMeasureDef_462 _) (q _) _ y') (.inr p : (T _).L)).symm)
      · by_cases hj' : j = i'
        · exact absurd (h j p (i', ω') (i, ω) he.symm hj'.symm).1 (Ne.symm hj)
        · exact (core_arithmetic_eq_lem_22044 (a := T) _ hj (.inr p : (T j).L)).trans (core_arithmetic_eq_lem_22044 (a := T) _ hj' (.inr p :
            (T j).L)).symm
  · simp only [sum_eq_lem_628, sum_eq_lem_1594]
  · rintro (_ | ⟨j, l | p⟩)
    exacts [.inl rfl, .inr ⟨.inl (some ⟨j, l⟩), rfl⟩, .inr ⟨.inr ⟨j, p⟩, rfl⟩]

private theorem tensor_liouville_ne_zero_lem_38 (e : TensorLiouvilleTellNs A) {N : Type} [Nonempty N] (convexMeasureDef_462 : A → N) (S : Set e.L)
    (h : ∀ l ∈ S, ∃ r : e.X l → N, ∀ ω x, e.T ω x ≠ 0 → r (x l) = convexMeasureDef_462 ω) :
    ∃ r : ∀ l, e.X l → N, ∀ ω x, e.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = convexMeasureDef_462 ω := by
  choose! r hr using h
  exact ⟨r, fun ω x hx l hl => hr l hl ω x hx⟩
end tell
end TensorLiouvilleTellNs

section
theorem TensorLiouvilleTellNs.TensorLiouvilleNs146.tensor_liouville_eq_lem_402 {e e' : TensorLiouvilleTellNs A} (h : e'.TensorLiouvilleNs146 e) : e'.TensorLiouvilleTellNs2 e :=
  ⟨Empty, _, fun _ => Unit, _, fun _ _ => (), Empty.elim, h.trans (TensorLiouvilleTellNs.tensor_liouville_eq_lem_380 e _ _), nofun⟩
theorem TensorLiouvilleTellNs.TensorLiouvilleNs146.tensor_liouville_eq_lem_690 {e e' : TensorLiouvilleTellNs A} (h : e'.TensorLiouvilleNs146 e) (R : ℝ) : e'.TensorLiouvilleTellNs4 R e :=
  ⟨Empty, _, Empty.elim, nofun, h.trans (TensorLiouvilleTellNs.tensor_liouville_eq_lem_380 e _ _)⟩
theorem TensorLiouvilleTellNs.TensorLiouvilleTellNs2.up {e e' : TensorLiouvilleTellNs A} (h : e'.TensorLiouvilleTellNs2 e) (c : ℝ) : (e'.up c).TensorLiouvilleTellNs2 (e.up c) :=
  let ⟨Q, _, M, _, convexMeasureDef_462, q, hi, hp⟩ := h
  ⟨Q, _, M, _, convexMeasureDef_462, q, hi.up le_rfl, hp⟩
theorem TensorLiouvilleTellNs.TensorLiouvilleTellNs4.up {R : ℝ} {e e' : TensorLiouvilleTellNs A} (h : e'.TensorLiouvilleTellNs4 R e) (c : ℝ) : (e'.up c).TensorLiouvilleTellNs4 R
    (e.up c) :=
  let ⟨Q, _, q, hq, hi⟩ := h
  ⟨Q, _, q, hq, hi.up le_rfl⟩
theorem TensorLiouvilleTellNs.TensorLiouvilleTellNs2.mul {e e' : TensorLiouvilleTellNs A} {f f' : TensorLiouvilleTellNs B} (h : e'.TensorLiouvilleTellNs2 e) (h' : f'.TensorLiouvilleTellNs2 f) :
    (e'.mul f').TensorLiouvilleTellNs2 (e.mul f) := by
  obtain ⟨Q, _, M, _, convexMeasureDef_462, q, hi, hp⟩ := h
  obtain ⟨Q', _, M', _, IsCombinatoricsGraphLtPred34, q', hi', hp'⟩ := h'
  let lb : ∀ p : Q ⊕ Q', A × B → Sum.elim (fun p => Option (M p)) (fun p => Option (M' p)) p :=
    fun p => match p with
    | .inl p => fun ω => some (convexMeasureDef_462 p ω.1)
    | .inr p => fun ω => some (IsCombinatoricsGraphLtPred34 p ω.2)
  refine ⟨Q ⊕ Q', _, _, fun p => by cases p <;> exact inferInstanceAs (Fintype (Option _)), lb,
    Sum.elim q q',
    (hi.mul hi').trans (TensorLiouvilleTellNs.tensor_liouville_prop_lem_196 e f convexMeasureDef_462 q IsCombinatoricsGraphLtPred34 q' lb (fun _ _ _ h => Option.some.inj h)
      fun _ _ _ h => Option.some.inj h), ?_⟩
  rintro (p | p)
  · obtain ⟨S, r, hq, hr⟩ := hp p
    refine ⟨Sum.inl '' S, fun l => match l with
        | .inl l => fun x => some (r l x)
        | .inr _ => fun _ => none,
      by convert hq using 2 <;> first | exact Set.image_image _ _ _ | rfl, ?_⟩
    rintro ω x hx _ ⟨l, hl, rfl⟩
    exact congrArg some (hr ω.1 _ (left_ne_zero_of_mul hx) l hl)
  · obtain ⟨S, r, hq, hr⟩ := hp' p
    refine ⟨Sum.inr '' S, fun l => match l with
        | .inl _ => fun _ => none
        | .inr l => fun x => some (r l x),
      by convert hq using 2 <;> first | exact Set.image_image _ _ _ | rfl, ?_⟩
    rintro ω x hx _ ⟨l, hl, rfl⟩
    exact congrArg some (hr ω.2 _ (right_ne_zero_of_mul hx) l hl)
theorem TensorLiouvilleTellNs.TensorLiouvilleTellNs4.mul {R : ℝ} {e e' : TensorLiouvilleTellNs A} {f f' : TensorLiouvilleTellNs B} (h : e'.TensorLiouvilleTellNs4 R e)
    (h' : f'.TensorLiouvilleTellNs4 R f) :
    (e'.mul f').TensorLiouvilleTellNs4 R (e.mul f) := by
  obtain ⟨Q, _, q, hq, hi⟩ := h
  obtain ⟨Q', _, q', hq', hi'⟩ := h'
  exact ⟨Q ⊕ Q', _, Sum.elim q q', Sum.rec hq hq', (hi.mul hi').trans
    (TensorLiouvilleTellNs.tensor_liouville_prop_lem_196 e f _ q _ q' (N := fun _ => Unit) (fun _ _ => ())
        (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl)⟩

open Classical in
private theorem TensorLiouvilleTellNs.tensor_liouville_eq_lem_40 {a a' : ι → TensorLiouvilleTellNs A} (h : ∀ i, (a' i).TensorLiouvilleTellNs2 (a i)) : (core_arithmetic_eq_lem_17920 a').TensorLiouvilleTellNs2
    (core_arithmetic_eq_lem_17920 a) := by
  choose Q mvpolyPolyProdDef_12 M combinatoricsGraphDef_404 convexMeasureDef_462 q hi hp using h
  let lb : ∀ p : Σ i, Q i, ι × A → Option (M p.1 p.2) :=
    fun p ω => if ω.1 = p.1 then some (convexMeasureDef_462 p.1 p.2 ω.2) else none
  refine ⟨Σ i, Q i, inferInstance, _, inferInstance, lb, fun p => q p.1 p.2,
    (TensorLiouvilleTellNs.core_arithmetic_eq_lem_24836 hi).trans (TensorLiouvilleTellNs.tensor_liouville_eq_lem_664 a convexMeasureDef_462 q lb fun i p ω ω' he hω => ?_), ?_⟩
  · by_cases h' : ω'.1 = i <;> simp_all [lb]
  rintro ⟨i, p⟩
  obtain ⟨S, r, hq, hr⟩ := hp i p
  obtain ⟨r', hr'⟩ := TensorLiouvilleTellNs.tensor_liouville_ne_zero_lem_38 (core_arithmetic_eq_lem_17920 a) (lb ⟨i, p⟩) ((fun l => some ⟨i, l⟩) '' S) <| by
    rintro _ ⟨l, hl, rfl⟩
    refine ⟨fun o => o.map (r l), ?_⟩
    rintro ⟨j, ω⟩ x hx
    obtain ⟨y, rfl⟩ := TensorLiouvilleTellNs.core_arithmetic_exists_lem_738 hx
    by_cases hj : j = i
    · subst hj
      simp only [lb, ite_true, TensorLiouvilleTellNs.core_arithmetic_eq_lem_18616]
      exact congrArg some (hr ω y (by rwa [TensorLiouvilleTellNs.core_arithmetic_exists_lem_1368] at hx) l hl)
    · simp [lb, hj, TensorLiouvilleTellNs.core_arithmetic_eq_lem_22044 _ (Ne.symm hj)]
  exact ⟨_, r', by convert hq using 2; exact Set.image_image _ _ _, hr'⟩
end

private theorem tensor_liouville_eq_zero_lem_50 [IsEmpty A] (s G : ℝ) (t : TensorLiouvilleTellNs B) (u : TensorLiouvilleTellNs A) (k : B → A → ℚ) :
    (core_arithmetic_eq_of_matrix_zmod_lem s t u k).ex F G = 0 :=
  CoreArithmeticNs3752.core_arithmetic_eq_zero_lem_72 F G (funext fun _ => by simp [core_arithmetic_eq_of_matrix_zmod_lem])

section link
variable {F} {s G : ℝ} (hG : 0 < G) (t : TensorLiouvilleTellNs B) (u : TensorLiouvilleTellNs A) (k : B → A → ℚ)
include hG

private theorem log_exp_card_le_lem_28 {M Q : Type} [Fintype M] [Fintype Q] (convexMeasureDef_462 : A → M) (q : Q → EuclideanPlaneR2)
    {S : Set u.L}
    {l₀ : u.L} (h₀ : l₀ ∈ S) (r : ∀ l, u.X l → M) (hr : ∀ ω x, u.T ω x ≠ 0 → ∀ l ∈ S, r l
        (x l) = convexMeasureDef_462 ω) {δ : ℝ}
    (hδ : integralDef_36 (u.d '' S ∪ Set.range q) ≤ integralDef_36 (u.d '' S) + δ) :
    (core_arithmetic_eq_of_matrix_zmod_lem s t (u.tensorLiouvilleDef_14 (fun _ => M) (fun _ => convexMeasureDef_462) q) k).ex F G ≤
      (core_arithmetic_eq_of_matrix_zmod_lem s t u k).ex F G * Real.exp (δ * Real.log (Fintype.card M) / G) := by
  classical
  rcases isEmpty_or_nonempty A with hA | ⟨⟨h_step_hyp_41136⟩⟩
  · rw [tensor_liouville_eq_zero_lem_50]
    exact mul_nonneg (CoreArithmeticNs3752.exp_ne_zero_lem_4 F G _) (Real.exp_pos _).le
  set a := core_arithmetic_eq_of_matrix_zmod_lem s t u k
  let S' : Finset a.V := Finset.univ.filter fun v => ∃ l ∈ S, v = .inr l
  let c : ∀ v, a.X v → M := fun v => match v with
    | .inl _ => fun _ => convexMeasureDef_462 h_step_hyp_41136
    | .inr l => r l
  have hc : a.IsCombinatoricsGraphNeZeroPred6 S' c := fun x hx => by
    obtain ⟨β, -, hβ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨α, -, hα⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
    have key v (core_arithmetic_eq_lem_15176 : v ∈ S') : c v (x v) = convexMeasureDef_462 α := by
      obtain ⟨l, hl, rfl⟩ := (Finset.mem_filter.1 core_arithmetic_eq_lem_15176).2
      exact hr α _ (right_ne_zero_of_mul hα) l hl
    exact fun v core_arithmetic_eq_lem_15176 w hw => (key v core_arithmetic_eq_lem_15176).trans (key w hw).symm
  have h_step_hyp_6472 : (core_arithmetic_eq_of_matrix_zmod_lem s t (u.tensorLiouvilleDef_14 (fun _ => M) (fun _ => convexMeasureDef_462) q) k).TensorLiouvilleNs146 (a.IsTensorLiouvillePropPred4 (.inr l₀) (c
      (.inr l₀)) q) := by
    refine CoreArithmeticNs3752.TensorLiouvilleNs146.tensor_liouville_prop_of_prod_lem (fun v => match v with
        | .inl (.inl l) => .inl l | .inl (.inr l) => .inr (.inl l) | .inr p => .inr (.inr p))
      (by rintro ((l | l) | p) <;> rfl) (fun _ _ => 1)
      (fun v => match v with
        | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun z => ?_)
      fun z _ => le_of_eq ?_
    · simp only [CoreArithmeticNs3752.IsTensorLiouvillePropPred4, a, core_arithmetic_eq_of_matrix_zmod_lem, TensorLiouvilleTellNs.tensorLiouvilleDef_14, id, Finset.prod_const_one, one_mul, core_arithmetic_lt_lem_154,
        Finset.mul_sum]
      have key (P P' : Prop) (b Y : ℚ) (h : Y ≠ 0 → (P ↔ P')) :
          b * (polynomial_rings_prop_of_mvpoly_poly_lem_412 P * Y) = polynomial_rings_prop_of_mvpoly_poly_lem_412 P' * (b * Y) := by
        by_cases hY : Y = 0
        · simp [hY]
        · rw [propext (h hY)]; ring
      refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => key _ _ _ _ fun hu =>
          ?_
      have := hr α _ hu l₀ h₀
      exact ⟨fun h p => (h p).trans this.symm, fun h p => (h p).trans this⟩
    · refine ((core_arithmetic_eq_lem_524 s t _ k z).trans (congrArg _ (TensorLiouvilleTellNs.tensor_liouville_eq_lem_886 u _ q _))).trans ?_
      refine Eq.trans ?_ (CoreArithmeticNs3752.sum_eq_lem_1594 a (.inr l₀) (c (.inr l₀)) q _).symm
      exact Eq.symm (core_arithmetic_eq_lem_524 s t u k _)
  have hrange : Set.range (fun v : S' => a.y v) = u.d '' S := by
    ext
    constructor
    · rintro ⟨⟨v, core_arithmetic_eq_lem_15176⟩, rfl⟩
      obtain ⟨l, hl, rfl⟩ := (Finset.mem_filter.1 core_arithmetic_eq_lem_15176).2
      exact ⟨l, hl, rfl⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨⟨.inr l, Finset.mem_filter.2 ⟨Finset.mem_univ _, l, hl, rfl⟩⟩, rfl⟩
  refine (CoreArithmeticNs3752.TensorLiouvilleNs146.combinatorics_graph_le_lem_722 F h_step_hyp_6472 hG).trans ((CoreArithmeticNs3752.log_exp_card_le_lem_8 F a S' c hc
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, l₀, h₀, rfl⟩) q hG).trans ?_)
  gcongr
  · exact CoreArithmeticNs3752.exp_ne_zero_lem_4 F G a
  rw [convex_measure_eq_lem_5086, convex_measure_eq_lem_5086, Set.Sum.elim_range, hrange]
  linarith

private theorem tensor_liouville_le_lem_114 {u' : TensorLiouvilleTellNs A} (h : u'.TensorLiouvilleTellNs2 u) : (core_arithmetic_eq_of_matrix_zmod_lem s t u' k).ex F G ≤
    (core_arithmetic_eq_of_matrix_zmod_lem s t u k).ex F G := by
  classical
  rcases isEmpty_or_nonempty A with hA | ⟨⟨h_step_hyp_41136⟩⟩
  · rw [tensor_liouville_eq_zero_lem_50]
    exact CoreArithmeticNs3752.exp_ne_zero_lem_4 F G _
  obtain ⟨Q, _, M, _, convexMeasureDef_462, q, hi, hp⟩ := h
  refine (CoreArithmeticNs3752.TensorLiouvilleNs146.combinatorics_graph_le_lem_722 F (core_arithmetic_prop_lem_730 (TensorLiouvilleTellNs.TensorLiouvilleNs146.core_arithmetic_eq_lem_114 t) hi k) hG).trans ?_
  let discrLogAbsDef_6 : Finset Q → ∀ p, A → M p := fun D => D.piecewise convexMeasureDef_462 fun p _ => convexMeasureDef_462 p h_step_hyp_41136
  suffices ∀ D, (core_arithmetic_eq_of_matrix_zmod_lem s t (u.tensorLiouvilleDef_14 M (discrLogAbsDef_6 D) q) k).ex F G ≤ (core_arithmetic_eq_of_matrix_zmod_lem s t u k).ex F G by
    simpa [discrLogAbsDef_6] using this Finset.univ
  intro D
  induction D using Finset.induction_on with
  | empty =>
    refine CoreArithmeticNs3752.TensorLiouvilleNs146.combinatorics_graph_le_lem_722 F (CoreArithmeticNs3752.CoreArithmeticNs24.IsAbsExistsPred156 (core_arithmetic_prop_lem_3928 (TensorLiouvilleTellNs.Loc.core_arithmetic_eq_lem_114 t) ?_ k)) hG
    refine ((TensorLiouvilleTellNs.CoreArithmeticNs2844.self u).tensorLiouvilleDef_14 _ q).core_arithmetic_eq_lem_236 (TensorLiouvilleTellNs.CoreArithmeticNs2844.self u) (fun l ω y ω' y' hd => ?_)
      fun ω y => (TensorLiouvilleTellNs.sum_eq_lem_1594 u _ q ω y).le
    rcases l with l | p
    · exact hd l rfl
    · show discrLogAbsDef_6 ∅ p ω = discrLogAbsDef_6 ∅ p ω'
      simp [discrLogAbsDef_6]
  | @insert p D h_nat_deg_hyp ih =>
    obtain ⟨S, r, hq, hr⟩ := hp p
    obtain ⟨l₀, h₀⟩ := (convexHull_nonempty_iff.1 ⟨_, hq⟩).of_image
    have : Nonempty (M p) := ⟨convexMeasureDef_462 p h_step_hyp_41136⟩
    obtain ⟨r', hr'⟩ := TensorLiouvilleTellNs.tensor_liouville_ne_zero_lem_38 (u.tensorLiouvilleDef_14 M (discrLogAbsDef_6 D) q) (convexMeasureDef_462 p) (Sum.inl '' S) <| by
      rintro _ ⟨l, hl, rfl⟩
      exact ⟨r l, fun ω x hx => hr ω (fun l => x (.inl l))
        (fun h0 => hx ((TensorLiouvilleTellNs.tensor_liouville_eq_lem_312 u _ q ω x).trans (by rw [h0, mul_zero]))) l hl⟩
    have hK : Bornology.IsBounded (u.d '' S) := (S.toFinite.image _).isBounded
    have hδ : integralDef_36 (u.d '' S ∪ Set.range fun _ : Unit => q p) ≤ integralDef_36 (u.d '' S) + 0 := by
      rw [add_zero, ← convex_measure_eq_lem_2460 hK]
      exact abs_le_lem_514 (Set.union_subset (subset_convexHull ℝ _) (Set.range_subset_iff.2 fun _ => hq))
        (isBounded_convexHull.2 hK)
    have step := log_exp_card_le_lem_28 (F := F) (s := s) hG t (u.tensorLiouvilleDef_14 M (discrLogAbsDef_6 D) q) k (convexMeasureDef_462 p)
        (fun _ : Unit => q p) (S := Sum.inl '' S)
      ⟨l₀, h₀, rfl⟩ r' hr' (δ := 0) (by convert hδ using 4 <;> exact Set.image_image _ _ _)
    simp only [zero_mul, zero_div, Real.exp_zero, mul_one] at step
    refine (CoreArithmeticNs3752.TensorLiouvilleNs146.combinatorics_graph_le_lem_722 F (CoreArithmeticNs3752.CoreArithmeticNs24.IsAbsExistsPred156 (core_arithmetic_prop_lem_3928 (TensorLiouvilleTellNs.Loc.core_arithmetic_eq_lem_114 t) ?_ k)) hG).trans (step.trans ih)
    refine ((TensorLiouvilleTellNs.CoreArithmeticNs2844.self u).tensorLiouvilleDef_14 _ q).core_arithmetic_eq_lem_236 (((TensorLiouvilleTellNs.CoreArithmeticNs2844.self u).tensorLiouvilleDef_14 _ q).tensorLiouvilleDef_14 _ _)
      (fun l ω y ω' y' hd => ?_) fun ω y => le_of_eq (by simp only [TensorLiouvilleTellNs.sum_eq_lem_1594])
    rcases l with l | p'
    · exact hd (.inl (.inl l)) rfl
    · show discrLogAbsDef_6 (insert p D) p' ω = discrLogAbsDef_6 (insert p D) p' ω'
      by_cases hp' : p' = p
      · subst hp'
        have h₁ : convexMeasureDef_462 p' ω = convexMeasureDef_462 p' ω' := hd (.inr ()) rfl
        simpa [discrLogAbsDef_6] using h₁
      · have h₁ : discrLogAbsDef_6 D p' ω = discrLogAbsDef_6 D p' ω' := hd (.inl (.inr p')) rfl
        simpa [discrLogAbsDef_6, Finset.piecewise, hp'] using h₁

private theorem log_exp_card_le_lem_36 {R : ℝ} (hR : 0 ≤ R) {a a' : ι → TensorLiouvilleTellNs A} (h : ∀ i, (a' i).TensorLiouvilleTellNs4 R
    (a i))
    (k : B → ι × A → ℚ) : (core_arithmetic_eq_of_matrix_zmod_lem s t (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 a') k).ex F G ≤
      (core_arithmetic_eq_of_matrix_zmod_lem s t (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 a) k).ex F G * Real.exp (7 * R * Real.log (Fintype.card ι) / G) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · rw [tensor_liouville_eq_zero_lem_50]
    exact mul_nonneg (CoreArithmeticNs3752.exp_ne_zero_lem_4 F G _) (Real.exp_pos _).le
  choose Q mvpolyPolyProdDef_12 q hq hi using h
  have h_step_hyp_6472 : (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 a').TensorLiouvilleNs146
      ((TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 a).tensorLiouvilleDef_14 (fun _ : (Σ i, Q i) => ι) (fun _ => Prod.fst) fun p => q p.1 p.2) :=
    (TensorLiouvilleTellNs.core_arithmetic_eq_lem_24836 hi).trans (TensorLiouvilleTellNs.tensor_liouville_eq_lem_664 a (M := fun _ _ => Unit) (fun _ _ _ => ()) q
        (fun _ => Prod.fst)
      fun _ _ _ _ he hω => ⟨he.symm.trans hω, rfl⟩)
  refine (CoreArithmeticNs3752.TensorLiouvilleNs146.combinatorics_graph_le_lem_722 F (core_arithmetic_prop_lem_730 (TensorLiouvilleTellNs.TensorLiouvilleNs146.core_arithmetic_eq_lem_114 t) h_step_hyp_6472 k) hG).trans ?_
  let r : ∀ o, (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 a).X o → ι := fun o => match o with
    | none => id
    | some _ => fun _ => i₀
  refine log_exp_card_le_lem_28 hG t (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 a) k Prod.fst _ (Set.mem_singleton none) r
    (fun ω x hx o ho => by
      rw [Set.mem_singleton_iff.1 ho]; exact not_not.1 fun coeff_ne_zero_of_val_lem => hx (TensorLiouvilleTellNs.core_arithmetic_eq_zero_lem_554 coeff_ne_zero_of_val_lem)) ?_
  have key : integralDef_36 ({0} ∪ Set.range fun p : (Σ i, Q i) => q p.1 p.2) ≤ integralDef_36 ({0} : Set EuclideanPlaneR2) + 7 * R := by
    rw [convex_measure_eq_zero_lem_936, zero_add]
    refine (convex_measure_le_lem_1208 (K' := {(0 : EuclideanPlaneR2)}) Bornology.isBounded_singleton hR
      fun p hp => ⟨0, rfl, ?_⟩).trans ?_
    · rcases hp with rfl | ⟨⟨i, p⟩, rfl⟩ <;> simp [hR, hq]
    · rw [convex_measure_eq_zero_lem_936, zero_add]
      nlinarith [Real.pi_le_four]
  convert key using 3 <;> exact Set.image_singleton
end link

theorem tensor_liouville_le_of_matrix_lem_2 {s G : ℝ} (hG : 0 < G) {b b' : κ → TensorLiouvilleTellNs A} {a a' : ι → TensorLiouvilleTellNs A} (hb : ∀ k,
    (b' k).TensorLiouvilleTellNs2 (b k))
    (ha : ∀ i, (a' i).TensorLiouvilleTellNs2 (a i)) (m : Matrix κ ι ℚ) : (poly_exists_lem_16 s b' a' m).ex F G ≤
        (poly_exists_lem_16 s b a m).ex F G := by
  unfold poly_exists_lem_16
  rw [CoreArithmeticNs3752.exp_eq_zero_lem, CoreArithmeticNs3752.exp_eq_zero_lem]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine (tensor_liouville_le_lem_114 hG _ _ _ (TensorLiouvilleTellNs.tensor_liouville_eq_lem_40 ha)).trans ?_
  rw [core_arithmetic_eq_lem_21428 F G s, core_arithmetic_eq_lem_21428 F G s (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 b)]
  exact tensor_liouville_le_lem_114 hG _ _ _ (TensorLiouvilleTellNs.tensor_liouville_eq_lem_40 hb)

theorem log_exp_le_of_matrix_lem_4 {s G R : ℝ} (hG : 0 < G) (hR : 0 ≤ R) {b b' : κ → TensorLiouvilleTellNs A} {a a' : ι → TensorLiouvilleTellNs A}
    (hb : ∀ k, (b' k).TensorLiouvilleTellNs4 R (b k)) (ha : ∀ i, (a' i).TensorLiouvilleTellNs4 R (a i)) (m : Matrix κ ι ℚ) :
    (poly_exists_lem_16 s b' a' m).ex F G ≤ (poly_exists_lem_16 s b a m).ex F G *
      Real.exp (7 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ)) / G) := by
  unfold poly_exists_lem_16
  rw [CoreArithmeticNs3752.exp_eq_zero_lem, CoreArithmeticNs3752.exp_eq_zero_lem, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [mul_add, add_div, Real.exp_add]
  refine (log_exp_card_le_lem_36 hG _ hR ha _).trans ?_
  rw [core_arithmetic_eq_lem_21428 F G s, core_arithmetic_eq_lem_21428 F G s (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 b), mul_comm (Real.exp _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (log_exp_card_le_lem_36 hG _ hR hb _) (Real.exp_pos _).le

variable {I : Finset matrixDef_658} {j : ℕ} {x : ConvexMeasureNs406 matrixDef_658} {E E' : Finset ℝ}

private def IsTensorLiouvilleEqPred72 (x : ConvexMeasureNs406 matrixDef_658) (E : Finset ℝ) (ω : CMFieldProperties I j) : ∀ l, (tensorLiouvilleDef_180 I j x E).X l :=
  Option.rec ω fun e => ω.convexMeasureDef_462 (x e)

private theorem tensor_liouville_eq_lem_250 (x : ConvexMeasureNs406 matrixDef_658) (E : Finset ℝ) :
    (tensorLiouvilleDef_180 I j x E).CoreArithmeticNs2844 (fun ω (_ : Unit) => IsTensorLiouvilleEqPred72 x E ω) fun _ _ => 1 := by
  intro ω z
  rw [Fintype.sum_unique, mul_one]
  refine (core_arithmetic_lt_lem_154 1).trans ((mul_one _).trans (congrArg polynomial_rings_prop_of_mvpoly_poly_lem_412 (propext ⟨fun
      ⟨h₁, h₂⟩ => funext fun o => ?_, ?_⟩)))
  · rcases o with _ | e
    exacts [h₁, h₂ e]
  · rintro rfl
    exact ⟨rfl, fun _ => rfl⟩

private theorem tensor_liouville_subset_lem_2 (z) : (tensorLiouvilleDef_180 I j x E).witt_subspace_eq_lem_40 z = -integralDef_22 x I j := by
  simp [TensorLiouvilleTellNs.witt_subspace_eq_lem_40, tensorLiouvilleDef_180]

theorem abs_lt_lem_318 (h : E ⊆ E') : (tensorLiouvilleDef_180 I j x E).TensorLiouvilleNs146 (tensorLiouvilleDef_180 I j x E') := by
  refine ((tensor_liouville_eq_lem_250 x E).core_arithmetic_eq_lem_236 (tensor_liouville_eq_lem_250 x E') ?_ fun _ _ => (tensor_liouville_subset_lem_2 _).trans_le
      (tensor_liouville_subset_lem_2 _).ge).IsAbsExistsPred156 ?_
  · rintro (_ | e) ω _ ω' _ hd
    exacts [hd none rfl, hd (some ⟨e, h e.2⟩) rfl]
  · rintro (_ | e)
    exacts [.inl rfl, .inr ⟨some ⟨e, h e.2⟩, rfl⟩]

private theorem tensor_liouville_eq_lem_828 (hx : x.CombinatoricsGraphNs34) (hE : CombinatoricsGraphNs1042 x E) {t : ℝ} (ht : 0 < t)
    (h : ∀ e ∈ E, e < t) :
    x t = ⊤ := by
  obtain ⟨_, hI⟩ := hx
  obtain ⟨T, hT⟩ := hI.high
  rcases le_total t T with h₁ | h₁
  · exact (hE.2 t T ht h₁ fun e he => .inl (h e he)).trans hT
  · exact top_le_iff.1 (hT ▸ hI.mono h₁)

theorem tensor_liouville_exists_lem_54 (hx : x.CombinatoricsGraphNs34) (hE : CombinatoricsGraphNs1042 x E) (h_exp_le_hyp_114 : ∀ e ∈ E', 0 < e) {R : ℝ}
    (hR : ∀ e ∈ E', e * absDef_16 j ≤ R) :
    ∃ e, (tensorLiouvilleDef_180 I j x E').TensorLiouvilleTellNs4 R e ∧ e.TensorLiouvilleTellNs2 (tensorLiouvilleDef_180 I j x E) := by
  let Q := {t : E' // ∃ e ∈ E, (t : ℝ) ≤ e}
  let _ : Fintype Q := Fintype.ofFinite Q
  let pl : ℝ → EuclideanPlaneR2 := fun t => !₂[t * absDef_16 j, 0]
  have hw : 0 ≤ absDef_16 j := Real.sqrt_nonneg _
  refine ⟨(tensorLiouvilleDef_180 I j x E).tensorLiouvilleDef_14 (fun _ : Q => ConvexMeasureNs544 I j) (fun t ω => ω.convexMeasureDef_462 (x t.1)) fun t => pl t.1,
    ⟨E', inferInstance, fun t => pl t, fun t => ?_, ?_⟩, Q, inferInstance, _, inferInstance, _, _,
        TensorLiouvilleTellNs.TensorLiouvilleNs146.core_arithmetic_eq_lem_114 _, ?_⟩
  · have ht := (h_exp_le_hyp_114 t t.2).le
    simpa [pl, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_sq_eq_abs, abs_of_nonneg ht,
      abs_of_nonneg hw] using hR t t.2
  · refine (((tensor_liouville_eq_lem_250 x E').core_arithmetic_eq_lem_236 (((tensor_liouville_eq_lem_250 x E).tensorLiouvilleDef_14 _ _).tensorLiouvilleDef_14 _ _) ?_
      fun ω _ => le_of_eq (by simp only [TensorLiouvilleTellNs.sum_eq_lem_1594, tensor_liouville_subset_lem_2])).IsAbsExistsPred156 ?_)
    · rintro (_ | ⟨t, ht⟩) ω _ ω' _ hd
      · exact hd (.inl (.inl none)) rfl
      · by_cases hb : ∃ e ∈ E, t ≤ e
        · exact hd (.inl (.inr ⟨⟨t, ht⟩, hb⟩)) rfl
        · push Not at hb
          show ω.convexMeasureDef_462 (x t) = ω'.convexMeasureDef_462 (x t)
          rw [tensor_liouville_eq_lem_828 hx hE (h_exp_le_hyp_114 t ht) hb]
          funext i
          simp [CMFieldProperties.convexMeasureDef_462, IsSubmoduleIffPred]
    · rintro (_ | t)
      exacts [.inl rfl, .inr ⟨.inr t, rfl⟩]
  · rintro ⟨⟨t, ht⟩, hb⟩
    have coeff_ne_zero_of_val_lem : (E.filter fun e => t ≤ e).Nonempty :=
      let ⟨e, he, hte⟩ := hb
      ⟨e, Finset.mem_filter.2 ⟨he, hte⟩⟩
    obtain ⟨he₀, h_step_hyp_25508⟩ := Finset.mem_filter.1 (Finset.min'_mem _ coeff_ne_zero_of_val_lem)
    set e₀ := (E.filter fun e => t ≤ e).min' coeff_ne_zero_of_val_lem
    have matrix_linear_exists_lem_1318 : 0 < t := h_exp_le_hyp_114 t ht
    have hxe : x t = x e₀ := hE.2 t e₀ matrix_linear_exists_lem_1318 h_step_hyp_25508 fun e he =>
      (lt_or_ge e t).imp_right fun hte => Finset.min'_le _ e (Finset.mem_filter.2 ⟨he, hte⟩)
    refine ⟨{none, some ⟨e₀, he₀⟩}, fun o => match o with
      | none => fun ω => ω.convexMeasureDef_462 (x t)
      | some _ => id, ?_, ?_⟩
    · have hs := subset_convexHull ℝ ((tensorLiouvilleDef_180 I j x E).d '' {none, some ⟨e₀, he₀⟩})
      convert (convex_convexHull ℝ _).smul_mem_of_zero_mem (hs ⟨none, Or.inl rfl, rfl⟩)
        (hs ⟨some ⟨e₀, he₀⟩, Or.inr rfl, rfl⟩)
        ⟨div_nonneg matrix_linear_exists_lem_1318.le (matrix_linear_exists_lem_1318.trans_le h_step_hyp_25508).le, div_le_one_of_le₀ h_step_hyp_25508
            (matrix_linear_exists_lem_1318.trans_le h_step_hyp_25508).le⟩ using 1
      ext i
      fin_cases i <;> simp [pl, tensorLiouvilleDef_180]
      rw [div_mul_eq_mul_div, eq_div_iff (matrix_linear_exists_lem_1318.trans_le h_step_hyp_25508).ne']
      ring
    · rintro ω z hz o (rfl | rfl) <;> simp_all [tensorLiouvilleDef_180]

end PlacedTensorLiouville.LiouvilleMeasureExtraction
