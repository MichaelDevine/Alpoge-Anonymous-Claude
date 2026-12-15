module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiMatrixLinearExists
public import Proofs.TensorLiouville.LiouvilleMeasureExtractiNormLe1004
import Proofs.CoreArithmetic.LiouvilleMeasureExtractiLogExpCard
import Proofs.CoreArithmetic.TensorLiouvilleTellNsCoreArithmeticNs2844

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction

variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat)

open Classical in
def TensorLiouvilleTellNs.tensorLiouvilleDef_14 (e : TensorLiouvilleTellNs A) {Q : Type} [Fintype Q] (M : Q → Type) [∀ p, Fintype (M p)] (convexMeasureDef_462 : ∀ p, A → M p)
    (q : Q → EuclideanPlaneR2) : TensorLiouvilleTellNs A where
  L := e.L ⊕ Q
  X := Sum.rec e.X M
  prop_fld_1054 := Sum.rec e.prop_fld_1054 inferInstance
  T ω z := if ∀ p, z (.inr p) = convexMeasureDef_462 p ω then e.T ω fun l => z (.inl l) else 0
  d := Sum.elim e.d q
  wt := Sum.rec e.wt fun _ _ => 0
  polynomial_rings_lt_lem_158 := e.polynomial_rings_lt_lem_158

def TensorLiouvilleTellNs.TensorLiouvilleTellNs2 (e' e : TensorLiouvilleTellNs A) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (M : Q → Type) (_ : ∀ p, Fintype (M p)) (convexMeasureDef_462 : ∀ p, A → M p) (q : Q → EuclideanPlaneR2),
    e'.TensorLiouvilleNs146 (e.tensorLiouvilleDef_14 M convexMeasureDef_462 q) ∧ ∀ p, ∃ (S : Set e.L) (r : ∀ l, e.X l → M p), q p ∈ convexHull ℝ (e.d '' S) ∧
      ∀ ω x, e.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = convexMeasureDef_462 p ω

def TensorLiouvilleTellNs.TensorLiouvilleTellNs4 (R : ℝ) (e' e : TensorLiouvilleTellNs A) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (q : Q → EuclideanPlaneR2), (∀ p, ‖q p‖ ≤ R) ∧ e'.TensorLiouvilleNs146 (e.tensorLiouvilleDef_14 (fun _ => Unit) (fun _ _ => ()) q)

namespace TensorLiouvilleTellNs
section tell
variable {A B : Type} {Q : Type} [Fintype Q] {M : Q → Type} [∀ p, Fintype (M p)]

private theorem tensor_liouville_eq_lem_312 (e : TensorLiouvilleTellNs A) (convexMeasureDef_462 : ∀ p, A → M p) (q : Q → EuclideanPlaneR2) (ω z) :
    (e.tensorLiouvilleDef_14 M convexMeasureDef_462 q).T ω z = polynomial_rings_prop_of_mvpoly_poly_lem_412 (∀ p, z (.inr p) = convexMeasureDef_462 p ω) * e.T ω fun l => z (.inl l) := core_arithmetic_lt_lem_154 _

private theorem tensor_liouville_eq_lem_886 (e : TensorLiouvilleTellNs A) (convexMeasureDef_462 : ∀ p, A → M p) (q : Q → EuclideanPlaneR2) (z) :
    (e.tensorLiouvilleDef_14 M convexMeasureDef_462 q).witt_subspace_eq_lem_40 z = e.witt_subspace_eq_lem_40 fun l => z (.inl l) := by
  refine congrArg (· + e.polynomial_rings_lt_lem_158) ((Fintype.sum_sum_type fun l => (e.tensorLiouvilleDef_14 M convexMeasureDef_462 q).wt l (z l)).trans ?_)
  exact (congrArg _ sum_const_zero).trans (add_zero _)

private def IsTensorLiouvillePropPred4 (e : TensorLiouvilleTellNs A) (convexMeasureDef_462 : ∀ p, A → M p) (q : Q → EuclideanPlaneR2) (ω : A) (y : ∀ l, e.X l) :
    ∀ l, (e.tensorLiouvilleDef_14 M convexMeasureDef_462 q).X l := Sum.rec y fun p => convexMeasureDef_462 p ω

private theorem sum_eq_lem_1594 (e : TensorLiouvilleTellNs A) (convexMeasureDef_462 : ∀ p, A → M p) (q : Q → EuclideanPlaneR2) (ω y) :
    (e.tensorLiouvilleDef_14 M convexMeasureDef_462 q).witt_subspace_eq_lem_40 (IsTensorLiouvillePropPred4 e convexMeasureDef_462 q ω y) = e.witt_subspace_eq_lem_40 y := tensor_liouville_eq_lem_886 ..

private theorem CoreArithmeticNs2844.tensorLiouvilleDef_14 {P : A → Type} [∀ ω, Fintype (P ω)] {e : TensorLiouvilleTellNs A} {n c} (h : e.CoreArithmeticNs2844 (P := P) n c)
    (convexMeasureDef_462 : ∀ p, A → M p) (q : Q → EuclideanPlaneR2) :
    (e.tensorLiouvilleDef_14 M convexMeasureDef_462 q).CoreArithmeticNs2844 (fun ω y => IsTensorLiouvillePropPred4 e convexMeasureDef_462 q ω (n ω y)) c := fun ω x => by
  refine (tensor_liouville_eq_lem_312 ..).trans ((congrArg _ (h ..)).trans ((mul_sum ..).trans ?_))
  refine sum_congr rfl fun y _ => (mul_assoc ..).symm.trans (congrArg (· * _) ?_)
  refine (prod_lt_lem_8 _ _).symm.trans (congrArg polynomial_rings_prop_of_mvpoly_poly_lem_412 (propext ⟨fun H => funext ?_, ?_⟩))
  · rintro (l | p)
    exacts [congrFun H.2 l, H.1 p]
  · rintro rfl
    exact ⟨fun _ => rfl, rfl⟩

private theorem tensor_liouville_eq_lem_380 (e : TensorLiouvilleTellNs A) (convexMeasureDef_462 : ∀ p, A → M p) (q : Q → EuclideanPlaneR2) : e.TensorLiouvilleNs146 (e.tensorLiouvilleDef_14 M convexMeasureDef_462 q) :=
  ((CoreArithmeticNs2844.self e).core_arithmetic_eq_lem_236 ((CoreArithmeticNs2844.self e).tensorLiouvilleDef_14 convexMeasureDef_462 q) (fun l _ _ _ _ h => h (.inl l) rfl)
    fun _ _ => (sum_eq_lem_1594 ..).ge).IsAbsExistsPred156 fun l => .inr ⟨.inl l, rfl⟩

private theorem tensor_liouville_prop_lem_196 {Q' : Type} [Fintype Q'] {M' : Q' → Type} [∀ p, Fintype (M' p)] (e : TensorLiouvilleTellNs A) (f : TensorLiouvilleTellNs B)
    (convexMeasureDef_462 : ∀ p, A → M p) (q : Q → EuclideanPlaneR2) (IsCombinatoricsGraphLtPred34 : ∀ p, B → M' p) (q' : Q' → EuclideanPlaneR2) {N : Q ⊕ Q' → Type} {_ : ∀ p, Fintype (N p)}
    (lb : ∀ p, A × B → N p) (h : ∀ p ω ω', lb (.inl p) ω = lb (.inl p) ω' → convexMeasureDef_462 p ω.1 = convexMeasureDef_462 p ω'.1)
    (h' : ∀ p ω ω', lb (.inr p) ω = lb (.inr p) ω' → IsCombinatoricsGraphLtPred34 p ω.2 = IsCombinatoricsGraphLtPred34 p ω'.2) :
    ((e.tensorLiouvilleDef_14 M convexMeasureDef_462 q).mul (f.tensorLiouvilleDef_14 M' IsCombinatoricsGraphLtPred34 q')).TensorLiouvilleNs146 ((e.mul f).tensorLiouvilleDef_14 N lb (Sum.elim q q')) := by
  refine ((((CoreArithmeticNs2844.self e).tensorLiouvilleDef_14 convexMeasureDef_462 q).mul ((CoreArithmeticNs2844.self f).tensorLiouvilleDef_14 IsCombinatoricsGraphLtPred34 q')).core_arithmetic_eq_lem_236
    (((CoreArithmeticNs2844.self e).mul (CoreArithmeticNs2844.self f)).tensorLiouvilleDef_14 lb _) ?_ fun ω y => le_of_eq ?_).IsAbsExistsPred156 ?_
  · rintro ((l | p) | (l | p)) ω y ω' y' H
    exacts [H (.inl (.inl l)) rfl, h p ω ω' (H (.inr (.inl p)) rfl), H (.inl (.inr l)) rfl,
      h' p ω ω' (H (.inr (.inr p)) rfl)]
  · rw [core_arithmetic_eq_lem_3156, sum_eq_lem_1594, sum_eq_lem_1594, sum_eq_lem_1594, core_arithmetic_eq_lem_3156]
  · rintro ((l | p) | (l | p))
    exacts [.inr ⟨.inl (.inl l), rfl⟩, .inr ⟨.inr (.inl p), rfl⟩, .inr ⟨.inl (.inr l), rfl⟩,
      .inr ⟨.inr (.inr p), rfl⟩]

private theorem tensor_liouville_eq_lem_664 (a : ι → TensorLiouvilleTellNs A) {Q : ι → Type} [∀ i, Fintype (Q i)] {M : ∀ i, Q i → Type}
    [∀ i p, Fintype (M i p)] (convexMeasureDef_462 : ∀ i p, A → M i p) (q : ∀ i, Q i → EuclideanPlaneR2) {N : (Σ i, Q i) → Type}
    [∀ p, Fintype (N p)] (lb : ∀ p, ι × A → N p)
    (h : ∀ i p ω ω', lb ⟨i, p⟩ ω = lb ⟨i, p⟩ ω' → ω.1 = i → ω'.1 = i ∧ convexMeasureDef_462 i p ω.2 = convexMeasureDef_462 i p ω'.2) :
    (core_arithmetic_eq_lem_17920 fun i => (a i).tensorLiouvilleDef_14 (M i) (convexMeasureDef_462 i) (q i)).TensorLiouvilleNs146 ((core_arithmetic_eq_lem_17920 a).tensorLiouvilleDef_14 N lb fun p => q p.1 p.2) := by
  let a' := fun i => (a i).tensorLiouvilleDef_14 (M i) (convexMeasureDef_462 i) (q i)
  have core_arithmetic_eq_lem_15082 (i l j ω) (y : ∀ l, (a j).X l) :
      IsCoreArithmeticEqPred10 a' j (IsTensorLiouvillePropPred4 (a j) (convexMeasureDef_462 j) (q j) ω y) (some ⟨i, .inl l⟩) = IsCoreArithmeticEqPred10 a j y (some ⟨i, l⟩) := by
    by_cases hj : i = j
    · subst hj
      exact (core_arithmetic_eq_lem_18616 (a := a') _ _).trans (core_arithmetic_eq_lem_18616 y l).symm
    · exact (core_arithmetic_eq_lem_22044 (a := a') _ hj _).trans (core_arithmetic_eq_lem_22044 y hj l).symm
  have new (i p ω) (y : ∀ l, (a i).X l) :
      IsCoreArithmeticEqPred10 a' i (IsTensorLiouvillePropPred4 (a i) (convexMeasureDef_462 i) (q i) ω y) (some ⟨i, .inr p⟩) = some (convexMeasureDef_462 i p ω) := core_arithmetic_eq_lem_18616 (a := a') _ _
  refine ((CoreArithmeticNs2844.core_arithmetic_eq_lem_17920 fun i => (CoreArithmeticNs2844.self (a i)).tensorLiouvilleDef_14 (convexMeasureDef_462 i) (q i)).core_arithmetic_eq_lem_236
    ((CoreArithmeticNs2844.core_arithmetic_eq_lem_17920 fun i => CoreArithmeticNs2844.self (a i)).tensorLiouvilleDef_14 lb _) ?_ fun ω y => le_of_eq ?_).IsAbsExistsPred156 ?_
  · rintro (_ | ⟨i, l | p⟩) ⟨j, ω⟩ y ⟨j', ω'⟩ y' H
    · exact H (.inl none) rfl
    · exact (core_arithmetic_eq_lem_15082 i l j ω y).trans ((H (.inl (some ⟨i, l⟩)) rfl).trans (core_arithmetic_eq_lem_15082 i l j' ω' y').symm)
    · have H' := H (.inr ⟨i, p⟩) rfl
      by_cases hj : j = i
      · obtain ⟨hj', e⟩ := h i p _ _ H' hj
        subst hj
        obtain rfl : j' = j := hj'
        exact (new _ p ω y).trans ((congrArg some e).trans (new _ p ω' y').symm)
      · have hj' : j' ≠ i := fun hj' => hj (h i p _ _ H'.symm hj').1
        exact (core_arithmetic_eq_lem_22044 (a := a') _ (Ne.symm hj) _).trans (core_arithmetic_eq_lem_22044 (a := a') _ hj'.symm _).symm
  · exact (sum_eq_lem_628 (a := a') _).trans ((sum_eq_lem_1594 ..).trans ((sum_eq_lem_1594 ..).trans (sum_eq_lem_628 y)).symm)
  · rintro (_ | ⟨i, l | p⟩)
    exacts [.inl rfl, .inr ⟨.inl (some ⟨i, l⟩), rfl⟩, .inr ⟨.inr ⟨i, p⟩, rfl⟩]

private theorem tensor_liouville_ne_zero_lem_38 (e : TensorLiouvilleTellNs A) {N : Type} [Nonempty N] (convexMeasureDef_462 : A → N) (S : Set e.L)
    (h : ∀ l ∈ S, ∃ r : e.X l → N, ∀ ω x, e.T ω x ≠ 0 → r (x l) = convexMeasureDef_462 ω) :
    ∃ r : ∀ l, e.X l → N, ∀ ω x, e.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = convexMeasureDef_462 ω := by
  have h' (l) : ∃ r : e.X l → N, l ∈ S → ∀ ω x, e.T ω x ≠ 0 → r (x l) = convexMeasureDef_462 ω := by
    by_cases hl : l ∈ S
    · exact (h l hl).imp fun _ hr _ => hr
    · exact ⟨fun _ => Classical.arbitrary N, fun hl' => absurd hl' hl⟩
  choose r hr using h'
  exact ⟨r, fun ω x hx l hl => hr l hl ω x hx⟩
end tell
end TensorLiouvilleTellNs

section
set_option linter.unusedSectionVars false
theorem TensorLiouvilleTellNs.TensorLiouvilleNs146.tensor_liouville_eq_lem_402 {e e' : TensorLiouvilleTellNs A} (h : e'.TensorLiouvilleNs146 e) : e'.TensorLiouvilleTellNs2 e :=
  ⟨Empty, inferInstance, fun _ => Unit, inferInstance, fun _ _ => (), Empty.elim, h.trans (TensorLiouvilleTellNs.tensor_liouville_eq_lem_380 ..),
    fun p => p.elim⟩
theorem TensorLiouvilleTellNs.TensorLiouvilleNs146.tensor_liouville_eq_lem_690 {e e' : TensorLiouvilleTellNs A} (h : e'.TensorLiouvilleNs146 e) (R : ℝ) : e'.TensorLiouvilleTellNs4 R e :=
  ⟨Empty, inferInstance, Empty.elim, fun p => p.elim, h.trans (TensorLiouvilleTellNs.tensor_liouville_eq_lem_380 ..)⟩
theorem TensorLiouvilleTellNs.TensorLiouvilleTellNs2.up {e e' : TensorLiouvilleTellNs A} (h : e'.TensorLiouvilleTellNs2 e) (c : ℝ) : (e'.up c).TensorLiouvilleTellNs2 (e.up c) :=
  let ⟨Q, _, M, _, convexMeasureDef_462, q, h, hq⟩ := h
  ⟨Q, _, M, _, convexMeasureDef_462, q, h.up le_rfl, hq⟩
theorem TensorLiouvilleTellNs.TensorLiouvilleTellNs4.up {R : ℝ} {e e' : TensorLiouvilleTellNs A} (h : e'.TensorLiouvilleTellNs4 R e) (c : ℝ) : (e'.up c).TensorLiouvilleTellNs4 R (e.up c) :=
  let ⟨Q, _, q, hq, h⟩ := h
  ⟨Q, _, q, hq, h.up le_rfl⟩
theorem TensorLiouvilleTellNs.TensorLiouvilleTellNs2.mul {e e' : TensorLiouvilleTellNs A} {f f' : TensorLiouvilleTellNs B} (h : e'.TensorLiouvilleTellNs2 e) (h' : f'.TensorLiouvilleTellNs2 f) :
    (e'.mul f').TensorLiouvilleTellNs2 (e.mul f) := by
  obtain ⟨Q, _, M, _, convexMeasureDef_462, q, h, hq⟩ := h
  obtain ⟨Q', _, M', _, IsCombinatoricsGraphLtPred34, q', h', hq'⟩ := h'
  let N : Q ⊕ Q' → Type := Sum.rec (fun p => Option (M p)) fun p => Option (M' p)
  let fin : ∀ p, Fintype (N p) := Sum.rec (fun _ => inferInstanceAs (Fintype (Option _)))
    fun _ => inferInstanceAs (Fintype (Option _))
  let lb : ∀ p, A × B → N p := Sum.rec (fun p ω => some (convexMeasureDef_462 p ω.1)) fun p ω => some (IsCombinatoricsGraphLtPred34 p ω.2)
  refine ⟨_, inferInstance, N, fin, lb, Sum.elim q q', (h.mul h').trans (TensorLiouvilleTellNs.tensor_liouville_prop_lem_196 e f convexMeasureDef_462 q IsCombinatoricsGraphLtPred34 q' lb
    (fun _ _ _ => Option.some.inj) fun _ _ _ => Option.some.inj), ?_⟩
  rintro (p | p)
  · obtain ⟨S, r, hS, hr⟩ := hq p
    refine ⟨Sum.inl '' S, Sum.rec (fun l x => some (r l x)) fun _ _ => none,
      (Set.image_image (TensorLiouvilleTellNs.mul _ _).d _ S).symm ▸ hS, ?_⟩
    rintro ω x hx _ ⟨l, hl, rfl⟩
    exact congrArg some (hr _ _ (left_ne_zero_of_mul hx) l hl)
  · obtain ⟨S, r, hS, hr⟩ := hq' p
    refine ⟨Sum.inr '' S, Sum.rec (fun _ _ => none) fun l x => some (r l x),
      (Set.image_image (TensorLiouvilleTellNs.mul _ _).d _ S).symm ▸ hS, ?_⟩
    rintro ω x hx _ ⟨l, hl, rfl⟩
    exact congrArg some (hr _ _ (right_ne_zero_of_mul hx) l hl)
theorem TensorLiouvilleTellNs.TensorLiouvilleTellNs4.mul {R : ℝ} {e e' : TensorLiouvilleTellNs A} {f f' : TensorLiouvilleTellNs B} (h : e'.TensorLiouvilleTellNs4 R e) (h' : f'.TensorLiouvilleTellNs4 R f) :
    (e'.mul f').TensorLiouvilleTellNs4 R (e.mul f) := by
  obtain ⟨Q, _, q, hq, h⟩ := h
  obtain ⟨Q', _, q', hq', h'⟩ := h'
  exact ⟨Q ⊕ Q', inferInstance, Sum.elim q q', Sum.rec hq hq', (h.mul h').trans
    (TensorLiouvilleTellNs.tensor_liouville_prop_lem_196 e f _ _ _ _ _ (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl)⟩

open Classical in
private theorem TensorLiouvilleTellNs.tensor_liouville_eq_lem_40 {a a' : ι → TensorLiouvilleTellNs A} (h : ∀ i, (a' i).TensorLiouvilleTellNs2 (a i)) : (core_arithmetic_eq_lem_17920 a').TensorLiouvilleTellNs2 (core_arithmetic_eq_lem_17920 a) := by
  choose Q _ M _ convexMeasureDef_462 q h S r hS hr using h
  let lb (p : Σ i, Q i) (ω : ι × A) : Option (M p.1 p.2) := if ω.1 = p.1 then some (convexMeasureDef_462 p.1 p.2 ω.2) else none
  refine ⟨_, inferInstance, _, inferInstance, lb, fun p => q p.1 p.2, (core_arithmetic_eq_lem_24836 h).trans
    (tensor_liouville_eq_lem_664 a convexMeasureDef_462 q lb fun i p ω ω' e hω => ?_), fun ⟨i, p⟩ => ?_⟩
  · have e' : some (convexMeasureDef_462 i p ω.2) = lb ⟨i, p⟩ ω' := (ite_eq_left hω).symm.trans e
    have h_step_hyp_25444 : ω'.1 = i := not_not.1 fun h_step_hyp_25444 => by cases e'.trans (ite_eq_right h_step_hyp_25444)
    exact ⟨h_step_hyp_25444, Option.some.inj (e'.trans (ite_eq_left h_step_hyp_25444))⟩
  · obtain ⟨r', hr'⟩ := tensor_liouville_ne_zero_lem_38 (core_arithmetic_eq_lem_17920 a) (lb ⟨i, p⟩) ((fun l => some ⟨i, l⟩) '' S i p) (by
      rintro _ ⟨l, hl, rfl⟩
      refine ⟨Option.map (r i p l), fun ⟨j, ω⟩ x hx => ?_⟩
      obtain ⟨y, rfl⟩ := core_arithmetic_exists_lem_738 hx
      by_cases hj : j = i
      · subst hj
        rw [core_arithmetic_exists_lem_1368] at hx
        exact (congrArg _ (core_arithmetic_eq_lem_18616 y l)).trans ((congrArg some (hr j p ω y hx l hl)).trans (ite_eq_left rfl).symm)
      · exact (congrArg _ (core_arithmetic_eq_lem_22044 y (Ne.symm hj) l)).trans (ite_eq_right hj).symm)
    exact ⟨_, r', (Set.image_image ..).symm ▸ hS i p, hr'⟩
end

section link
variable {F} {s G : ℝ} (hG : 0 < G) (t : TensorLiouvilleTellNs B) (u : TensorLiouvilleTellNs A) (k : B → A → ℚ)
include hG

private theorem log_exp_card_le_lem_28 {M Q : Type} [Fintype M] [Fintype Q] (convexMeasureDef_462 : A → M) (q : Q → EuclideanPlaneR2) {S : Set u.L}
    {l₀ : u.L} (h₀ : l₀ ∈ S) (r : ∀ l, u.X l → M) (hr : ∀ ω x, u.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = convexMeasureDef_462 ω) {δ : ℝ}
    (hδ : integralDef_36 (u.d '' S ∪ Set.range q) ≤ integralDef_36 (u.d '' S) + δ) :
    (core_arithmetic_eq_of_matrix_zmod_lem s t (u.tensorLiouvilleDef_14 (fun _ => M) (fun _ => convexMeasureDef_462) q) k).ex F G ≤
      (core_arithmetic_eq_of_matrix_zmod_lem s t u k).ex F G * Real.exp (δ * Real.log (Fintype.card M) / G) := by
  classical
  rcases isEmpty_or_nonempty A with hA | ⟨⟨h_step_hyp_41136⟩⟩
  · rw [CoreArithmeticNs3752.core_arithmetic_eq_zero_lem_72 F G (funext fun z => sum_eq_zero fun _ _ => sum_of_isEmpty _)]
    exact mul_nonneg (CoreArithmeticNs3752.exp_ne_zero_lem_4 ..) (Real.exp_pos _).le
  let a := core_arithmetic_eq_of_matrix_zmod_lem s t u k
  let S' : Finset a.V := univ.filter fun v => v ∈ Sum.inr '' S
  let c : ∀ v, a.X v → M := Sum.rec (fun _ _ => convexMeasureDef_462 h_step_hyp_41136) r
  have hc : a.IsCombinatoricsGraphNeZeroPred6 S' c := fun z hz => by
    obtain ⟨β, -, hβ⟩ := exists_ne_zero_of_sum_ne_zero hz
    obtain ⟨α, -, hα⟩ := exists_ne_zero_of_sum_ne_zero hβ
    have core_arithmetic_eq_lem_15176 : ∀ v ∈ S', c v (z v) = convexMeasureDef_462 α := fun v core_arithmetic_eq_lem_15176 => by
      obtain ⟨l, hl, rfl⟩ := (mem_filter.1 core_arithmetic_eq_lem_15176).2
      exact hr α _ (right_ne_zero_of_mul hα) l hl
    exact fun v h w h' => (core_arithmetic_eq_lem_15176 v h).trans (core_arithmetic_eq_lem_15176 w h').symm
  have hS' : Set.range (fun v : S' => a.y v) = u.d '' S := by
    ext p
    refine ⟨?_, fun ⟨l, hl, e⟩ => ⟨⟨.inr l, mem_filter.2 ⟨mem_univ _, l, hl, rfl⟩⟩, e⟩⟩
    rintro ⟨⟨v, core_arithmetic_eq_lem_15176⟩, rfl⟩
    obtain ⟨l, hl, rfl⟩ := (mem_filter.1 core_arithmetic_eq_lem_15176).2
    exact ⟨l, hl, rfl⟩
  have h₁ : (core_arithmetic_eq_of_matrix_zmod_lem s t (u.tensorLiouvilleDef_14 (fun _ => M) (fun _ => convexMeasureDef_462) q) k).TensorLiouvilleNs146 (a.IsTensorLiouvillePropPred4 (.inr l₀) (c (.inr l₀)) q) := by
    refine CoreArithmeticNs3752.TensorLiouvilleNs146.tensor_liouville_prop_of_prod_lem (Sum.elim (Sum.map id .inl) fun p => .inr (.inr p)) ?_ (fun _ _ => 1)
      (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun z => ?_) fun z _ => ?_
    · rintro ((l | l) | p) <;> rfl
    · rw [prod_const_one, one_mul]
      refine Eq.symm ((core_arithmetic_lt_lem_154 _).trans ((mul_sum ..).trans (sum_congr rfl fun β _ => (mul_sum ..).trans
        (sum_congr rfl fun α _ => (mul_left_comm ..).trans (congrArg _ (Eq.trans ?_ (TensorLiouvilleTellNs.tensor_liouville_eq_lem_312 ..).symm))))))
      by_cases hα : u.T α (fun l => z (.inr (.inl l))) = 0
      · exact (mul_eq_zero_of_right _ hα).trans (mul_eq_zero_of_right _ hα).symm
      · exact congrArg (fun m => polynomial_rings_prop_of_mvpoly_poly_lem_412 (∀ p, z (.inr (.inr p)) = m) * _) (hr α _ hα l₀ h₀)
    · refine ((core_arithmetic_eq_lem_524 ..).trans (Eq.symm ((CoreArithmeticNs3752.sum_eq_lem_1594 ..).trans ((core_arithmetic_eq_lem_524 ..).trans ?_)))).le
      exact congrArg₂ (· + ·) rfl (TensorLiouvilleTellNs.tensor_liouville_eq_lem_886 u (fun _ => convexMeasureDef_462) q fun l => z (.inr l)).symm
  refine (h₁.combinatorics_graph_le_lem_722 F hG).trans ((CoreArithmeticNs3752.log_exp_card_le_lem_8 F a S' c hc (mem_filter.2 ⟨mem_univ _, l₀, h₀, rfl⟩) q hG).trans ?_)
  rw [convex_measure_eq_lem_5086, convex_measure_eq_lem_5086, Set.Sum.elim_range, hS']
  have h₂ := CoreArithmeticNs3752.exp_ne_zero_lem_4 F G a
  have h₃ := Real.log_natCast_nonneg (Fintype.card M)
  gcongr
  linarith

private theorem tensor_liouville_le_lem_114 {u' : TensorLiouvilleTellNs A} (h : u'.TensorLiouvilleTellNs2 u) : (core_arithmetic_eq_of_matrix_zmod_lem s t u' k).ex F G ≤ (core_arithmetic_eq_of_matrix_zmod_lem s t u k).ex F G := by
  classical
  obtain ⟨Q, _, M, _, convexMeasureDef_462, q, h, hq⟩ := h
  refine ((core_arithmetic_prop_lem_730 (TensorLiouvilleTellNs.TensorLiouvilleNs146.core_arithmetic_eq_lem_114 t) h k).combinatorics_graph_le_lem_722 F hG).trans ?_
  rcases isEmpty_or_nonempty A with hA | ⟨⟨h_step_hyp_41136⟩⟩
  · rw [CoreArithmeticNs3752.core_arithmetic_eq_zero_lem_72 F G (funext fun z => sum_eq_zero fun _ _ => sum_of_isEmpty _)]
    exact CoreArithmeticNs3752.exp_ne_zero_lem_4 ..
  suffices H : ∀ D : Finset Q, (core_arithmetic_eq_of_matrix_zmod_lem s t (u.tensorLiouvilleDef_14 M (D.piecewise convexMeasureDef_462 fun p _ => convexMeasureDef_462 p h_step_hyp_41136) q) k).ex F G ≤
      (core_arithmetic_eq_of_matrix_zmod_lem s t u k).ex F G by simpa using H univ
  intro D
  induction D using Finset.induction_on with
  | empty =>
    refine (core_arithmetic_prop_lem_3928 (TensorLiouvilleTellNs.Loc.core_arithmetic_eq_lem_114 t) (((TensorLiouvilleTellNs.CoreArithmeticNs2844.self u).tensorLiouvilleDef_14 _ q).core_arithmetic_eq_lem_236 (TensorLiouvilleTellNs.CoreArithmeticNs2844.self u) ?_
      fun _ _ => (TensorLiouvilleTellNs.sum_eq_lem_1594 ..).le) k).IsAbsExistsPred156.combinatorics_graph_le_lem_722 F hG
    rintro (l | p) ω y ω' y' H
    exacts [H l rfl, rfl]
  | insert p D hp ih =>
    obtain ⟨S, r, hS, hr⟩ := hq p
    obtain ⟨_, l₀, h₀, -⟩ : (u.d '' S).Nonempty := convexHull_nonempty_iff.1 ⟨_, hS⟩
    let lb := D.piecewise convexMeasureDef_462 fun p _ => convexMeasureDef_462 p h_step_hyp_41136
    have supp_coeff_le_of_mvpoly_poly_lem_80 : Bornology.IsBounded (u.d '' S) := (S.toFinite.image _).isBounded
    have h₁ := log_exp_card_le_lem_28 (F := F) (s := s) hG t (u.tensorLiouvilleDef_14 M lb q) k (convexMeasureDef_462 p) (fun _ : Unit => q p)
      (S := Sum.inl '' S) ⟨l₀, h₀, rfl⟩ (Sum.rec r fun _ _ => convexMeasureDef_462 p h_step_hyp_41136) (δ := 0) (by
        rintro ω x hx _ ⟨l, hl, rfl⟩
        exact hr ω _ (right_ne_zero_of_mul ((TensorLiouvilleTellNs.tensor_liouville_eq_lem_312 ..).symm.trans_ne hx)) l hl) (by
        rw [add_zero, show (u.tensorLiouvilleDef_14 M lb q).d '' (Sum.inl '' S) = u.d '' S from Set.image_image ..,
          ← convex_measure_eq_lem_2460 supp_coeff_le_of_mvpoly_poly_lem_80]
        exact abs_le_lem_514 (Set.union_subset (subset_convexHull ..) (Set.range_subset_iff.2 fun _ => hS))
          (isBounded_convexHull.2 supp_coeff_le_of_mvpoly_poly_lem_80))
    rw [zero_mul, zero_div, Real.exp_zero, mul_one] at h₁
    refine le_trans ((core_arithmetic_prop_lem_3928 (TensorLiouvilleTellNs.Loc.core_arithmetic_eq_lem_114 t) (((TensorLiouvilleTellNs.CoreArithmeticNs2844.self u).tensorLiouvilleDef_14 _ q).core_arithmetic_eq_lem_236
      (((TensorLiouvilleTellNs.CoreArithmeticNs2844.self u).tensorLiouvilleDef_14 lb q).tensorLiouvilleDef_14 _ _) ?_ fun _ _ => le_of_eq ?_) k).IsAbsExistsPred156.combinatorics_graph_le_lem_722 F hG) (h₁.trans ih)
    · rintro (l | p') ω y ω' y' H
      · exact H (.inl (.inl l)) rfl
      · change (insert p D).piecewise convexMeasureDef_462 (fun p _ => convexMeasureDef_462 p h_step_hyp_41136) p' ω =
          (insert p D).piecewise convexMeasureDef_462 (fun p _ => convexMeasureDef_462 p h_step_hyp_41136) p' ω'
        by_cases hp' : p' = p
        · subst hp'
          rw [piecewise_insert_self]
          exact H (.inr ()) rfl
        · rw [piecewise_insert_of_ne _ _ _ hp']
          exact H (.inl (.inr p')) rfl
    · rw [TensorLiouvilleTellNs.sum_eq_lem_1594, TensorLiouvilleTellNs.sum_eq_lem_1594, TensorLiouvilleTellNs.sum_eq_lem_1594]

private theorem log_exp_card_le_lem_36 {R : ℝ} (hR : 0 ≤ R) {a a' : ι → TensorLiouvilleTellNs A} (h : ∀ i, (a' i).TensorLiouvilleTellNs4 R (a i))
    (k : B → ι × A → ℚ) : (core_arithmetic_eq_of_matrix_zmod_lem s t (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 a') k).ex F G ≤
      (core_arithmetic_eq_of_matrix_zmod_lem s t (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 a) k).ex F G * Real.exp (7 * R * Real.log (Fintype.card ι) / G) := by
  choose Q _ q hq h using h
  refine ((core_arithmetic_prop_lem_730 (TensorLiouvilleTellNs.TensorLiouvilleNs146.core_arithmetic_eq_lem_114 t) ((TensorLiouvilleTellNs.core_arithmetic_eq_lem_24836 h).trans (TensorLiouvilleTellNs.tensor_liouville_eq_lem_664 a _ q (N := fun _ => ι)
    (fun _ => Prod.fst) fun i p ω ω' e hω => ⟨e.symm.trans hω, rfl⟩)) k).combinatorics_graph_le_lem_722 F hG).trans ?_
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [CoreArithmeticNs3752.core_arithmetic_eq_zero_lem_72 F G (funext fun z => sum_eq_zero fun _ _ => sum_of_isEmpty _)]
    exact mul_nonneg (CoreArithmeticNs3752.exp_ne_zero_lem_4 ..) (Real.exp_pos _).le
  refine log_exp_card_le_lem_28 hG t (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 a) k Prod.fst _ (S := {none}) rfl
    (Option.rec id fun _ _ => Classical.arbitrary ι) ?_ ?_
  · rintro ω x hx _ rfl
    exact not_not.1 (mt TensorLiouvilleTellNs.core_arithmetic_eq_zero_lem_554 hx)
  · refine (convex_measure_le_lem_1208 (Set.toFinite _).isBounded hR ?_).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (Real.pi_le_four.trans (by norm_num)) hR) _)
    rintro _ (hp | ⟨p, rfl⟩)
    · exact ⟨_, hp, (dist_self _).trans_le hR⟩
    · exact ⟨0, ⟨none, rfl, rfl⟩, (dist_zero_right _).trans_le (hq p.1 p.2)⟩
end link

theorem tensor_liouville_le_of_matrix_lem_2 {s G : ℝ} (hG : 0 < G) {b b' : κ → TensorLiouvilleTellNs A} {a a' : ι → TensorLiouvilleTellNs A} (hb : ∀ k, (b' k).TensorLiouvilleTellNs2 (b k))
    (ha : ∀ i, (a' i).TensorLiouvilleTellNs2 (a i)) (m : Matrix κ ι ℚ) : (poly_exists_lem_16 s b' a' m).ex F G ≤ (poly_exists_lem_16 s b a m).ex F G := by
  rw [poly_exists_lem_16, poly_exists_lem_16, CoreArithmeticNs3752.exp_eq_zero_lem, CoreArithmeticNs3752.exp_eq_zero_lem]
  refine mul_le_mul_of_nonneg_left ((tensor_liouville_le_lem_114 hG _ _ _ (TensorLiouvilleTellNs.tensor_liouville_eq_lem_40 ha)).trans ?_) (Real.exp_pos _).le
  rw [core_arithmetic_eq_lem_21428, core_arithmetic_eq_lem_21428 F G s (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 b)]
  exact tensor_liouville_le_lem_114 hG _ _ _ (TensorLiouvilleTellNs.tensor_liouville_eq_lem_40 hb)

theorem log_exp_le_of_matrix_lem_4 {s G R : ℝ} (hG : 0 < G) (hR : 0 ≤ R) {b b' : κ → TensorLiouvilleTellNs A} {a a' : ι → TensorLiouvilleTellNs A}
    (hb : ∀ k, (b' k).TensorLiouvilleTellNs4 R (b k)) (ha : ∀ i, (a' i).TensorLiouvilleTellNs4 R (a i)) (m : Matrix κ ι ℚ) :
    (poly_exists_lem_16 s b' a' m).ex F G ≤ (poly_exists_lem_16 s b a m).ex F G *
      Real.exp (7 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ)) / G) := by
  rw [poly_exists_lem_16, poly_exists_lem_16, CoreArithmeticNs3752.exp_eq_zero_lem, CoreArithmeticNs3752.exp_eq_zero_lem, mul_assoc, add_comm (Real.log _), mul_add, add_div, Real.exp_add,
    ← mul_assoc (CoreArithmeticNs3752.ex ..)]
  refine mul_le_mul_of_nonneg_left ((log_exp_card_le_lem_36 hG _ hR ha _).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)) (Real.exp_pos _).le
  rw [core_arithmetic_eq_lem_21428, core_arithmetic_eq_lem_21428 F G s (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 b)]
  exact log_exp_card_le_lem_36 hG _ hR hb _

variable {I : Finset matrixDef_658} {j : ℕ} {x : ConvexMeasureNs406 matrixDef_658} {E E' : Finset ℝ}

private def IsTensorLiouvilleEqPred72 (x : ConvexMeasureNs406 matrixDef_658) (E : Finset ℝ) (ω : CMFieldProperties I j) : ∀ l, (tensorLiouvilleDef_180 I j x E).X l :=
  Option.rec ω fun e => ω.convexMeasureDef_462 (x e)

private theorem tensor_liouville_eq_lem_250 (x : ConvexMeasureNs406 matrixDef_658) (E : Finset ℝ) :
    (tensorLiouvilleDef_180 I j x E).CoreArithmeticNs2844 (fun ω (_ : Unit) => IsTensorLiouvilleEqPred72 x E ω) fun _ _ => 1 := fun ω z => by
  rw [Fintype.sum_unique]
  refine (core_arithmetic_lt_lem_154 1).trans (congrArg (polynomial_rings_prop_of_mvpoly_poly_lem_412 · * 1) (propext ⟨fun H => funext ?_, ?_⟩))
  · rintro (_ | e)
    exacts [H.1, H.2 e]
  · rintro rfl
    exact ⟨rfl, fun _ => rfl⟩

private theorem tensor_liouville_subset_lem_2 (z) : (tensorLiouvilleDef_180 I j x E).witt_subspace_eq_lem_40 z = -integralDef_22 x I j :=
  (congrArg (· + _) sum_const_zero).trans (zero_add _)

theorem abs_lt_lem_318 (h : E ⊆ E') : (tensorLiouvilleDef_180 I j x E).TensorLiouvilleNs146 (tensorLiouvilleDef_180 I j x E') := by
  refine ((tensor_liouville_eq_lem_250 x E).core_arithmetic_eq_lem_236 (tensor_liouville_eq_lem_250 x E') ?_ fun _ _ => ((tensor_liouville_subset_lem_2 _).trans (tensor_liouville_subset_lem_2 _).symm).le).IsAbsExistsPred156 ?_
  · rintro (_ | e) ω _ ω' _ H
    exacts [H none rfl, H (some ⟨e, h e.2⟩) rfl]
  · rintro (_ | e)
    exacts [.inl rfl, .inr ⟨some ⟨e, h e.2⟩, rfl⟩]

private theorem tensor_liouville_eq_lem_828 (hx : x.CombinatoricsGraphNs34) (hE : CombinatoricsGraphNs1042 x E) {t : ℝ} (ht : 0 < t) (h : ∀ e ∈ E, e < t) :
    x t = ⊤ := by
  obtain ⟨_, hx⟩ := hx
  obtain ⟨u, hu⟩ := hx.high
  rcases le_total u t with hut | hut
  · exact top_le_iff.1 (hu.ge.trans (hx.mono hut))
  · exact (hE.2 t u ht hut fun e he => .inl (h e he)).trans hu

theorem tensor_liouville_exists_lem_54 (hx : x.CombinatoricsGraphNs34) (hE : CombinatoricsGraphNs1042 x E) (h_exp_le_hyp_114 : ∀ e ∈ E', 0 < e) {R : ℝ} (hR : ∀ e ∈ E', e * absDef_16 j ≤ R) :
    ∃ e, (tensorLiouvilleDef_180 I j x E').TensorLiouvilleTellNs4 R e ∧ e.TensorLiouvilleTellNs2 (tensorLiouvilleDef_180 I j x E) := by
  classical
  let Q := {t : E' // ∃ e ∈ E, (t : ℝ) ≤ e}
  let convexMeasureDef_462 (t : Q) (ω : CMFieldProperties I j) : ConvexMeasureNs544 I j := ω.convexMeasureDef_462 (x t.1)
  let q (t : E') : EuclideanPlaneR2 := !₂[t * absDef_16 j, 0]
  refine ⟨(tensorLiouvilleDef_180 I j x E).tensorLiouvilleDef_14 (fun _ => ConvexMeasureNs544 I j) convexMeasureDef_462 fun t => q t.1, ⟨E', inferInstance, q, fun t => ?_, ?_⟩,
    Q, inferInstance, _, inferInstance, convexMeasureDef_462, _, TensorLiouvilleTellNs.TensorLiouvilleNs146.core_arithmetic_eq_lem_114 _, fun ⟨t, ht⟩ => ?_⟩
  · have h : 0 ≤ (t : ℝ) * absDef_16 j := mul_nonneg (h_exp_le_hyp_114 t t.2).le (Real.sqrt_nonneg _)
    simpa [q, EuclideanSpace.norm_eq, Real.sqrt_sq h] using hR t t.2
  · refine ((tensor_liouville_eq_lem_250 x E').core_arithmetic_eq_lem_236 (((tensor_liouville_eq_lem_250 x E).tensorLiouvilleDef_14 _ _).tensorLiouvilleDef_14 _ q) ?_ fun _ _ => le_of_eq ?_).IsAbsExistsPred156 ?_
    · rintro (_ | t) ω _ ω' _ H
      · exact H (.inl (.inl none)) rfl
      by_cases ht : ∃ e ∈ E, (t : ℝ) ≤ e
      · exact H (.inl (.inr ⟨t, ht⟩)) rfl
      · change ω.convexMeasureDef_462 (x t) = ω'.convexMeasureDef_462 (x t)
        rw [tensor_liouville_eq_lem_828 hx hE (h_exp_le_hyp_114 t t.2) fun e he => lt_of_not_ge fun h => ht ⟨e, he, h⟩]
        exact funext fun i => filter_congr fun _ _ => iff_of_true trivial trivial
    · rw [TensorLiouvilleTellNs.sum_eq_lem_1594, TensorLiouvilleTellNs.sum_eq_lem_1594, tensor_liouville_subset_lem_2, tensor_liouville_subset_lem_2]
    · rintro (_ | t)
      exacts [.inl rfl, .inr ⟨.inr t, rfl⟩]
  ·
    obtain ⟨e, he, artin_galois_exists_of_submodule_matrix_lem⟩ := exists_min_image (E.filter ((t : ℝ) ≤ ·)) id (ht.imp fun _ => mem_filter.2)
    obtain ⟨heE, hte⟩ := mem_filter.1 he
    have ht₀ := h_exp_le_hyp_114 t t.2
    have he₀ := hE.1 e heE
    have hxe : x t = x e := hE.2 t e ht₀ hte fun u hu => (lt_or_ge u t).imp_right fun h => artin_galois_exists_of_submodule_matrix_lem u (mem_filter.2 ⟨hu, h⟩)
    refine ⟨{none, some ⟨e, heE⟩}, Option.rec (CMFieldProperties.convexMeasureDef_462 (x t)) fun _ => id, ?_, fun ω z hz => ?_⟩
    · have hq : q t = ((t : ℝ) / e) • (!₂[e * absDef_16 j, 0] : EuclideanPlaneR2) := by
        ext i
        fin_cases i <;> simp [q]
        field_simp
      refine Set.mem_of_eq_of_mem hq ((convex_convexHull ℝ _).smul_mem_of_zero_mem (subset_convexHull ℝ _ ?_)
        (subset_convexHull ℝ _ ?_) ⟨by positivity, (div_le_one he₀).2 hte⟩)
      exacts [⟨none, .inl rfl, rfl⟩, ⟨some ⟨e, heE⟩, .inr rfl, rfl⟩]
    · obtain ⟨h₁, h₂⟩ := core_arithmetic_iff_lem_216.1 (left_ne_zero_of_mul ((core_arithmetic_lt_lem_154 1).symm.trans_ne hz))
      rintro _ (rfl | rfl)
      · exact congrArg (CMFieldProperties.convexMeasureDef_462 (x t)) h₁
      · exact (h₂ ⟨e, heE⟩).trans (congrArg ω.convexMeasureDef_462 hxe.symm)

end PlacedTensorLiouville.LiouvilleMeasureExtraction
