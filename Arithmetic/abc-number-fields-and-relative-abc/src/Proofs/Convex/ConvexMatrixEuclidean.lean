module

public import Proofs.Matrix.MatrixTendstoEventually5
public import Proofs.Matrix.MatrixEuclideanTendstoLe
import Proofs.Metric.DistNormExpLe
import Proofs.Finset.FinsetSum8

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65

variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat)

open Classical in
def aux_sym_340.aux_decl_346 (e : aux_sym_340 A) {Q : Type} [Fintype Q] (M : Q → Type) [∀ p, Fintype (M p)] (aux_sym_5829 : ∀ p, A → M p)
    (q : Q → AuxNs119) : aux_sym_340 A where
  L := e.L ⊕ Q
  X := Sum.rec e.X M
  h_step_24426 := Sum.rec e.h_step_24426 inferInstance
  T ω z := if ∀ p, z (.inr p) = aux_sym_5829 p ω then e.T ω fun l => z (.inl l) else 0
  d := Sum.elim e.d q
  wt := Sum.rec e.wt fun _ _ => 0
  aux_sym_6643 := e.aux_sym_6643

def aux_sym_340.AuxNs1515 (e' e : aux_sym_340 A) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (M : Q → Type) (_ : ∀ p, Fintype (M p)) (aux_sym_5829 : ∀ p, A → M p) (q : Q → AuxNs119),
    e'.aux_sym_7606 (e.aux_decl_346 M aux_sym_5829 q) ∧ ∀ p, ∃ (S : Set e.L) (r : ∀ l, e.X l → M p), q p ∈ convexHull ℝ (e.d '' S) ∧
      ∀ ω x, e.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = aux_sym_5829 p ω

def aux_sym_340.AuxNs6408 (R : ℝ) (e' e : aux_sym_340 A) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (q : Q → AuxNs119), (∀ p, ‖q p‖ ≤ R) ∧ e'.aux_sym_7606 (e.aux_decl_346 (fun _ => Unit) (fun _ _ => ()) q)

namespace aux_sym_340
section tell
variable {A B : Type} {Q : Type} [Fintype Q] {M : Q → Type} [∀ p, Fintype (M p)]

private theorem aux_eq_lem_5657 (e : aux_sym_340 A) (aux_sym_5829 : ∀ p, A → M p) (q : Q → AuxNs119) (ω z) :
    (e.aux_decl_346 M aux_sym_5829 q).T ω z = aux_sym_4076 (∀ p, z (.inr p) = aux_sym_5829 p ω) * e.T ω fun l => z (.inl l) := aux_eq_lem_3408 _

private theorem aux_eq_lem_15399 (e : aux_sym_340 A) (aux_sym_5829 : ∀ p, A → M p) (q : Q → AuxNs119) (z) :
    (e.aux_decl_346 M aux_sym_5829 q).aux_decl_350 z = e.aux_decl_350 fun l => z (.inl l) := by
  refine congrArg (· + e.aux_sym_6643) ((Fintype.sum_sum_type fun l => (e.aux_decl_346 M aux_sym_5829 q).wt l (z l)).trans ?_)
  exact (congrArg _ sum_const_zero).trans (add_zero _)

private def aux_sym_5038 (e : aux_sym_340 A) (aux_sym_5829 : ∀ p, A → M p) (q : Q → AuxNs119) (ω : A) (y : ∀ l, e.X l) :
    ∀ l, (e.aux_decl_346 M aux_sym_5829 q).X l := Sum.rec y fun p => aux_sym_5829 p ω

private theorem aux_eq_lem_10015 (e : aux_sym_340 A) (aux_sym_5829 : ∀ p, A → M p) (q : Q → AuxNs119) (ω y) :
    (e.aux_decl_346 M aux_sym_5829 q).aux_decl_350 (aux_sym_5038 e aux_sym_5829 q ω y) = e.aux_decl_350 y := aux_eq_lem_15399 ..

private theorem AuxNs4866.aux_decl_346 {P : A → Type} [∀ ω, Fintype (P ω)] {e : aux_sym_340 A} {n c} (h : e.AuxNs4866 (P := P) n c)
    (aux_sym_5829 : ∀ p, A → M p) (q : Q → AuxNs119) :
    (e.aux_decl_346 M aux_sym_5829 q).AuxNs4866 (fun ω y => aux_sym_5038 e aux_sym_5829 q ω (n ω y)) c := fun ω x => by
  refine (aux_eq_lem_5657 ..).trans ((congrArg _ (h ..)).trans ((mul_sum ..).trans ?_))
  refine sum_congr rfl fun y _ => (mul_assoc ..).symm.trans (congrArg (· * _) ?_)
  refine (aux_eq_lem_3210 _ _).symm.trans (congrArg aux_sym_4076 (propext ⟨fun H => funext ?_, ?_⟩))
  · rintro (l | p)
    exacts [congrFun H.2 l, H.1 p]
  · rintro rfl
    exact ⟨fun _ => rfl, rfl⟩

private theorem aux_lem_13143 (e : aux_sym_340 A) (aux_sym_5829 : ∀ p, A → M p) (q : Q → AuxNs119) : e.aux_sym_7606 (e.aux_decl_346 M aux_sym_5829 q) :=
  ((AuxNs4866.self e).aux_decl_367 ((AuxNs4866.self e).aux_decl_346 aux_sym_5829 q) (fun l _ _ _ _ h => h (.inl l) rfl)
    fun _ _ => (aux_eq_lem_10015 ..).ge).aux_sym_4418 fun l => .inr ⟨.inl l, rfl⟩

private theorem aux_lem_26157 {Q' : Type} [Fintype Q'] {M' : Q' → Type} [∀ p, Fintype (M' p)] (e : aux_sym_340 A) (f : aux_sym_340 B)
    (aux_sym_5829 : ∀ p, A → M p) (q : Q → AuxNs119) (aux_sym_10838 : ∀ p, B → M' p) (q' : Q' → AuxNs119) {N : Q ⊕ Q' → Type} {_ : ∀ p, Fintype (N p)}
    (lb : ∀ p, A × B → N p) (h : ∀ p ω ω', lb (.inl p) ω = lb (.inl p) ω' → aux_sym_5829 p ω.1 = aux_sym_5829 p ω'.1)
    (h' : ∀ p ω ω', lb (.inr p) ω = lb (.inr p) ω' → aux_sym_10838 p ω.2 = aux_sym_10838 p ω'.2) :
    ((e.aux_decl_346 M aux_sym_5829 q).mul (f.aux_decl_346 M' aux_sym_10838 q')).aux_sym_7606 ((e.mul f).aux_decl_346 N lb (Sum.elim q q')) := by
  refine ((((AuxNs4866.self e).aux_decl_346 aux_sym_5829 q).mul ((AuxNs4866.self f).aux_decl_346 aux_sym_10838 q')).aux_decl_367
    (((AuxNs4866.self e).mul (AuxNs4866.self f)).aux_decl_346 lb _) ?_ fun ω y => le_of_eq ?_).aux_sym_4418 ?_
  · rintro ((l | p) | (l | p)) ω y ω' y' H
    exacts [H (.inl (.inl l)) rfl, h p ω ω' (H (.inr (.inl p)) rfl), H (.inl (.inr l)) rfl,
      h' p ω ω' (H (.inr (.inr p)) rfl)]
  · rw [aux_eq_lem_2158, aux_eq_lem_10015, aux_eq_lem_10015, aux_eq_lem_10015, aux_eq_lem_2158]
  · rintro ((l | p) | (l | p))
    exacts [.inr ⟨.inl (.inl l), rfl⟩, .inr ⟨.inr (.inl p), rfl⟩, .inr ⟨.inl (.inr l), rfl⟩,
      .inr ⟨.inr (.inr p), rfl⟩]

private theorem aux_lem_22674 (a : ι → aux_sym_340 A) {Q : ι → Type} [∀ i, Fintype (Q i)] {M : ∀ i, Q i → Type}
    [∀ i p, Fintype (M i p)] (aux_sym_5829 : ∀ i p, A → M i p) (q : ∀ i, Q i → AuxNs119) {N : (Σ i, Q i) → Type}
    [∀ p, Fintype (N p)] (lb : ∀ p, ι × A → N p)
    (h : ∀ i p ω ω', lb ⟨i, p⟩ ω = lb ⟨i, p⟩ ω' → ω.1 = i → ω'.1 = i ∧ aux_sym_5829 i p ω.2 = aux_sym_5829 i p ω'.2) :
    (aux_sym_7739 fun i => (a i).aux_decl_346 (M i) (aux_sym_5829 i) (q i)).aux_sym_7606 ((aux_sym_7739 a).aux_decl_346 N lb fun p => q p.1 p.2) := by
  let a' := fun i => (a i).aux_decl_346 (M i) (aux_sym_5829 i) (q i)
  have aux_sym_6542 (i l j ω) (y : ∀ l, (a j).X l) :
      aux_sym_240 a' j (aux_sym_5038 (a j) (aux_sym_5829 j) (q j) ω y) (some ⟨i, .inl l⟩) = aux_sym_240 a j y (some ⟨i, l⟩) := by
    by_cases hj : i = j
    · subst hj
      exact (aux_sym_8029 (a := a') _ _).trans (aux_sym_8029 y l).symm
    · exact (aux_lem_28492 (a := a') _ hj _).trans (aux_lem_28492 y hj l).symm
  have new (i p ω) (y : ∀ l, (a i).X l) :
      aux_sym_240 a' i (aux_sym_5038 (a i) (aux_sym_5829 i) (q i) ω y) (some ⟨i, .inr p⟩) = some (aux_sym_5829 i p ω) := aux_sym_8029 (a := a') _ _
  refine ((AuxNs4866.aux_sym_7739 fun i => (AuxNs4866.self (a i)).aux_decl_346 (aux_sym_5829 i) (q i)).aux_decl_367
    ((AuxNs4866.aux_sym_7739 fun i => AuxNs4866.self (a i)).aux_decl_346 lb _) ?_ fun ω y => le_of_eq ?_).aux_sym_4418 ?_
  · rintro (_ | ⟨i, l | p⟩) ⟨j, ω⟩ y ⟨j', ω'⟩ y' H
    · exact H (.inl none) rfl
    · exact (aux_sym_6542 i l j ω y).trans ((H (.inl (some ⟨i, l⟩)) rfl).trans (aux_sym_6542 i l j' ω' y').symm)
    · have H' := H (.inr ⟨i, p⟩) rfl
      by_cases hj : j = i
      · obtain ⟨hj', e⟩ := h i p _ _ H' hj
        subst hj
        obtain rfl : j' = j := hj'
        exact (new _ p ω y).trans ((congrArg some e).trans (new _ p ω' y').symm)
      · have hj' : j' ≠ i := fun hj' => hj (h i p _ _ H'.symm hj').1
        exact (aux_lem_28492 (a := a') _ (Ne.symm hj) _).trans (aux_lem_28492 (a := a') _ hj'.symm _).symm
  · exact (aux_eq_lem_4136 (a := a') _).trans ((aux_eq_lem_10015 ..).trans ((aux_eq_lem_10015 ..).trans (aux_eq_lem_4136 y)).symm)
  · rintro (_ | ⟨i, l | p⟩)
    exacts [.inl rfl, .inr ⟨.inl (some ⟨i, l⟩), rfl⟩, .inr ⟨.inr ⟨i, p⟩, rfl⟩]

private theorem aux_ne_zero_lem_962 (e : aux_sym_340 A) {N : Type} [Nonempty N] (aux_sym_5829 : A → N) (S : Set e.L)
    (h : ∀ l ∈ S, ∃ r : e.X l → N, ∀ ω x, e.T ω x ≠ 0 → r (x l) = aux_sym_5829 ω) :
    ∃ r : ∀ l, e.X l → N, ∀ ω x, e.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = aux_sym_5829 ω := by
  have h' (l) : ∃ r : e.X l → N, l ∈ S → ∀ ω x, e.T ω x ≠ 0 → r (x l) = aux_sym_5829 ω := by
    by_cases hl : l ∈ S
    · exact (h l hl).imp fun _ hr _ => hr
    · exact ⟨fun _ => Classical.arbitrary N, fun hl' => absurd hl' hl⟩
  choose r hr using h'
  exact ⟨r, fun ω x hx l hl => hr l hl ω x hx⟩
end tell
end aux_sym_340

section
set_option linter.unusedSectionVars false
theorem aux_sym_340.aux_sym_7606.aux_lem_13947 {e e' : aux_sym_340 A} (h : e'.aux_sym_7606 e) : e'.AuxNs1515 e :=
  ⟨Empty, inferInstance, fun _ => Unit, inferInstance, fun _ _ => (), Empty.elim, h.trans (aux_sym_340.aux_lem_13143 ..),
    fun p => p.elim⟩
theorem aux_sym_340.aux_sym_7606.aux_lem_23506 {e e' : aux_sym_340 A} (h : e'.aux_sym_7606 e) (R : ℝ) : e'.AuxNs6408 R e :=
  ⟨Empty, inferInstance, Empty.elim, fun p => p.elim, h.trans (aux_sym_340.aux_lem_13143 ..)⟩
theorem aux_sym_340.AuxNs1515.up {e e' : aux_sym_340 A} (h : e'.AuxNs1515 e) (c : ℝ) : (e'.up c).AuxNs1515 (e.up c) :=
  let ⟨Q, _, M, _, aux_sym_5829, q, h, hq⟩ := h
  ⟨Q, _, M, _, aux_sym_5829, q, h.up le_rfl, hq⟩
theorem aux_sym_340.AuxNs6408.up {R : ℝ} {e e' : aux_sym_340 A} (h : e'.AuxNs6408 R e) (c : ℝ) : (e'.up c).AuxNs6408 R (e.up c) :=
  let ⟨Q, _, q, hq, h⟩ := h
  ⟨Q, _, q, hq, h.up le_rfl⟩
theorem aux_sym_340.AuxNs1515.mul {e e' : aux_sym_340 A} {f f' : aux_sym_340 B} (h : e'.AuxNs1515 e) (h' : f'.AuxNs1515 f) :
    (e'.mul f').AuxNs1515 (e.mul f) := by
  obtain ⟨Q, _, M, _, aux_sym_5829, q, h, hq⟩ := h
  obtain ⟨Q', _, M', _, aux_sym_10838, q', h', hq'⟩ := h'
  let N : Q ⊕ Q' → Type := Sum.rec (fun p => Option (M p)) fun p => Option (M' p)
  let fin : ∀ p, Fintype (N p) := Sum.rec (fun _ => inferInstanceAs (Fintype (Option _)))
    fun _ => inferInstanceAs (Fintype (Option _))
  let lb : ∀ p, A × B → N p := Sum.rec (fun p ω => some (aux_sym_5829 p ω.1)) fun p ω => some (aux_sym_10838 p ω.2)
  refine ⟨_, inferInstance, N, fin, lb, Sum.elim q q', (h.mul h').trans (aux_sym_340.aux_lem_26157 e f aux_sym_5829 q aux_sym_10838 q' lb
    (fun _ _ _ => Option.some.inj) fun _ _ _ => Option.some.inj), ?_⟩
  rintro (p | p)
  · obtain ⟨S, r, hS, hr⟩ := hq p
    refine ⟨Sum.inl '' S, Sum.rec (fun l x => some (r l x)) fun _ _ => none,
      (Set.image_image (aux_sym_340.mul _ _).d _ S).symm ▸ hS, ?_⟩
    rintro ω x hx _ ⟨l, hl, rfl⟩
    exact congrArg some (hr _ _ (left_ne_zero_of_mul hx) l hl)
  · obtain ⟨S, r, hS, hr⟩ := hq' p
    refine ⟨Sum.inr '' S, Sum.rec (fun _ _ => none) fun l x => some (r l x),
      (Set.image_image (aux_sym_340.mul _ _).d _ S).symm ▸ hS, ?_⟩
    rintro ω x hx _ ⟨l, hl, rfl⟩
    exact congrArg some (hr _ _ (right_ne_zero_of_mul hx) l hl)
theorem aux_sym_340.AuxNs6408.mul {R : ℝ} {e e' : aux_sym_340 A} {f f' : aux_sym_340 B} (h : e'.AuxNs6408 R e) (h' : f'.AuxNs6408 R f) :
    (e'.mul f').AuxNs6408 R (e.mul f) := by
  obtain ⟨Q, _, q, hq, h⟩ := h
  obtain ⟨Q', _, q', hq', h'⟩ := h'
  exact ⟨Q ⊕ Q', inferInstance, Sum.elim q q', Sum.rec hq hq', (h.mul h').trans
    (aux_sym_340.aux_lem_26157 e f _ _ _ _ _ (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl)⟩

open Classical in
private theorem aux_sym_340.aux_lem_1114 {a a' : ι → aux_sym_340 A} (h : ∀ i, (a' i).AuxNs1515 (a i)) : (aux_sym_7739 a').AuxNs1515 (aux_sym_7739 a) := by
  choose Q _ M _ aux_sym_5829 q h S r hS hr using h
  let lb (p : Σ i, Q i) (ω : ι × A) : Option (M p.1 p.2) := if ω.1 = p.1 then some (aux_sym_5829 p.1 p.2 ω.2) else none
  refine ⟨_, inferInstance, _, inferInstance, lb, fun p => q p.1 p.2, (aux_lem_32173 h).trans
    (aux_lem_22674 a aux_sym_5829 q lb fun i p ω ω' e hω => ?_), fun ⟨i, p⟩ => ?_⟩
  · have e' : some (aux_sym_5829 i p ω.2) = lb ⟨i, p⟩ ω' := (ite_eq_left hω).symm.trans e
    have h_step_22505 : ω'.1 = i := not_not.1 fun h_step_22505 => by cases e'.trans (ite_eq_right h_step_22505)
    exact ⟨h_step_22505, Option.some.inj (e'.trans (ite_eq_left h_step_22505))⟩
  · obtain ⟨r', hr'⟩ := aux_ne_zero_lem_962 (aux_sym_7739 a) (lb ⟨i, p⟩) ((fun l => some ⟨i, l⟩) '' S i p) (by
      rintro _ ⟨l, hl, rfl⟩
      refine ⟨Option.map (r i p l), fun ⟨j, ω⟩ x hx => ?_⟩
      obtain ⟨y, rfl⟩ := aux_lem_17536 hx
      by_cases hj : j = i
      · subst hj
        rw [aux_eq_lem_16313] at hx
        exact (congrArg _ (aux_sym_8029 y l)).trans ((congrArg some (hr j p ω y hx l hl)).trans (ite_eq_left rfl).symm)
      · exact (congrArg _ (aux_lem_28492 y (Ne.symm hj) l)).trans (ite_eq_right hj).symm)
    exact ⟨_, r', (Set.image_image ..).symm ▸ hS i p, hr'⟩
end

section link
variable {F} {s G : ℝ} (hG : 0 < G) (t : aux_sym_340 B) (u : aux_sym_340 A) (k : B → A → ℚ)
include hG

private theorem exp_log_le_lem_112 {M Q : Type} [Fintype M] [Fintype Q] (aux_sym_5829 : A → M) (q : Q → AuxNs119) {S : Set u.L}
    {l₀ : u.L} (h₀ : l₀ ∈ S) (r : ∀ l, u.X l → M) (hr : ∀ ω x, u.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = aux_sym_5829 ω) {δ : ℝ}
    (hδ : aux_sym_8658 (u.d '' S ∪ Set.range q) ≤ aux_sym_8658 (u.d '' S) + δ) :
    (aux_sym_307 s t (u.aux_decl_346 (fun _ => M) (fun _ => aux_sym_5829) q) k).ex F G ≤
      (aux_sym_307 s t u k).ex F G * Real.exp (δ * Real.log (Fintype.card M) / G) := by
  classical
  rcases isEmpty_or_nonempty A with hA | ⟨⟨h_step_36316⟩⟩
  · rw [aux_sym_10314.aux_eq_zero_lem_130 F G (funext fun z => sum_eq_zero fun _ _ => sum_of_isEmpty _)]
    exact mul_nonneg (aux_sym_10314.aux_le_lem_863 ..) (Real.exp_pos _).le
  let a := aux_sym_307 s t u k
  let S' : Finset a.V := univ.filter fun v => v ∈ Sum.inr '' S
  let c : ∀ v, a.X v → M := Sum.rec (fun _ _ => aux_sym_5829 h_step_36316) r
  have hc : a.finsetDef_282 S' c := fun z hz => by
    obtain ⟨β, -, hβ⟩ := exists_ne_zero_of_sum_ne_zero hz
    obtain ⟨α, -, hα⟩ := exists_ne_zero_of_sum_ne_zero hβ
    have aux_sym_6589 : ∀ v ∈ S', c v (z v) = aux_sym_5829 α := fun v aux_sym_6589 => by
      obtain ⟨l, hl, rfl⟩ := (mem_filter.1 aux_sym_6589).2
      exact hr α _ (right_ne_zero_of_mul hα) l hl
    exact fun v h w h' => (aux_sym_6589 v h).trans (aux_sym_6589 w h').symm
  have hS' : Set.range (fun v : S' => a.y v) = u.d '' S := by
    ext p
    refine ⟨?_, fun ⟨l, hl, e⟩ => ⟨⟨.inr l, mem_filter.2 ⟨mem_univ _, l, hl, rfl⟩⟩, e⟩⟩
    rintro ⟨⟨v, aux_sym_6589⟩, rfl⟩
    obtain ⟨l, hl, rfl⟩ := (mem_filter.1 aux_sym_6589).2
    exact ⟨l, hl, rfl⟩
  have h₁ : (aux_sym_307 s t (u.aux_decl_346 (fun _ => M) (fun _ => aux_sym_5829) q) k).aux_sym_7606 (a.aux_sym_5038 (.inr l₀) (c (.inr l₀)) q) := by
    refine aux_sym_10314.aux_sym_7606.of_prod_lem (Sum.elim (Sum.map id .inl) fun p => .inr (.inr p)) ?_ (fun _ _ => 1)
      (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun z => ?_) fun z _ => ?_
    · rintro ((l | l) | p) <;> rfl
    · rw [prod_const_one, one_mul]
      refine Eq.symm ((aux_eq_lem_3408 _).trans ((mul_sum ..).trans (sum_congr rfl fun β _ => (mul_sum ..).trans
        (sum_congr rfl fun α _ => (mul_left_comm ..).trans (congrArg _ (Eq.trans ?_ (aux_sym_340.aux_eq_lem_5657 ..).symm))))))
      by_cases hα : u.T α (fun l => z (.inr (.inl l))) = 0
      · exact (mul_eq_zero_of_right _ hα).trans (mul_eq_zero_of_right _ hα).symm
      · exact congrArg (fun m => aux_sym_4076 (∀ p, z (.inr (.inr p)) = m) * _) (hr α _ hα l₀ h₀)
    · refine ((aux_eq_lem_432 ..).trans (Eq.symm ((aux_sym_10314.aux_eq_lem_10015 ..).trans ((aux_eq_lem_432 ..).trans ?_)))).le
      exact congrArg₂ (· + ·) rfl (aux_sym_340.aux_eq_lem_15399 u (fun _ => aux_sym_5829) q fun l => z (.inr l)).symm
  refine (h₁.aux_lem_7908 F hG).trans ((aux_sym_10314.exp_log_le_of_finset_lem_3 F a S' c hc (mem_filter.2 ⟨mem_univ _, l₀, h₀, rfl⟩) q hG).trans ?_)
  rw [aux_eq_lem_11216, aux_eq_lem_11216, Set.Sum.elim_range, hS']
  have h₂ := aux_sym_10314.aux_le_lem_863 F G a
  have h₃ := Real.log_natCast_nonneg (Fintype.card M)
  gcongr
  linarith

private theorem aux_le_lem_4031 {u' : aux_sym_340 A} (h : u'.AuxNs1515 u) : (aux_sym_307 s t u' k).ex F G ≤ (aux_sym_307 s t u k).ex F G := by
  classical
  obtain ⟨Q, _, M, _, aux_sym_5829, q, h, hq⟩ := h
  refine ((aux_lem_6026 (aux_sym_340.aux_sym_7606.aux_sym_169 t) h k).aux_lem_7908 F hG).trans ?_
  rcases isEmpty_or_nonempty A with hA | ⟨⟨h_step_36316⟩⟩
  · rw [aux_sym_10314.aux_eq_zero_lem_130 F G (funext fun z => sum_eq_zero fun _ _ => sum_of_isEmpty _)]
    exact aux_sym_10314.aux_le_lem_863 ..
  suffices H : ∀ D : Finset Q, (aux_sym_307 s t (u.aux_decl_346 M (D.piecewise aux_sym_5829 fun p _ => aux_sym_5829 p h_step_36316) q) k).ex F G ≤
      (aux_sym_307 s t u k).ex F G by simpa using H univ
  intro D
  induction D using Finset.induction_on with
  | empty =>
    refine (aux_lem_33094 (aux_sym_340.Loc.aux_sym_169 t) (((aux_sym_340.AuxNs4866.self u).aux_decl_346 _ q).aux_decl_367 (aux_sym_340.AuxNs4866.self u) ?_
      fun _ _ => (aux_sym_340.aux_eq_lem_10015 ..).le) k).aux_sym_4418.aux_lem_7908 F hG
    rintro (l | p) ω y ω' y' H
    exacts [H l rfl, rfl]
  | insert p D hp ih =>
    obtain ⟨S, r, hS, hr⟩ := hq p
    obtain ⟨_, l₀, h₀, -⟩ : (u.d '' S).Nonempty := convexHull_nonempty_iff.1 ⟨_, hS⟩
    let lb := D.piecewise aux_sym_5829 fun p _ => aux_sym_5829 p h_step_36316
    have aux_sym_7917 : Bornology.IsBounded (u.d '' S) := (S.toFinite.image _).isBounded
    have h₁ := exp_log_le_lem_112 (F := F) (s := s) hG t (u.aux_decl_346 M lb q) k (aux_sym_5829 p) (fun _ : Unit => q p)
      (S := Sum.inl '' S) ⟨l₀, h₀, rfl⟩ (Sum.rec r fun _ _ => aux_sym_5829 p h_step_36316) (δ := 0) (by
        rintro ω x hx _ ⟨l, hl, rfl⟩
        exact hr ω _ (right_ne_zero_of_mul ((aux_sym_340.aux_eq_lem_5657 ..).symm.trans_ne hx)) l hl) (by
        rw [add_zero, show (u.aux_decl_346 M lb q).d '' (Sum.inl '' S) = u.d '' S from Set.image_image ..,
          ← convex_eq_lem_2 aux_sym_7917]
        exact aux_le_lem_2406 (Set.union_subset (subset_convexHull ..) (Set.range_subset_iff.2 fun _ => hS))
          (isBounded_convexHull.2 aux_sym_7917))
    rw [zero_mul, zero_div, Real.exp_zero, mul_one] at h₁
    refine le_trans ((aux_lem_33094 (aux_sym_340.Loc.aux_sym_169 t) (((aux_sym_340.AuxNs4866.self u).aux_decl_346 _ q).aux_decl_367
      (((aux_sym_340.AuxNs4866.self u).aux_decl_346 lb q).aux_decl_346 _ _) ?_ fun _ _ => le_of_eq ?_) k).aux_sym_4418.aux_lem_7908 F hG) (h₁.trans ih)
    · rintro (l | p') ω y ω' y' H
      · exact H (.inl (.inl l)) rfl
      · change (insert p D).piecewise aux_sym_5829 (fun p _ => aux_sym_5829 p h_step_36316) p' ω =
          (insert p D).piecewise aux_sym_5829 (fun p _ => aux_sym_5829 p h_step_36316) p' ω'
        by_cases hp' : p' = p
        · subst hp'
          rw [piecewise_insert_self]
          exact H (.inr ()) rfl
        · rw [piecewise_insert_of_ne _ _ _ hp']
          exact H (.inl (.inr p')) rfl
    · rw [aux_sym_340.aux_eq_lem_10015, aux_sym_340.aux_eq_lem_10015, aux_sym_340.aux_eq_lem_10015]

private theorem exp_log_le_lem_117 {R : ℝ} (hR : 0 ≤ R) {a a' : ι → aux_sym_340 A} (h : ∀ i, (a' i).AuxNs6408 R (a i))
    (k : B → ι × A → ℚ) : (aux_sym_307 s t (aux_sym_340.aux_sym_7739 a') k).ex F G ≤
      (aux_sym_307 s t (aux_sym_340.aux_sym_7739 a) k).ex F G * Real.exp (7 * R * Real.log (Fintype.card ι) / G) := by
  choose Q _ q hq h using h
  refine ((aux_lem_6026 (aux_sym_340.aux_sym_7606.aux_sym_169 t) ((aux_sym_340.aux_lem_32173 h).trans (aux_sym_340.aux_lem_22674 a _ q (N := fun _ => ι)
    (fun _ => Prod.fst) fun i p ω ω' e hω => ⟨e.symm.trans hω, rfl⟩)) k).aux_lem_7908 F hG).trans ?_
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [aux_sym_10314.aux_eq_zero_lem_130 F G (funext fun z => sum_eq_zero fun _ _ => sum_of_isEmpty _)]
    exact mul_nonneg (aux_sym_10314.aux_le_lem_863 ..) (Real.exp_pos _).le
  refine exp_log_le_lem_112 hG t (aux_sym_340.aux_sym_7739 a) k Prod.fst _ (S := {none}) rfl
    (Option.rec id fun _ _ => Classical.arbitrary ι) ?_ ?_
  · rintro ω x hx _ rfl
    exact not_not.1 (mt aux_sym_340.aux_eq_zero_lem_1158 hx)
  · refine (le_of_dist_lem_14 (Set.toFinite _).isBounded hR ?_).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (Real.pi_le_four.trans (by norm_num)) hR) _)
    rintro _ (hp | ⟨p, rfl⟩)
    · exact ⟨_, hp, (dist_self _).trans_le hR⟩
    · exact ⟨0, ⟨none, rfl, rfl⟩, (dist_zero_right _).trans_le (hq p.1 p.2)⟩
end link

theorem le_of_matrix_lem_90 {s G : ℝ} (hG : 0 < G) {b b' : κ → aux_sym_340 A} {a a' : ι → aux_sym_340 A} (hb : ∀ k, (b' k).AuxNs1515 (b k))
    (ha : ∀ i, (a' i).AuxNs1515 (a i)) (m : Matrix κ ι ℚ) : (aux_sym_5631 s b' a' m).ex F G ≤ (aux_sym_5631 s b a m).ex F G := by
  rw [aux_sym_5631, aux_sym_5631, aux_sym_10314.aux_eq_lem_1656, aux_sym_10314.aux_eq_lem_1656]
  refine mul_le_mul_of_nonneg_left ((aux_le_lem_4031 hG _ _ _ (aux_sym_340.aux_lem_1114 ha)).trans ?_) (Real.exp_pos _).le
  rw [aux_eq_lem_13785, aux_eq_lem_13785 F G s (aux_sym_340.aux_sym_7739 b)]
  exact aux_le_lem_4031 hG _ _ _ (aux_sym_340.aux_lem_1114 hb)

theorem exp_log_le_of_matrix_lem_7 {s G R : ℝ} (hG : 0 < G) (hR : 0 ≤ R) {b b' : κ → aux_sym_340 A} {a a' : ι → aux_sym_340 A}
    (hb : ∀ k, (b' k).AuxNs6408 R (b k)) (ha : ∀ i, (a' i).AuxNs6408 R (a i)) (m : Matrix κ ι ℚ) :
    (aux_sym_5631 s b' a' m).ex F G ≤ (aux_sym_5631 s b a m).ex F G *
      Real.exp (7 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ)) / G) := by
  rw [aux_sym_5631, aux_sym_5631, aux_sym_10314.aux_eq_lem_1656, aux_sym_10314.aux_eq_lem_1656, mul_assoc, add_comm (Real.log _), mul_add, add_div, Real.exp_add,
    ← mul_assoc (aux_sym_10314.ex ..)]
  refine mul_le_mul_of_nonneg_left ((exp_log_le_lem_117 hG _ hR ha _).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)) (Real.exp_pos _).le
  rw [aux_eq_lem_13785, aux_eq_lem_13785 F G s (aux_sym_340.aux_sym_7739 b)]
  exact exp_log_le_lem_117 hG _ hR hb _

variable {I : Finset auxDef_9505} {j : ℕ} {x : aux_sym_1917 auxDef_9505} {E E' : Finset ℝ}

private def finsetOptionDef_15 (x : aux_sym_1917 auxDef_9505) (E : Finset ℝ) (ω : aux_sym_8238 I j) : ∀ l, (aux_sym_10393 I j x E).X l :=
  Option.rec ω fun e => ω.aux_sym_5829 (x e)

private theorem of_finset_lem_95 (x : aux_sym_1917 auxDef_9505) (E : Finset ℝ) :
    (aux_sym_10393 I j x E).AuxNs4866 (fun ω (_ : Unit) => finsetOptionDef_15 x E ω) fun _ _ => 1 := fun ω z => by
  rw [Fintype.sum_unique]
  refine (aux_eq_lem_3408 1).trans (congrArg (aux_sym_4076 · * 1) (propext ⟨fun H => funext ?_, ?_⟩))
  · rintro (_ | e)
    exacts [H.1, H.2 e]
  · rintro rfl
    exact ⟨rfl, fun _ => rfl⟩

private theorem aux_eq_lem_2630 (z) : (aux_sym_10393 I j x E).aux_decl_350 z = -integralFinsetDef_2 x I j :=
  (congrArg (· + _) sum_const_zero).trans (zero_add _)

theorem aux_lem_21051 (h : E ⊆ E') : (aux_sym_10393 I j x E).aux_sym_7606 (aux_sym_10393 I j x E') := by
  refine ((of_finset_lem_95 x E).aux_decl_367 (of_finset_lem_95 x E') ?_ fun _ _ => ((aux_eq_lem_2630 _).trans (aux_eq_lem_2630 _).symm).le).aux_sym_4418 ?_
  · rintro (_ | e) ω _ ω' _ H
    exacts [H none rfl, H (some ⟨e, h e.2⟩) rfl]
  · rintro (_ | e)
    exacts [.inl rfl, .inr ⟨some ⟨e, h e.2⟩, rfl⟩]

private theorem aux_eq_lem_14062 (hx : x.AuxNs392) (hE : AuxNs6574 x E) {t : ℝ} (ht : 0 < t) (h : ∀ e ∈ E, e < t) :
    x t = ⊤ := by
  obtain ⟨_, hx⟩ := hx
  obtain ⟨u, hu⟩ := hx.high
  rcases le_total u t with hut | hut
  · exact top_le_iff.1 (hu.ge.trans (hx.mono hut))
  · exact (hE.2 t u ht hut fun e he => .inl (h e he)).trans hu

theorem aux_exists_lem_275 (hx : x.AuxNs392) (hE : AuxNs6574 x E) (h_step_42058 : ∀ e ∈ E', 0 < e) {R : ℝ} (hR : ∀ e ∈ E', e * aux_sym_197 j ≤ R) :
    ∃ e, (aux_sym_10393 I j x E').AuxNs6408 R e ∧ e.AuxNs1515 (aux_sym_10393 I j x E) := by
  classical
  let Q := {t : E' // ∃ e ∈ E, (t : ℝ) ≤ e}
  let aux_sym_5829 (t : Q) (ω : aux_sym_8238 I j) : AuxNs1832 I j := ω.aux_sym_5829 (x t.1)
  let q (t : E') : AuxNs119 := !₂[t * aux_sym_197 j, 0]
  refine ⟨(aux_sym_10393 I j x E).aux_decl_346 (fun _ => AuxNs1832 I j) aux_sym_5829 fun t => q t.1, ⟨E', inferInstance, q, fun t => ?_, ?_⟩,
    Q, inferInstance, _, inferInstance, aux_sym_5829, _, aux_sym_340.aux_sym_7606.aux_sym_169 _, fun ⟨t, ht⟩ => ?_⟩
  · have h : 0 ≤ (t : ℝ) * aux_sym_197 j := mul_nonneg (h_step_42058 t t.2).le (Real.sqrt_nonneg _)
    simpa [q, EuclideanSpace.norm_eq, Real.sqrt_sq h] using hR t t.2
  · refine ((of_finset_lem_95 x E').aux_decl_367 (((of_finset_lem_95 x E).aux_decl_346 _ _).aux_decl_346 _ q) ?_ fun _ _ => le_of_eq ?_).aux_sym_4418 ?_
    · rintro (_ | t) ω _ ω' _ H
      · exact H (.inl (.inl none)) rfl
      by_cases ht : ∃ e ∈ E, (t : ℝ) ≤ e
      · exact H (.inl (.inr ⟨t, ht⟩)) rfl
      · change ω.aux_sym_5829 (x t) = ω'.aux_sym_5829 (x t)
        rw [aux_eq_lem_14062 hx hE (h_step_42058 t t.2) fun e he => lt_of_not_ge fun h => ht ⟨e, he, h⟩]
        exact funext fun i => filter_congr fun _ _ => iff_of_true trivial trivial
    · rw [aux_sym_340.aux_eq_lem_10015, aux_sym_340.aux_eq_lem_10015, aux_eq_lem_2630, aux_eq_lem_2630]
    · rintro (_ | t)
      exacts [.inl rfl, .inr ⟨.inr t, rfl⟩]
  ·
    obtain ⟨e, he, aux_sym_2099⟩ := exists_min_image (E.filter ((t : ℝ) ≤ ·)) id (ht.imp fun _ => mem_filter.2)
    obtain ⟨heE, hte⟩ := mem_filter.1 he
    have ht₀ := h_step_42058 t t.2
    have he₀ := hE.1 e heE
    have hxe : x t = x e := hE.2 t e ht₀ hte fun u hu => (lt_or_ge u t).imp_right fun h => aux_sym_2099 u (mem_filter.2 ⟨hu, h⟩)
    refine ⟨{none, some ⟨e, heE⟩}, Option.rec (aux_sym_8238.aux_sym_5829 (x t)) fun _ => id, ?_, fun ω z hz => ?_⟩
    · have hq : q t = ((t : ℝ) / e) • (!₂[e * aux_sym_197 j, 0] : AuxNs119) := by
        ext i
        fin_cases i <;> simp [q]
        field_simp
      refine Set.mem_of_eq_of_mem hq ((convex_convexHull ℝ _).smul_mem_of_zero_mem (subset_convexHull ℝ _ ?_)
        (subset_convexHull ℝ _ ?_) ⟨by positivity, (div_le_one he₀).2 hte⟩)
      exacts [⟨none, .inl rfl, rfl⟩, ⟨some ⟨e, heE⟩, .inr rfl, rfl⟩]
    · obtain ⟨h₁, h₂⟩ := aux_iff_lem_373.1 (left_ne_zero_of_mul ((aux_eq_lem_3408 1).symm.trans_ne hz))
      rintro _ (rfl | rfl)
      · exact congrArg (aux_sym_8238.aux_sym_5829 (x t)) h₁
      · exact (h₂ ⟨e, heE⟩).trans (congrArg ω.aux_sym_5829 hxe.symm)

end aux_sym_4249.AuxNs65
