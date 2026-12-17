module

public import Proofs.Matrix.MatrixTendstoEventually13
public import Proofs.Matrix.MatrixEuclideanTendstoLe3
import Proofs.Metric.DistNormExpLe2
import Proofs.Finset.FinsetSum33

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65

variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat)

open Classical in
def aux_sym_340.aux_decl_346 (e : aux_sym_340 A) {Q : Type} [Fintype Q] (M : Q → Type) [∀ p, Fintype (M p)]
    (aux_sym_5829 : ∀ p, A → M p)
    (q : Q → AuxNs119) : aux_sym_340 A where
  L := e.L ⊕ Q
  X := Sum.rec e.X M
  h_step_24426 := Sum.rec e.h_step_24426 inferInstance
  T ω z := if ∀ p, z (.inr p) = aux_sym_5829 p ω then e.T ω fun l => z (.inl l) else 0
  d := Sum.elim e.d q
  wt := Sum.rec e.wt fun _ _ => 0
  aux_sym_6643 := e.aux_sym_6643

def aux_sym_340.AuxNs1515 (e' e : aux_sym_340 A) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (M : Q → Type) (_ : ∀ p, Fintype (M p)) (aux_sym_5829 : ∀ p, A → M p)
      (q : Q → AuxNs119),
    e'.aux_sym_7606 (e.aux_decl_346 M aux_sym_5829 q) ∧ ∀ p, ∃ (S : Set e.L) (r : ∀ l, e.X l → M p), q p ∈ convexHull ℝ
        (e.d '' S) ∧
      ∀ ω x, e.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = aux_sym_5829 p ω

def aux_sym_340.AuxNs6408 (R : ℝ) (e' e : aux_sym_340 A) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (q : Q → AuxNs119), (∀ p, ‖q p‖ ≤ R) ∧ e'.aux_sym_7606 (e.aux_decl_346 (fun _ => Unit)
      (fun _ _ => ()) q)

namespace aux_sym_340
section tell
variable {A B : Type} {Q : Type} [Fintype Q] {M : Q → Type} [∀ p, Fintype (M p)]

private theorem aux_eq_lem_5657 (e : aux_sym_340 A) (aux_sym_5829 : ∀ p, A → M p) (q : Q → AuxNs119) (ω z) :
    (e.aux_decl_346 M aux_sym_5829 q).T ω z = aux_sym_4076 (∀ p, z (.inr p) = aux_sym_5829 p ω) * e.T ω fun l => z (.inl l) :=
  aux_eq_lem_3408 _

private theorem aux_eq_lem_15399 (e : aux_sym_340 A) (aux_sym_5829 : ∀ p, A → M p) (q : Q → AuxNs119) (z) :
    (e.aux_decl_346 M aux_sym_5829 q).aux_decl_350 z = e.aux_decl_350 fun l => z (.inl l) := by
  show ∑ l : e.L ⊕ Q, _ + _ = _
  rw [Fintype.sum_sum_type]
  simp [aux_decl_350, aux_sym_340.aux_decl_346]

private def aux_sym_5038 (e : aux_sym_340 A) (aux_sym_5829 : ∀ p, A → M p) (q : Q → AuxNs119) (ω : A) (y : ∀ l, e.X l) :
    ∀ l, (e.aux_decl_346 M aux_sym_5829 q).X l := Sum.rec y fun p => aux_sym_5829 p ω

private theorem aux_eq_lem_10015 (e : aux_sym_340 A) (aux_sym_5829 : ∀ p, A → M p) (q : Q → AuxNs119) (ω y) :
    (e.aux_decl_346 M aux_sym_5829 q).aux_decl_350 (aux_sym_5038 e aux_sym_5829 q ω y) = e.aux_decl_350 y :=
  aux_eq_lem_15399 e aux_sym_5829 q _

private theorem AuxNs4866.aux_decl_346 {P : A → Type} [∀ ω, Fintype (P ω)] {e : aux_sym_340 A} {n c} (h : e.AuxNs4866
    (P := P) n c)
    (aux_sym_5829 : ∀ p, A → M p) (q : Q → AuxNs119) :
    (e.aux_decl_346 M aux_sym_5829 q).AuxNs4866 (fun ω y => aux_sym_5038 e aux_sym_5829 q ω (n ω y)) c := by
  intro ω z
  refine (aux_eq_lem_5657 e aux_sym_5829 q ω z).trans ((congrArg _ (h ω _)).trans ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← mul_assoc, ← aux_eq_lem_3210]
  congr 1
  refine congrArg aux_sym_4076 (propext ⟨fun ⟨h₁, h₂⟩ => funext fun l => ?_, ?_⟩)
  · rcases l with l | p'
    exacts [congrFun h₂ l, h₁ p']
  · rintro rfl
    exact ⟨fun _ => rfl, rfl⟩

private theorem aux_lem_13143 (e : aux_sym_340 A) (aux_sym_5829 : ∀ p, A → M p) (q : Q → AuxNs119) : e.aux_sym_7606 (e.aux_decl_346 M aux_sym_5829 q) :=
  ((AuxNs4866.self e).aux_decl_367 ((AuxNs4866.self e).aux_decl_346 aux_sym_5829 q) (fun l _ _ _ _ h => h (.inl l) rfl)
    fun ω y => (aux_eq_lem_10015 e aux_sym_5829 q ω y).ge).aux_sym_4418 fun l => .inr ⟨.inl l, rfl⟩

private theorem aux_lem_26157 {Q' : Type} [Fintype Q'] {M' : Q' → Type} [∀ p, Fintype (M' p)]
    (e : aux_sym_340 A) (f : aux_sym_340 B)
    (aux_sym_5829 : ∀ p, A → M p) (q : Q → AuxNs119) (aux_sym_10838 : ∀ p, B → M' p) (q' : Q' → AuxNs119) {N : Q ⊕ Q' → Type}
        {_ : ∀ p, Fintype (N p)}
    (lb : ∀ p, A × B → N p) (h : ∀ p ω ω', lb (.inl p) ω = lb (.inl p) ω' → aux_sym_5829 p ω.1 = aux_sym_5829 p ω'.1)
    (h' : ∀ p ω ω', lb (.inr p) ω = lb (.inr p) ω' → aux_sym_10838 p ω.2 = aux_sym_10838 p ω'.2) :
    ((e.aux_decl_346 M aux_sym_5829 q).mul (f.aux_decl_346 M' aux_sym_10838 q')).aux_sym_7606 ((e.mul f).aux_decl_346 N lb (Sum.elim q q')) := by
  refine ((((AuxNs4866.self e).aux_decl_346 aux_sym_5829 q).mul ((AuxNs4866.self f).aux_decl_346 aux_sym_10838 q')).aux_decl_367
    (((AuxNs4866.self e).mul (AuxNs4866.self f)).aux_decl_346 lb _) ?_ fun ω y => le_of_eq ?_).aux_sym_4418 ?_
  · rintro ((l | p) | (l | p)) ω y ω' y' hd
    exacts [hd (.inl (.inl l)) rfl, h p ω ω' (hd (.inr (.inl p)) rfl), hd (.inl (.inr l)) rfl,
      h' p ω ω' (hd (.inr (.inr p)) rfl)]
  · simp only [aux_eq_lem_2158, aux_eq_lem_10015]
  · rintro ((l | p) | (l | p))
    exacts [.inr ⟨.inl (.inl l), rfl⟩, .inr ⟨.inr (.inl p), rfl⟩, .inr ⟨.inl (.inr l), rfl⟩,
      .inr ⟨.inr (.inr p), rfl⟩]

private theorem aux_lem_22674 (a : ι → aux_sym_340 A) {Q : ι → Type} [∀ i, Fintype (Q i)]
    {M : ∀ i, Q i → Type}
    [∀ i p, Fintype (M i p)] (aux_sym_5829 : ∀ i p, A → M i p) (q : ∀ i, Q i → AuxNs119) {N : (Σ i, Q i) → Type}
    [∀ p, Fintype (N p)] (lb : ∀ p, ι × A → N p)
    (h : ∀ i p ω ω', lb ⟨i, p⟩ ω = lb ⟨i, p⟩ ω' → ω.1 = i → ω'.1 = i ∧ aux_sym_5829 i p ω.2 = aux_sym_5829 i p ω'.2) :
    (aux_sym_7739 fun i => (a i).aux_decl_346 (M i) (aux_sym_5829 i) (q i)).aux_sym_7606 ((aux_sym_7739 a).aux_decl_346 N lb fun p => q p.1 p.2) := by
  refine ((AuxNs4866.aux_sym_7739 fun i => (AuxNs4866.self (a i)).aux_decl_346 (aux_sym_5829 i) (q i)).aux_decl_367
    ((AuxNs4866.aux_sym_7739 fun i => AuxNs4866.self (a i)).aux_decl_346 lb _) ?_ fun ω y => le_of_eq ?_).aux_sym_4418 ?_
  · let T i := (a i).aux_decl_346 (M i) (aux_sym_5829 i) (q i)
    rintro (_ | ⟨j, l | p⟩) ⟨i, ω⟩ y ⟨i', ω'⟩ y' hd
    · exact hd (.inl none) rfl
    · have key i y ω : aux_sym_240 T i (aux_sym_5038 (a i) (aux_sym_5829 i) (q i) ω y) (some ⟨j, .inl l⟩) = aux_sym_240 a i y (some
        ⟨j, l⟩) := by
        by_cases hj : j = i
        · subst hj
          exact (aux_sym_8029 (a := T) _ (.inl l : (T j).L)).trans (aux_sym_8029 _ l).symm
        · exact (aux_lem_28492 (a := T) _ hj (.inl l : (T j).L)).trans (aux_lem_28492 _ hj l).symm
      exact (key i y ω).trans ((hd (.inl (some ⟨j, l⟩)) rfl).trans (key i' y' ω').symm)
    · have he := hd (.inr ⟨j, p⟩) rfl
      by_cases hj : j = i
      · subst hj
        obtain ⟨rfl, h₂⟩ := h j p (j, ω) (i', ω') he rfl
        exact (aux_sym_8029 (a := T) _ (.inr p : (T _).L)).trans ((congrArg some h₂).trans
          (aux_sym_8029 (a := T) (aux_sym_5038 (a _) (aux_sym_5829 _) (q _) _ y') (.inr p : (T _).L)).symm)
      · by_cases hj' : j = i'
        · exact absurd (h j p (i', ω') (i, ω) he.symm hj'.symm).1 (Ne.symm hj)
        · exact (aux_lem_28492 (a := T) _ hj (.inr p : (T j).L)).trans (aux_lem_28492 (a := T) _ hj' (.inr p :
            (T j).L)).symm
  · simp only [aux_eq_lem_4136, aux_eq_lem_10015]
  · rintro (_ | ⟨j, l | p⟩)
    exacts [.inl rfl, .inr ⟨.inl (some ⟨j, l⟩), rfl⟩, .inr ⟨.inr ⟨j, p⟩, rfl⟩]

private theorem aux_ne_zero_lem_962 (e : aux_sym_340 A) {N : Type} [Nonempty N] (aux_sym_5829 : A → N) (S : Set e.L)
    (h : ∀ l ∈ S, ∃ r : e.X l → N, ∀ ω x, e.T ω x ≠ 0 → r (x l) = aux_sym_5829 ω) :
    ∃ r : ∀ l, e.X l → N, ∀ ω x, e.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = aux_sym_5829 ω := by
  choose! r hr using h
  exact ⟨r, fun ω x hx l hl => hr l hl ω x hx⟩
end tell
end aux_sym_340

section
theorem aux_sym_340.aux_sym_7606.aux_lem_13947 {e e' : aux_sym_340 A} (h : e'.aux_sym_7606 e) : e'.AuxNs1515 e :=
  ⟨Empty, _, fun _ => Unit, _, fun _ _ => (), Empty.elim, h.trans (aux_sym_340.aux_lem_13143 e _ _), nofun⟩
theorem aux_sym_340.aux_sym_7606.aux_lem_23506 {e e' : aux_sym_340 A} (h : e'.aux_sym_7606 e) (R : ℝ) : e'.AuxNs6408 R e :=
  ⟨Empty, _, Empty.elim, nofun, h.trans (aux_sym_340.aux_lem_13143 e _ _)⟩
theorem aux_sym_340.AuxNs1515.up {e e' : aux_sym_340 A} (h : e'.AuxNs1515 e) (c : ℝ) : (e'.up c).AuxNs1515 (e.up c) :=
  let ⟨Q, _, M, _, aux_sym_5829, q, hi, hp⟩ := h
  ⟨Q, _, M, _, aux_sym_5829, q, hi.up le_rfl, hp⟩
theorem aux_sym_340.AuxNs6408.up {R : ℝ} {e e' : aux_sym_340 A} (h : e'.AuxNs6408 R e) (c : ℝ) : (e'.up c).AuxNs6408 R
    (e.up c) :=
  let ⟨Q, _, q, hq, hi⟩ := h
  ⟨Q, _, q, hq, hi.up le_rfl⟩
theorem aux_sym_340.AuxNs1515.mul {e e' : aux_sym_340 A} {f f' : aux_sym_340 B} (h : e'.AuxNs1515 e) (h' : f'.AuxNs1515 f) :
    (e'.mul f').AuxNs1515 (e.mul f) := by
  obtain ⟨Q, _, M, _, aux_sym_5829, q, hi, hp⟩ := h
  obtain ⟨Q', _, M', _, aux_sym_10838, q', hi', hp'⟩ := h'
  let lb : ∀ p : Q ⊕ Q', A × B → Sum.elim (fun p => Option (M p)) (fun p => Option (M' p)) p :=
    fun p => match p with
    | .inl p => fun ω => some (aux_sym_5829 p ω.1)
    | .inr p => fun ω => some (aux_sym_10838 p ω.2)
  refine ⟨Q ⊕ Q', _, _, fun p => by cases p <;> exact inferInstanceAs (Fintype (Option _)), lb,
    Sum.elim q q',
    (hi.mul hi').trans (aux_sym_340.aux_lem_26157 e f aux_sym_5829 q aux_sym_10838 q' lb (fun _ _ _ h => Option.some.inj h)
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
theorem aux_sym_340.AuxNs6408.mul {R : ℝ} {e e' : aux_sym_340 A} {f f' : aux_sym_340 B} (h : e'.AuxNs6408 R e)
    (h' : f'.AuxNs6408 R f) :
    (e'.mul f').AuxNs6408 R (e.mul f) := by
  obtain ⟨Q, _, q, hq, hi⟩ := h
  obtain ⟨Q', _, q', hq', hi'⟩ := h'
  exact ⟨Q ⊕ Q', _, Sum.elim q q', Sum.rec hq hq', (hi.mul hi').trans
    (aux_sym_340.aux_lem_26157 e f _ q _ q' (N := fun _ => Unit) (fun _ _ => ())
        (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl)⟩

open Classical in
private theorem aux_sym_340.aux_lem_1114 {a a' : ι → aux_sym_340 A} (h : ∀ i, (a' i).AuxNs1515 (a i)) : (aux_sym_7739 a').AuxNs1515
    (aux_sym_7739 a) := by
  choose Q aux_sym_3294 M aux_sym_6060 aux_sym_5829 q hi hp using h
  let lb : ∀ p : Σ i, Q i, ι × A → Option (M p.1 p.2) :=
    fun p ω => if ω.1 = p.1 then some (aux_sym_5829 p.1 p.2 ω.2) else none
  refine ⟨Σ i, Q i, inferInstance, _, inferInstance, lb, fun p => q p.1 p.2,
    (aux_sym_340.aux_lem_32173 hi).trans (aux_sym_340.aux_lem_22674 a aux_sym_5829 q lb fun i p ω ω' he hω => ?_), ?_⟩
  · by_cases h' : ω'.1 = i <;> simp_all [lb]
  rintro ⟨i, p⟩
  obtain ⟨S, r, hq, hr⟩ := hp i p
  obtain ⟨r', hr'⟩ := aux_sym_340.aux_ne_zero_lem_962 (aux_sym_7739 a) (lb ⟨i, p⟩) ((fun l => some ⟨i, l⟩) '' S) <| by
    rintro _ ⟨l, hl, rfl⟩
    refine ⟨fun o => o.map (r l), ?_⟩
    rintro ⟨j, ω⟩ x hx
    obtain ⟨y, rfl⟩ := aux_sym_340.aux_lem_17536 hx
    by_cases hj : j = i
    · subst hj
      simp only [lb, ite_true, aux_sym_340.aux_sym_8029]
      exact congrArg some (hr ω y (by rwa [aux_sym_340.aux_eq_lem_16313] at hx) l hl)
    · simp [lb, hj, aux_sym_340.aux_lem_28492 _ (Ne.symm hj)]
  exact ⟨_, r', by convert hq using 2; exact Set.image_image _ _ _, hr'⟩
end

private theorem aux_eq_zero_lem_1241 [IsEmpty A] (s G : ℝ) (t : aux_sym_340 B) (u : aux_sym_340 A) (k : B → A → ℚ) :
    (aux_sym_307 s t u k).ex F G = 0 :=
  aux_sym_10314.aux_eq_zero_lem_130 F G (funext fun _ => by simp [aux_sym_307])

section link
variable {F} {s G : ℝ} (hG : 0 < G) (t : aux_sym_340 B) (u : aux_sym_340 A) (k : B → A → ℚ)
include hG

private theorem exp_log_le_lem_112 {M Q : Type} [Fintype M] [Fintype Q] (aux_sym_5829 : A → M) (q : Q → AuxNs119)
    {S : Set u.L}
    {l₀ : u.L} (h₀ : l₀ ∈ S) (r : ∀ l, u.X l → M) (hr : ∀ ω x, u.T ω x ≠ 0 → ∀ l ∈ S, r l
        (x l) = aux_sym_5829 ω) {δ : ℝ}
    (hδ : aux_sym_8658 (u.d '' S ∪ Set.range q) ≤ aux_sym_8658 (u.d '' S) + δ) :
    (aux_sym_307 s t (u.aux_decl_346 (fun _ => M) (fun _ => aux_sym_5829) q) k).ex F G ≤
      (aux_sym_307 s t u k).ex F G * Real.exp (δ * Real.log (Fintype.card M) / G) := by
  classical
  rcases isEmpty_or_nonempty A with hA | ⟨⟨h_step_36316⟩⟩
  · rw [aux_eq_zero_lem_1241]
    exact mul_nonneg (aux_sym_10314.aux_le_lem_863 F G _) (Real.exp_pos _).le
  set a := aux_sym_307 s t u k
  let S' : Finset a.V := Finset.univ.filter fun v => ∃ l ∈ S, v = .inr l
  let c : ∀ v, a.X v → M := fun v => match v with
    | .inl _ => fun _ => aux_sym_5829 h_step_36316
    | .inr l => r l
  have hc : a.finsetDef_282 S' c := fun x hx => by
    obtain ⟨β, -, hβ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨α, -, hα⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
    have key v (aux_sym_6589 : v ∈ S') : c v (x v) = aux_sym_5829 α := by
      obtain ⟨l, hl, rfl⟩ := (Finset.mem_filter.1 aux_sym_6589).2
      exact hr α _ (right_ne_zero_of_mul hα) l hl
    exact fun v aux_sym_6589 w hw => (key v aux_sym_6589).trans (key w hw).symm
  have h_step_5657 : (aux_sym_307 s t (u.aux_decl_346 (fun _ => M) (fun _ => aux_sym_5829) q) k).aux_sym_7606 (a.aux_sym_5038 (.inr l₀) (c
      (.inr l₀)) q) := by
    refine aux_sym_10314.aux_sym_7606.of_prod_lem (fun v => match v with
        | .inl (.inl l) => .inl l | .inl (.inr l) => .inr (.inl l) | .inr p => .inr (.inr p))
      (by rintro ((l | l) | p) <;> rfl) (fun _ _ => 1)
      (fun v => match v with
        | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun z => ?_)
      fun z _ => le_of_eq ?_
    · simp only [aux_sym_10314.aux_sym_5038, a, aux_sym_307, aux_sym_340.aux_decl_346, id, Finset.prod_const_one, one_mul, aux_eq_lem_3408,
        Finset.mul_sum]
      have key (P P' : Prop) (b Y : ℚ) (h : Y ≠ 0 → (P ↔ P')) :
          b * (aux_sym_4076 P * Y) = aux_sym_4076 P' * (b * Y) := by
        by_cases hY : Y = 0
        · simp [hY]
        · rw [propext (h hY)]; ring
      refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => key _ _ _ _ fun hu =>
          ?_
      have := hr α _ hu l₀ h₀
      exact ⟨fun h p => (h p).trans this.symm, fun h p => (h p).trans this⟩
    · refine ((aux_eq_lem_432 s t _ k z).trans (congrArg _ (aux_sym_340.aux_eq_lem_15399 u _ q _))).trans ?_
      refine Eq.trans ?_ (aux_sym_10314.aux_eq_lem_10015 a (.inr l₀) (c (.inr l₀)) q _).symm
      exact Eq.symm (aux_eq_lem_432 s t u k _)
  have hrange : Set.range (fun v : S' => a.y v) = u.d '' S := by
    ext
    constructor
    · rintro ⟨⟨v, aux_sym_6589⟩, rfl⟩
      obtain ⟨l, hl, rfl⟩ := (Finset.mem_filter.1 aux_sym_6589).2
      exact ⟨l, hl, rfl⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨⟨.inr l, Finset.mem_filter.2 ⟨Finset.mem_univ _, l, hl, rfl⟩⟩, rfl⟩
  refine (aux_sym_10314.aux_sym_7606.aux_lem_7908 F h_step_5657 hG).trans ((aux_sym_10314.exp_log_le_of_finset_lem_3 F a S' c hc
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, l₀, h₀, rfl⟩) q hG).trans ?_)
  gcongr
  · exact aux_sym_10314.aux_le_lem_863 F G a
  rw [aux_eq_lem_11216, aux_eq_lem_11216, Set.Sum.elim_range, hrange]
  linarith

private theorem aux_le_lem_4031 {u' : aux_sym_340 A} (h : u'.AuxNs1515 u) : (aux_sym_307 s t u' k).ex F G ≤
    (aux_sym_307 s t u k).ex F G := by
  classical
  rcases isEmpty_or_nonempty A with hA | ⟨⟨h_step_36316⟩⟩
  · rw [aux_eq_zero_lem_1241]
    exact aux_sym_10314.aux_le_lem_863 F G _
  obtain ⟨Q, _, M, _, aux_sym_5829, q, hi, hp⟩ := h
  refine (aux_sym_10314.aux_sym_7606.aux_lem_7908 F (aux_lem_6026 (aux_sym_340.aux_sym_7606.aux_sym_169 t) hi k) hG).trans ?_
  let aux_sym_7133 : Finset Q → ∀ p, A → M p := fun D => D.piecewise aux_sym_5829 fun p _ => aux_sym_5829 p h_step_36316
  suffices ∀ D, (aux_sym_307 s t (u.aux_decl_346 M (aux_sym_7133 D) q) k).ex F G ≤ (aux_sym_307 s t u k).ex F G by
    simpa [aux_sym_7133] using this Finset.univ
  intro D
  induction D using Finset.induction_on with
  | empty =>
    refine aux_sym_10314.aux_sym_7606.aux_lem_7908 F (aux_sym_10314.AuxNs57.aux_sym_4418 (aux_lem_33094 (aux_sym_340.Loc.aux_sym_169 t) ?_ k)) hG
    refine ((aux_sym_340.AuxNs4866.self u).aux_decl_346 _ q).aux_decl_367 (aux_sym_340.AuxNs4866.self u) (fun l ω y ω' y' hd => ?_)
      fun ω y => (aux_sym_340.aux_eq_lem_10015 u _ q ω y).le
    rcases l with l | p
    · exact hd l rfl
    · show aux_sym_7133 ∅ p ω = aux_sym_7133 ∅ p ω'
      simp [aux_sym_7133]
  | @insert p D h_step_5827 ih =>
    obtain ⟨S, r, hq, hr⟩ := hp p
    obtain ⟨l₀, h₀⟩ := (convexHull_nonempty_iff.1 ⟨_, hq⟩).of_image
    have : Nonempty (M p) := ⟨aux_sym_5829 p h_step_36316⟩
    obtain ⟨r', hr'⟩ := aux_sym_340.aux_ne_zero_lem_962 (u.aux_decl_346 M (aux_sym_7133 D) q) (aux_sym_5829 p) (Sum.inl '' S) <| by
      rintro _ ⟨l, hl, rfl⟩
      exact ⟨r l, fun ω x hx => hr ω (fun l => x (.inl l))
        (fun h0 => hx ((aux_sym_340.aux_eq_lem_5657 u _ q ω x).trans (by rw [h0, mul_zero]))) l hl⟩
    have hK : Bornology.IsBounded (u.d '' S) := (S.toFinite.image _).isBounded
    have hδ : aux_sym_8658 (u.d '' S ∪ Set.range fun _ : Unit => q p) ≤ aux_sym_8658 (u.d '' S) + 0 := by
      rw [add_zero, ← convex_eq_lem_2 hK]
      exact aux_le_lem_2406 (Set.union_subset (subset_convexHull ℝ _) (Set.range_subset_iff.2 fun _ => hq))
        (isBounded_convexHull.2 hK)
    have step := exp_log_le_lem_112 (F := F) (s := s) hG t (u.aux_decl_346 M (aux_sym_7133 D) q) k (aux_sym_5829 p)
        (fun _ : Unit => q p) (S := Sum.inl '' S)
      ⟨l₀, h₀, rfl⟩ r' hr' (δ := 0) (by convert hδ using 4 <;> exact Set.image_image _ _ _)
    simp only [zero_mul, zero_div, Real.exp_zero, mul_one] at step
    refine (aux_sym_10314.aux_sym_7606.aux_lem_7908 F (aux_sym_10314.AuxNs57.aux_sym_4418 (aux_lem_33094 (aux_sym_340.Loc.aux_sym_169 t) ?_ k)) hG).trans (step.trans ih)
    refine ((aux_sym_340.AuxNs4866.self u).aux_decl_346 _ q).aux_decl_367 (((aux_sym_340.AuxNs4866.self u).aux_decl_346 _ q).aux_decl_346 _ _)
      (fun l ω y ω' y' hd => ?_) fun ω y => le_of_eq (by simp only [aux_sym_340.aux_eq_lem_10015])
    rcases l with l | p'
    · exact hd (.inl (.inl l)) rfl
    · show aux_sym_7133 (insert p D) p' ω = aux_sym_7133 (insert p D) p' ω'
      by_cases hp' : p' = p
      · subst hp'
        have h₁ : aux_sym_5829 p' ω = aux_sym_5829 p' ω' := hd (.inr ()) rfl
        simpa [aux_sym_7133] using h₁
      · have h₁ : aux_sym_7133 D p' ω = aux_sym_7133 D p' ω' := hd (.inl (.inr p')) rfl
        simpa [aux_sym_7133, Finset.piecewise, hp'] using h₁

private theorem exp_log_le_lem_117 {R : ℝ} (hR : 0 ≤ R) {a a' : ι → aux_sym_340 A} (h : ∀ i, (a' i).AuxNs6408 R
    (a i))
    (k : B → ι × A → ℚ) : (aux_sym_307 s t (aux_sym_340.aux_sym_7739 a') k).ex F G ≤
      (aux_sym_307 s t (aux_sym_340.aux_sym_7739 a) k).ex F G * Real.exp (7 * R * Real.log (Fintype.card ι) / G) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · rw [aux_eq_zero_lem_1241]
    exact mul_nonneg (aux_sym_10314.aux_le_lem_863 F G _) (Real.exp_pos _).le
  choose Q aux_sym_3294 q hq hi using h
  have h_step_5657 : (aux_sym_340.aux_sym_7739 a').aux_sym_7606
      ((aux_sym_340.aux_sym_7739 a).aux_decl_346 (fun _ : (Σ i, Q i) => ι) (fun _ => Prod.fst) fun p => q p.1 p.2) :=
    (aux_sym_340.aux_lem_32173 hi).trans (aux_sym_340.aux_lem_22674 a (M := fun _ _ => Unit) (fun _ _ _ => ()) q
        (fun _ => Prod.fst)
      fun _ _ _ _ he hω => ⟨he.symm.trans hω, rfl⟩)
  refine (aux_sym_10314.aux_sym_7606.aux_lem_7908 F (aux_lem_6026 (aux_sym_340.aux_sym_7606.aux_sym_169 t) h_step_5657 k) hG).trans ?_
  let r : ∀ o, (aux_sym_340.aux_sym_7739 a).X o → ι := fun o => match o with
    | none => id
    | some _ => fun _ => i₀
  refine exp_log_le_lem_112 hG t (aux_sym_340.aux_sym_7739 a) k Prod.fst _ (Set.mem_singleton none) r
    (fun ω x hx o ho => by
      rw [Set.mem_singleton_iff.1 ho]; exact not_not.1 fun aux_sym_8036 => hx (aux_sym_340.aux_eq_zero_lem_1158 aux_sym_8036)) ?_
  have key : aux_sym_8658 ({0} ∪ Set.range fun p : (Σ i, Q i) => q p.1 p.2) ≤ aux_sym_8658 ({0} : Set AuxNs119) + 7 * R := by
    rw [aux_eq_zero_lem_1794, zero_add]
    refine (le_of_dist_lem_14 (K' := {(0 : AuxNs119)}) Bornology.isBounded_singleton hR
      fun p hp => ⟨0, rfl, ?_⟩).trans ?_
    · rcases hp with rfl | ⟨⟨i, p⟩, rfl⟩ <;> simp [hR, hq]
    · rw [aux_eq_zero_lem_1794, zero_add]
      nlinarith [Real.pi_le_four]
  convert key using 3 <;> exact Set.image_singleton
end link

theorem le_of_matrix_lem_90 {s G : ℝ} (hG : 0 < G) {b b' : κ → aux_sym_340 A} {a a' : ι → aux_sym_340 A} (hb : ∀ k,
    (b' k).AuxNs1515 (b k))
    (ha : ∀ i, (a' i).AuxNs1515 (a i)) (m : Matrix κ ι ℚ) : (aux_sym_5631 s b' a' m).ex F G ≤
        (aux_sym_5631 s b a m).ex F G := by
  unfold aux_sym_5631
  rw [aux_sym_10314.aux_eq_lem_1656, aux_sym_10314.aux_eq_lem_1656]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine (aux_le_lem_4031 hG _ _ _ (aux_sym_340.aux_lem_1114 ha)).trans ?_
  rw [aux_eq_lem_13785 F G s, aux_eq_lem_13785 F G s (aux_sym_340.aux_sym_7739 b)]
  exact aux_le_lem_4031 hG _ _ _ (aux_sym_340.aux_lem_1114 hb)

theorem exp_log_le_of_matrix_lem_7 {s G R : ℝ} (hG : 0 < G) (hR : 0 ≤ R) {b b' : κ → aux_sym_340 A} {a a' : ι → aux_sym_340 A}
    (hb : ∀ k, (b' k).AuxNs6408 R (b k)) (ha : ∀ i, (a' i).AuxNs6408 R (a i)) (m : Matrix κ ι ℚ) :
    (aux_sym_5631 s b' a' m).ex F G ≤ (aux_sym_5631 s b a m).ex F G *
      Real.exp (7 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ)) / G) := by
  unfold aux_sym_5631
  rw [aux_sym_10314.aux_eq_lem_1656, aux_sym_10314.aux_eq_lem_1656, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [mul_add, add_div, Real.exp_add]
  refine (exp_log_le_lem_117 hG _ hR ha _).trans ?_
  rw [aux_eq_lem_13785 F G s, aux_eq_lem_13785 F G s (aux_sym_340.aux_sym_7739 b), mul_comm (Real.exp _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (exp_log_le_lem_117 hG _ hR hb _) (Real.exp_pos _).le

variable {I : Finset auxDef_9505} {j : ℕ} {x : aux_sym_1917 auxDef_9505} {E E' : Finset ℝ}

private def finsetOptionDef_15 (x : aux_sym_1917 auxDef_9505) (E : Finset ℝ) (ω : aux_sym_8238 I j) : ∀ l, (aux_sym_10393 I j x E).X l :=
  Option.rec ω fun e => ω.aux_sym_5829 (x e)

private theorem of_finset_lem_95 (x : aux_sym_1917 auxDef_9505) (E : Finset ℝ) :
    (aux_sym_10393 I j x E).AuxNs4866 (fun ω (_ : Unit) => finsetOptionDef_15 x E ω) fun _ _ => 1 := by
  intro ω z
  rw [Fintype.sum_unique, mul_one]
  refine (aux_eq_lem_3408 1).trans ((mul_one _).trans (congrArg aux_sym_4076 (propext ⟨fun
      ⟨h₁, h₂⟩ => funext fun o => ?_, ?_⟩)))
  · rcases o with _ | e
    exacts [h₁, h₂ e]
  · rintro rfl
    exact ⟨rfl, fun _ => rfl⟩

private theorem aux_eq_lem_2630 (z) : (aux_sym_10393 I j x E).aux_decl_350 z = -integralFinsetDef_2 x I j := by
  simp [aux_sym_340.aux_decl_350, aux_sym_10393]

theorem aux_lem_21051 (h : E ⊆ E') : (aux_sym_10393 I j x E).aux_sym_7606 (aux_sym_10393 I j x E') := by
  refine ((of_finset_lem_95 x E).aux_decl_367 (of_finset_lem_95 x E') ?_ fun _ _ => (aux_eq_lem_2630 _).trans_le
      (aux_eq_lem_2630 _).ge).aux_sym_4418 ?_
  · rintro (_ | e) ω _ ω' _ hd
    exacts [hd none rfl, hd (some ⟨e, h e.2⟩) rfl]
  · rintro (_ | e)
    exacts [.inl rfl, .inr ⟨some ⟨e, h e.2⟩, rfl⟩]

private theorem aux_eq_lem_14062 (hx : x.AuxNs392) (hE : AuxNs6574 x E) {t : ℝ} (ht : 0 < t)
    (h : ∀ e ∈ E, e < t) :
    x t = ⊤ := by
  obtain ⟨_, hI⟩ := hx
  obtain ⟨T, hT⟩ := hI.high
  rcases le_total t T with h₁ | h₁
  · exact (hE.2 t T ht h₁ fun e he => .inl (h e he)).trans hT
  · exact top_le_iff.1 (hT ▸ hI.mono h₁)

theorem aux_exists_lem_275 (hx : x.AuxNs392) (hE : AuxNs6574 x E) (h_step_42058 : ∀ e ∈ E', 0 < e) {R : ℝ}
    (hR : ∀ e ∈ E', e * aux_sym_197 j ≤ R) :
    ∃ e, (aux_sym_10393 I j x E').AuxNs6408 R e ∧ e.AuxNs1515 (aux_sym_10393 I j x E) := by
  let Q := {t : E' // ∃ e ∈ E, (t : ℝ) ≤ e}
  let _ : Fintype Q := Fintype.ofFinite Q
  let pl : ℝ → AuxNs119 := fun t => !₂[t * aux_sym_197 j, 0]
  have hw : 0 ≤ aux_sym_197 j := Real.sqrt_nonneg _
  refine ⟨(aux_sym_10393 I j x E).aux_decl_346 (fun _ : Q => AuxNs1832 I j) (fun t ω => ω.aux_sym_5829 (x t.1)) fun t => pl t.1,
    ⟨E', inferInstance, fun t => pl t, fun t => ?_, ?_⟩, Q, inferInstance, _, inferInstance, _, _,
        aux_sym_340.aux_sym_7606.aux_sym_169 _, ?_⟩
  · have ht := (h_step_42058 t t.2).le
    simpa [pl, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_sq_eq_abs, abs_of_nonneg ht,
      abs_of_nonneg hw] using hR t t.2
  · refine (((of_finset_lem_95 x E').aux_decl_367 (((of_finset_lem_95 x E).aux_decl_346 _ _).aux_decl_346 _ _) ?_
      fun ω _ => le_of_eq (by simp only [aux_sym_340.aux_eq_lem_10015, aux_eq_lem_2630])).aux_sym_4418 ?_)
    · rintro (_ | ⟨t, ht⟩) ω _ ω' _ hd
      · exact hd (.inl (.inl none)) rfl
      · by_cases hb : ∃ e ∈ E, t ≤ e
        · exact hd (.inl (.inr ⟨⟨t, ht⟩, hb⟩)) rfl
        · push Not at hb
          show ω.aux_sym_5829 (x t) = ω'.aux_sym_5829 (x t)
          rw [aux_eq_lem_14062 hx hE (h_step_42058 t ht) hb]
          funext i
          simp [aux_sym_8238.aux_sym_5829, aux_sym_205]
    · rintro (_ | t)
      exacts [.inl rfl, .inr ⟨.inr t, rfl⟩]
  · rintro ⟨⟨t, ht⟩, hb⟩
    have aux_sym_8036 : (E.filter fun e => t ≤ e).Nonempty :=
      let ⟨e, he, hte⟩ := hb
      ⟨e, Finset.mem_filter.2 ⟨he, hte⟩⟩
    obtain ⟨he₀, h_step_22554⟩ := Finset.mem_filter.1 (Finset.min'_mem _ aux_sym_8036)
    set e₀ := (E.filter fun e => t ≤ e).min' aux_sym_8036
    have aux_sym_9449 : 0 < t := h_step_42058 t ht
    have hxe : x t = x e₀ := hE.2 t e₀ aux_sym_9449 h_step_22554 fun e he =>
      (lt_or_ge e t).imp_right fun hte => Finset.min'_le _ e (Finset.mem_filter.2 ⟨he, hte⟩)
    refine ⟨{none, some ⟨e₀, he₀⟩}, fun o => match o with
      | none => fun ω => ω.aux_sym_5829 (x t)
      | some _ => id, ?_, ?_⟩
    · have hs := subset_convexHull ℝ ((aux_sym_10393 I j x E).d '' {none, some ⟨e₀, he₀⟩})
      convert (convex_convexHull ℝ _).smul_mem_of_zero_mem (hs ⟨none, Or.inl rfl, rfl⟩)
        (hs ⟨some ⟨e₀, he₀⟩, Or.inr rfl, rfl⟩)
        ⟨div_nonneg aux_sym_9449.le (aux_sym_9449.trans_le h_step_22554).le, div_le_one_of_le₀ h_step_22554
            (aux_sym_9449.trans_le h_step_22554).le⟩ using 1
      ext i
      fin_cases i <;> simp [pl, aux_sym_10393]
      rw [div_mul_eq_mul_div, eq_div_iff (aux_sym_9449.trans_le h_step_22554).ne']
      ring
    · rintro ω z hz o (rfl | rfl) <;> simp_all [aux_sym_10393]

end aux_sym_4249.AuxNs65
