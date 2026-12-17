module

public import Proofs.Finset.LogFinsetCardLe19
public import Proofs.Matrix.MatrixTendstoNhds3

@[expose] public section

open Finset
set_option warn.classDefReducibility false
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1256
variable {ρ κ Ω Ω' M : Type} {E : Finset ℝ}

abbrev finsetOptionDef (κ : Type) (E : Finset ℝ) (Ω : Type) : Type := Option (κ × E) → Setoid Ω

def optionDef_139 : Option (κ × E) → finsetDef_450 E
  | none => .inl true
  | some q => .inr q.2

def aux_sym_289 (R : finsetOptionDef κ E Ω) (i : κ) : finsetDef_450 E → Setoid Ω
  | .inl false => ⊥
  | .inl true => R none
  | .inr e => R (some (i, e))

def aux_sym_204 (r : ρ) (i : κ) : finsetDef_450 E → κ ⊕ ρ
  | .inl true => .inr r
  | _ => .inl i

def finsetDef_288 (R : finsetOptionDef κ E Ω) (S : Finset (finsetDef_450 E)) (M : Type) : finsetOptionDef κ E (Ω × M) := fun q =>
  ⟨fun a b => R q a.1 b.1 ∧ (optionDef_139 q ∈ S → a.2 = b.2), fun _ => ⟨(R q).refl' _, fun _ => rfl⟩,
    fun h => ⟨(R q).symm' h.1, fun hq => (h.2 hq).symm⟩,
    fun h h' => ⟨(R q).trans' h.1 h'.1, fun hq => (h.2 hq).trans (h'.2 hq)⟩⟩

theorem iff_of_finset_lem_20 {R : finsetOptionDef κ E Ω} {S : Finset (finsetDef_450 E)} {q} {a b : Ω × M} :
    finsetDef_288 R S M q a b ↔ R q a.1 b.1 ∧ (optionDef_139 q ∈ S → a.2 = b.2) := Iff.rfl

theorem iff_of_finset_lem_27 {R : finsetOptionDef κ E Ω} {S : Finset (finsetDef_450 E)} (ho : .inl false ∈ S) (i : κ)
    (p : finsetDef_450 E) (a b : Ω × M) :
    aux_sym_289 (finsetDef_288 R S M) i p a b ↔ aux_sym_289 R i p a.1 b.1 ∧ (p ∈ S → a.2 = b.2) := by
  rcases p with (_ | _) | e
  · change (⊥ : Setoid (Ω × M)) a b ↔ (⊥ : Setoid Ω) a.1 b.1 ∧ _
    simp only [Setoid.bot_def, ho, true_implies]
    exact Prod.ext_iff
  all_goals exact Iff.rfl

structure aux_sym_190 (ρ κ : Type) (E : Finset ℝ) : Type 1 where
  φ : AuxNs2581 (finsetDef_450 E)
  v : Matrix ρ κ ℤ
  P : AuxNs160 (finsetDef_450 E)
  aux_sym_8391 : P.X → ℝ
  ne : (∃ r i, v r i ≠ 0) ∨ ∃ u, P.c u ≠ 0

namespace aux_sym_190
variable (C : aux_sym_190 ρ κ E)

def aux_sym_2772 (R : finsetOptionDef κ E Ω) : (ρ × κ × Ω) ⊕ C.P.U → finsetDef_450 E → ((κ ⊕ ρ) × Set Ω) ⊕ C.P.X
  | .inl (r, i, ω), p => .inl (aux_sym_204 r i p, {ω' | aux_sym_289 R i p ω ω'})
  | .inr u, p => .inr (C.P.l u p)

theorem aux_iff_lem_644 (R : finsetOptionDef κ E Ω) (r r' : ρ) (i i' : κ) (ω ω' : Ω) (p : finsetDef_450 E) :
    C.aux_sym_2772 R (.inl (r, i, ω)) p = C.aux_sym_2772 R (.inl (r', i', ω')) p ↔
      aux_sym_204 r i p = aux_sym_204 r' i' p ∧ aux_sym_289 R i p ω ω' := by
  simp only [aux_sym_2772, Sum.inl.injEq, Prod.mk.injEq]
  refine and_congr_right fun hi => ?_
  have hs : aux_sym_289 R i' p = aux_sym_289 R i p := by rcases p with (_ | _) | _ <;> simp_all [aux_sym_289, aux_sym_204]
  rw [hs]
  set s := aux_sym_289 R i p
  refine ⟨fun h => ?_, fun h => Set.ext fun x => ⟨s.trans' (s.symm' h), s.trans' h⟩⟩
  have : ω' ∈ {x | s ω' x} := s.refl' ω'
  rwa [← h] at this

theorem aux_injective_lem_68 (R : finsetOptionDef κ E Ω) : Function.Injective (C.aux_sym_2772 R) := by
  rintro (⟨r, i, ω⟩ | u) (⟨r', i', ω'⟩ | u') h
  · obtain ⟨hi : Sum.inl i = .inl i', h0 : (⊥ : Setoid Ω) ω ω'⟩ :=
      (C.aux_iff_lem_644 R r r' i i' ω ω' _).1 (congrFun h (.inl false))
    obtain ⟨hr : Sum.inr r = .inr r', -⟩ :=
      (C.aux_iff_lem_644 R r r' i i' ω ω' _).1 (congrFun h (.inl true))
    rw [Setoid.bot_def] at h0
    cases hi; cases hr; rw [h0]
  · cases congrFun h (.inl false)
  · cases congrFun h (.inl false)
  · exact congrArg _ (C.P.inj (funext fun p => Sum.inr_injective (congrFun h p)))

variable [Fintype ρ] [Fintype κ] [Fintype Ω] [Fintype Ω']

def aux_sym_10171 (R : finsetOptionDef κ E Ω) : AuxNs160 (finsetDef_450 E) where
  U := (ρ × κ × Ω) ⊕ C.P.U
  X := ((κ ⊕ ρ) × Set Ω) ⊕ C.P.X
  c := Sum.elim (fun u => C.v u.1 u.2.1) C.P.c
  l := C.aux_sym_2772 R
  inj := C.aux_injective_lem_68 R

def wt (R : finsetOptionDef κ E Ω) (β : κ → ℝ) : (C.aux_sym_10171 R).X → ℝ := Sum.elim (fun a => Sum.elim β 0 a.1) C.aux_sym_8391

def auxDef_140 (R : finsetOptionDef κ E Ω) (β : κ → ℝ) : ℝ := (C.aux_sym_10171 R).val C.φ (.inl false) (C.wt R β)

theorem aux_sym_8499 [Nonempty Ω] (R : finsetOptionDef κ E Ω) : ∃ u, (C.aux_sym_10171 R).c u ≠ 0 := by
  obtain ⟨ω⟩ := ‹Nonempty Ω›
  simp only [aux_sym_10171]
  rcases C.ne with ⟨r, i, h⟩ | ⟨u, h⟩
  exacts [⟨.inl (r, i, ω), Int.cast_ne_zero.2 h⟩, ⟨.inr u, h⟩]

theorem aux_le_lem_9374 [Nonempty Ω] (R : finsetOptionDef κ E Ω) {β β' : κ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, β i ≤ β' i + c) :
    C.auxDef_140 R β ≤ C.auxDef_140 R β' + c := by
  refine AuxNs160.aux_le_lem_2833 _ _ (C.aux_sym_8499 R) ?_
  rintro (⟨r, i, ω⟩ | u)
  exacts [h i, le_add_of_nonneg_right hc]

theorem aux_le_lem_3503 [Nonempty Ω'] {R' : finsetOptionDef κ E Ω'} {R : finsetOptionDef κ E Ω} (e : Ω' → Ω)
    (he : Function.Injective e) (h : ∀ q a b, R q (e a) (e b) → R' q a b) (β : κ → ℝ) :
    C.auxDef_140 R' β ≤ C.auxDef_140 R β := by
  have hs : ∀ i p a b, aux_sym_289 R i p (e a) (e b) → aux_sym_289 R' i p a b := by
    rintro i ((_ | _) | _) a b hab
    · change (⊥ : Setoid Ω) (e a) (e b) at hab
      change (⊥ : Setoid Ω') a b
      rw [Setoid.bot_def] at hab ⊢
      exact he hab
    all_goals exact h _ _ _ hab
  refine AuxNs160.aux_lem_351 (N := C.aux_sym_10171 R) (N' := C.aux_sym_10171 R') _ _
    (Sum.map (fun u => (u.1, u.2.1, e u.2.2)) id) (by rintro (_ | _) <;> rfl) ?_ ?_ (C.aux_sym_8499 R')
    (by rintro (_ | _) <;> exact le_rfl)
  · rintro (⟨r, i, a⟩ | u) (⟨r', i', b⟩ | u') v aux_sym_6589
    · exact (C.aux_iff_lem_644 R' r r' i i' a b v).2
        (((C.aux_iff_lem_644 R r r' i i' (e a) (e b) v).1 aux_sym_6589).imp_right (hs _ _ _ _))
    all_goals simp_all [aux_sym_10171, aux_sym_2772]
  · rintro (⟨r, i, ω⟩ | u) hu
    · obtain ⟨⟨r', i', a⟩ | u', hu⟩ := hu (.inl false)
      · obtain ⟨-, rfl⟩ := (C.aux_iff_lem_644 R r' r i' i (e a) ω _).1 hu
        exact ⟨.inl (r, i, a), rfl⟩
      · cases hu
    · exact ⟨.inr u, rfl⟩

theorem aux_eq_lem_12427 [Nonempty Ω'] {R' : finsetOptionDef κ E Ω'} {R : finsetOptionDef κ E Ω} (e : Ω' ≃ Ω)
    (h : ∀ q a b, R q (e a) (e b) ↔ R' q a b) (β : κ → ℝ) : C.auxDef_140 R' β = C.auxDef_140 R β := by
  have : Nonempty Ω := .map e ‹_›
  refine le_antisymm (C.aux_le_lem_3503 e e.injective (fun q a b => (h q a b).1) β)
    (C.aux_le_lem_3503 e.symm e.symm.injective (fun q a b hab => ?_) β)
  simpa using (h q _ _).2 hab

theorem log_card_eq_of_finset_lem_4 [Nonempty Ω] [Fintype M] [Nonempty M] (R : finsetOptionDef κ E Ω) {S : Finset (finsetDef_450 E)}
    (ho : .inl false ∈ S) (β : κ → ℝ) :
    C.auxDef_140 (finsetDef_288 R S M) β = C.auxDef_140 R fun i => β i + C.φ.g S * Real.log (Fintype.card M) := by
  classical
  obtain ⟨m₀⟩ := ‹Nonempty M›
  have h1 : C.auxDef_140 (finsetDef_288 R S M) β =
      ((C.aux_sym_10171 R).cat Sum.isLeft ho m₀).val C.φ _ fun a => C.wt R β a.1 :=
    AuxNs160.aux_lem_611 _ _ (Sum.elim (fun x => ⟨(.inl (x.1, x.2.1, x.2.2.1), x.2.2.2), .inl rfl⟩)
      fun u => ⟨(.inr u, m₀), .inr rfl⟩) ?hs (by rintro (_ | _) <;> rfl) ?hl (C.aux_sym_8499 _)
      (by rintro (_ | _) <;> rfl)
  have h2 := AuxNs160.log_card_lem_6 (b := Sum.isLeft) C.φ ho m₀ (by rintro (_ | _) _ <;> rfl)
    (C.aux_sym_8499 R) (C.wt R β)
  rw [h1, h2]
  unfold auxDef_140
  refine le_antisymm ?_ ?_ <;>
    refine (AuxNs160.aux_le_lem_2833 (c := 0) _ _ (C.aux_sym_8499 R) ?_).trans (add_zero _).le <;>
    rintro (_ | _) <;> simp [aux_sym_10171, wt, aux_sym_2772, aux_sym_204]
  case hs =>
    rintro ⟨⟨⟨r, i, ω⟩ | u, m⟩, hm⟩
    · exact ⟨.inl (r, i, ω, m), rfl⟩
    · obtain rfl : m = m₀ := hm.resolve_left (by simp [aux_sym_10171, aux_sym_2772])
      exact ⟨.inr u, rfl⟩
  case hl =>
    rintro (⟨r, i, ω, m⟩ | u) (⟨r', i', ω', m'⟩ | u') v
    · simp only [AuxNs160.cat, aux_sym_10171, Sum.elim_inl, Prod.mk.injEq]
      rw [aux_iff_lem_644, aux_iff_lem_644, iff_of_finset_lem_27 ho]
      by_cases aux_sym_6589 : v ∈ S <;> simp [aux_sym_6589, and_assoc]
    all_goals simp [AuxNs160.cat, aux_sym_10171, aux_sym_2772]

theorem log_sum_eq_of_finset_lem_6 [Nonempty Ω] (R : finsetOptionDef κ E Ω) {q : ℕ} (n : Fin q → ℕ) (hn : ∀ k, 0 < n k)
    (S : Fin q → Finset (finsetDef_450 E)) (ho : ∀ k, .inl false ∈ S k)
    {R' : finsetOptionDef κ E (Ω × ∀ k, Fin (n k))}
    (h : ∀ p a b, R' p a b ↔ R p a.1 b.1 ∧ ∀ k, optionDef_139 p ∈ S k → a.2 k = b.2 k) (β : κ → ℝ) :
    C.auxDef_140 R' β = C.auxDef_140 R fun i => β i + ∑ k, C.φ.g (S k) * Real.log (n k) := by
  induction q generalizing Ω with
  | zero =>
    rw [C.aux_eq_lem_12427 (R := R) (Equiv.prodUnique Ω _) fun p a b => by simp [h]]
    simp
  | succ q ih =>
    have : ∀ k, Nonempty (Fin (n k)) := fun k => ⟨⟨0, hn k⟩⟩
    let e := (Equiv.prodAssoc Ω (Fin (n 0)) (∀ k : Fin q, Fin (n k.succ))).trans
      ((Equiv.refl Ω).prodCongr (Fin.consEquiv fun k => Fin (n k)))
    rw [← C.aux_eq_lem_12427 e (R := R') (R' := fun p => (R' p).comap e) (fun _ _ _ => Iff.rfl),
      ih (finsetDef_288 R (S 0) _) (fun k => n k.succ) (fun k => hn _) (fun k => S k.succ) (fun k => ho _)
        ?_,
      log_card_eq_of_finset_lem_4 _ _ (ho 0)]
    · congr 1
      funext i
      rw [Fin.sum_univ_succ, Fintype.card_fin]
      ring
    · rintro p ⟨⟨ω, m⟩, f⟩ ⟨⟨ω', m'⟩, f'⟩
      simp [e, h, Setoid.comap_rel, iff_of_finset_lem_20, Fin.forall_fin_succ, and_assoc]

end aux_sym_190
end aux_sym_4249.AuxNs65.AuxNs1256
