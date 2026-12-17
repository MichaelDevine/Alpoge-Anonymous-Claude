module

public import Proofs.Finset.LogFinsetCardLe5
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

theorem iff_of_finset_lem_27 {R : finsetOptionDef κ E Ω} {S : Finset (finsetDef_450 E)} (ho : .inl false ∈ S) (i : κ) (p : finsetDef_450 E)
    (a b : Ω × M) : aux_sym_289 (finsetDef_288 R S M) i p a b ↔ aux_sym_289 R i p a.1 b.1 ∧ (p ∈ S → a.2 = b.2) := by
  rcases p with (_ | _) | _
  · exact Prod.ext_iff.trans (and_congr_right fun _ => ⟨fun h _ => h, fun h => h ho⟩)
  · rfl
  · rfl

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
  have h_step_22216 (Y : Setoid Ω) : {a | Y ω a} = {a | Y ω' a} ↔ Y ω ω' :=
    ⟨fun h => (Set.ext_iff.1 h ω').2 (Y.refl' _),
      fun h => Set.ext fun _ => ⟨fun h' => Y.trans' (Y.symm' h) h', fun h' => Y.trans' h h'⟩⟩
  simp only [aux_sym_2772, Sum.inl.injEq, Prod.mk.injEq]
  refine and_congr_right fun h => ?_
  have hs : aux_sym_289 R i' p = aux_sym_289 R i p := by
    rcases p with (_ | _) | _
    · rfl
    · rfl
    · rw [show i = i' from Sum.inl.inj h]
  rw [hs, h_step_22216]

theorem aux_injective_lem_68 (R : finsetOptionDef κ E Ω) : Function.Injective (C.aux_sym_2772 R) := by
  rintro (⟨r, i, ω⟩ | u) (⟨r', i', ω'⟩ | u') h
  · obtain ⟨h1, h2⟩ := (C.aux_iff_lem_644 R ..).1 (congrFun h (.inl false))
    obtain ⟨h3, -⟩ := (C.aux_iff_lem_644 R ..).1 (congrFun h (.inl true))
    rw [show i = i' from Sum.inl.inj h1, show ω = ω' from h2, show r = r' from Sum.inr.inj h3]
  · cases congrFun h (.inl false)
  · cases congrFun h (.inl false)
  · rw [C.P.inj (funext fun p => Sum.inr.inj (congrFun h p))]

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
  rcases C.ne with ⟨r, i, h⟩ | ⟨u, h⟩
  · exact ⟨.inl (r, i, Classical.arbitrary Ω), Int.cast_ne_zero.2 h⟩
  · exact ⟨.inr u, h⟩

theorem aux_le_lem_9374 [Nonempty Ω] (R : finsetOptionDef κ E Ω) {β β' : κ → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, β i ≤ β' i + c) :
    C.auxDef_140 R β ≤ C.auxDef_140 R β' + c := by
  refine AuxNs160.aux_le_lem_2833 _ _ (C.aux_sym_8499 R) ?_
  rintro (⟨r, i, ω⟩ | u)
  · exact h i
  · exact le_add_of_nonneg_right hc

theorem aux_le_lem_3503 [Nonempty Ω'] {R' : finsetOptionDef κ E Ω'} {R : finsetOptionDef κ E Ω} (e : Ω' → Ω) (he : Function.Injective e)
    (h : ∀ q a b, R q (e a) (e b) → R' q a b) (β : κ → ℝ) : C.auxDef_140 R' β ≤ C.auxDef_140 R β := by
  refine AuxNs160.aux_lem_351 (N := C.aux_sym_10171 R) (N' := C.aux_sym_10171 R') _ _ (Sum.map (fun u => (u.1, u.2.1, e u.2.2)) id)
    ?_ ?_ ?_ (C.aux_sym_8499 R') ?_
  · rintro (_ | _) <;> rfl
  · rintro (⟨r, i, ω⟩ | u) (⟨r', i', ω'⟩ | u') p hp
    · obtain ⟨h1, h2⟩ := (C.aux_iff_lem_644 R ..).1 hp
      refine (C.aux_iff_lem_644 R' ..).2 ⟨h1, ?_⟩
      rcases p with (_ | _) | _
      exacts [he h2, h _ _ _ h2, h _ _ _ h2]
    · cases hp
    · cases hp
    · exact congrArg Sum.inr (Sum.inr.inj hp)
  · rintro (⟨r, i, ω⟩ | u) hu
    · obtain ⟨⟨r', i', ω'⟩ | u', h'⟩ := hu (.inl false)
      · obtain rfl : e ω' = ω := ((C.aux_iff_lem_644 R ..).1 h').2
        exact ⟨.inl (r, i, ω'), rfl⟩
      · cases h'
    · exact ⟨.inr u, rfl⟩
  · rintro (_ | _) <;> exact le_rfl

theorem aux_eq_lem_12427 [Nonempty Ω'] {R' : finsetOptionDef κ E Ω'} {R : finsetOptionDef κ E Ω} (e : Ω' ≃ Ω)
    (h : ∀ q a b, R q (e a) (e b) ↔ R' q a b) (β : κ → ℝ) : C.auxDef_140 R' β = C.auxDef_140 R β :=
  have : Nonempty Ω := ⟨e (Classical.arbitrary Ω')⟩
  le_antisymm (C.aux_le_lem_3503 e e.injective (fun q a b => (h q a b).1) β)
    (C.aux_le_lem_3503 e.symm e.symm.injective (fun q a b h' => by simpa using (h q _ _).2 h') β)

theorem log_card_eq_of_finset_lem_4 [Nonempty Ω] [Fintype M] [Nonempty M] (R : finsetOptionDef κ E Ω) {S : Finset (finsetDef_450 E)} (ho : .inl false ∈ S)
    (β : κ → ℝ) : C.auxDef_140 (finsetDef_288 R S M) β = C.auxDef_140 R fun i => β i + C.φ.g S * Real.log (Fintype.card M) := by
  classical
  obtain ⟨m₀⟩ := ‹Nonempty M›
  have h1 := AuxNs160.log_card_lem_6 (N := C.aux_sym_10171 R) (b := Sum.isLeft) C.φ ho m₀ (by rintro (_ | _) _ <;> rfl) (C.aux_sym_8499 R)
    (C.wt R β)
  refine Eq.trans ?_ (h1.trans (le_antisymm ?_ ?_))
  · refine AuxNs160.aux_lem_611 (N := (C.aux_sym_10171 R).cat Sum.isLeft ho m₀) (N' := C.aux_sym_10171 (finsetDef_288 R S M)) _ _
      (Sum.elim (fun u => ⟨(.inl (u.1, u.2.1, u.2.2.1), u.2.2.2), .inl rfl⟩) fun u => ⟨(.inr u, m₀), .inr rfl⟩)
      ?_ ?_ ?_ (C.aux_sym_8499 _) ?_
    · rintro ⟨⟨⟨r, i, ω⟩ | u, m⟩, h⟩
      · exact ⟨.inl (r, i, ω, m), rfl⟩
      · obtain rfl : m = m₀ := h.resolve_left Bool.false_ne_true
        exact ⟨.inr u, rfl⟩
    · rintro (_ | _) <;> rfl
    · rintro (⟨r, i, ω, m⟩ | u) (⟨r', i', ω', m'⟩ | u') p
      · refine Prod.ext_iff.trans (((C.aux_iff_lem_644 R ..).and Iff.rfl).trans
          (Iff.trans ?_ (C.aux_iff_lem_644 (finsetDef_288 R S M) ..).symm))
        rw [iff_of_finset_lem_27 ho, and_assoc]
        by_cases hp : p ∈ S <;> simp [AuxNs160.cat, hp]
      · exact ⟨fun h => (by cases congrArg Prod.fst h), fun h => by cases h⟩
      · exact ⟨fun h => (by cases congrArg Prod.fst h), fun h => by cases h⟩
      · exact ⟨fun h => congrArg Sum.inr (Sum.inr.inj (congrArg Prod.fst h)),
          fun h => Prod.ext (congrArg Sum.inr (Sum.inr.inj h)) rfl⟩
    · rintro (_ | _) <;> rfl
  all_goals
    refine (AuxNs160.aux_le_lem_2833 _ _ (C.aux_sym_8499 R) (c := 0) ?_).trans_eq (add_zero _)
    rintro (_ | _) <;> simp [aux_sym_10171, wt, aux_sym_2772, aux_sym_204]

theorem log_sum_eq_of_finset_lem_6 [Nonempty Ω] (R : finsetOptionDef κ E Ω) {q : ℕ} (n : Fin q → ℕ) (hn : ∀ k, 0 < n k)
    (S : Fin q → Finset (finsetDef_450 E)) (ho : ∀ k, .inl false ∈ S k) {R' : finsetOptionDef κ E (Ω × ∀ k, Fin (n k))}
    (h : ∀ p a b, R' p a b ↔ R p a.1 b.1 ∧ ∀ k, optionDef_139 p ∈ S k → a.2 k = b.2 k) (β : κ → ℝ) :
    C.auxDef_140 R' β = C.auxDef_140 R fun i => β i + ∑ k, C.φ.g (S k) * Real.log (n k) := by
  induction q generalizing Ω β with
  | zero =>
    simp only [univ_eq_empty, sum_empty, add_zero]
    exact C.aux_eq_lem_12427 (Equiv.prodUnique _ _) (fun p a b => by simp [h]) β
  | succ q ih =>
    have h0 : Nonempty (Fin (n 0)) := ⟨⟨0, hn 0⟩⟩
    have hq : Nonempty (∀ k : Fin q, Fin (n k.succ)) := ⟨fun k => ⟨0, hn _⟩⟩
    let e : (Ω × Fin (n 0)) × (∀ k : Fin q, Fin (n k.succ)) ≃ Ω × ∀ k, Fin (n k) :=
      (Equiv.prodAssoc ..).trans ((Equiv.refl Ω).prodCongr (Fin.consEquiv fun k => Fin (n k)))
    rw [← C.aux_eq_lem_12427 (R' := fun p => (R' p).comap e) e (fun _ _ _ => Iff.rfl),
      ih (finsetDef_288 R (S 0) (Fin (n 0))) (fun k => n k.succ) (fun k => hn _) (fun k => S k.succ) (fun k => ho _)
        fun p a b => (h p _ _).trans (by simp [e, iff_of_finset_lem_20, Fin.forall_fin_succ, and_assoc]),
      C.log_card_eq_of_finset_lem_4 R (ho 0)]
    congr 1
    funext i
    rw [Fin.sum_univ_succ, Fintype.card_fin]
    ring

end aux_sym_190
end aux_sym_4249.AuxNs65.AuxNs1256
