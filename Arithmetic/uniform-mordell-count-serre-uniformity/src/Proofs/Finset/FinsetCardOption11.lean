module

public import Proofs.Finset.FinsetCardOptionDefs2

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.aux_sym_209

namespace AuxNs5827
variable {𝓛 : aux_sym_4874} {aux_sym_5128 aux_sym_3127 : Type}

abbrev AuxStruct101 (𝓛 : aux_sym_4874) := zmodDef 𝓛.T × (𝓛.aux_sym_4462 ⊕ Fin 𝓛.aux_sym_4055)
abbrev AuxNs11 (𝓛 : aux_sym_4874) := zmodDef 𝓛.T × Fin 𝓛.aux_sym_9152

structure OptionStruct {aux_sym_2924 aux_sym_9112 I : Type} (tg : aux_sym_2924 → aux_sym_9112 → Option (aux_sym_5128 ⊕ aux_sym_3127 × Bool)) (aux_sym_2516 : I → Option aux_sym_3127) : Prop where
  inj : ∀ i i' t, aux_sym_2516 i = some t → aux_sym_2516 i' = some t → i = i'
  used : ∀ t, (∃ i, aux_sym_2516 i = some t) ↔ ∃ j s, tg j s = some (.inr (t, true))

variable (ν : aux_sym_5128 ≃ AuxStruct101 𝓛) (aux_sym_2516 : AuxNs11 𝓛 → Option aux_sym_3127)
def aux_sym_259 (n : 𝓛.AuxStruct196) : Option (aux_sym_5128 ⊕ aux_sym_3127 × Bool) :=
  n.2.elim (fun q => some (.inl (ν.symm (n.1, .inl q)))) (Sum.elim
    (fun r => (aux_sym_2516 (n.1, r.1)).map fun t => .inr (t, r.2)) fun a => some (.inl (ν.symm (n.1, .inr a))))
def aux_sym_6703 (z : aux_sym_5128 ⊕ aux_sym_3127 × Bool) : Option 𝓛.AuxStruct196 :=
  if h : ∃ n, aux_sym_259 ν aux_sym_2516 n = some z then some h.choose else none
def optionDef_127 (aux_sym_2767 : 𝓛.aux_sym_2924 → 𝓛.aux_sym_899 → F) (tg : 𝓛.aux_sym_2924 → 𝓛.aux_sym_9112 → Option (aux_sym_5128 ⊕ aux_sym_3127 × Bool)) : aux_sym_3711 𝓛 :=
  ⟨aux_sym_2767, fun j s => (tg j s).bind (aux_sym_6703 ν aux_sym_2516)⟩
def aux_sym_2738 (o : Option aux_sym_5128) : F := aux_sym_294 (∃ w : zmodDef 𝓛.T × 𝓛.aux_sym_4462, o = some (ν.symm (w.1, .inl w.2)))
def aux_sym_3123 (o : AuxStruct101 𝓛) : 𝓛.AuxStruct196 := (o.1, o.2.map id .inr)

lemma aux_eq_lem_1105 (o : aux_sym_5128) : aux_sym_259 ν aux_sym_2516 (aux_sym_3123 (ν o)) = some (.inl o) := by
  obtain ⟨⟨g, q | a⟩, rfl⟩ := ν.symm.surjective o <;> simp [aux_sym_259, aux_sym_3123]
lemma aux_injective_lem_257 : (aux_sym_3123 (𝓛 := 𝓛)).Injective := by
  rintro ⟨g, q | a⟩ ⟨g', q' | a'⟩ <;> simp [aux_sym_3123]

variable {ν aux_sym_2516} {aux_sym_2767 : 𝓛.aux_sym_2924 → 𝓛.aux_sym_899 → F} {tg : 𝓛.aux_sym_2924 → 𝓛.aux_sym_9112 → Option (aux_sym_5128 ⊕ aux_sym_3127 × Bool)} (ho : OptionStruct tg aux_sym_2516)
include ho

lemma aux_eq_lem_7568 {n n' z} (h : aux_sym_259 ν aux_sym_2516 n = some z) (h' : aux_sym_259 ν aux_sym_2516 n' = some z) : n = n' := by
  rw [← h'] at h
  have hz : aux_sym_259 ν aux_sym_2516 n' ≠ none := by simp [h']
  obtain ⟨g, q | ⟨r, b⟩ | a⟩ := n <;> obtain ⟨g', q' | ⟨r', b'⟩ | a'⟩ := n' <;>
    simp only [aux_sym_259, Sum.elim_inl, Sum.elim_inr] at h hz
  case inr.inl.inr.inl =>
    rcases e : aux_sym_2516 (g, r) with _ | t <;> rcases e' : aux_sym_2516 (g', r') with _ | t' <;> simp [e, e'] at h hz
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ho.inj _ _ _ e e')
    rfl
  all_goals first | (simp at h; done) | simpa using h

lemma aux_iff_lem_1718 {z n} : aux_sym_6703 ν aux_sym_2516 z = some n ↔ aux_sym_259 ν aux_sym_2516 n = some z := by
  unfold aux_sym_6703
  split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec, fun e => congrArg _ (aux_eq_lem_7568 ho h.choose_spec e)⟩
  · simpa using fun e => h ⟨n, e⟩

lemma aux_iff_lem_1225 {j s n} : (optionDef_127 ν aux_sym_2516 aux_sym_2767 tg).src j s = some n ↔ ∃ z, tg j s = some z ∧ aux_sym_259 ν aux_sym_2516 n = some z := by
  simp only [optionDef_127, Option.bind_eq_some_iff, aux_iff_lem_1718 ho]

lemma aux_sym_8926 (o : aux_sym_5128) : aux_sym_6703 ν aux_sym_2516 (.inl o) = some (aux_sym_3123 (ν o)) := (aux_iff_lem_1718 ho).2 (aux_eq_lem_1105 ..)
lemma aux_eq_lem_14598 {i t} (h : aux_sym_2516 i = some t) (b) :
    aux_sym_6703 ν aux_sym_2516 (.inr (t, b)) = some (i.1, .inr (.inl (i.2, b))) := (aux_iff_lem_1718 ho).2 (by simp [aux_sym_259, h])

variable [Fintype aux_sym_3127] {E : (𝓛.aux_sym_1456 → F) → aux_sym_7418} {v : (aux_sym_5128 → aux_sym_7815 (𝓛.l + 1)) → aux_sym_7418} (hw : optionSumProdDef_2 E aux_sym_2767 tg v)
include hw

omit ho in
lemma aux_eq_lem_379 {j s j' s' z} (h : tg j s = some z) (h' : tg j' s' = some z) : j = j' ∧ s = s' := by
  refine Prod.mk.inj (?_ : (j, s) = (j', s'))
  rcases z with o | ⟨t, b⟩
  · exact (hw.1 o).unique h h'
  · exact ((hw.2.1 t).resolve_right (fun o => o b j s h) b).unique h h'

lemma aux_iff_lem_424 (t b) : (∃ i, aux_sym_2516 i = some t) ↔ ∃ j s, tg j s = some (.inr (t, b)) := by
  have k : ∀ b b', (∃ j s, tg j s = some (.inr (t, b))) → ∃ j s, tg j s = some (.inr (t, b')) :=
    fun b b' ⟨j, s, h⟩ => let ⟨p, e, _⟩ := (hw.2.1 t).resolve_right (fun o => o b j s h) b'; ⟨p.1, p.2, e⟩
  exact (ho.used t).trans ⟨k _ _, k _ _⟩

lemma aux_eq_lem_1866 {n z} (h : aux_sym_259 ν aux_sym_2516 n = some z) : ∃ j s, tg j s = some z := by
  rcases z with o | ⟨t, b⟩
  · exact let ⟨p, e, _⟩ := hw.1 o; ⟨p.1, p.2, e⟩
  · refine (aux_iff_lem_424 ho hw t b).1 ?_
    obtain ⟨g, q | ⟨r, b⟩ | a⟩ := n <;> simp [aux_sym_259] at h
    exact ⟨_, h.1⟩

lemma aux_eq_lem_8206 {j s n} (h : (optionDef_127 ν aux_sym_2516 aux_sym_2767 tg).src j s = some n) :
    (optionDef_127 ν aux_sym_2516 aux_sym_2767 tg).aux_sym_935 n = some j.2.1 := by
  have e : ∃ p : 𝓛.aux_sym_2924 × 𝓛.aux_sym_9112, (optionDef_127 ν aux_sym_2516 aux_sym_2767 tg).src p.1 p.2 = some n := ⟨(j, s), h⟩
  obtain ⟨z, a, b⟩ := (aux_iff_lem_1225 ho).1 h
  obtain ⟨z', a', b'⟩ := (aux_iff_lem_1225 ho).1 e.choose_spec
  obtain rfl : z = z' := Option.some.inj (b.symm.trans b')
  rw [aux_sym_3711.aux_sym_935, dite_eq_left e, (aux_eq_lem_379 hw a a').1]

lemma aux_iff_lem_80 {n} : (optionDef_127 ν aux_sym_2516 aux_sym_2767 tg).aux_sym_935 n = none ↔ aux_sym_259 ν aux_sym_2516 n = none := by
  rcases e : aux_sym_259 ν aux_sym_2516 n with _ | z
  · simp [aux_sym_3711.aux_sym_935, aux_iff_lem_1225 ho, e]
  · obtain ⟨j, s, h⟩ := aux_eq_lem_1866 ho hw e
    simp [aux_eq_lem_8206 ho hw ((aux_iff_lem_1225 ho).2 ⟨z, h, e⟩)]

lemma aux_eq_lem_3276 {n c} (h : (optionDef_127 ν aux_sym_2516 aux_sym_2767 tg).aux_sym_935 n = some c) :
    ∃ j s, j.2.1 = c ∧ tg j s = aux_sym_259 ν aux_sym_2516 n := by
  obtain ⟨z, e⟩ := Option.ne_none_iff_exists'.1 (mt (aux_iff_lem_80 (ν := ν) (n := n) ho hw).2 (by simp [h]))
  obtain ⟨j, s, a⟩ := aux_eq_lem_1866 ho hw e
  exact ⟨j, s, Option.some.inj ((aux_eq_lem_8206 ho hw ((aux_iff_lem_1225 ho).2 ⟨z, a, e⟩)).symm.trans h), a.trans e.symm⟩

omit ho in
lemma sum_le_lem_20 : ∑ p, wt (fun s => aux_sym_2738 ν ((tg p s).bind Sum.getLeft?)) ≤ 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) := by
  have e : ∑ p, wt (fun s => aux_sym_2738 ν ((tg p s).bind Sum.getLeft?)) =
      #{p : 𝓛.aux_sym_2924 × 𝓛.aux_sym_9112 | aux_sym_2738 ν ((tg p.1 p.2).bind Sum.getLeft?) = 1} := by
    simp only [wt, card_filter, Fintype.sum_prod_type (α₁ := 𝓛.aux_sym_2924)]
  have k : ∀ p : 𝓛.aux_sym_2924 × 𝓛.aux_sym_9112, ∃ w : Option (zmodDef 𝓛.T × 𝓛.aux_sym_4462), aux_sym_2738 ν ((tg p.1 p.2).bind Sum.getLeft?) = 1 →
      ∃ u, w = some u ∧ tg p.1 p.2 = some (.inl (ν.symm (u.1, .inl u.2))) := fun p => by
    by_cases h : aux_sym_2738 ν ((tg p.1 p.2).bind Sum.getLeft?) = 1
    · obtain ⟨u, hu⟩ := aux_sym_9302.1 h
      exact ⟨some u, fun _ => ⟨u, rfl, by simpa [Option.bind_eq_some_iff] using hu⟩⟩
    · exact ⟨none, (absurd · h)⟩
  choose w hw' using k
  rw [e]
  refine (card_le_card_of_injOn (t := univ.map .some) w (fun p hp => ?_) fun p hp p' hp' o => ?_).trans (by simp)
  · obtain ⟨u, a, -⟩ := hw' p (by simpa using hp)
    simp [a]
  · obtain ⟨u, a, b⟩ := hw' p (by simpa using hp)
    obtain ⟨u', a', b'⟩ := hw' p' (by simpa using hp')
    obtain rfl : u = u' := Option.some.inj (a.symm.trans (o.trans a'))
    exact Prod.ext (aux_eq_lem_379 hw b b').1 (aux_eq_lem_379 hw b b').2

lemma sum_le_lem_458 (c) : #{o : zmodDef 𝓛.T × 𝓛.aux_sym_4462 | (optionDef_127 ν aux_sym_2516 aux_sym_2767 tg).aux_sym_935 (o.1, .inl o.2) = some c} ≤
    ∑ a : zmodDef 𝓛.T × 𝓛.aux_sym_5425, wt fun s => aux_sym_2738 ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?) := by
  have e : ∑ a : zmodDef 𝓛.T × 𝓛.aux_sym_5425, wt (fun s => aux_sym_2738 ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?)) =
      #{p : (zmodDef 𝓛.T × 𝓛.aux_sym_5425) × 𝓛.aux_sym_9112 | aux_sym_2738 ν ((tg (p.1.1, c, p.1.2) p.2).bind Sum.getLeft?) = 1} := by
    simp only [wt, card_filter, Fintype.sum_prod_type (α₁ := zmodDef 𝓛.T × 𝓛.aux_sym_5425)]
  rw [e, ← card_image_of_injective _ (f := fun o : zmodDef 𝓛.T × 𝓛.aux_sym_4462 =>
    (some (.inl (ν.symm (o.1, .inl o.2))) : Option (aux_sym_5128 ⊕ aux_sym_3127 × Bool))) (fun o o' h => by simpa [Prod.ext_iff] using h)]
  refine le_trans (card_le_card fun z hz => ?_) (card_image_le (f := fun p => tg (p.1.1, c, p.1.2) p.2))
  obtain ⟨o, h, rfl⟩ := mem_image.1 hz
  obtain ⟨j, s, rfl, a⟩ := aux_eq_lem_3276 ho hw (mem_filter.1 h).2
  refine mem_image.2 ⟨((j.1, j.2.2), s), mem_filter.2 ⟨mem_univ _, ?_⟩, a⟩
  exact aux_sym_9302.2 ⟨o, by rw [show tg _ _ = _ from a]; rfl⟩

lemma of_card_sum_lem_2 (h4 : card 𝓛.aux_sym_9112 ≤ 2 ^ 𝓛.T) (hb : ∀ c, (𝓛.H + 1) *
      ∑ a : zmodDef 𝓛.T × 𝓛.aux_sym_5425, wt (fun s => aux_sym_2738 ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?)) ≤
      ∑ p, wt (fun s => aux_sym_2738 ν ((tg p s).bind Sum.getLeft?)) + (𝓛.H + 1) * card 𝓛.aux_sym_9112) :
    (optionDef_127 ν aux_sym_2516 aux_sym_2767 tg).AuxNs149 := by
  refine ⟨fun n j s j' s' h h' => ?_, fun g q => ?_, fun g a => ?_, fun g r => ?_, fun c => ?_⟩
  · obtain ⟨z, a, b⟩ := (aux_iff_lem_1225 ho).1 h
    obtain ⟨z', a', b'⟩ := (aux_iff_lem_1225 ho).1 h'
    obtain rfl : z = z' := Option.some.inj (b.symm.trans b')
    exact aux_eq_lem_379 hw a a'
  · simp [aux_iff_lem_80 ho hw, aux_sym_259]
  · simp [aux_iff_lem_80 ho hw, aux_sym_259]
  · simp [aux_iff_lem_80 ho hw, aux_sym_259]
  · refine (sum_le_lem_458 ho hw c).trans (Nat.le_of_mul_le_mul_left ((hb c).trans ?_) 𝓛.H.succ_pos)
    have := sum_le_lem_20 (ν := ν) hw
    nlinarith [Nat.mul_le_mul_left (𝓛.H + 1) h4]

lemma aux_eq_lem_11497 (w : AuxStruct101 𝓛 → aux_sym_7815 (𝓛.l + 1)) : (optionDef_127 ν aux_sym_2516 aux_sym_2767 tg).val E w = v fun o => w (ν o) := by
  have un : ∀ t, (∀ b j s, tg j s ≠ some (.inr (t, b))) ↔ ∀ i, aux_sym_2516 i ≠ some t := fun t =>
    ⟨fun h i e => let ⟨j, s, a⟩ := (aux_iff_lem_424 ho hw t true).1 ⟨i, e⟩; h _ j s a,
      fun h b j s a => let ⟨i, e⟩ := (aux_iff_lem_424 ho hw t b).2 ⟨j, s, a⟩; h i e⟩
  have cn : ∀ i : AuxNs11 𝓛, (optionDef_127 ν aux_sym_2516 aux_sym_2767 tg).aux_sym_935 (i.1, .inr (.inl (i.2, false))) = none ↔ aux_sym_2516 i = none :=
    fun i => by simp [aux_iff_lem_80 ho hw, aux_sym_259]
  rw [hw.2.2, aux_sym_3711.val]
  simp only [un, cn]
  refine (sum_eq_lem_328 (fun y i => (aux_sym_2516 i).elim 0 y) (fun y _ => ⟨fun i e => by simp [e], ?_⟩)
    (fun y y' h h' e => funext fun t => ?_) fun y h => ?_).symm
  · refine prod_congr rfl fun j _ => congrArg E (congrArg _ (funext fun s => congrFun ?_ s.2))
    simp only [optionDef_127]
    rcases e : tg j s.1 with _ | o | ⟨t, b⟩
    · rfl
    · rw [Option.bind_some, aux_sym_8926 ho]
      simp only [Option.elim_some, Sum.elim_inl]
      obtain ⟨g, q | a⟩ := ν o <;> rfl
    · obtain ⟨i, hi⟩ := (aux_iff_lem_424 ho hw t b).2 ⟨_, _, e⟩
      rw [Option.bind_some, aux_eq_lem_14598 ho hi]
      simp [hi]
  · by_cases q : ∃ i, aux_sym_2516 i = some t
    · obtain ⟨i, hi⟩ := q
      simpa [hi] using congrFun e i
    · rw [h t (not_exists.1 q), h' t (not_exists.1 q)]
  · refine ⟨fun t => if q : ∃ i, aux_sym_2516 i = some t then y q.choose else 0, fun t q => dite_eq_right (not_exists.2 q),
      funext fun i => ?_⟩
    rcases e : aux_sym_2516 i with _ | t
    · exact (h i e).symm
    · have q : ∃ i, aux_sym_2516 i = some t := ⟨i, e⟩
      rw [Option.elim_some, dite_eq_left q, ho.inj _ _ _ q.choose_spec e]

end AuxNs5827
end
end aux_sym_4249.AuxNs385
