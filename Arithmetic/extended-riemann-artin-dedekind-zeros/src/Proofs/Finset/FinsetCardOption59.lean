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
  rcases hx : ν o with ⟨g, q | a⟩ <;> simp [aux_sym_259, aux_sym_3123, ← hx]
lemma aux_injective_lem_257 : (aux_sym_3123 (𝓛 := 𝓛)).Injective := by
  rintro ⟨g, q | a⟩ ⟨g', q' | a'⟩ h <;> simp_all [aux_sym_3123]

variable {ν aux_sym_2516} {aux_sym_2767 : 𝓛.aux_sym_2924 → 𝓛.aux_sym_899 → F} {tg : 𝓛.aux_sym_2924 → 𝓛.aux_sym_9112 → Option (aux_sym_5128 ⊕ aux_sym_3127 × Bool)} (ho : OptionStruct tg aux_sym_2516)
include ho

lemma aux_eq_lem_7568 {n n' z} (h : aux_sym_259 ν aux_sym_2516 n = some z) (h' : aux_sym_259 ν aux_sym_2516 n' = some z) : n = n' := by
  obtain ⟨g, q | ⟨r, b⟩ | a⟩ := n <;> obtain ⟨g', q' | ⟨r', b'⟩ | a'⟩ := n' <;> rcases z with o | ⟨t, c⟩ <;>
    simp [aux_sym_259] at h h' <;> first | (have := ho.inj _ _ _ h.1 h'.1; simp_all) | (subst h; simp_all)

lemma aux_iff_lem_1718 {z n} : aux_sym_6703 ν aux_sym_2516 z = some n ↔ aux_sym_259 ν aux_sym_2516 n = some z := by
  unfold aux_sym_6703
  split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec, fun hn => congrArg some (aux_eq_lem_7568 ho h.choose_spec hn)⟩
  · exact ⟨fun e => absurd e (by simp), fun hn => absurd ⟨n, hn⟩ h⟩

lemma aux_iff_lem_1225 {j s n} : (optionDef_127 ν aux_sym_2516 aux_sym_2767 tg).src j s = some n ↔ ∃ z, tg j s = some z ∧ aux_sym_259 ν aux_sym_2516 n = some z := by
  simp only [optionDef_127, Option.bind_eq_some_iff, aux_iff_lem_1718 ho]

lemma aux_sym_8926 (o : aux_sym_5128) : aux_sym_6703 ν aux_sym_2516 (.inl o) = some (aux_sym_3123 (ν o)) := by
  exact (aux_iff_lem_1718 ho).2 (aux_eq_lem_1105 ν aux_sym_2516 o)
lemma aux_eq_lem_14598 {i t} (h : aux_sym_2516 i = some t) (b) :
    aux_sym_6703 ν aux_sym_2516 (.inr (t, b)) = some (i.1, .inr (.inl (i.2, b))) := by
  exact (aux_iff_lem_1718 ho).2 (by simp [aux_sym_259, h])

variable [Fintype aux_sym_3127] {E : (𝓛.aux_sym_1456 → F) → aux_sym_7418} {v : (aux_sym_5128 → aux_sym_7815 (𝓛.l + 1)) → aux_sym_7418} (hw : optionSumProdDef_2 E aux_sym_2767 tg v)
include hw

omit ho in
lemma aux_eq_lem_379 {j s j' s' z} (h : tg j s = some z) (h' : tg j' s' = some z) : j = j' ∧ s = s' := by
  have key : ((j, s) : 𝓛.aux_sym_2924 × 𝓛.aux_sym_9112) = (j', s') := by
    rcases z with o | ⟨t, b⟩
    · exact (hw.1 o).unique h h'
    · exact (((hw.2.1 t).resolve_right fun hn => hn b j s h) b).unique h h'
  simpa using key

lemma aux_iff_lem_424 (t b) : (∃ i, aux_sym_2516 i = some t) ↔ ∃ j s, tg j s = some (.inr (t, b)) := by
  rw [ho.used t]
  rcases hw.2.1 t with h | h
  · exact ⟨fun _ => (h b).exists.elim fun _ hs => ⟨_, _, hs⟩, fun _ => (h true).exists.elim fun _ hs => ⟨_, _, hs⟩⟩
  · exact ⟨fun ⟨j, s, hs⟩ => (h true j s hs).elim, fun ⟨j, s, hs⟩ => (h b j s hs).elim⟩

lemma aux_eq_lem_1866 {n z} (h : aux_sym_259 ν aux_sym_2516 n = some z) : ∃ j s, tg j s = some z := by
  obtain ⟨g, q | ⟨r, b⟩ | a⟩ := n <;> simp [aux_sym_259] at h
  · subst h; exact (hw.1 _).exists.elim fun _ hs => ⟨_, _, hs⟩
  · obtain ⟨t, ht, rfl⟩ := h; exact (aux_iff_lem_424 ho hw t b).1 ⟨_, ht⟩
  · subst h; exact (hw.1 _).exists.elim fun _ hs => ⟨_, _, hs⟩

private lemma aux_eq_lem_7526 {j s j' s' n} (h : (optionDef_127 ν aux_sym_2516 aux_sym_2767 tg).src j s = some n)
    (h' : (optionDef_127 ν aux_sym_2516 aux_sym_2767 tg).src j' s' = some n) : j = j' ∧ s = s' := by
  obtain ⟨z, hz, hn⟩ := (aux_iff_lem_1225 ho).1 h
  obtain ⟨z', hz', hn'⟩ := (aux_iff_lem_1225 ho).1 h'
  obtain rfl : z = z' := Option.some.inj (hn.symm.trans hn')
  exact aux_eq_lem_379 hw hz hz'

lemma aux_eq_lem_8206 {j s n} (h : (optionDef_127 ν aux_sym_2516 aux_sym_2767 tg).src j s = some n) :
    (optionDef_127 ν aux_sym_2516 aux_sym_2767 tg).aux_sym_935 n = some j.2.1 := by
  have he : ∃ s : 𝓛.aux_sym_2924 × 𝓛.aux_sym_9112, (optionDef_127 ν aux_sym_2516 aux_sym_2767 tg).src s.1 s.2 = some n := ⟨(j, s), h⟩
  rw [aux_sym_3711.aux_sym_935, dite_eq_left he, (aux_eq_lem_7526 ho hw he.choose_spec h).1]

lemma aux_iff_lem_80 {n} : (optionDef_127 ν aux_sym_2516 aux_sym_2767 tg).aux_sym_935 n = none ↔ aux_sym_259 ν aux_sym_2516 n = none := by
  refine ⟨fun h => by_contra fun hn => ?_, fun h => dite_eq_right fun ⟨⟨j, s⟩, hs⟩ => ?_⟩
  · obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hn
    obtain ⟨j, s, hs⟩ := aux_eq_lem_1866 ho hw hz
    simp [aux_eq_lem_8206 ho hw ((aux_iff_lem_1225 ho).2 ⟨z, hs, hz⟩)] at h
  · obtain ⟨z, -, hz⟩ := (aux_iff_lem_1225 ho).1 hs
    simp [h] at hz

lemma aux_eq_lem_3276 {n c} (h : (optionDef_127 ν aux_sym_2516 aux_sym_2767 tg).aux_sym_935 n = some c) :
    ∃ j s, j.2.1 = c ∧ tg j s = aux_sym_259 ν aux_sym_2516 n := by
  have aux_sym_8036 : aux_sym_259 ν aux_sym_2516 n ≠ none := fun hn => by simp [(aux_iff_lem_80 ho hw).2 hn] at h
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 aux_sym_8036
  obtain ⟨j, s, hs⟩ := aux_eq_lem_1866 ho hw hz
  refine ⟨j, s, ?_, hs.trans hz.symm⟩
  rw [aux_eq_lem_8206 ho hw ((aux_iff_lem_1225 ho).2 ⟨z, hs, hz⟩)] at h
  exact Option.some.inj h

omit ho in
lemma sum_le_lem_20 : ∑ p, wt (fun s => aux_sym_2738 ν ((tg p s).bind Sum.getLeft?)) ≤ 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) := by
  have hsum : ∑ p, wt (fun s => aux_sym_2738 ν ((tg p s).bind Sum.getLeft?)) =
      #{x : 𝓛.aux_sym_2924 × 𝓛.aux_sym_9112 | aux_sym_2738 ν ((tg x.1 x.2).bind Sum.getLeft?) = 1} := by
    simp only [wt, Finset.card_filter, Fintype.sum_prod_type]
  rw [hsum]
  calc _ ≤ #((univ : Finset (zmodDef 𝓛.T × 𝓛.aux_sym_4462)).image
        fun w => (some (.inl (ν.symm (w.1, .inl w.2))) : Option (aux_sym_5128 ⊕ aux_sym_3127 × Bool))) := by
        refine card_le_card_of_injOn (fun x => tg x.1 x.2) (fun x hx => ?_) (fun x hx y hy hxy => ?_)
        · simp only [mem_coe, mem_filter, mem_univ, true_and, aux_sym_2738, aux_sym_9302, Option.bind_eq_some_iff,
            Sum.getLeft?_eq_some_iff] at hx
          obtain ⟨w, z, hz, rfl⟩ := hx
          simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range]
          exact ⟨w, hz.symm⟩
        · simp only [mem_coe, mem_filter, mem_univ, true_and, aux_sym_2738, aux_sym_9302, Option.bind_eq_some_iff] at hx
          obtain ⟨w, z, hz, -⟩ := hx
          obtain ⟨h1, h2⟩ := aux_eq_lem_379 hw hz (by rw [← show tg x.1 x.2 = tg y.1 y.2 from hxy]; exact hz)
          exact Prod.ext h1 h2
    _ ≤ #(univ : Finset (zmodDef 𝓛.T × 𝓛.aux_sym_4462)) := card_image_le
    _ = 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) := by simp

lemma sum_le_lem_458 (c) : #{o : zmodDef 𝓛.T × 𝓛.aux_sym_4462 | (optionDef_127 ν aux_sym_2516 aux_sym_2767 tg).aux_sym_935 (o.1, .inl o.2) = some c} ≤
    ∑ a : zmodDef 𝓛.T × 𝓛.aux_sym_5425, wt fun s => aux_sym_2738 ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?) := by
  have hsum : ∑ a : zmodDef 𝓛.T × 𝓛.aux_sym_5425, wt (fun s => aux_sym_2738 ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?)) =
      #{x : (zmodDef 𝓛.T × 𝓛.aux_sym_5425) × 𝓛.aux_sym_9112 | aux_sym_2738 ν ((tg (x.1.1, c, x.1.2) x.2).bind Sum.getLeft?) = 1} := by
    simp only [wt, Finset.card_filter, Fintype.sum_prod_type]
  rw [hsum]
  calc _ ≤ #(((univ : Finset ((zmodDef 𝓛.T × 𝓛.aux_sym_5425) × 𝓛.aux_sym_9112)).filter
        fun x => aux_sym_2738 ν ((tg (x.1.1, c, x.1.2) x.2).bind Sum.getLeft?) = 1).image
        fun x => tg (x.1.1, c, x.1.2) x.2) := by
        refine card_le_card_of_injOn (fun o => (some (.inl (ν.symm (o.1, .inl o.2))) : Option (aux_sym_5128 ⊕ aux_sym_3127 × Bool)))
          (fun o ho' => ?_) (fun o _ o' _ h => ?_)
        · simp only [mem_coe, mem_filter, mem_univ, true_and] at ho'
          obtain ⟨j, s, rfl, hs⟩ := aux_eq_lem_3276 ho hw ho'
          simp only [coe_image, coe_filter, mem_univ, true_and, Set.mem_image]
          refine ⟨((j.1, j.2.2), s), ?_, hs.trans (by simp [aux_sym_259])⟩
          simp only [aux_sym_2738, aux_sym_9302]
          exact ⟨o, by simp [hs, aux_sym_259]⟩
        · simpa [Prod.ext_iff] using h
    _ ≤ _ := card_image_le

lemma of_card_sum_lem_2 (h4 : card 𝓛.aux_sym_9112 ≤ 2 ^ 𝓛.T) (hb : ∀ c, (𝓛.H + 1) *
      ∑ a : zmodDef 𝓛.T × 𝓛.aux_sym_5425, wt (fun s => aux_sym_2738 ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?)) ≤
      ∑ p, wt (fun s => aux_sym_2738 ν ((tg p s).bind Sum.getLeft?)) + (𝓛.H + 1) * card 𝓛.aux_sym_9112) :
    (optionDef_127 ν aux_sym_2516 aux_sym_2767 tg).AuxNs149 := by
  refine ⟨fun n j s j' s' h h' => aux_eq_lem_7526 ho hw h h', fun g q => ?_, fun g a => ?_, fun g r => ?_, fun c => ?_⟩
  · simp [aux_iff_lem_80 ho hw, aux_sym_259]
  · simp [aux_iff_lem_80 ho hw, aux_sym_259]
  · simp [aux_iff_lem_80 ho hw, aux_sym_259]
  · refine (sum_le_lem_458 ho hw c).trans (Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos 𝓛.H))
    calc _ ≤ _ := hb c
      _ ≤ 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) + (𝓛.H + 1) * 2 ^ 𝓛.T :=
        Nat.add_le_add (sum_le_lem_20 hw) (Nat.mul_le_mul_left _ h4)
      _ = (𝓛.H + 1) * ((𝓛.π + 1) * 2 ^ 𝓛.T) := by ring

lemma aux_eq_lem_11497 (w : AuxStruct101 𝓛 → aux_sym_7815 (𝓛.l + 1)) : (optionDef_127 ν aux_sym_2516 aux_sym_2767 tg).val E w = v fun o => w (ν o) := by
  have h_step_18955 : ∀ i, (optionDef_127 ν aux_sym_2516 aux_sym_2767 tg).aux_sym_935 (i.1, .inr (.inl (i.2, false))) = none ↔ aux_sym_2516 i = none :=
    fun i => by rw [aux_iff_lem_80 ho hw]; simp [aux_sym_259]
  have h_step_32090 : ∀ (y : aux_sym_3127 → aux_sym_7815 (𝓛.l + 1)) j s, ((optionDef_127 ν aux_sym_2516 aux_sym_2767 tg).src j s).elim 0
      (fun n => n.2.elim (fun q => w (n.1, .inl q))
        (Sum.elim (fun r => (aux_sym_2516 (n.1, r.1)).elim 0 y) fun a => w (n.1, .inr a))) =
      (tg j s).elim 0 (Sum.elim (fun o => w (ν o)) fun t => y t.1) := by
    intro y j s
    rcases hz : tg j s with _ | o | ⟨t, b⟩
    · simp [optionDef_127, hz]
    · rw [show (optionDef_127 ν aux_sym_2516 aux_sym_2767 tg).src j s = some (aux_sym_3123 (ν o)) by simp [optionDef_127, hz, aux_sym_8926 ho]]
      rcases hx : ν o with ⟨g, q | a⟩ <;> simp [aux_sym_3123, hx]
    · obtain ⟨i, hi⟩ := (aux_iff_lem_424 ho hw t b).2 ⟨j, s, hz⟩
      rw [show (optionDef_127 ν aux_sym_2516 aux_sym_2767 tg).src j s = some (i.1, .inr (.inl (i.2, b))) by simp [optionDef_127, hz, aux_eq_lem_14598 ho hi]]
      simp [hi]
  rw [hw.2.2, aux_sym_3711.val]
  symm
  refine sum_eq_lem_328 (fun y i => (aux_sym_2516 i).elim 0 y) (fun y _ => ⟨fun i hi => ?_, ?_⟩) (fun a b ha hb hab => ?_)
    (fun y' hy' => ?_)
  · simp [(h_step_18955 i).1 hi]
  · refine Finset.prod_congr rfl fun j _ => congrArg E (funext fun p => ?_)
    rcases p with _ | ⟨s, k⟩
    · rfl
    · exact congrFun (h_step_32090 y j s) k
  · funext t
    by_cases ht : ∃ i, aux_sym_2516 i = some t
    · obtain ⟨i, hi⟩ := ht
      simpa [hi] using congrFun hab i
    · have hn : ∀ b' j s, tg j s ≠ some (.inr (t, b')) := fun b' j s h => ht ((aux_iff_lem_424 ho hw t b').2 ⟨j, s, h⟩)
      rw [ha t hn, hb t hn]
  · refine ⟨fun t => if h : ∃ i, aux_sym_2516 i = some t then y' h.choose else 0, fun t ht => ?_, funext fun i => ?_⟩
    · dsimp only
      rw [dite_eq_right]
      rintro ⟨i, hi⟩
      obtain ⟨j, s, h⟩ := (aux_iff_lem_424 ho hw t true).1 ⟨i, hi⟩
      exact ht true j s h
    · rcases hi : aux_sym_2516 i with _ | t
      · exact (hy' i ((h_step_18955 i).2 hi)).symm
      · have h : ∃ i, aux_sym_2516 i = some t := ⟨i, hi⟩
        simp only [Option.elim, dite_eq_left h]
        rw [ho.inj _ _ t h.choose_spec hi]

end AuxNs5827
end
end aux_sym_4249.AuxNs385
