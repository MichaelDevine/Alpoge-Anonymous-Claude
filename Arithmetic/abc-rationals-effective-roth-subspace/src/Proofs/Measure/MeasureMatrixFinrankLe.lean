module

public import Proofs.Measure.MeasureSubmoduleLinearMap3
public import Proofs.Matrix.MatrixFinrankSubmodule3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
variable {p : ℕ} [Fact p.Prime] {j d : ℕ} {g g' : aux_sym_2902 p j} {s s' : Finset ℕ} {AuxStruct50 h_step_46006 : Submodule (ZMod p) (auxDef_270 p)}

namespace aux_sym_7945
theorem aux_le_lem_115 (p j : ℕ) [hp : Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  hp.out.two_le.trans (Nat.le_self_pow j.succ_ne_zero p)

def aux_sym_205 : aux_sym_2902 p j →* AuxNs4788 (ZMod p) := (zmod_eq_lem_14 (p := p) (n := j)).choose
theorem aux_eq_lem_1363 (g : aux_sym_2902 p j) (a : aux_sym_7019 p j) : (aux_sym_205 g).1 (zmodDef_53 a) = zmodDef_53 (g.1 a) :=
  (zmod_eq_lem_14 (p := p) (n := j)).choose_spec.2.1 g a
theorem aux_lem_477 {h : AuxNs4788 (ZMod p)} (hh : AuxNs4788.AuxStruct101 h d) : ∃ g : aux_sym_2902 p j, aux_sym_205 g = h ∧ AuxNs4788.AuxStruct101 g d :=
  (zmod_eq_lem_14 (p := p) (n := j)).choose_spec.2.2 h d hh

theorem zmod_eq_lem_244 (n : ℕ) : aux_sym_1611 p 0 (n : ZMod (p ^ (j + 1))) = n := by
  rw [aux_sym_1611, pow_zero, Nat.div_one, ZMod.val_natCast]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 ((Nat.mod_modEq _ _).of_dvd (dvd_pow_self p j.succ_ne_zero))
theorem zmod_eq_lem_151 (x : ZMod p) : aux_sym_1611 p 0 (x.val : ZMod (p ^ (j + 1))) = x := by
  rw [zmod_eq_lem_244, ZMod.natCast_zmod_val]
theorem aux_eq_lem_11311 (a : aux_sym_7019 p j) (l : ℕ) : zmodDef_53 a l = aux_sym_1611 p 0 (a l) := rfl
theorem finsupp_eq_lem_118 (l : ℕ) : zmodDef_53 (aux_sym_253 l : aux_sym_7019 p j) = Finsupp.single l 1 := by
  rw [zmodDef_53, Finsupp.mapRange_single, ← Nat.cast_one (R := ZMod (p ^ (j + 1))), zmod_eq_lem_244, Nat.cast_one]
theorem aux_eq_lem_8300 (a b : aux_sym_7019 p j) : zmodDef_53 (a + b) = zmodDef_53 a + zmodDef_53 b := Finsupp.ext fun _ => aux_sym_1907 _ _
theorem eq_of_zmod_lem_286 (c : ZMod (p ^ (j + 1))) (a : aux_sym_7019 p j) : zmodDef_53 (c • a) = aux_sym_1611 p 0 c • zmodDef_53 a :=
  Finsupp.ext fun _ => aux_sym_2518 _ _
theorem aux_surjective_lem_77 : Function.Surjective (zmodDef_53 : aux_sym_7019 p j → auxDef_270 p) := fun v =>
  ⟨v.mapRange (fun x => (x.val : ZMod (p ^ (j + 1)))) (by simp), Finsupp.ext fun l => zmod_eq_lem_151 (v l)⟩
theorem zmod_mem_lem_4 {a : aux_sym_7019 p j} (h : a.support ⊆ s) : zmodDef_53 a ∈ aux_sym_251 (ZMod p) s :=
  aux_sym_1381.2 (Finsupp.support_mapRange.trans h)
theorem finsupp_eq_lem_134 (g : aux_sym_2902 p j) (l : ℕ) : (aux_sym_205 g).1 (Finsupp.single l 1) = zmodDef_53 (aux_sym_53 g l) := by
  rw [← aux_eq_lem_1363, finsupp_eq_lem_118]
theorem aux_ne_zero_lem_581 (g : aux_sym_2902 p j) (l : ℕ) : zmodDef_53 (aux_sym_53 g l) ≠ 0 := by
  rw [← finsupp_eq_lem_134]
  simp
theorem aux_lem_6003 (hg : AuxNs4788.AuxStruct101 g d) : AuxNs4788.AuxStruct101 (aux_sym_205 g) d :=
  ⟨fun l hl => by rw [finsupp_eq_lem_134, aux_sym_53, hg.1 l hl, finsupp_eq_lem_118],
    fun l hl => by rw [finsupp_eq_lem_134]; exact aux_sym_1381.1 (zmod_mem_lem_4 (hg.2 l hl))⟩
theorem aux_le_lem_2622 {d d' : ℕ} (h : d ≤ d') : aux_sym_7833 p d ≤ aux_sym_7833 p d' :=
  Finsupp.supported_mono (Finset.coe_subset.2 (Finset.range_mono h))

theorem zmod_finset_iff_lem : AuxNs464 g s d AuxStruct50 ↔
    AuxNs4788.AuxStruct101 g d ∧ s ⊆ Finset.range d ∧ AuxStruct50 = (aux_sym_251 (ZMod p) s).map (aux_sym_205 g).1.toLinearMap := by
  simp only [AuxNs464, eq_of_finset_lem_221, Submodule.map_span, Set.image_image, LinearEquiv.coe_coe, finsupp_eq_lem_134]
theorem finset_lem_72 (hg : AuxNs4788.AuxStruct101 g d) : AuxNs464 g (Finset.range d) d (aux_sym_7833 p d) :=
  zmod_finset_iff_lem.2 ⟨hg, subset_rfl, (finset_eq_lem_89 (aux_lem_6003 hg)).symm⟩
theorem aux_lem_21194 (hg : AuxNs4788.AuxStruct101 g d) : AuxNs464 g ∅ d ⊥ := ⟨hg, Finset.empty_subset _, by simp⟩
theorem submodule_zmod_lem_7 (hg : AuxNs4788.AuxStruct101 g d) {i : ℕ} (hi : i < d) :
    AuxNs464 g {i} d (Submodule.span (ZMod p) {zmodDef_53 (aux_sym_53 g i)}) := ⟨hg, by simpa using hi, by simp⟩
end aux_sym_7945
open aux_sym_7945

namespace AuxNs464
theorem finrank_zmod_eq_lem_2 (h : AuxNs464 g s d AuxStruct50) : Module.finrank (ZMod p) AuxStruct50 = s.card := by
  rw [(zmod_finset_iff_lem.1 h).2.2, LinearEquiv.finrank_map_eq, finrank_eq_lem_46]
theorem mono (h : AuxNs464 g s d AuxStruct50) {d' : ℕ} (hd : d ≤ d') : AuxNs464 g s d' AuxStruct50 :=
  ⟨aux_lem_6645 h.1 hd, h.2.1.trans (Finset.range_mono hd), h.2.2⟩
theorem aux_decl_213 (h : AuxNs464 g s d AuxStruct50) (h' : AuxNs464 g s' d h_step_46006) : AuxNs464 g (s ∪ s') d (AuxStruct50 ⊔ h_step_46006) := by
  refine zmod_finset_iff_lem.2 ⟨h.1, Finset.union_subset h.2.1 h'.2.1, ?_⟩
  rw [(zmod_finset_iff_lem.1 h).2.2, (zmod_finset_iff_lem.1 h').2.2, ← Submodule.map_sup, ← Finsupp.supported_union,
    ← Finset.coe_union]
theorem aux_decl_208 (h : AuxNs464 g s d AuxStruct50) (h' : AuxNs464 g s' d h_step_46006) : AuxNs464 g (s ∩ s') d (AuxStruct50 ⊓ h_step_46006) := by
  refine zmod_finset_iff_lem.2 ⟨h.1, Finset.inter_subset_left.trans h.2.1, ?_⟩
  rw [(zmod_finset_iff_lem.1 h).2.2, (zmod_finset_iff_lem.1 h').2.2, ← Submodule.map_inf _ (aux_sym_205 g).1.injective,
    ← Finsupp.supported_inter, ← Finset.coe_inter]
theorem move (h : AuxNs464 g s d AuxStruct50) (hg : AuxNs4788.AuxStruct101 g' d) (e : ∀ a, zmodDef_53 a ∈ AuxStruct50 ↔ zmodDef_53 (g'.1 a) ∈ h_step_46006) :
    AuxNs464 (g' * g) s d h_step_46006 := by
  refine zmod_finset_iff_lem.2 ⟨aux_lem_2273 hg h.1, h.2.1, Submodule.ext fun v => ?_⟩
  obtain ⟨a, rfl⟩ := aux_surjective_lem_77 (j := j) v
  obtain ⟨a, rfl⟩ := g'.1.surjective a
  rw [← e, (zmod_finset_iff_lem.1 h).2.2, ← aux_eq_lem_1363, map_mul]
  exact exists_congr fun x => and_congr_right fun _ => (aux_sym_205 g').1.injective.eq_iff.symm
end AuxNs464

theorem finset_exists_of_submodule_zmod_lem {AuxStruct50 h_step_46006 : Submodule (ZMod p) (auxDef_270 p)} {d : ℕ} (h : AuxStruct50 ≤ aux_sym_7833 p d) (h' : h_step_46006 ≤ aux_sym_7833 p d) :
    ∃ (g : aux_sym_2902 p j) (s s' : Finset ℕ), AuxNs464 g s d AuxStruct50 ∧ AuxNs464 g s' d h_step_46006 ∧ AuxNs464 g (s ∪ s') d (AuxStruct50 ⊔ h_step_46006) ∧
      AuxNs464 g (s ∩ s') d (AuxStruct50 ⊓ h_step_46006) := by
  obtain ⟨k, s, s', hk, hs, hs', e, e'⟩ := finset_eq_of_submodule_lem h h'
  obtain ⟨g, rfl, hg⟩ := aux_lem_477 (j := j) hk
  have a := zmod_finset_iff_lem.2 ⟨hg, hs, e⟩
  have a' := zmod_finset_iff_lem.2 ⟨hg, hs', e'⟩
  exact ⟨g, s, s', a, a', a.aux_decl_213 a', a.aux_decl_208 a'⟩
theorem aux_lem_4458 {AuxStruct50 : Submodule (ZMod p) (auxDef_270 p)} {d : ℕ} (h : AuxStruct50 ≤ aux_sym_7833 p d) :
    ∃ (g : aux_sym_2902 p j) (s : Finset ℕ), AuxNs464 g s d AuxStruct50 :=
  let ⟨g, s, _, a, _⟩ := finset_exists_of_submodule_zmod_lem (j := j) h h
  ⟨g, s, a⟩

namespace aux_sym_7945
theorem finset_lt_lem_16 (h : AuxStruct50 ≤ aux_sym_7833 p d) {a : aux_sym_7019 p j} (ha : zmodDef_53 a ≠ 0) (aux_sym_5150 : a.support ⊆ Finset.range d) :
    ∃ (g : aux_sym_2902 p j) (s : Finset ℕ) (i : ℕ), AuxNs464 g s d AuxStruct50 ∧ i < d ∧ aux_sym_53 g i = a := by
  obtain ⟨g, s, s', hs, hs', -⟩ := finset_exists_of_submodule_zmod_lem (j := j) (h_step_46006 := Submodule.span (ZMod p) {zmodDef_53 a}) h
    (Submodule.span_le.2 (Set.singleton_subset_iff.2 (zmod_mem_lem_4 aux_sym_5150)))
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 (hs'.finrank_zmod_eq_lem_2.symm.trans (finrank_span_singleton ha))
  have hi : i < d := by simpa using hs'.2.1
  have line : Submodule.span (ZMod p) {zmodDef_53 a} = Submodule.span (ZMod p) {zmodDef_53 (aux_sym_53 g i)} := by simpa using hs'.2.2
  obtain ⟨v, rfl⟩ := g.1.surjective a
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (line.le (Submodule.mem_span_singleton_self _))
  have aux_sym_6589 : zmodDef_53 v = c • Finsupp.single i 1 := (aux_sym_205 g).1.injective (by rw [aux_eq_lem_1363, map_smul, finsupp_eq_lem_134, hc])
  have unit : IsUnit (1 + Finsupp.lapply (R := ZMod (p ^ (j + 1))) i (v - aux_sym_253 i)) := by
    have : aux_sym_1611 p 0 (v i) = c := by simpa [aux_eq_lem_11311] using congrArg (· i) aux_sym_6589
    rw [aux_sym_8872]
    simpa [this] using fun e => ha (by rw [← hc, e, zero_smul])
  have fin : ∀ l, d ≤ l → Finsupp.lapply (R := ZMod (p ^ (j + 1))) i (aux_sym_253 l : aux_sym_7019 p j) = 0 := fun l hl =>
    Finsupp.single_eq_of_ne (by omega)
  let k := auxDef_4147 _ _ unit (eventually_atTop.2 ⟨d, fin⟩)
  have hk : AuxNs4788.AuxStruct101 k d := of_finset_lem_100 _ _ fin
    (sub_mem (finset_mem_lem_10 hs.1 (aux_sym_1381.2 aux_sym_5150)) (mem_of_finset_lem_27 (Finset.mem_range.2 hi)))
  have self : aux_sym_53 (g * k) i = g.1 v := congrArg g.1 (by simp [k, aux_eq_lem_9168])
  have other : ∀ l ≠ i, aux_sym_53 (g * k) l = aux_sym_53 g l := fun l hl => congrArg g.1 (by
    simp [k, aux_eq_lem_9168, Finsupp.single_eq_of_ne hl.symm])
  refine ⟨g * k, s, i, ⟨aux_lem_2273 hs.1 hk, hs.2.1, ?_⟩, hi, self⟩
  rw [hs.2.2, Submodule.span_eq_iSup_of_singleton_spans, Submodule.span_eq_iSup_of_singleton_spans,
    iSup_image, iSup_image]
  refine iSup_congr fun l => iSup_congr fun _ => ?_
  rcases eq_or_ne l i with rfl | hl
  · rw [self, line]
  · rw [other l hl]

theorem matrix_lem_41 (h : AuxNs464 g s d AuxStruct50) (h' : AuxNs464 g' s' d AuxStruct50) :
    ∃ (π : Equiv.Perm (Fin d)) (M : Matrix (Fin d) (Fin d) (ZMod (p ^ (j + 1)))), IsUnit M ∧
      (∀ α : Fin d, (π α : ℕ) ∈ s' ↔ (α : ℕ) ∈ s) ∧ (∀ α β : Fin d, (α : ℕ) ∈ s → (β : ℕ) ∉ s → aux_sym_1611 p 0 (M α β) = 0) ∧
      ∀ α, aux_sym_53 g' (π α) = ∑ β, M α β • aux_sym_53 g β := by
  have card : ∀ t ⊆ Finset.range d, Fintype.card {α : Fin d // (α : ℕ) ∈ t} = t.card := fun t ht => by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr ⟨fun α => ⟨α.1, α.2⟩, fun l => ⟨⟨l, Finset.mem_range.1 (ht l.2)⟩, l.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  let e : {α : Fin d // (α : ℕ) ∈ s} ≃ {α : Fin d // (α : ℕ) ∈ s'} := Fintype.equivOfCardEq (by
    rw [card s h.2.1, card s' h'.2.1, ← h.finrank_zmod_eq_lem_2, ← h'.finrank_zmod_eq_lem_2])
  have hk := aux_lem_2273 (aux_lem_14983 h.1) h'.1
  have back : ∀ a, g.1 ((g⁻¹ * g').1 a) = g'.1 a := fun a => g.1.apply_symm_apply _
  refine ⟨e.extendSubtype, _, matrix_lem_136 hk e.extendSubtype,
    fun α => ⟨not_imp_not.1 (e.extendSubtype_not_mem α), e.extendSubtype_mem α⟩, fun α β hα hβ => ?_, fun α => ?_⟩
  · have mem : zmodDef_53 (aux_sym_53 g' (e.extendSubtype α)) ∈ AuxStruct50 :=
      h'.2.2.ge (Submodule.subset_span ⟨_, e.extendSubtype_mem α hα, rfl⟩)
    obtain ⟨x, hx, ex⟩ := (zmod_finset_iff_lem.1 h).2.2.le mem
    rw [aux_sym_53, ← back, ← aux_eq_lem_1363] at ex
    rw [(aux_sym_205 g).1.injective ex] at hx
    exact Finsupp.notMem_support_iff.1 fun hm => hβ (aux_sym_1381.1 hx hm)
  · rw [aux_sym_53, ← back, sum_eq_lem_396 (aux_lem_10691 hk (mem_of_finset_lem_27 (Finset.mem_range.2 (e.extendSubtype α).2))), map_sum]
    simp only [map_smul, Matrix.of_apply]

theorem linear_map_finset_iff_lem {φ : AuxNs781 p} (hφ : AuxNs5229 p φ) : ∃ (g : aux_sym_2902 p j) (i : ℕ) (t : Finset ℕ), i ∈ t ∧
    (∀ l, l ∈ t ↔ φ (Finsupp.single l 1) ≠ 0) ∧ (∀ l ∉ t, aux_sym_53 g l = aux_sym_253 l) ∧ aux_sym_53 g i = aux_sym_253 i ∧
    (∀ l, (aux_sym_53 g l).support ⊆ {l, i}) ∧
    ∀ d, t ⊆ Finset.range d → AuxNs464 g ((Finset.range d).erase i) d (LinearMap.ker φ ⊓ aux_sym_7833 p d) := by
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hφ.2
  obtain ⟨t, ht⟩ : ∃ t : Finset ℕ, ∀ l, l ∈ t ↔ φ (Finsupp.single l 1) ≠ 0 :=
    ⟨(Finset.range d₀).filter fun l => φ (Finsupp.single l 1) ≠ 0, fun l => by
      simpa using fun h => lt_of_not_ge fun hl => h (hd₀ l hl)⟩
  obtain ⟨i, hi⟩ : ∃ i, φ (Finsupp.single i 1) ≠ 0 := by
    by_contra! h
    exact hφ.1 (Finsupp.lhom_ext' fun l => LinearMap.ext_ring (h l))
  let c : ℕ → ZMod p := fun l => if l = i then 0 else -(φ (Finsupp.single l 1) / φ (Finsupp.single i 1))
  let ψ := Finsupp.linearCombination (ZMod (p ^ (j + 1))) fun l => ((c l).val : ZMod (p ^ (j + 1)))
  have hψ : ∀ l, ψ (aux_sym_253 l) = (c l).val := fun l => by simp [ψ]
  have zero : ∀ l ∉ t, ψ (aux_sym_253 l) = 0 := fun l hl => by simp [hψ, c, not_not.1 (mt (ht l).2 hl)]
  have self : ψ (aux_sym_253 i) = 0 := by simp [hψ, c]
  have aux_sym_3399 : ∀ d, t ⊆ Finset.range d → ∀ l, d ≤ l → ψ (aux_sym_253 l) = 0 := fun d hd l hl =>
    zero l fun h => (Finset.mem_range.1 (hd h)).not_ge hl
  let g := auxDef_4147 ψ (aux_sym_253 i) (by simp [self]) (eventually_atTop.2 ⟨_, aux_sym_3399 _ t.subset_range_sup_succ⟩)
  have hg : ∀ l, aux_sym_53 g l = aux_sym_253 l + ψ (aux_sym_253 l) • aux_sym_253 i := fun l => aux_eq_lem_9168 _ _ _
  have gi : aux_sym_53 g i = aux_sym_253 i := by rw [hg, self, zero_smul, add_zero]
  refine ⟨g, i, t, (ht i).2 hi, ht, fun l hl => by rw [hg, zero l hl, zero_smul, add_zero], gi, fun l => ?_,
    fun d hd => ?_⟩
  · rw [hg]
    exact aux_sym_1381.1 (add_mem (mem_of_finset_lem_27 (by simp)) (Submodule.smul_mem _ _ (mem_of_finset_lem_27 (by simp))))
  have aux_sym_7472 : AuxNs4788.AuxStruct101 g d := of_finset_lem_100 _ _ (aux_sym_3399 d hd) (mem_of_finset_lem_27 (hd ((ht i).2 hi)))
  have val : ∀ x, φ ((aux_sym_205 g).1 x) = x i * φ (Finsupp.single i 1) := fun x => by
    refine LinearMap.congr_fun (f := φ ∘ₗ (aux_sym_205 g).1.toLinearMap)
      (g := (Finsupp.lapply i).smulRight (φ (Finsupp.single i 1))) (Finsupp.lhom_ext' fun l => LinearMap.ext_ring ?_) x
    change φ ((aux_sym_205 g).1 (Finsupp.single l 1)) = Finsupp.single l (1 : ZMod p) i • φ (Finsupp.single i 1)
    rw [finsupp_eq_lem_134, hg, aux_eq_lem_8300, eq_of_zmod_lem_286, finsupp_eq_lem_118, finsupp_eq_lem_118, hψ, zmod_eq_lem_151, map_add, map_smul]
    rcases eq_or_ne l i with rfl | hl
    · simp [c]
    · simp [c, hl, hi, Finsupp.single_eq_of_ne hl.symm]
  refine zmod_finset_iff_lem.2 ⟨aux_sym_7472, Finset.erase_subset _ _, Submodule.ext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := (aux_sym_205 g).1.surjective y
  rw [Submodule.mem_inf, LinearMap.mem_ker, val, mul_eq_zero_iff_right hi]
  refine ⟨fun ⟨h₁, h₂⟩ => ⟨x, aux_sym_1381.2 (Finset.subset_erase.2 ⟨aux_sym_1381.1 (finset_mem_lem_10 (aux_lem_6003 aux_sym_7472) h₂), ?_⟩), rfl⟩,
    fun ⟨x', hx', e⟩ => ?_⟩
  · exact Finsupp.notMem_support_iff.2 h₁
  · obtain rfl : x' = x := (aux_sym_205 g).1.injective e
    have := Finset.subset_erase.1 (aux_sym_1381.1 hx')
    exact ⟨Finsupp.notMem_support_iff.1 this.2, aux_lem_10691 (aux_lem_6003 aux_sym_7472) (aux_sym_1381.2 this.1)⟩
end aux_sym_7945

end aux_sym_4249.aux_sym_1256
