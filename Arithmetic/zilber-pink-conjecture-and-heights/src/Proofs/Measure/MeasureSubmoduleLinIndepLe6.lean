module
public import Proofs.Measure.MeasureLinearMapPrime3

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (finsuppDef_57)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ}
namespace AuxNs1518
theorem aux_sym_2305 : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow j.succ_ne_zero p)
theorem zmod_eq_lem_244 (n : ℕ) (hn : n < p) : aux_sym_1611 p 0 ((n : ℕ) : ZMod (p ^ (j + 1))) = n := by
  have : n < p ^ (j + 1) := hn.trans_le (Nat.le_self_pow j.succ_ne_zero p)
  simp [aux_sym_1611, ZMod.val_natCast, Nat.mod_eq_of_lt this]
theorem zmod_eq_lem_169 (c : ZMod p) : aux_sym_1611 p 0 ((c.val : ℕ) : ZMod (p ^ (j + 1))) = c := by
  rw [zmod_eq_lem_244 _ (ZMod.val_lt c), ZMod.natCast_zmod_val]
theorem finsupp_eq_lem_118 (l : ℕ) : zmodDef_53 (aux_sym_253 l : aux_sym_7019 p j) = Finsupp.single l 1 := by
  simpa [zmodDef_53, aux_sym_253] using
    congrArg (Finsupp.single l) (zmod_eq_lem_244 (p := p) (j := j) 1 (Fact.out : p.Prime).one_lt)
theorem aux_eq_lem_8300 (a b : aux_sym_7019 p j) : zmodDef_53 (a + b) = zmodDef_53 a + zmodDef_53 b :=
  Finsupp.ext fun l => by simp [zmodDef_53, aux_sym_1907]
theorem eq_of_zmod_lem_286 (c : ZMod (p ^ (j + 1))) (a : aux_sym_7019 p j) : zmodDef_53 (c • a) = aux_sym_1611 p 0 c • zmodDef_53 a :=
  Finsupp.ext fun l => by simp [zmodDef_53, aux_sym_2518]
theorem aux_eq_lem_7639 (d : auxDef_270 p) : ∃ a : aux_sym_7019 p j, zmodDef_53 a = d :=
  ⟨d.mapRange (fun c => ((c.val : ℕ) : ZMod (p ^ (j + 1)))) (by simp),
    Finsupp.ext fun l => by
      rw [zmodDef_53, Finsupp.mapRange_apply, Finsupp.mapRange_apply]; exact zmod_eq_lem_169 _⟩
theorem aux_lem_28258 (g : aux_sym_2902 p j) : ∃ c : AuxNs6406 p, ∀ a, c.1 (zmodDef_53 a) = zmodDef_53 (g.1 a) := by
  obtain ⟨b, -, hb, -⟩ := zmod_eq_lem_14 (p := p) (n := j)
  exact ⟨⟨(b g).1, (b g).2⟩, hb g⟩
omit [Fact p.Prime] in
theorem aux_lem_32901 (l : ℕ) : aux_sym_53 (1 : aux_sym_2902 p j) l = aux_sym_253 l := rfl
theorem aux_ne_zero_lem_581 (g : aux_sym_2902 p j) (i : ℕ) : zmodDef_53 (aux_sym_53 g i) ≠ 0 := by
  obtain ⟨c, hc⟩ := aux_lem_28258 g
  rw [aux_sym_53, ← hc, finsupp_eq_lem_118]
  exact (LinearEquiv.map_ne_zero_iff _).2 (Finsupp.single_ne_zero.2 one_ne_zero)
theorem lin_indep_zmod_lem_8 {i i' : ℕ} (h : i ≠ i') :
    LinearIndependent (ZMod p) ![(Finsupp.single i 1 : auxDef_270 p), Finsupp.single i' 1] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 := Finsupp.ext_iff.1 hst i
  have h2 := Finsupp.ext_iff.1 hst i'
  simp [h, Ne.symm h] at h1 h2
  exact ⟨h1, h2⟩
theorem aux_lem_6651 {i : ℕ} {a : aux_sym_7019 p j} (ha : ¬ aux_sym_5910 p i (zmodDef_53 a)) :
    ∃ g : aux_sym_2902 p j, aux_sym_53 g i = a ∧ ∀ l < i, aux_sym_53 g l = aux_sym_253 l := by
  let v : Fin (i + 1) → aux_sym_7019 p j := Fin.snoc (fun k : Fin i => aux_sym_253 k) a
  have aux_sym_6589 : (fun k => zmodDef_53 (v k)) =
      Fin.snoc (fun k : Fin i => (Finsupp.single (k : ℕ) 1 : auxDef_270 p)) (zmodDef_53 a) := by
    funext k
    exact Fin.lastCases (by simp [v]) (fun k => by simp [v, finsupp_eq_lem_118]) k
  have indep : LinearIndependent (ZMod p) fun k => zmodDef_53 (v k) := by
    rw [aux_sym_6589, linearIndependent_finSnoc]
    refine ⟨Finsupp.basisSingleOne.linearIndependent.comp (fun k : Fin i => (k : ℕ))
      Fin.val_injective,
      fun mem => ha (Finset.coe_subset.1 ((Finsupp.mem_supported _ _).1
        (Submodule.span_le.2 (Set.range_subset_iff.2 fun k =>
          Finsupp.single_mem_supported _ _ (by simp)) mem)))⟩
  obtain ⟨g, hg⟩ := aux_lem_30523 v indep Fin.valEmbedding
  refine ⟨g, ?_, fun l hl => ?_⟩
  · simpa [v] using hg (Fin.last i)
  · have := hg (Fin.castSucc ⟨l, hl⟩)
    simp only [v, Fin.snoc_castSucc] at this
    exact this
theorem aux_iff_lem_195 {d : auxDef_270 p} : aux_sym_5910 p 0 d ↔ d = 0 := by
  simp [aux_sym_5910, Finset.subset_empty]
theorem aux_ne_zero_lem_442 {i : ℕ} {d : auxDef_270 p} (h : ¬ aux_sym_5910 p i d) : d ≠ 0 := by
  rintro rfl
  exact h (by simp [aux_sym_5910])
theorem aux_eq_lem_1669 {a : aux_sym_7019 p j} (ha : zmodDef_53 a ≠ 0) : ∃ g : aux_sym_2902 p j, aux_sym_53 g 0 = a := by
  obtain ⟨g, hg, -⟩ := aux_lem_6651 (i := 0) (a := a) (by rwa [aux_iff_lem_195])
  exact ⟨g, hg⟩
theorem eventually_filter_subset_lem_2 {R : Type} [Zero R] (a : ℕ →₀ R) :
    ∀ᶠ n in atTop, a.support ⊆ Finset.range n :=
  eventually_atTop.2 ⟨a.support.sup id + 1, fun _ hn _ hx =>
    Finset.mem_range.2 ((Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)).trans_le hn)⟩
theorem submodule_zmod_le_of_finset_lem {d : auxDef_270 p} {n : ℕ} (h : d.support ⊆ Finset.range n) :
    Submodule.span (ZMod p) {d} ≤ aux_sym_7833 p n :=
  (Submodule.span_singleton_le_iff_mem _ _).2
    ((Finsupp.mem_supported _ _).2 (Finset.coe_subset.2 h))
theorem submodule_zmod_le_lem (d : auxDef_270 p) : ∀ᶠ n in atTop, Submodule.span (ZMod p) {d} ≤ aux_sym_7833 p n :=
  (eventually_filter_subset_lem_2 d).mono fun _ h => submodule_zmod_le_of_finset_lem h
theorem finsupp_lem_57 (i : ℕ) : AuxNs5229 p (Finsupp.lapply i) := by
  refine ⟨fun h => ?_, eventually_atTop.2 ⟨i + 1, fun n hn => ?_⟩⟩
  · have := LinearMap.congr_fun h (Finsupp.single i 1)
    simp at this
  · simp [e, Finsupp.single_apply]
    omega
theorem aux_sym_3218 {d : auxDef_270 p} (hd : d ≠ 0) : ∃ φ : AuxNs781 p, AuxNs5229 p φ ∧ φ d ≠ 0 := by
  obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 hd
  exact ⟨Finsupp.lapply l, finsupp_lem_57 l, by simpa using hl⟩
theorem AuxNs5229.eventually_lem {φ : AuxNs781 p} (hφ : AuxNs5229 p φ) :
    ∀ᶠ d in atTop, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 :=
  eventually_forall_ge_atTop.2 hφ.2
private theorem aux_eq_zero_lem_543 {φ : AuxNs781 p} {i : ℕ} (hφ : finsuppDef_57 p i φ) {d : auxDef_270 p}
    (hd : d.support ⊆ Finset.range i) : φ d = 0 := by
  rw [← Finsupp.sum_single d, Finsupp.sum, map_sum]
  exact Finset.sum_eq_zero fun k hk => by
    rw [← Finsupp.smul_single_one, map_smul, hφ k (Finset.mem_range.1 (hd hk)), _root_.smul_zero]
theorem aux_eq_lem_9791 {g : aux_sym_2902 p j} {i : ℕ} (hg : AuxNs4788.AuxStruct101 g i) {c : AuxNs6406 p}
    (hc : ∀ a, c.1 (zmodDef_53 a) = zmodDef_53 (g.1 a))
    {φ : AuxNs781 p} (hφ : finsuppDef_57 p i φ) : φ ∘ₗ c.1.symm.toLinearMap = φ := by
  have key : φ ∘ₗ c.1.toLinearMap = φ := Finsupp.lhom_ext fun l b => by
    show φ (c.1 (Finsupp.single l b)) = φ (Finsupp.single l b)
    rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul]
    congr 1
    rw [show c.1 (Finsupp.single l 1) = zmodDef_53 (g.1 (aux_sym_253 l)) by rw [← hc, finsupp_eq_lem_118]]
    rcases lt_or_ge l i with hl | hl
    · rw [hφ l hl]
      exact aux_eq_zero_lem_543 hφ (Finsupp.support_mapRange.trans (hg.2 l hl))
    · rw [show (aux_sym_253 l : aux_sym_7019 p j) = Finsupp.single l 1 from rfl, hg.1 l hl]
      exact congrArg φ (finsupp_eq_lem_118 l)
  exact LinearMap.ext fun v => by simpa using (LinearMap.congr_fun key (c.1.symm v)).symm
def zmodDef_15 (j : ℕ) : OnePoint (ZMod p) → aux_sym_7019 p j
  | OnePoint.infty => aux_sym_253 1
  | (s : ZMod p) => aux_sym_253 0 + ((s.val : ℕ) : ZMod (p ^ (j + 1))) • aux_sym_253 1
def zmodDef_26 (j : ℕ) : OnePoint (ZMod p) → aux_sym_7019 p j
  | OnePoint.infty => aux_sym_253 0
  | (_ : ZMod p) => aux_sym_253 1
omit [Fact p.Prime] in
theorem eq_of_zmod_lem_30 (v : OnePoint (ZMod p)) : aux_sym_9634 (zmodDef_15 j v) = aux_sym_4010 (aux_sym_9634 (aux_sym_253 0)) (aux_sym_9634 (aux_sym_253 1)) v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe s =>
    show aux_sym_198 _ aux_sym_5913 (aux_sym_253 0 + _ • aux_sym_253 1) = _
    rw [aux_lem_32335, aux_eq_lem_4425]
    rfl
omit [Fact p.Prime] in
theorem eq_of_zmod_lem_339 (v : OnePoint (ZMod p)) :
    aux_sym_9634 (zmodDef_26 j v) = aux_sym_8286 (aux_sym_9634 (aux_sym_253 0)) (aux_sym_9634 (aux_sym_253 1)) v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe s => rfl
theorem finsupp_eq_of_zmod_lem (v : OnePoint (ZMod p)) :
    zmodDef_53 (zmodDef_15 j v) = zmodDef_303 p (Finsupp.single 0 1) (Finsupp.single 1 1) v := by
  induction v using OnePoint.rec with
  | infty => exact finsupp_eq_lem_118 1
  | coe s =>
    show zmodDef_53 (aux_sym_253 0 + _ • aux_sym_253 1) = Finsupp.single 0 1 + s • Finsupp.single 1 1
    rw [aux_eq_lem_8300, eq_of_zmod_lem_286, finsupp_eq_lem_118, finsupp_eq_lem_118, zmod_eq_lem_169]
omit [Fact p.Prime] in
theorem finset_subset_of_zmod_lem (v : OnePoint (ZMod p)) :
    (zmodDef_15 j v).support ⊆ Finset.range 2 ∧ (zmodDef_26 j v).support ⊆ Finset.range 2 := by
  have h : ∀ a : aux_sym_7019 p j, (∀ x, 2 ≤ x → a x = 0) → a.support ⊆ Finset.range 2 :=
    fun a h x hx => Finset.mem_range.2 (by_contra fun hx2 =>
      (Finsupp.mem_support_iff.1 hx) (h x (by omega)))
  have n0 : ∀ x, 2 ≤ x → (0 : ℕ) ≠ x ∧ (1 : ℕ) ≠ x := fun x hx => ⟨by omega, by omega⟩
  induction v using OnePoint.rec <;>
    exact ⟨h _ fun x hx => by simp [zmodDef_15, n0 x hx], h _ fun x hx => by simp [zmodDef_26, n0 x hx]⟩
theorem submodule_zmod_eq_lem_2 (v : OnePoint (ZMod p)) :
    ∃ g : aux_sym_2902 p j, aux_sym_53 g 0 = zmodDef_15 j v ∧ aux_sym_53 g 1 = zmodDef_26 j v ∧
    Submodule.span (ZMod (p ^ (j + 1))) (aux_sym_53 g '' (({0, 1} : Finset ℕ) : Set ℕ)) =
      Submodule.span (ZMod (p ^ (j + 1))) (aux_sym_53 (1 : aux_sym_2902 p j) '' (({0, 1} : Finset ℕ) : Set ℕ)) := by
  have indep : LinearIndependent (ZMod p) fun k => zmodDef_53 (![zmodDef_15 j v, zmodDef_26 j v] k) := by
    rw [show (fun k => zmodDef_53 (![zmodDef_15 j v, zmodDef_26 j v] k)) = ![zmodDef_53 (zmodDef_15 j v), zmodDef_53 (zmodDef_26 j v)]
      from funext fun k => by fin_cases k <;> rfl]
    induction v using OnePoint.rec with
    | infty => simpa [zmodDef_15, zmodDef_26, finsupp_eq_lem_118] using lin_indep_zmod_lem_8 (p := p) one_ne_zero
    | coe c =>
      rw [LinearIndependent.pair_iff, finsupp_eq_of_zmod_lem (j := j) (c : OnePoint (ZMod p))]
      intro s t hst
      have h0 := Finsupp.ext_iff.1 hst 0
      have h1 := Finsupp.ext_iff.1 hst 1
      simp [zmodDef_303, zmodDef_26, finsupp_eq_lem_118] at h0 h1
      subst h0
      simpa using h1
  obtain ⟨g, hg⟩ := aux_lem_30523 _ indep Fin.valEmbedding
  have aux_sym_6713 : aux_sym_53 g 0 = zmodDef_15 j v := hg 0
  have g1 : aux_sym_53 g 1 = zmodDef_26 j v := hg 1
  refine ⟨g, aux_sym_6713, g1, ?_⟩
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
    aux_sym_6713, g1, aux_lem_32901]
  induction v using OnePoint.rec with
  | infty => exact congrArg _ (Set.pair_comm _ _)
  | coe s =>
    show Submodule.span _ {aux_sym_253 0 + _ • aux_sym_253 1, aux_sym_253 1} = _
    apply le_antisymm <;>
      rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff] <;>
      refine ⟨Submodule.mem_span_pair.2 ?_, Submodule.subset_span (by simp)⟩
    · exact ⟨1, _, by rw [one_smul]⟩
    · exact ⟨1, -_, by rw [one_smul, neg_smul, add_neg_cancel_right]⟩
end AuxNs1518
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
