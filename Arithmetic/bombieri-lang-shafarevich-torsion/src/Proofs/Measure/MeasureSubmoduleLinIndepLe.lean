module

public import Proofs.Measure.MeasureLinearMapPrime

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ}

namespace AuxNs1518

theorem aux_sym_2305 : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero j) p)

theorem zmod_eq_lem_244 (n : ℕ) (hn : n < p) : aux_sym_1611 p 0 ((n : ℕ) : ZMod (p ^ (j + 1))) = n := by
  have : n < p ^ (j + 1) := hn.trans_le (Nat.le_self_pow (Nat.succ_ne_zero j) p)
  rw [aux_sym_1611, ZMod.val_cast_of_lt this, pow_zero, Nat.div_one]

theorem zmod_eq_lem_169 (c : ZMod p) : aux_sym_1611 p 0 ((c.val : ℕ) : ZMod (p ^ (j + 1))) = c := by
  rw [zmod_eq_lem_244 _ (ZMod.val_lt c), ZMod.natCast_zmod_val]

theorem finsupp_eq_lem_118 (l : ℕ) : zmodDef_53 (aux_sym_253 l : aux_sym_7019 p j) = Finsupp.single l 1 := by
  have one : aux_sym_1611 p 0 (1 : ZMod (p ^ (j + 1))) = 1 := by
    simpa using zmod_eq_lem_244 (j := j) 1 (Fact.out : p.Prime).one_lt
  rw [zmodDef_53, Finsupp.mapRange_single, one]

theorem aux_eq_lem_8300 (a b : aux_sym_7019 p j) : zmodDef_53 (a + b) = zmodDef_53 a + zmodDef_53 b :=
  Finsupp.ext fun l => aux_sym_1907 (a l) (b l)

theorem eq_of_zmod_lem_286 (c : ZMod (p ^ (j + 1))) (a : aux_sym_7019 p j) : zmodDef_53 (c • a) = aux_sym_1611 p 0 c • zmodDef_53 a :=
  Finsupp.ext fun l => aux_sym_2518 c (a l)

theorem aux_eq_lem_7639 (d : auxDef_270 p) : ∃ a : aux_sym_7019 p j, zmodDef_53 a = d :=
  ⟨d.mapRange (fun c => ((c.val : ℕ) : ZMod (p ^ (j + 1)))) (by simp), Finsupp.ext fun l => zmod_eq_lem_169 (d l)⟩

theorem aux_lem_28258 (g : aux_sym_2902 p j) : ∃ c : AuxNs6406 p, ∀ a, c.1 (zmodDef_53 a) = zmodDef_53 (g.1 a) :=
  let ⟨b, _, hb, _⟩ := zmod_eq_lem_14 (p := p) (n := j)
  ⟨⟨(b g).1, (b g).2⟩, hb g⟩

omit [Fact p.Prime] in
theorem aux_lem_32901 (l : ℕ) : aux_sym_53 (1 : aux_sym_2902 p j) l = aux_sym_253 l := rfl

theorem aux_ne_zero_lem_581 (g : aux_sym_2902 p j) (i : ℕ) : zmodDef_53 (aux_sym_53 g i) ≠ 0 := by
  obtain ⟨c, hc⟩ := aux_lem_28258 g
  rw [← hc, finsupp_eq_lem_118]
  simp

theorem lin_indep_zmod_lem_8 {i i' : ℕ} (h : i ≠ i') :
    LinearIndependent (ZMod p) ![(Finsupp.single i 1 : auxDef_270 p), Finsupp.single i' 1] := by
  rw [LinearIndependent.pair_iff]
  intro s t e
  have e₁ := DFunLike.congr_fun e i
  have e₂ := DFunLike.congr_fun e i'
  simp [h, h.symm] at e₁ e₂
  exact ⟨e₁, e₂⟩

theorem aux_lem_6651 {i : ℕ} {a : aux_sym_7019 p j} (ha : ¬ aux_sym_5910 p i (zmodDef_53 a)) :
    ∃ g : aux_sym_2902 p j, aux_sym_53 g i = a ∧ ∀ l < i, aux_sym_53 g l = aux_sym_253 l := by
  have ind : LinearIndependent (ZMod p) fun l : Fin (i + 1) =>
      zmodDef_53 ((Fin.snoc (fun l : Fin i => aux_sym_253 l) a : Fin (i + 1) → aux_sym_7019 p j) l) := by
    have e := Fin.comp_snoc (zmodDef_53 : aux_sym_7019 p j → auxDef_270 p) (fun l : Fin i => aux_sym_253 l) a
    rw [← Function.comp_def zmodDef_53, e, linearIndependent_finSnoc]
    simp only [Function.comp_def, finsupp_eq_lem_118]
    refine ⟨(Finsupp.basisSingleOne (R := ZMod p)).linearIndependent.comp Fin.val Fin.val_injective, fun h => ha ?_⟩
    have le : Submodule.span (ZMod p) (Set.range fun l : Fin i => (Finsupp.single l 1 : auxDef_270 p)) ≤ aux_sym_7833 p i := by
      rw [Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      exact Finsupp.single_mem_supported _ _ (by simp)
    exact Finset.coe_subset.1 (le h)
  obtain ⟨g, hg⟩ := aux_lem_30523 _ ind Fin.valEmbedding
  exact ⟨g, by simpa using hg (Fin.last i), fun l hl =>
    (hg (Fin.castSucc ⟨l, hl⟩)).trans (by rw [Fin.snoc_castSucc])⟩

theorem aux_iff_lem_195 {d : auxDef_270 p} : aux_sym_5910 p 0 d ↔ d = 0 := by simp [aux_sym_5910]

theorem aux_ne_zero_lem_442 {i : ℕ} {d : auxDef_270 p} (h : ¬ aux_sym_5910 p i d) : d ≠ 0 := by
  rintro rfl
  exact h (by simp [aux_sym_5910])

theorem aux_eq_lem_1669 {a : aux_sym_7019 p j} (ha : zmodDef_53 a ≠ 0) : ∃ g : aux_sym_2902 p j, aux_sym_53 g 0 = a :=
  (aux_lem_6651 (i := 0) (by rwa [aux_iff_lem_195])).imp fun _ h => h.1

theorem eventually_filter_subset_lem_2 {R : Type} [Zero R] (a : ℕ →₀ R) : ∀ᶠ n in atTop, a.support ⊆ Finset.range n :=
  (eventually_gt_atTop (a.support.sup id)).mono fun _ hn _ hl =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hl).trans_lt hn)

theorem submodule_zmod_le_of_finset_lem {d : auxDef_270 p} {n : ℕ} (h : d.support ⊆ Finset.range n) : Submodule.span (ZMod p) {d} ≤ aux_sym_7833 p n := by
  rw [Submodule.span_singleton_le_iff_mem]
  exact Finset.coe_subset.2 h

theorem submodule_zmod_le_lem (d : auxDef_270 p) : ∀ᶠ n in atTop, Submodule.span (ZMod p) {d} ≤ aux_sym_7833 p n :=
  (eventually_filter_subset_lem_2 d).mono fun _ => submodule_zmod_le_of_finset_lem

theorem aux_sym_3218 {d : auxDef_270 p} (hd : d ≠ 0) : ∃ φ : AuxNs781 p, AuxNs5229 p φ ∧ φ d ≠ 0 := by
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hd
  refine ⟨Finsupp.lapply i, ⟨fun e => hi ?_, (eventually_gt_atTop i).mono fun n hn => ?_⟩, hi⟩
  · exact DFunLike.congr_fun e d
  · simp [e, hn.ne']

theorem finsupp_lem_57 (i : ℕ) : AuxNs5229 p (Finsupp.lapply i) := by
  refine ⟨fun e => ?_, (eventually_gt_atTop i).mono fun n hn => by simp [e, hn.ne']⟩
  simpa using DFunLike.congr_fun e (Finsupp.single i 1)

theorem AuxNs5229.eventually_lem {φ : AuxNs781 p} (hφ : AuxNs5229 p φ) :
    ∀ᶠ d in atTop, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 :=
  let ⟨n, hn⟩ := eventually_atTop.1 hφ.2
  (eventually_ge_atTop n).mono fun _ hd i hi => hn i (hd.trans hi)

theorem aux_eq_lem_9791 {g : aux_sym_2902 p j} {i : ℕ} (hg : AuxNs4788.AuxStruct101 g i) {c : AuxNs6406 p} (hc : ∀ a, c.1 (zmodDef_53 a) = zmodDef_53 (g.1 a))
    {φ : AuxNs781 p} (hφ : finsuppDef_57 p i φ) : φ ∘ₗ c.1.symm.toLinearMap = φ := by
  have aux_sym_7754 : ∀ d : auxDef_270 p, d.support ⊆ Finset.range i → φ d = 0 := fun d hd => by
    rw [← d.sum_single, map_finsuppSum]
    refine Finset.sum_eq_zero fun l hl => ?_
    beta_reduce
    rw [← Finsupp.smul_single_one, φ.map_smul, hφ l (Finset.mem_range.1 (hd hl)), smul_eq_mul, mul_zero]
  have e : φ ∘ₗ c.1.toLinearMap = φ := by
    refine Finsupp.lhom_ext' fun l => LinearMap.ext_ring ?_
    change φ (c.1 (Finsupp.single l 1)) = φ (Finsupp.single l 1)
    rw [← finsupp_eq_lem_118 (j := j), hc]
    rcases lt_or_ge l i with hl | hl
    · rw [aux_sym_7754 (zmodDef_53 (aux_sym_53 g l)) (Finsupp.support_mapRange.trans (hg.2 l hl)), finsupp_eq_lem_118, hφ l hl]
    · rw [hg.1 l hl]
  refine LinearMap.ext fun d => ?_
  simpa using (DFunLike.congr_fun e (c.1.symm d)).symm

def zmodDef_15 (j : ℕ) : OnePoint (ZMod p) → aux_sym_7019 p j
  | OnePoint.infty => aux_sym_253 1
  | (s : ZMod p) => aux_sym_253 0 + ((s.val : ℕ) : ZMod (p ^ (j + 1))) • aux_sym_253 1
def zmodDef_26 (j : ℕ) : OnePoint (ZMod p) → aux_sym_7019 p j
  | OnePoint.infty => aux_sym_253 0
  | (_ : ZMod p) => aux_sym_253 1

omit [Fact p.Prime] in
theorem eq_of_zmod_lem_30 (v : OnePoint (ZMod p)) : aux_sym_9634 (zmodDef_15 j v) = aux_sym_4010 (aux_sym_9634 (aux_sym_253 0)) (aux_sym_9634 (aux_sym_253 1)) v := by
  cases v with
  | infty => rfl
  | coe s => exact (aux_lem_32335 aux_sym_5913 _ _).trans (by rw [aux_eq_lem_4425]; rfl)

omit [Fact p.Prime] in
theorem eq_of_zmod_lem_339 (v : OnePoint (ZMod p)) : aux_sym_9634 (zmodDef_26 j v) = aux_sym_8286 (aux_sym_9634 (aux_sym_253 0)) (aux_sym_9634 (aux_sym_253 1)) v := by
  cases v <;> rfl

theorem finsupp_eq_of_zmod_lem (v : OnePoint (ZMod p)) :
    zmodDef_53 (zmodDef_15 j v) = zmodDef_303 p (Finsupp.single 0 1) (Finsupp.single 1 1) v := by
  cases v with
  | infty => exact finsupp_eq_lem_118 1
  | coe s => exact (aux_eq_lem_8300 _ _).trans (by rw [eq_of_zmod_lem_286, zmod_eq_lem_169, finsupp_eq_lem_118, finsupp_eq_lem_118]; rfl)

omit [Fact p.Prime] in
theorem finset_subset_of_zmod_lem (v : OnePoint (ZMod p)) :
    (zmodDef_15 j v).support ⊆ Finset.range 2 ∧ (zmodDef_26 j v).support ⊆ Finset.range 2 := by
  have s : ∀ l < 2, (aux_sym_253 l : aux_sym_7019 p j).support ⊆ Finset.range 2 := fun l hl =>
    Finsupp.support_single_subset.trans (by simpa using hl)
  cases v with
  | infty => exact ⟨s 1 one_lt_two, s 0 two_pos⟩
  | coe c =>
    exact ⟨Finsupp.support_add.trans (Finset.union_subset (s 0 two_pos) (Finsupp.support_smul.trans (s 1 one_lt_two))),
      s 1 one_lt_two⟩

theorem submodule_zmod_eq_lem_2 (v : OnePoint (ZMod p)) : ∃ g : aux_sym_2902 p j, aux_sym_53 g 0 = zmodDef_15 j v ∧ aux_sym_53 g 1 = zmodDef_26 j v ∧
    Submodule.span (ZMod (p ^ (j + 1))) (aux_sym_53 g '' (({0, 1} : Finset ℕ) : Set ℕ)) =
      Submodule.span (ZMod (p ^ (j + 1))) (aux_sym_53 (1 : aux_sym_2902 p j) '' (({0, 1} : Finset ℕ) : Set ℕ)) := by
  have ind : LinearIndependent (ZMod p) fun l : Fin 2 => zmodDef_53 ((![zmodDef_15 j v, zmodDef_26 j v] : Fin 2 → aux_sym_7019 p j) l) := by
    have e : (fun l : Fin 2 => zmodDef_53 ((![zmodDef_15 j v, zmodDef_26 j v] : Fin 2 → aux_sym_7019 p j) l)) =
        ![zmodDef_53 (zmodDef_15 j v), zmodDef_53 (zmodDef_26 j v)] := by
      ext1 l; fin_cases l <;> rfl
    rw [e, finsupp_eq_of_zmod_lem]
    cases v with
    | infty => simpa [zmodDef_303, zmodDef_26, finsupp_eq_lem_118] using lin_indep_zmod_lem_8 (p := p) (one_ne_zero (α := ℕ))
    | coe s =>
      rw [LinearIndependent.pair_iff]
      intro a b e
      have e₁ := DFunLike.congr_fun e 0
      have e₂ := DFunLike.congr_fun e 1
      simp [zmodDef_303, zmodDef_26, finsupp_eq_lem_118] at e₁ e₂
      exact ⟨e₁, by simpa [e₁] using e₂⟩
  obtain ⟨g, hg⟩ := aux_lem_30523 _ ind Fin.valEmbedding
  have h₀ : aux_sym_53 g 0 = zmodDef_15 j v := hg 0
  have h₁ : aux_sym_53 g 1 = zmodDef_26 j v := hg 1
  refine ⟨g, h₀, h₁, ?_⟩
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_pair, h₀, h₁, aux_lem_32901]
  cases v with
  | infty => rw [Set.pair_comm]; rfl
  | coe s =>
    refine Submodule.ext fun x => ?_
    simp only [Submodule.mem_span_pair, zmodDef_15, zmodDef_26]
    constructor <;> rintro ⟨a, b, rfl⟩
    · exact ⟨a, a * s.val + b, by module⟩
    · exact ⟨a, b - a * s.val, by module⟩

end AuxNs1518

end aux_sym_4249.aux_sym_1256
