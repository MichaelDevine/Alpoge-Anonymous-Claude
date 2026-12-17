module

public import Proofs.Measure.MeasureZmodPrime176

import Proofs.Finset.FinsetIff3

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_1069
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_1069 (of_finset_lem_79 aux_lem_22646)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_1069
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (of_zmod_finset_lem_26 auxDef_1269 auxDef_4104 finsupp_i_union_of_zmod_lem)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter

open scoped BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs1767
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256

variable {q : ℕ} {Γ Δ : Type}

private theorem aux_iff_lem_1797 {hq : 2 ≤ q} {l : ℕ} {ω ω' : aux_sym_1797} :
    aux_sym_271 q l ω = aux_sym_271 q l ω' ↔ ω (aux_sym_225 q l) = ω' (aux_sym_225 q l) := by
  have lt : ∀ ω : aux_sym_1797, (ω (aux_sym_225 q l) : ℕ) < q := fun ω =>
    (ω (aux_sym_225 q l)).2.trans_eq (Nat.sub_add_cancel hq)
  rw [aux_sym_271, aux_sym_271, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt ω), Nat.mod_eq_of_lt
      (lt ω'), Fin.val_inj]

theorem aux_eq_lem_8772 (g g' : auxDef_4947) (Z : aux_sym_1797 → Γ) : aux_decl_574 (g * g') Z = aux_decl_574 g (aux_decl_574 g' Z) := rfl

theorem aux_lem_32138 {a b : ℕ} : aux_sym_225 q a = aux_sym_225 q b ↔ a = b := ⟨congrArg Prod.snd, congrArg _⟩

theorem aux_ne_lem_253 (a b : ℕ) : aux_sym_5913 a ≠ auxDef_6369 b := by change 2 * a ≠ 2 * b + 1; omega

theorem aux_iff_lem_1740 {ι : ℕ ↪ ℕ} {d : ℕ} {n : aux_sym_247} :
    n ∈ finsetDef_233 q ι d ↔ ∃ l < d, aux_sym_225 q (ι l) = n := by
  simp [finsetDef_233, Finset.mem_image, Finset.mem_range]

theorem aux_lem_5221 (d l : ℕ) : aux_sym_225 q (auxDef_6369 l) ∉ finsetDef_233 q aux_sym_5913 d := fun h => by
  obtain ⟨m, -, e⟩ := aux_iff_lem_1740.1 h; exact aux_ne_lem_253 m l (aux_lem_32138.1 e)

private theorem aux_lem_24146 (d l : ℕ) : aux_sym_225 q (aux_sym_5913 l) ∉ finsetDef_233 q auxDef_6369 d := fun h => by
  obtain ⟨m, -, e⟩ := aux_iff_lem_1740.1 h; exact aux_ne_lem_253 l m (aux_lem_32138.1 e).symm

theorem aux_lem_23406 {ι : ℕ ↪ ℕ} {I : Finset aux_sym_247} (h : ∀ l, aux_sym_225 q (ι l) ∉ I) (d : ℕ) :
    Disjoint I (finsetDef_233 q ι d) :=
  Finset.disjoint_right.2 fun _ hn => by obtain ⟨l, -, rfl⟩ := aux_iff_lem_1740.1 hn; exact h l

theorem aux_lem_9699 (d d' : ℕ) : Disjoint (finsetDef_233 q aux_sym_5913 d) (finsetDef_233 q auxDef_6369 d') :=
  aux_lem_23406 (fun l => aux_lem_5221 d l) d'

theorem aux_lem_14394 {I : Finset aux_sym_247} {l : ℕ} (h : aux_sym_225 q l ∈ I) : DependsOn (aux_sym_271 q l)
    (I : Set aux_sym_247) :=
  fun _ _ e => by simp only [aux_sym_271, e _ h]

theorem eq_of_finset_lem_283 (hq : 2 ≤ q) {g g' : auxDef_4947} {I : Finset aux_sym_247} (hg : Renaming g.1 I)
    (hg' : Renaming g'.1 I)
    (h : ∀ n ∈ I, ∃ l, aux_sym_225 q l = n ∧ aux_decl_574 g (aux_sym_271 q l) = aux_decl_574 g' (aux_sym_271 q l)) : g = g' := by
  have off : ∀ {k : auxDef_4947}, Renaming k.1 I → ∀ ω, ∀ n ∉ I, k.1.symm ω n = ω n :=
    fun {k} hk ω n hn =>
    congrFun (Renaming.eq_of_finset_lem_117 hk (Finset.disjoint_singleton_right.2 hn) (Z := fun ω : aux_sym_1797 => ω n)
      (fun x y hxy => hxy n (by simp))) ω
  have e : g.1.symm = g'.1.symm := by
    refine Equiv.ext fun ω => funext fun n => ?_
    by_cases hn : n ∈ I
    · obtain ⟨l, rfl, hl⟩ := h n hn
      exact (aux_iff_lem_1797 (hq := hq)).1 (congrFun hl ω)
    · rw [off hg ω n hn, off hg' ω n hn]
  exact Subtype.ext (by simpa using congrArg Equiv.symm e)

theorem sum_eq_of_zmod_lem_12 {ι : ℕ ↪ ℕ} {g : auxDef_4947} {a : ℕ →₀ ZMod q} {f : ℕ → aux_sym_1797 → ZMod q}
    (h : ∀ l ∈ a.support, aux_decl_574 g (aux_sym_271 q (ι l)) = f l) :
    aux_decl_574 g (aux_sym_198 q ι a) = fun ω => a.sum fun l c => c * f l ω :=
  funext fun ω => show (a.sum fun l c => c * aux_sym_271 q (ι l) (g.1.symm ω)) = _ from
    Finsupp.sum_congr fun l hl => by rw [← h l hl]; rfl

theorem aux_lem_5798 [Fintype Γ] [Fintype Δ] {A : aux_sym_1797 → Γ} {B : aux_sym_1797 → Δ}
    (h : AuxNs2909 (aux_sym_352 A B)) : AuxNs2909 (aux_sym_352 B A) :=
  aux_sym_1069.aux_lem_17925 h (Equiv.prodComm Γ Δ)

theorem aux_lem_15142 [Fintype Γ] [AddCommGroup Γ] {A B : aux_sym_1797 → Γ} (h : AuxNs2909 (aux_sym_352 A B)) :
    AuxNs2909 (aux_sym_352 (fun ω => A ω + B ω) B) :=
  aux_sym_1069.aux_lem_17925 h
    ⟨fun x => (x.1 + x.2, x.2), fun x => (x.1 - x.2, x.2), fun x => by simp, fun x => by simp⟩

theorem aux_lem_22646 [Fintype Γ] {A B : aux_sym_1797 → Γ} (hA : AuxNs2909 A) (hB : AuxNs2909 B) : AuxNs2429 A B :=
  aux_sym_1069.aux_lem_22646 hA hB

def both (q : ℕ) (s : Finset ℕ) : Finset aux_sym_247 :=
  (s.image fun l => aux_sym_225 q (aux_sym_5913 l)) ∪ s.image fun l => aux_sym_225 q (auxDef_6369 l)

theorem aux_iff_lem_2084 {s : Finset ℕ} {n : aux_sym_247} :
    n ∈ both q s ↔ ∃ l ∈ s, aux_sym_225 q (aux_sym_5913 l) = n ∨ aux_sym_225 q (auxDef_6369 l) = n := by
  simp only [both, Finset.mem_union, Finset.mem_image, and_or_left, exists_or]

theorem eq_of_finset_lem_166 {g : auxDef_4947} {I : Finset aux_sym_247} (hg : Renaming g.1 I) {l : ℕ}
    (h : aux_sym_225 q l ∉ I) :
    aux_decl_574 g (aux_sym_271 q l) = aux_sym_271 q l :=
  Renaming.eq_of_finset_lem_117 hg (Finset.disjoint_singleton_right.2 h)
      (aux_lem_14394 (Finset.mem_singleton_self _))

private theorem finset_subset_lem_9 (d : ℕ) :
    finsetDef_233 q aux_sym_5913 d ⊆ both q (Finset.range d) ∧ finsetDef_233 q auxDef_6369 d ⊆ both q (Finset.range d) := by
  constructor <;> intro _ hn <;> obtain ⟨l, hl, rfl⟩ := aux_iff_lem_1740.1 hn <;>
    exact aux_iff_lem_2084.2 ⟨l, by simpa using hl, by simp⟩

def AuxNs1085 (q : ℕ) (s : Finset ℕ) (σ : auxDef_4947) : Prop :=
  Renaming σ.1 (both q s) ∧ ∀ l ∈ s,
  aux_decl_574 σ (aux_sym_271 q (aux_sym_5913 l)) = (fun ω => aux_sym_271 q (aux_sym_5913 l) ω + aux_sym_271 q (auxDef_6369 l) ω) ∧
    aux_decl_574 σ (aux_sym_271 q (auxDef_6369 l)) = aux_sym_271 q (auxDef_6369 l)

theorem finset_iff_lem_9 {p j d : ℕ} {σ : auxDef_4947} :
    aux_decl_715 p j d σ ↔ AuxNs1085 (p ^ (j + 1)) (Finset.range d) σ := by
  have e : finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d ∪ finsetDef_233 (p ^ (j + 1)) auxDef_6369 d =
      both (p ^ (j + 1)) (Finset.range d) := by
    ext n; simp only [Finset.mem_union, aux_iff_lem_1740, aux_iff_lem_2084, Finset.mem_range]; grind
  simp only [aux_decl_715, AuxNs1085, e, Finset.mem_range]

theorem of_finset_lem_44 [NeZero q] (hq : 2 ≤ q) (s : Finset ℕ) :
    AuxNs2909 (aux_sym_352 (fun ω (l : s) => aux_sym_271 q (aux_sym_5913 l) ω) fun ω (l : s) => aux_sym_271 q (auxDef_6369 l) ω) := by
  let i : s ⊕ s ↪ ℕ := ⟨Sum.elim (fun l => aux_sym_5913 l) fun l => auxDef_6369 l,
    (aux_sym_5913.injective.comp Subtype.val_injective).sumElim (auxDef_6369.injective.comp Subtype.val_injective)
      fun a b => aux_ne_lem_253 a b⟩
  exact aux_sym_1069.aux_lem_17925 (aux_lem_25377 hq i) (Equiv.sumArrowEquivProdArrow _ _ _)

private def aux_sym_5086 (q : ℕ) (s : Finset ℕ) : (ℕ →₀ ZMod q) →ₗ[ZMod q] ℕ →₀ ZMod q :=
  ∑ l ∈ s, (Finsupp.lapply (2 * l)).smulRight (Finsupp.single (2 * l + 1) 1)

private theorem zmod_finsupp_eq_of_finset_lem {s : Finset ℕ} (x : ℕ →₀ ZMod q) :
    aux_sym_5086 q s x = ∑ l ∈ s, x (2 * l) • Finsupp.single (2 * l + 1) (1 : ZMod q) := by
  simp [aux_sym_5086]

private theorem eq_zero_of_zmod_finset_lem {s : Finset ℕ} (x : ℕ →₀ ZMod q) : aux_sym_5086 q s (aux_sym_5086 q s x) = 0 := by
  have h : ∀ a b : ℕ, (2 * a + 1 = 2 * b) ↔ False := fun a b => iff_false_intro (by omega)
  simp [zmod_finsupp_eq_of_finset_lem, h]

private theorem finsupp_eq_zero_of_finset_lem {s : Finset ℕ} {m : ℕ} (h : ∀ l ∈ s, m ≠ 2 * l) :
    aux_sym_5086 q s (Finsupp.single m 1) = 0 := by
  rw [zmod_finsupp_eq_of_finset_lem]; exact Finset.sum_eq_zero fun l hl => by simp [h l hl]

private theorem finsupp_eq_of_finset_lem {s : Finset ℕ} {l : ℕ} (hl : l ∈ s) :
    aux_sym_5086 q s (Finsupp.single (2 * l) 1) = Finsupp.single (2 * l + 1) 1 := by
  rw [zmod_finsupp_eq_of_finset_lem,
    Finset.sum_eq_single l (fun b _ hb => by simp [Finsupp.single_apply]; omega) (absurd hl)]
  simp

private def linearMapZmodFilterDef (q : ℕ) (s : Finset ℕ) : AuxNs4788 (ZMod q) :=
  ⟨LinearEquiv.ofLinearMap (1 + aux_sym_5086 q s) (1 - aux_sym_5086 q s)
    (LinearMap.ext fun x => by simp [eq_zero_of_zmod_finset_lem]) (LinearMap.ext fun x => by simp [eq_zero_of_zmod_finset_lem]),
    Filter.eventually_atTop.2 ⟨2 * s.sup id + 1, fun n hn => by
      have h : ∀ l ∈ s, n ≠ 2 * l := fun l hl => by
        have := Finset.le_sup (f := id) hl; simp only [id] at this; omega
      simp [finsupp_eq_zero_of_finset_lem h]⟩⟩

private theorem eq_of_zmod_finset_lem_3 {s : Finset ℕ} (x : ℕ →₀ ZMod q) :
    (linearMapZmodFilterDef q s).1 x = x + aux_sym_5086 q s x := rfl

theorem exists_of_finset_lem_11 [NeZero q] (hq : 2 ≤ q) (s : Finset ℕ) : ∃ σ, AuxNs1085 q s σ := by
  let ι := Function.Embedding.refl ℕ
  let g := linearMapZmodFilterDef q s
  let T := s.image (fun l => 2 * l) ∪ s.image (fun l => 2 * l + 1)
  have hc : ∀ m, aux_sym_271 q m = aux_sym_198 q ι (Finsupp.single m 1) := fun m => (finsupp_eq_lem_8 ι m).symm
  have hfix : ∀ m ∉ T, g.1 (Finsupp.single m 1) = Finsupp.single m 1 := fun m hm => by
    rw [eq_of_zmod_finset_lem_3, finsupp_eq_zero_of_finset_lem fun l hl e => hm (by simp [T, e, hl]), add_zero]
  have hsupp : ∀ m ∈ T, (g.1 (Finsupp.single m 1)).support ⊆ T := fun m hm => by
    rcases Finset.mem_union.1 hm with h | h <;> obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 h
    · rw [eq_of_zmod_finset_lem_3, finsupp_eq_of_finset_lem hl]
      refine Finsupp.support_add.trans (Finset.union_subset ?_ ?_) <;>
        refine Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 ?_)
      all_goals simp [T, hl]
    · rw [eq_of_zmod_finset_lem_3, finsupp_eq_zero_of_finset_lem (m := 2 * l + 1) fun l' _ => by omega, add_zero]
      exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hm)
  have hT : T.image (fun m => aux_sym_225 q (ι m)) ⊆ both q s := by
    simp only [T, Finset.image_union, Finset.image_image]; exact subset_rfl
  refine ⟨aux_sym_7793 q ι g, Renaming.mono (finsupp_i_union_of_zmod_lem ι hq hfix) (Finset.union_subset hT
    ((Finset.image_subset_image (Finset.biUnion_subset.2 hsupp)).trans hT)),
    fun l hl => ⟨?_, ?_⟩⟩
  · rw [hc (aux_sym_5913 l), eq_of_zmod_lem_98 ι hq, show aux_sym_5913 l = 2 * l from rfl, eq_of_zmod_finset_lem_3,
      finsupp_eq_of_finset_lem hl, aux_lem_32335,
      finsupp_eq_lem_8, finsupp_eq_lem_8]
    rfl
  · rw [hc (auxDef_6369 l), eq_of_zmod_lem_98 ι hq, show auxDef_6369 l = 2 * l + 1 from rfl, eq_of_zmod_finset_lem_3,
      finsupp_eq_zero_of_finset_lem (m := 2 * l + 1) fun l' _ => by omega, add_zero, finsupp_eq_lem_8]

namespace AuxNs1085

variable {s t : Finset ℕ} {σ σ' : auxDef_4947}

theorem eq_of_zmod_lem_63 (h : AuxNs1085 q s σ) {a : ℕ →₀ ZMod q} (ha : a.support ⊆ s) :
    aux_decl_574 σ (aux_sym_198 q aux_sym_5913 a) = fun ω => aux_sym_198 q aux_sym_5913 a ω + aux_sym_198 q auxDef_6369 a ω := by
  funext ω
  simp only [aux_decl_574, Function.comp, aux_sym_198, Finsupp.sum, ← Finset.sum_add_distrib, ← mul_add]
  exact Finset.sum_congr rfl fun l hl => congrArg (a l * ·) (congrFun (h.2 l (ha hl)).1 ω)

theorem eq_of_zmod_lem_388 (h : AuxNs1085 q s σ) {a : ℕ →₀ ZMod q} (ha : a.support ⊆ s) :
    aux_decl_574 σ (aux_sym_198 q auxDef_6369 a) = aux_sym_198 q auxDef_6369 a := by
  funext ω
  simp only [aux_decl_574, Function.comp, aux_sym_198, Finsupp.sum]
  exact Finset.sum_congr rfl fun l hl => congrArg (a l * ·) (congrFun (h.2 l (ha hl)).2 ω)

end AuxNs1085

theorem finsupp_eq_of_zmod_lem_2 (hq : 2 ≤ q) (ι : ℕ ↪ ℕ) (g : AuxNs4788 (ZMod q)) (l : ℕ) :
    aux_decl_574 (aux_sym_7793 q ι g) (aux_sym_271 q (ι l)) = aux_sym_198 q ι (g.1 (Finsupp.single l 1)) := by
  rw [← finsupp_eq_lem_8 ι l, eq_of_zmod_lem_98 ι hq]

theorem AuxNs1085.aux_lem_290 (hq : 2 ≤ q) {d : ℕ} {σ : auxDef_4947} (h : AuxNs1085 q (Finset.range d) σ)
    {g : AuxNs4788 (ZMod q)}
    (hg : AuxNs4788.AuxStruct101 g d) : σ * (aux_sym_7793 q aux_sym_5913 g * aux_sym_7793 q auxDef_6369 g) = aux_sym_7793 q aux_sym_5913 g * aux_sym_7793 q auxDef_6369 g * σ := by
  have hE := of_zmod_lem_116 aux_sym_5913 hq hg
  have hO := of_zmod_lem_116 auxDef_6369 hq hg
  have h_step_30552 : ∀ l, aux_decl_574 (aux_sym_7793 q auxDef_6369 g) (aux_sym_271 q (aux_sym_5913 l)) = aux_sym_271 q (aux_sym_5913 l) :=
    fun l => eq_of_finset_lem_166 hO (aux_lem_24146 d l)
  have h_step_32464 : ∀ l, aux_decl_574 (aux_sym_7793 q aux_sym_5913 g) (aux_sym_271 q (auxDef_6369 l)) = aux_sym_271 q (auxDef_6369 l) :=
    fun l => eq_of_finset_lem_166 hE (aux_lem_5221 d l)
  have h_step_8585 : ∀ l < d, aux_decl_574 (aux_sym_7793 q aux_sym_5913 g) (aux_sym_198 q auxDef_6369 (g.1 (Finsupp.single l 1))) =
      aux_sym_198 q auxDef_6369 (g.1 (Finsupp.single l 1)) := fun l hl =>
    Renaming.eq_of_finset_lem_117 hE (aux_lem_9699 d d) (of_zmod_finset_lem_26 auxDef_6369 (hg.2 l hl))
  have sub := finset_subset_lem_9 (q := q) d
  have h_step_10386 := Renaming.mul (hE.mono sub.1) (hO.mono sub.2)
  refine eq_of_finset_lem_283 hq (Renaming.mul h.1 h_step_10386) (Renaming.mul h_step_10386 h.1) fun n hn => ?_
  obtain ⟨l, hl, rfl | rfl⟩ := aux_iff_lem_2084.1 hn <;> refine ⟨_, rfl, ?_⟩ <;>
    simp only [aux_eq_lem_8772] <;>
    have hl' := Finset.mem_range.1 hl
  · have vadd : ∀ (k : auxDef_4947) (Z Z' : aux_sym_1797 → ZMod q),
        aux_decl_574 k (fun ω => Z ω + Z' ω) = fun ω => aux_decl_574 k Z ω + aux_decl_574 k Z' ω :=
      fun _ _ _ => rfl
    rw [h_step_30552, finsupp_eq_of_zmod_lem_2 hq, h.eq_of_zmod_lem_63 (hg.2 l hl'), (h.2 l hl).1, vadd, vadd, h_step_30552, finsupp_eq_of_zmod_lem_2
        hq, finsupp_eq_of_zmod_lem_2 hq,
      h_step_8585 l hl']
  · rw [finsupp_eq_of_zmod_lem_2 hq, h_step_8585 l hl', h.eq_of_zmod_lem_388 (hg.2 l hl'), (h.2 l hl).2, finsupp_eq_of_zmod_lem_2 hq,
      h_step_8585 l hl']

def aux_sym_159 (q d : ℕ) (n : aux_sym_247) : aux_sym_247 :=
  if n.1 = q - 2 ∧ n.2 < 2 * d then (n.1, if n.2 % 2 = 0 then n.2 + 1 else n.2 - 1) else n

theorem aux_eq_lem_11718 {d l : ℕ} (h : l < d) : aux_sym_159 q d (aux_sym_225 q (aux_sym_5913 l)) = aux_sym_225 q (auxDef_6369 l) := by
  simp only [aux_sym_159, aux_sym_225, show aux_sym_5913 l = 2 * l from rfl, show auxDef_6369 l = 2 * l + 1 from rfl]
  simp [show 2 * l < 2 * d by omega]; rfl

theorem aux_eq_lem_14694 {d l : ℕ} (h : l < d) : aux_sym_159 q d (aux_sym_225 q (auxDef_6369 l)) = aux_sym_225 q (aux_sym_5913 l) := by
  simp only [aux_sym_159, aux_sym_225, show aux_sym_5913 l = 2 * l from rfl, show auxDef_6369 l = 2 * l + 1 from rfl]
  simp [show 2 * l + 1 < 2 * d by omega, show (2 * l + 1) % 2 = 1 by omega]; rfl

theorem aux_eq_lem_872 (d : ℕ) (n : aux_sym_247) : (aux_sym_159 q d n).1 = n.1 := by
  unfold aux_sym_159
  by_cases h : n.1 = q - 2 ∧ n.2 < 2 * d <;> simp [h]

theorem eq_of_finset_lem_160 {d : ℕ} {n : aux_sym_247} (h : n ∉ both q (Finset.range d)) :
    aux_sym_159 q d n = n := by
  obtain ⟨a, b⟩ := n
  refine if_neg fun hab => h (aux_iff_lem_2084.2 ?_)
  obtain ⟨ha, hb⟩ : a = q - 2 ∧ b < 2 * d := hab
  subst ha
  refine ⟨b / 2, Finset.mem_range.2 (by omega), ?_⟩
  rcases Nat.mod_two_eq_zero_or_one b with e | e
  exacts [.inl (Prod.ext rfl (show 2 * (b / 2) = b by omega)),
    .inr (Prod.ext rfl (show 2 * (b / 2) + 1 = b by omega))]

theorem aux_lem_9322 (q d : ℕ) : Function.Involutive (aux_sym_159 q d) := by
  rintro ⟨a, b⟩
  by_cases h1 : a = q - 2
  · by_cases h2 : b < 2 * d
    · rcases Nat.mod_two_eq_zero_or_one b with hb | hb
      · have : b + 1 < 2 * d := by omega
        have : (b + 1) % 2 = 1 := by omega
        simp [aux_sym_159, h1, h2, hb, *]; rfl
      · have : b - 1 < 2 * d := by omega
        have : (b - 1) % 2 = 0 := by omega
        have : b - 1 + 1 = b := by omega
        simp [aux_sym_159, h1, h2, hb, *]; rfl
    · simp [aux_sym_159, h2]; rfl
  · simp [aux_sym_159, h1]; rfl

theorem zmod_lt_lem_4 (hq : 2 ≤ q) (d : ℕ) : ∃ τ : auxDef_4947,
    (∀ g : AuxNs4788 (ZMod q), AuxNs4788.AuxStruct101 g d → τ * aux_sym_7793 q aux_sym_5913 g = aux_sym_7793 q auxDef_6369 g * τ) ∧ ∀ l < d,
      (aux_sym_3124 {aux_sym_225 q (aux_sym_5913 l)}).move τ.1 = aux_sym_3124 {aux_sym_225 q (auxDef_6369 l)} ∧
        (aux_sym_90 {aux_sym_225 q (aux_sym_5913 l)}).move τ.1 = aux_sym_90 {aux_sym_225 q (auxDef_6369 l)} := by
  let t : ℕ → Equiv.Perm ℕ := fun k =>
    Function.Involutive.toPerm (fun m => (aux_sym_159 q d (k, m)).2) fun m => by
    change (aux_sym_159 q d (k, (aux_sym_159 q d (k, m)).2)).2 = m
    rw [show ((k, (aux_sym_159 q d (k, m)).2) : aux_sym_247) = aux_sym_159 q d (k, m) from Prod.ext
        (aux_eq_lem_872 (q := q) d (k, m)).symm rfl]
    exact congrArg Prod.snd (aux_lem_9322 q d ((k, m) : aux_sym_247))
  have ht : auxDef_1269 t = aux_sym_159 q d := funext fun n => Prod.ext (aux_eq_lem_872 (q := q) d n).symm rfl
  have inv : ∀ n, auxDef_1269 t (auxDef_1269 t n) = n := fun n => by rw [ht]; exact aux_lem_9322 q d n
  have hτ : Renaming (auxDef_4104 t) (both q (Finset.range d)) :=
    aux_sym_1069.of_finset_lem_79 inv fun n hn => ht ▸ eq_of_finset_lem_160 hn
  let τ : auxDef_4947 := ⟨auxDef_4104 t, _, hτ⟩
  have hc : ∀ m, aux_decl_574 τ (aux_sym_271 q m) = aux_sym_271 q (aux_sym_159 q d (aux_sym_225 q m)).2 := fun m => rfl
  have aux_sym_9789 : ∀ l < d, aux_decl_574 τ (aux_sym_271 q (aux_sym_5913 l)) = aux_sym_271 q (auxDef_6369 l) := fun l hl => by
    rw [hc, aux_eq_lem_11718 hl]; rfl
  have h_step_42461 : ∀ l < d, aux_decl_574 τ (aux_sym_271 q (auxDef_6369 l)) = aux_sym_271 q (aux_sym_5913 l) := fun l hl => by
    rw [hc, aux_eq_lem_14694 hl]; rfl
  refine ⟨τ, fun g hg => ?_, fun l hl => ⟨?_, ?_⟩⟩
  · have hE := of_zmod_lem_116 aux_sym_5913 hq hg
    have hO := of_zmod_lem_116 auxDef_6369 hq hg
    have sub := finset_subset_lem_9 (q := q) d
    refine eq_of_finset_lem_283 hq (Renaming.mul hτ (hE.mono sub.1)) (Renaming.mul (hO.mono sub.2) hτ)
      fun n hn => ?_
    obtain ⟨l, hl, rfl | rfl⟩ := aux_iff_lem_2084.1 hn <;> refine ⟨_, rfl, ?_⟩ <;>
      simp only [aux_eq_lem_8772] <;>
      have hl' := Finset.mem_range.1 hl
    · rw [aux_sym_9789 l hl', finsupp_eq_of_zmod_lem_2 hq, finsupp_eq_of_zmod_lem_2 hq,
        sum_eq_of_zmod_lem_12 fun m hm => aux_sym_9789 m (Finset.mem_range.1 (hg.2 l hl' hm))]
      rfl
    · rw [h_step_42461 l hl', eq_of_finset_lem_166 hE (aux_lem_5221 d l), h_step_42461 l hl',
        eq_of_finset_lem_166 hO (aux_lem_24146 d l)]
  · ext a b
    simp only [AuxNs2836.aux_iff_lem_1832, AuxNs2836.aux_iff_lem_2007, Finset.mem_singleton, forall_eq]
    have key : ∀ {x y : aux_sym_247}, x = y → (a x = b x ↔ a y = b y) := by rintro x y rfl; rfl
    exact key (show auxDef_1269 t (aux_sym_225 q (aux_sym_5913 l)) = aux_sym_225 q (auxDef_6369 l) by rw [ht, aux_eq_lem_11718 hl])
  · ext a b
    simp only [AuxNs2836.aux_iff_lem_1832, AuxNs2836.aux_sym_8342, Finset.mem_singleton]
    have e : ∀ n, auxDef_1269 t n = aux_sym_225 q (aux_sym_5913 l) ↔ n = aux_sym_225 q (auxDef_6369 l) := fun n =>
      ⟨fun h' => (inv n).symm.trans (by rw [show auxDef_1269 t n = _ from h', ht, aux_eq_lem_11718 hl]),
        fun h' => by rw [show n = _ from h', ht, aux_eq_lem_14694 hl]⟩
    constructor
    · intro H n hn
      have := H (auxDef_1269 t n) fun h' => hn ((e n).1 h')
      have key : ∀ {x y : aux_sym_247}, x = y → (a x = b x → a y = b y) := by
        rintro x y rfl; exact id
      exact key (inv n) this
    · intro H n hn
      exact H _ fun h' =>
        hn ((inv n).symm.trans (by rw [show auxDef_1269 t n = _ from h', ht, aux_eq_lem_14694 hl]))

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs1767
