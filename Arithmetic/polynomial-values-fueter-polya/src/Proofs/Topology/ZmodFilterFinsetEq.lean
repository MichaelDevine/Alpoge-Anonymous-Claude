module

public import Proofs.Measure.MeasureZmodPrime29
import Proofs.Finset.FinsetIff

@[expose] public section

open Filter
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1767
variable {q : ℕ} {Γ Δ : Type}

theorem aux_eq_lem_8772 (g g' : auxDef_4947) (Z : aux_sym_1797 → Γ) : aux_decl_574 (g * g') Z = aux_decl_574 g (aux_decl_574 g' Z) := rfl

theorem aux_lem_32138 {a b : ℕ} : aux_sym_225 q a = aux_sym_225 q b ↔ a = b := ⟨fun e => congrArg Prod.snd e, fun e => e ▸ rfl⟩
theorem aux_ne_lem_253 (a b : ℕ) : aux_sym_5913 a ≠ auxDef_6369 b := by
  change 2 * a ≠ 2 * b + 1
  omega

theorem aux_iff_lem_1740 {ι : ℕ ↪ ℕ} {d : ℕ} {n : aux_sym_247} : n ∈ finsetDef_233 q ι d ↔ ∃ l < d, aux_sym_225 q (ι l) = n := by
  simp [finsetDef_233]
theorem aux_lem_5221 (d l : ℕ) : aux_sym_225 q (auxDef_6369 l) ∉ finsetDef_233 q aux_sym_5913 d := fun h =>
  let ⟨m, _, e⟩ := aux_iff_lem_1740.1 h
  aux_ne_lem_253 m l (aux_lem_32138.1 e)
theorem aux_lem_23406 {ι : ℕ ↪ ℕ} {I : Finset aux_sym_247} (h : ∀ l, aux_sym_225 q (ι l) ∉ I) (d : ℕ) : Disjoint I (finsetDef_233 q ι d) :=
  Finset.disjoint_right.2 fun _ hn => let ⟨l, _, e⟩ := aux_iff_lem_1740.1 hn; e ▸ h l
theorem aux_lem_9699 (d d' : ℕ) : Disjoint (finsetDef_233 q aux_sym_5913 d) (finsetDef_233 q auxDef_6369 d') := aux_lem_23406 (aux_lem_5221 d) d'

theorem aux_lem_14394 {I : Finset aux_sym_247} {l : ℕ} (h : aux_sym_225 q l ∈ I) : DependsOn (aux_sym_271 q l) (I : Set aux_sym_247) :=
  fun _ _ e => by rw [aux_sym_271, aux_sym_271, e _ h]

theorem eq_of_finset_lem_283 (hq : 2 ≤ q) {g g' : auxDef_4947} {I : Finset aux_sym_247} (hg : Renaming g.1 I) (hg' : Renaming g'.1 I)
    (h : ∀ n ∈ I, ∃ l, aux_sym_225 q l = n ∧ aux_decl_574 g (aux_sym_271 q l) = aux_decl_574 g' (aux_sym_271 q l)) : g = g' := by
  refine inv_injective (Subtype.ext (Equiv.ext fun ω => funext fun n => ?_))
  by_cases hn : n ∈ I
  · obtain ⟨l, rfl, e⟩ := h n hn
    have aux_sym_1626 : Setoid.ker (aux_sym_271 q l) (g.1.symm ω) (g'.1.symm ω) := congrFun e ω
    rw [aux_lem_19882 hq l] at aux_sym_1626
    exact AuxNs2836.aux_iff_lem_2007.1 aux_sym_1626 _ (Finset.mem_singleton_self _)
  · exact (AuxNs2836.aux_sym_8342.1 (hg.aux_decl_130.1 ω) n hn).trans (AuxNs2836.aux_sym_8342.1 (hg'.aux_decl_130.1 ω) n hn).symm

theorem sum_eq_of_zmod_lem_12 {ι : ℕ ↪ ℕ} {g : auxDef_4947} {a : ℕ →₀ ZMod q} {f : ℕ → aux_sym_1797 → ZMod q}
    (h : ∀ l ∈ a.support, aux_decl_574 g (aux_sym_271 q (ι l)) = f l) :
    aux_decl_574 g (aux_sym_198 q ι a) = fun ω => a.sum fun l c => c * f l ω :=
  funext fun ω => Finset.sum_congr rfl fun l hl => congrArg (a l * ·) (congrFun (h l hl) ω)

theorem aux_lem_5798 [Fintype Γ] [Fintype Δ] {A : aux_sym_1797 → Γ} {B : aux_sym_1797 → Δ} (h : AuxNs2909 (aux_sym_352 A B)) : AuxNs2909 (aux_sym_352 B A) :=
  let ⟨hA, hB, hi⟩ := aux_sym_3104.1 h
  aux_sym_3104.2 ⟨hB, hA, hi.symm⟩
theorem aux_lem_15142 [Fintype Γ] [AddCommGroup Γ] {A B : aux_sym_1797 → Γ} (h : AuxNs2909 (aux_sym_352 A B)) :
    AuxNs2909 (aux_sym_352 (fun ω => A ω + B ω) B) :=
  let ⟨hA, hB, hi⟩ := aux_sym_3104.1 h
  let ⟨hA', hi'⟩ := hi.aux_sym_4519 hA Equiv.addRight
  aux_sym_3104.2 ⟨hA', hB, hi'⟩
theorem aux_lem_22646 [Fintype Γ] {A B : aux_sym_1797 → Γ} (hA : AuxNs2909 A) (hB : AuxNs2909 B) : AuxNs2429 A B :=
  fun c => (hA.2 c).trans (hB.2 c).symm

def both (q : ℕ) (s : Finset ℕ) : Finset aux_sym_247 := (s.image fun l => aux_sym_225 q (aux_sym_5913 l)) ∪ s.image fun l => aux_sym_225 q (auxDef_6369 l)
theorem aux_iff_lem_2084 {s : Finset ℕ} {n : aux_sym_247} : n ∈ both q s ↔ ∃ l ∈ s, aux_sym_225 q (aux_sym_5913 l) = n ∨ aux_sym_225 q (auxDef_6369 l) = n := by
  simp only [both, Finset.mem_union, Finset.mem_image, and_or_left, exists_or]
theorem eq_of_finset_lem_166 {g : auxDef_4947} {I : Finset aux_sym_247} (hg : Renaming g.1 I) {l : ℕ} (h : aux_sym_225 q l ∉ I) :
    aux_decl_574 g (aux_sym_271 q l) = aux_sym_271 q l :=
  Renaming.eq_of_finset_lem_117 hg (Finset.disjoint_singleton_right.2 h) (aux_lem_14394 (Finset.mem_singleton_self _))

def AuxNs1085 (q : ℕ) (s : Finset ℕ) (σ : auxDef_4947) : Prop := Renaming σ.1 (both q s) ∧ ∀ l ∈ s,
  aux_decl_574 σ (aux_sym_271 q (aux_sym_5913 l)) = (fun ω => aux_sym_271 q (aux_sym_5913 l) ω + aux_sym_271 q (auxDef_6369 l) ω) ∧ aux_decl_574 σ (aux_sym_271 q (auxDef_6369 l)) = aux_sym_271 q (auxDef_6369 l)
theorem finset_iff_lem_9 {p j d : ℕ} {σ : auxDef_4947} : aux_decl_715 p j d σ ↔ AuxNs1085 (p ^ (j + 1)) (Finset.range d) σ := by
  simp only [aux_decl_715, AuxNs1085, Finset.mem_range]
  rfl

theorem of_finset_lem_44 [NeZero q] (hq : 2 ≤ q) (s : Finset ℕ) :
    AuxNs2909 (aux_sym_352 (fun ω (l : s) => aux_sym_271 q (aux_sym_5913 l) ω) fun ω (l : s) => aux_sym_271 q (auxDef_6369 l) ω) := by
  have dep : ∀ ι : ℕ ↪ ℕ, DependsOn (fun ω (l : s) => aux_sym_271 q (ι l) ω)
      ((s.image fun l => aux_sym_225 q (ι l) : Finset aux_sym_247) : Set aux_sym_247) := fun ι _ _ e =>
    funext fun l => aux_lem_14394 (Finset.mem_image_of_mem (fun l => aux_sym_225 q (ι l)) l.2) e
  refine aux_sym_3104.2 ⟨aux_lem_25377 hq ((Function.Embedding.subtype _).trans aux_sym_5913),
    aux_lem_25377 hq ((Function.Embedding.subtype _).trans auxDef_6369), of_finset_lem_76 (dep aux_sym_5913) (dep auxDef_6369) ?_⟩
  simp only [Finset.disjoint_left, Finset.mem_image]
  rintro _ ⟨a, -, rfl⟩ ⟨b, -, e⟩
  exact aux_ne_lem_253 a b (aux_lem_32138.1 e).symm

theorem exists_of_finset_lem_11 [NeZero q] (hq : 2 ≤ q) (s : Finset ℕ) : ∃ σ, AuxNs1085 q s σ := by
  have E : ∀ l : s, DependsOn (aux_sym_271 q (aux_sym_5913 l)) (both q s : Set aux_sym_247) := fun l =>
    aux_lem_14394 (aux_iff_lem_2084.2 ⟨l, l.2, .inl rfl⟩)
  have O : ∀ l : s, DependsOn (aux_sym_271 q (auxDef_6369 l)) (both q s : Set aux_sym_247) := fun l =>
    aux_lem_14394 (aux_iff_lem_2084.2 ⟨l, l.2, .inr rfl⟩)
  obtain ⟨σ, hσ, e⟩ := conj (I := both q s)
    (fun _ _ e => Prod.ext (funext fun l => E l e) (funext fun l => O l e))
    (fun _ _ e => Prod.ext (funext fun l => congrArg₂ (· + ·) (E l e) (O l e)) (funext fun l => O l e))
    (aux_lem_22646 (of_finset_lem_44 hq s) (aux_lem_15142 (of_finset_lem_44 hq s)))
  exact ⟨σ, hσ, fun l hl => ⟨funext fun ω => congrFun (congrArg Prod.fst (congrFun e ω)) ⟨l, hl⟩,
    funext fun ω => congrFun (congrArg Prod.snd (congrFun e ω)) ⟨l, hl⟩⟩⟩

namespace AuxNs1085
variable {s t : Finset ℕ} {σ σ' : auxDef_4947}

theorem eq_of_zmod_lem_63 (h : AuxNs1085 q s σ) {a : ℕ →₀ ZMod q} (ha : a.support ⊆ s) :
    aux_decl_574 σ (aux_sym_198 q aux_sym_5913 a) = fun ω => aux_sym_198 q aux_sym_5913 a ω + aux_sym_198 q auxDef_6369 a ω := by
  rw [sum_eq_of_zmod_lem_12 fun l hl => (h.2 l (ha hl)).1]
  simp only [aux_sym_198, Finsupp.sum, mul_add, Finset.sum_add_distrib]
theorem eq_of_zmod_lem_388 (h : AuxNs1085 q s σ) {a : ℕ →₀ ZMod q} (ha : a.support ⊆ s) : aux_decl_574 σ (aux_sym_198 q auxDef_6369 a) = aux_sym_198 q auxDef_6369 a :=
  sum_eq_of_zmod_lem_12 fun l hl => (h.2 l (ha hl)).2
end AuxNs1085

theorem finsupp_eq_of_zmod_lem_2 (hq : 2 ≤ q) (ι : ℕ ↪ ℕ) (g : AuxNs4788 (ZMod q)) (l : ℕ) :
    aux_decl_574 (aux_sym_7793 q ι g) (aux_sym_271 q (ι l)) = aux_sym_198 q ι (g.1 (Finsupp.single l 1)) := by
  rw [← finsupp_eq_lem_8, eq_of_zmod_lem_98 ι hq]

theorem AuxNs1085.aux_lem_290 (hq : 2 ≤ q) {d : ℕ} {σ : auxDef_4947} (h : AuxNs1085 q (Finset.range d) σ) {g : AuxNs4788 (ZMod q)}
    (hg : AuxNs4788.AuxStruct101 g d) : σ * (aux_sym_7793 q aux_sym_5913 g * aux_sym_7793 q auxDef_6369 g) = aux_sym_7793 q aux_sym_5913 g * aux_sym_7793 q auxDef_6369 g * σ := by
  have aux_sym_3392 := of_zmod_lem_116 aux_sym_5913 hq hg
  have h_step_21708 := of_zmod_lem_116 auxDef_6369 hq hg
  have r : Renaming (aux_sym_7793 q aux_sym_5913 g * aux_sym_7793 q auxDef_6369 g).1 (both q (Finset.range d)) :=
    (aux_sym_3392.mono Finset.subset_union_left).mul (h_step_21708.mono Finset.subset_union_right)
  have h_step_54733 : ∀ l < d, aux_decl_574 (aux_sym_7793 q aux_sym_5913 g * aux_sym_7793 q auxDef_6369 g) (aux_sym_271 q (aux_sym_5913 l)) = aux_sym_198 q aux_sym_5913 (g.1 (Finsupp.single l 1)) :=
    fun l hl => by
      rw [aux_eq_lem_8772, Renaming.eq_of_finset_lem_117 h_step_21708 (aux_lem_9699 d d).symm (aux_lem_14394 (aux_iff_lem_1740.2 ⟨l, hl, rfl⟩)),
        finsupp_eq_of_zmod_lem_2 hq]
  have h_step_41558 : ∀ l < d, aux_decl_574 (aux_sym_7793 q aux_sym_5913 g * aux_sym_7793 q auxDef_6369 g) (aux_sym_271 q (auxDef_6369 l)) = aux_sym_198 q auxDef_6369 (g.1 (Finsupp.single l 1)) :=
    fun l hl => by rw [aux_eq_lem_8772, finsupp_eq_of_zmod_lem_2 hq, Renaming.eq_of_finset_lem_117 aux_sym_3392 (aux_lem_9699 d d) (of_zmod_finset_lem_26 auxDef_6369 (hg.2 l hl))]
  refine eq_of_finset_lem_283 hq (h.1.mul r) (r.mul h.1) fun n hn => ?_
  obtain ⟨l, hl, e | e⟩ := aux_iff_lem_2084.1 hn <;> refine ⟨_, e, ?_⟩ <;> have hl' := Finset.mem_range.1 hl
  · rw [aux_eq_lem_8772, h_step_54733 l hl', h.eq_of_zmod_lem_63 (hg.2 l hl'), aux_eq_lem_8772 _ σ, (h.2 l hl).1, ← h_step_54733 l hl', ← h_step_41558 l hl']
    rfl
  · rw [aux_eq_lem_8772, h_step_41558 l hl', h.eq_of_zmod_lem_388 (hg.2 l hl'), aux_eq_lem_8772 _ σ, (h.2 l hl).2, h_step_41558 l hl']

def aux_sym_159 (q d : ℕ) (n : aux_sym_247) : aux_sym_247 :=
  if n.1 = q - 2 ∧ n.2 < 2 * d then (n.1, if n.2 % 2 = 0 then n.2 + 1 else n.2 - 1) else n
theorem aux_eq_lem_11718 {d l : ℕ} (h : l < d) : aux_sym_159 q d (aux_sym_225 q (aux_sym_5913 l)) = aux_sym_225 q (auxDef_6369 l) := by
  refine (ite_eq_left ⟨rfl, show 2 * l < 2 * d by omega⟩).trans (Prod.ext rfl (ite_eq_left ?_))
  exact Nat.mul_mod_right 2 l
theorem aux_eq_lem_14694 {d l : ℕ} (h : l < d) : aux_sym_159 q d (aux_sym_225 q (auxDef_6369 l)) = aux_sym_225 q (aux_sym_5913 l) := by
  refine (ite_eq_left ⟨rfl, show 2 * l + 1 < 2 * d by omega⟩).trans (Prod.ext rfl (ite_eq_right ?_))
  change ¬(2 * l + 1) % 2 = 0
  omega
theorem aux_eq_lem_872 (d : ℕ) (n : aux_sym_247) : (aux_sym_159 q d n).1 = n.1 := by
  by_cases h : n.1 = q - 2 ∧ n.2 < 2 * d
  · rw [show aux_sym_159 q d n = _ from ite_eq_left h]
  · rw [show aux_sym_159 q d n = _ from ite_eq_right h]
theorem eq_of_finset_lem_160 {d : ℕ} {n : aux_sym_247} (h : n ∉ both q (Finset.range d)) : aux_sym_159 q d n = n := by
  refine ite_eq_right fun hn => h (aux_iff_lem_2084.2 ⟨n.2 / 2, Finset.mem_range.2 (by omega), ?_⟩)
  rcases Nat.mod_two_eq_zero_or_one n.2 with e | e
  · exact .inl (Prod.ext hn.1.symm (by change 2 * (n.2 / 2) = n.2; omega))
  · exact .inr (Prod.ext hn.1.symm (by change 2 * (n.2 / 2) + 1 = n.2; omega))
theorem aux_lem_9322 (q d : ℕ) : Function.Involutive (aux_sym_159 q d) := fun n => by
  by_cases hn : n ∈ both q (Finset.range d)
  · obtain ⟨l, hl, rfl | rfl⟩ := aux_iff_lem_2084.1 hn <;> rw [Finset.mem_range] at hl
    · rw [aux_eq_lem_11718 hl, aux_eq_lem_14694 hl]
    · rw [aux_eq_lem_14694 hl, aux_eq_lem_11718 hl]
  · rw [eq_of_finset_lem_160 hn, eq_of_finset_lem_160 hn]

theorem zmod_lt_lem_4 (hq : 2 ≤ q) (d : ℕ) : ∃ τ : auxDef_4947,
    (∀ g : AuxNs4788 (ZMod q), AuxNs4788.AuxStruct101 g d → τ * aux_sym_7793 q aux_sym_5913 g = aux_sym_7793 q auxDef_6369 g * τ) ∧ ∀ l < d,
      (aux_sym_3124 {aux_sym_225 q (aux_sym_5913 l)}).move τ.1 = aux_sym_3124 {aux_sym_225 q (auxDef_6369 l)} ∧ (aux_sym_90 {aux_sym_225 q (aux_sym_5913 l)}).move τ.1 = aux_sym_90 {aux_sym_225 q (auxDef_6369 l)} := by
  obtain ⟨t, ht, aux_sym_2394, move⟩ := finset_eq_lem_144 (aux_lem_9322 q d).toPerm
    (fun n => congrArg (· + 2) (aux_eq_lem_872 d n)) _ fun _ => eq_of_finset_lem_160
  let τ : auxDef_4947 := ⟨t, _, ht⟩
  have co : ∀ {a b}, aux_sym_159 q d (aux_sym_225 q a) = aux_sym_225 q b → aux_decl_574 τ (aux_sym_271 q a) = aux_sym_271 q b := fun {a b} e => funext fun ω => by
    have := aux_sym_2394 (t.symm ω) (aux_sym_225 q a)
    rw [t.apply_symm_apply] at this
    exact congrArg Nat.cast (this.symm.trans (congrArg (fun n => (ω n : ℕ)) e))
  refine ⟨τ, fun g hg => ?_, fun l hl => ?_⟩
  · have aux_sym_3392 := of_zmod_lem_116 aux_sym_5913 hq hg
    have h_step_21708 := of_zmod_lem_116 auxDef_6369 hq hg
    refine eq_of_finset_lem_283 hq (ht.mul (aux_sym_3392.mono Finset.subset_union_left)) ((h_step_21708.mono Finset.subset_union_right).mul ht)
      fun n hn => ?_
    obtain ⟨l, hl, e | e⟩ := aux_iff_lem_2084.1 hn <;> refine ⟨_, e, ?_⟩ <;> rw [Finset.mem_range] at hl
    · rw [aux_eq_lem_8772, aux_eq_lem_8772, co (aux_eq_lem_11718 hl), finsupp_eq_of_zmod_lem_2 hq, finsupp_eq_of_zmod_lem_2 hq]
      exact sum_eq_of_zmod_lem_12 fun m hm => co (aux_eq_lem_11718 (Finset.mem_range.1 (hg.2 l hl hm)))
    · rw [aux_eq_lem_8772, aux_eq_lem_8772, eq_of_finset_lem_166 aux_sym_3392 (aux_lem_5221 d l), co (aux_eq_lem_14694 hl),
        Renaming.eq_of_finset_lem_117 h_step_21708 (aux_lem_9699 d d).symm (aux_lem_14394 (aux_iff_lem_1740.2 ⟨l, hl, rfl⟩))]
  · have := move {aux_sym_225 q (aux_sym_5913 l)}
    rwa [Finset.image_singleton, Function.Involutive.coe_toPerm, aux_eq_lem_11718 hl] at this

end aux_sym_4249.aux_sym_1256.AuxNs1767
