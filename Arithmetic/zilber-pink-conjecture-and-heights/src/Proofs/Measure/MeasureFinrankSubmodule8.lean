module

public import Proofs.Measure.MeasureMatrixSubmodule16

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_788
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_788 (Is aux_sym_3123 aux_lem_7423 top aux_sym_155)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_788
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_788.Is
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_788.Is (aux_decl_367 top)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_788.Is
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (AuxNs3134 aux_lem_9289 aux_sym_294 aux_lem_19882 aux_eq_lem_4383 of_lin_indep_zmod_lem_4)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_7945
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_7945 (AuxNs2000 aux_lem_29144 aux_lem_851 sum_eq_lem_318 aux_eq_lem_13131)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_7945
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

namespace aux_sym_7945
open _root_.aux_sym_4249.aux_sym_1256.aux_sym_7945

abbrev finsetDef_354 (q : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) : Finset aux_sym_247 := s.image fun l => aux_sym_225 q (ι l)

theorem aux_injective_lem_115 (q : ℕ) (ι : ℕ ↪ ℕ) : Function.Injective fun l => aux_sym_225 q (ι l) :=
  fun _ _ e => ι.injective (congrArg Prod.snd e)

theorem of_finset_lem_106 {q : ℕ} {ι : ℕ ↪ ℕ} {s t : Finset ℕ} (h : Disjoint s t) :
    Disjoint (finsetDef_354 q ι s) (finsetDef_354 q ι t) :=
  (Finset.disjoint_image (aux_injective_lem_115 q ι)).2 h

theorem of_zmod_finset_lem_24 {q : ℕ} (ι : ℕ ↪ ℕ) {a : ℕ →₀ ZMod q} {s : Finset ℕ}
    (h : a.support ⊆ s) : DependsOn (aux_sym_198 q ι a) (finsetDef_354 q ι s : Set aux_sym_247) := fun _ _ e =>
  Finsupp.sum_congr fun l hl => by
    simp only [aux_sym_271]; rw [e _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (h hl)))]

theorem aux_lem_31701 {Γ : Type} {Z : aux_sym_1797 → Γ} {I : Finset aux_sym_247} (h : DependsOn Z (I : Set aux_sym_247)) :
    auxDef_10189 Z (aux_sym_9859 I) :=
  fun _ _ e => h fun n hn => congrFun e ⟨n, hn⟩

theorem of_finset_lem_354 (I : Finset aux_sym_247) : DependsOn (aux_sym_9859 I) (I : Set aux_sym_247) :=
  fun _ _ e => funext fun n => e n n.2

theorem eq_of_finset_lem_440 (I : Finset aux_sym_247) : (aux_sym_788.aux_decl_51 I).top W = aux_sym_9505 W (aux_sym_9859 I) := rfl

theorem eq_of_finset_lem_362 (I : Finset aux_sym_247) : (aux_sym_788.aux_decl_51 I).aux_sym_191 W = finsetDef_215 W I :=
  one_smul _ _

theorem iff_of_finset_lem_63 {I : Finset aux_sym_247} {y : W.M.F} : (aux_sym_788.aux_decl_51 I).aux_sym_7508 y ↔ AuxNs6681 I y := by
  show AuxNs6681 I ((1 : auxDef_4947)⁻¹ • y) ↔ _
  rw [inv_one, one_smul]

theorem eq_of_finset_lem_146 {γ : auxDef_4947} {I : Finset aux_sym_247} (h : Renaming γ.1 I) :
    γ • aux_sym_9505 W (aux_sym_9859 I) = aux_sym_9505 W (aux_sym_9859 I) ∧ γ • finsetDef_215 W I = finsetDef_215 W I :=
  ⟨(aux_sym_788.aux_sym_155 ⟨γ, I⟩).symm.trans (congrArg (fun Y => W.F (aux_sym_1917.F Y)) h.eq_of_finset_lem_403.1),
    (aux_sym_788.aux_eq_lem_13221 (B := ⟨γ, I⟩) (B' := aux_sym_788.aux_decl_51 I) h.eq_of_finset_lem_403.2).trans (one_smul _ _)⟩

theorem aux_eq_lem_6710 {x : aux_sym_6687 W (j + 1)} (hx : Eqv x) (ι : ℕ ↪ ℕ) (g : aux_sym_2902 p j) {a : aux_sym_7019 p j}
    (ha : AuxNs2909 (aux_sym_198 _ ι a)) : aux_sym_7793 _ ι g • x (aux_sym_198 _ ι a) = x (aux_sym_198 _ ι (g.1 a)) := by
  rw [hx _ _ ha, eq_of_zmod_lem_98 ι (aux_le_lem_115 p j)]

theorem aux_lem_9358 (ι : ℕ ↪ ℕ) (g : aux_sym_2902 p j) (l : ℕ) : AuxNs2909 (aux_sym_198 _ ι (aux_sym_53 g l)) :=
  (aux_iff_lem_1763.1 (of_lin_indep_zmod_lem_4 ι (fun _ : Unit => aux_sym_53 g l)
    (linearIndependent_unique_iff.2 (aux_ne_zero_lem_581 g l)))).1 ()

theorem aux_eq_lem_5095 (ι : ℕ ↪ ℕ) (g : aux_sym_2902 p j) (l : ℕ) :
    (auxDef_9214 ι g l).top W = aux_sym_9505 W (aux_sym_198 _ ι (aux_sym_53 g l)) := by
  have hc := aux_lem_19882 (aux_le_lem_115 p j) (ι l)
  rw [aux_sym_788.aux_sym_155]; show aux_sym_7793 _ ι g • aux_sym_9505 W (aux_sym_9859 {aux_sym_225 (p ^ (j + 1)) (ι l)}) = _
  rw [(eq_of_finset_lem_440 (W := W) _).symm.trans (aux_sym_788.Is.top hc), aux_sym_7913 _ (aux_sym_788.Is.aux_decl_367 hc),
    ← finsupp_eq_lem_8, eq_of_zmod_lem_98 ι (aux_le_lem_115 p j)]

private theorem finset_list_subsingleton_lem {K : Type} [Field K] {W : AuxStruct53 K} (q : ℕ) (ι : ℕ ↪ ℕ) :
    ∀ L : List ℕ, L.Nodup → aux_sym_9505 W (aux_sym_9859 (L.toFinset.image fun l => aux_sym_225 q (ι l))) =
      (L.map fun l => aux_sym_9505 W (aux_sym_9859 {aux_sym_225 q (ι l)})).foldr (fun a b => box a b) 0
  | [], _ => by
    rw [List.toFinset_nil, Finset.image_empty, ← aux_eq_zero_lem_579 (W := W) ()]
    exact aux_eq_lem_12077 (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl
  | a :: L, hn => by
    have hd : Disjoint ({aux_sym_225 q (ι a)} : Finset aux_sym_247) (L.toFinset.image fun l => aux_sym_225 q (ι l)) :=
      Finset.disjoint_singleton_left.2 fun hm => by
        obtain ⟨x, hx, e⟩ := Finset.mem_image.1 hm
        exact (List.nodup_cons.1 hn).1 (aux_injective_lem_115 q ι e ▸ List.mem_toFinset.1 hx)
    rw [List.toFinset_cons, Finset.image_insert, Finset.insert_eq, aux_eq_lem_4383 hd,
      finset_list_subsingleton_lem q ι L (List.nodup_cons.1 hn).2]
    rfl

theorem eq_of_finset_lem_65 (q : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) :
    aux_sym_9505 W (aux_sym_9859 (finsetDef_354 q ι s)) = aux_sym_4518 s fun l => aux_sym_9505 W (aux_sym_9859 {aux_sym_225 q (ι l)}) := by
  have := finset_list_subsingleton_lem (W := W) q ι s.toList s.nodup_toList
  rwa [Finset.toList_toFinset] at this

theorem eq_of_finset_lem_110 (ι : ℕ ↪ ℕ) (g : aux_sym_2902 p j) (s : Finset ℕ) :
    aux_sym_7793 _ ι g • aux_sym_9505 W (aux_sym_9859 (finsetDef_354 (p ^ (j + 1)) ι s)) = aux_sym_4518 s fun l => aux_sym_9505 W (aux_sym_198 _ ι (aux_sym_53 g l)) := by
  rw [eq_of_finset_lem_65, eq_of_finset_lem_52]
  exact aux_eq_lem_11186 fun l _ => by rw [← aux_eq_lem_5095, aux_sym_788.aux_sym_155]; rfl

theorem finset_lem_60 (ι : ℕ ↪ ℕ) {g : aux_sym_2902 p j} {d : ℕ} (hg : AuxNs4788.AuxStruct101 g d) :
    aux_sym_9505 W (aux_sym_9859 (finsetDef_233 (p ^ (j + 1)) ι d)) =
      aux_sym_4518 (Finset.range d) fun l => aux_sym_9505 W (aux_sym_198 _ ι (aux_sym_53 g l)) := by
  rw [← (eq_of_finset_lem_146 (W := W) (of_zmod_lem_116 ι (aux_le_lem_115 p j) hg)).1]
  exact eq_of_finset_lem_110 ι g (Finset.range d)

theorem eq_of_finset_lem_140 (ι : ℕ ↪ ℕ) (g : aux_sym_2902 p j) {s : Finset ℕ} {β : ℕ →₀ ℝ}
    (hβ : ∀ i, β i = if i ∈ s then 1 else 0) :
    aux_sym_318 W ι g β = aux_sym_4518 s fun l => aux_sym_9505 W (aux_sym_198 _ ι (aux_sym_53 g l)) := by
  have e : β.support = s := by ext i; simp [Finsupp.mem_support_iff, hβ]
  rw [aux_sym_318, e]
  refine aux_eq_lem_11186 fun l hl => ?_
  rw [hβ, ite_eq_left hl, aux_eq_lem_5095]
  simp [aux_sym_5807]
  rw [Real.toNNReal_of_nonpos (by norm_num), aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_4274]

variable [W.IsDense]

theorem aux_lem_11704 {Γ : Type} [Fintype Γ] {E : aux_sym_1797 → Γ} (hE : AuxNs2909 E) {x : W.M.F}
    (hx : AuxNs3846 x ∧ aux_sym_34 E x) : AuxNs2000 E x (aux_sym_9505 W E) := by
  obtain ⟨_, -, ind⟩ := aux_lem_9289 Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.aux_lem_17258 ind.symm
  have htop : aux_sym_788.top W B = aux_sym_9505 W E := aux_sym_788.Is.top hB
  rw [← htop]
  refine ⟨hx.1, (aux_sym_788.aux_sym_3123 B).1, ?_, hx.2, htop ▸ aux_sym_9660 (aux_sym_788.Is.aux_decl_367 hB)⟩
  simpa using (of_nnreal_lem_262 (aux_sym_788.aux_sym_2786 B) ⟨(aux_sym_788.aux_sym_3123 B).1, (aux_sym_788.aux_lem_7423 B).1.aux_sym_6757⟩
    ⟨(aux_sym_788.aux_sym_3123 B).2, (aux_sym_788.aux_lem_7423 B).2.aux_sym_6757⟩ hx.1 (aux_sym_788.aux_lem_21342 (hx.2.on (le_of_eq hB.symm))) 1).1

variable {D : AuxNs413 W} {η l : ℝ} (h : aux_sym_5591 p η l) {G : aux_sym_6687 W j} (hG : aux_sym_8606 D η l j G)
  {c c' : Prop} [Decidable c] [Decidable c'] {L : aux_sym_1797 → ZMod (p ^ (j + 1))}

include h hG

omit h hG in
private theorem aux_lem_6633 (hL : AuxNs2909 L) : AuxNs2909 (aux_sym_27 p j ∘ L) := by
  convert hL.comp (aux_lem_30302 (ZMod.castHom (pow_dvd_pow p j.le_succ)
    (ZMod (p ^ j))).toAddMonoidHom (ZMod.ringHom_surjective _)) using 1
  funext ω
  exact (ZMod.cast_eq_val (L ω)).symm

theorem aux_lem_3000 (hL : AuxNs2909 L) : AuxNs2000 L (aux_sym_283 G c L) (aux_sym_283 G c' L) := by
  have hf := aux_lem_10371 h hG (c := True) hL
  have hg := aux_lem_10371 h hG (c := False) hL
  have hb := (hG.nnreal_eq_zero_lem_8 h hL).2.2 1 1
  rw [one_smul, one_smul] at hb
  have hd : AuxNs2000 L (auxDef_6216 G L) (G.up (j + 1) L) := ⟨hf.1, hg.1, hb, hf.2, hg.2⟩
  unfold aux_sym_283; split_ifs
  exacts [aux_lem_29144 hf.1 hf.2, hd, hd.symm, aux_lem_29144 hg.1 hg.2]

theorem aux_lem_17077 (hL : AuxNs2909 L) :
    aux_sym_6129 (aux_sym_283 G c L) (aux_sym_283 G c' L) = j * aux_sym_197 η + if c ∧ c' then Real.log p else 0 := by
  have := (hG.nnreal_eq_zero_lem_8 h hL).1
  unfold aux_sym_283; split_ifs <;> simp_all [aux_sym_2604, aux_sym_876 (G.up _ _), (hG.log_eq_lem_108 h hL).2,
    hG.aux_sym_9005 h (aux_lem_6633 hL)] <;> ring

theorem log_eq_lem_64 (hL : AuxNs2909 L) :
    aux_sym_6129 (aux_sym_283 G c L) (aux_sym_9505 W L) = j * aux_sym_197 η + if c then Real.log p else 0 := by
  unfold aux_sym_283; split_ifs
  · rw [aux_sym_876, (hG.log_eq_lem_108 h hL).1, add_comm]
  · rw [aux_sym_876, (hG.zmod_lt_lem_8 h j.le_succ).2.2.2.2.1 L hL, add_zero]

omit h hG [W.IsDense] in
theorem finset_card_eq_lem_44 {d : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range d) (a b : ℝ) :
    ∑ i ∈ Finset.range d, (a + if i ∈ s then b else 0) = d * a + s.card * b := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, Finset.sum_ite_mem,
    Finset.inter_eq_right.2 hs, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]

theorem of_finset_lem_62 (g : aux_sym_2902 p j) (s : Finset ℕ) (c : ℕ → Prop) [DecidablePred c]
    {t : Finset ℕ} (ht : ∀ i ∈ s, (aux_sym_53 g i).support ⊆ t) :
    AuxNs3846 (aux_sym_4518 s fun i => aux_sym_283 G (c i) (aux_sym_9634 (aux_sym_53 g i))) ∧
      aux_sym_34 (aux_sym_9859 (finsetDef_354 (p ^ (j + 1)) aux_sym_5913 t)) (aux_sym_4518 s fun i => aux_sym_283 G (c i) (aux_sym_9634 (aux_sym_53 g i))) := by
  have hm := fun i => aux_lem_10371 h hG (c := c i) (aux_lem_5230 g i)
  refine ⟨(sum_eq_lem_318 (aux_lem_21082 g s)
    fun i _ => aux_lem_29144 (hm i).1 (hm i).2).1, ?_⟩
  exact (aux_eq_lem_13789 _).1.aux_sym_4518 fun i hi =>
    (hm i).2.mono (aux_lem_31701 (of_zmod_finset_lem_24 aux_sym_5913 (ht i hi)))

end aux_sym_7945

open aux_sym_7945

variable [W.IsDense] {D : AuxNs413 W} {η l : ℝ} (h : aux_sym_5591 p η l) {G : aux_sym_6687 W j} (hG : aux_sym_8606 D η l j G)
  {AuxStruct50 h_step_46006 : Submodule (ZMod p) (auxDef_270 p)} {d : ℕ}

include h hG

omit h hG [W.IsDense] in
private theorem aux_eq_lem_14231 (G : aux_sym_6687 W j) (d : ℕ) : aux_sym_1152 G d = finsetDef_130 G 1 ∅ d :=
  aux_eq_lem_11186 fun l _ => by simp

private theorem log_card_eq_of_finset_lem (g : aux_sym_2902 p j) {s s' : Finset ℕ} (hs : s ⊆ Finset.range d) :
    aux_sym_6129 (finsetDef_130 G g s d) (finsetDef_130 G g s' d) = d * (j * aux_sym_197 η) + (s ∩ s').card * Real.log p := by
  rw [finset_eq_lem_14, finset_eq_lem_14, (sum_eq_lem_318 (aux_lem_21082 g _)
      fun i _ => aux_lem_3000 h hG (c := i ∈ s) (c' := i ∈ s') (aux_lem_5230 g i)).2.1,
    ← finset_card_eq_lem_44 (Finset.inter_subset_left.trans hs)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [aux_lem_17077 h hG (aux_lem_5230 g i)]
  simp [Finset.mem_inter]

theorem aux_sym_7945.aux_eq_lem_1017 {g : aux_sym_2902 p j} (hg : AuxNs4788.AuxStruct101 g d) : aux_sym_1152 G d = finsetDef_130 G g ∅ d := by
  rw [aux_eq_lem_14231, ← aux_eq_lem_9755 h hG (aux_lem_21194 (aux_lem_851 d)), aux_eq_lem_9755 h hG (aux_lem_21194 hg)]

theorem aux_eq_lem_12005 : aux_sym_3952 G ⊥ d = aux_sym_1152 G d :=
  (aux_eq_lem_9755 h hG (aux_lem_21194 (aux_lem_851 d))).trans (aux_eq_lem_14231 G d).symm

theorem aux_eq_lem_6756 (hB : AuxStruct50 ≤ aux_sym_7833 p d) :
    aux_sym_3952 G AuxStruct50 (d + 1) = aux_sym_3952 G AuxStruct50 d ⊞₂ G.up (j + 1) (aux_sym_9634 (aux_sym_253 d)) := by
  obtain ⟨g, s, hA⟩ := aux_lem_4458 hB
  rw [aux_eq_lem_9755 h hG (hA.mono (Nat.le_succ d)), aux_eq_lem_9755 h hG hA, finset_eq_lem_14, finset_eq_lem_14, Finset.range_add_one,
    (of_finset_lem_392 h hG g (insert d (Finset.range d)) (· ∈ s)).aux_lem_218 (by simp), aux_sym_7494]
  have hd : d ∉ s := fun hs => by simpa using hA.2.1 hs
  rw [aux_eq_lem_297 G hd, show aux_sym_53 g d = aux_sym_253 d from hA.1.1 d le_rfl]

theorem aux_le_lem_4179 (hB : AuxStruct50 ≤ aux_sym_7833 p d) :
    AuxNs3846 (aux_sym_3952 G AuxStruct50 d) ∧ aux_sym_34 (aux_sym_9859 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d)) (aux_sym_3952 G AuxStruct50 d) ∧
      ∀ u, AuxNs3134 u → 0 ≤ aux_sym_6129 (aux_sym_3952 G AuxStruct50 d) u := by
  obtain ⟨g, s, hA⟩ := aux_lem_4458 hB
  rw [aux_eq_lem_9755 h hG hA, finset_eq_lem_14]
  obtain ⟨hN, h_step_38548⟩ := of_finset_lem_62 h hG g (Finset.range d) (· ∈ s)
    fun i hi => hA.1.2 i (Finset.mem_range.1 hi)
  refine ⟨hN, h_step_38548, fun u hu => ?_⟩
  rw [aux_sym_876]
  refine le_trans (Finset.sum_nonneg fun i _ => ?_) (sum_lem_175 u _ _)
  rw [aux_sym_876]
  exact aux_le_lem_4315 (aux_lem_14732 h hG) (aux_sym_3047 h hG id) (aux_lem_5230 g i) hu

theorem aux_eq_lem_1223 (hB : AuxStruct50 ≤ aux_sym_7833 p d) {g : aux_sym_2902 p j} (hg : AuxNs4788.AuxStruct101 g d)
    (hB' : ∀ a, zmodDef_53 a ∈ AuxStruct50 ↔ zmodDef_53 (g.1 a) ∈ h_step_46006) : aux_sym_7793 _ aux_sym_5913 g • aux_sym_3952 G AuxStruct50 d = aux_sym_3952 G h_step_46006 d := by
  obtain ⟨g₀, s, hA⟩ := aux_lem_4458 hB
  rw [aux_eq_lem_9755 h hG hA, aux_eq_lem_9755 h hG (hA.move hg hB'), finset_eq_lem_14, finset_eq_lem_14, eq_of_finset_lem_52]
  exact aux_eq_lem_11186 fun i _ => aux_eq_lem_6710 (aux_lem_14732 h hG).eqv aux_sym_5913 g (aux_lem_5230 g₀ i)

theorem finrank_submodule_eq_lem_12 (hB : AuxStruct50 ≤ aux_sym_7833 p d) (hB' : h_step_46006 ≤ aux_sym_7833 p d) : aux_sym_6129 (aux_sym_3952 G AuxStruct50 d) (aux_sym_3952 G h_step_46006 d) =
    d * (j * aux_sym_197 η) + Module.finrank (ZMod p) (AuxStruct50 ⊓ h_step_46006 : Submodule (ZMod p) (auxDef_270 p)) * Real.log p ∧
    aux_sym_3952 G AuxStruct50 d ⊞₂ aux_sym_3952 G h_step_46006 d = aux_sym_3952 G (AuxStruct50 ⊔ h_step_46006) d ⊞₂ aux_sym_3952 G (AuxStruct50 ⊓ h_step_46006) d := by
  obtain ⟨g, s, s', h1, h2, h3, h4⟩ := finset_exists_of_submodule_zmod_lem hB hB'
  rw [aux_eq_lem_9755 h hG h1, aux_eq_lem_9755 h hG h2, aux_eq_lem_9755 h hG h3, aux_eq_lem_9755 h hG h4, h4.finrank_zmod_eq_lem_2]
  refine ⟨log_card_eq_of_finset_lem h hG g h1.2.1, ?_⟩
  have P := fun (s s' : Finset ℕ) => (sum_eq_lem_318 (aux_lem_21082 g (.range d))
    fun i _ => aux_lem_3000 h hG (c := i ∈ s) (c' := i ∈ s') (aux_lem_5230 g i)).2.2
  simp only [finset_eq_lem_14]
  rw [P, P]
  refine aux_eq_lem_11186 fun i _ => ?_
  unfold aux_sym_283
  by_cases ha : i ∈ s <;> by_cases hb : i ∈ s' <;> simp [ha, hb, aux_sym_7494]

theorem aux_sym_7945.aux_lem_20629 (hB : AuxStruct50 ≤ aux_sym_7833 p d) :
    aux_sym_6129 (aux_sym_3952 G AuxStruct50 d) (aux_sym_9505 W (aux_sym_9859 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d))) = aux_sym_6129 (aux_sym_3952 G AuxStruct50 d) (aux_sym_4576 G d) := by
  obtain ⟨g, s, hA⟩ := aux_lem_4458 hB
  rw [show aux_sym_4576 G d = aux_sym_3952 G (aux_sym_7833 p d) d from rfl, aux_eq_lem_9755 h hG hA, aux_eq_lem_9755 h hG (finset_lem_72 hA.1),
    log_card_eq_of_finset_lem h hG g hA.2.1, finset_lem_60 aux_sym_5913 hA.1, finset_eq_lem_14,
    (sum_eq_lem_318 (aux_lem_21082 g _) fun i _ =>
      aux_lem_11704 (aux_lem_5230 g i) (aux_lem_10371 h hG (aux_lem_5230 g i))).2.1,
    Finset.inter_eq_left.2 hA.2.1, ← finset_card_eq_lem_44 hA.2.1]
  exact Finset.sum_congr rfl fun i _ => log_eq_lem_64 h hG (aux_lem_5230 g i)

theorem eq_of_finset_lem_74 (hB : AuxStruct50 ≤ aux_sym_7833 p d) {a : aux_sym_7019 p j} (ha : zmodDef_53 a ≠ 0)
    (aux_sym_5150 : a.support ⊆ Finset.range d) : aux_sym_6129 (aux_sym_3952 G AuxStruct50 d) (G.up (j + 1) (aux_sym_9634 a)) = j * aux_sym_197 η := by
  obtain ⟨g, s, i, hA, hi, hga⟩ := finset_lt_lem_16 hB ha aux_sym_5150
  rw [aux_eq_lem_9755 h hG hA, finset_eq_lem_14, ← hga, ← aux_eq_lem_297 G (Finset.notMem_empty i),
    (aux_eq_lem_13131 (aux_lem_21082 g _)
      (fun k _ => aux_lem_10371 h hG (aux_lem_5230 g k)) (Finset.mem_range.2 hi)
      (aux_lem_3000 h hG (aux_lem_5230 g i))).1,
    aux_lem_17077 h hG (aux_lem_5230 g i)]
  simp

theorem aux_sym_7945.eq_of_finset_lem_310 {a : aux_sym_7019 p j} (ha : zmodDef_53 a ≠ 0) (aux_sym_5150 : a.support ⊆ Finset.range d) :
    aux_sym_6129 (aux_sym_9505 W (aux_sym_9859 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d))) (G.up (j + 1) (aux_sym_9634 a)) = j * aux_sym_197 η := by
  obtain ⟨g, s, i, hA, hi, hga⟩ := finset_lt_lem_16 (AuxStruct50 := ⊥) bot_le ha aux_sym_5150
  have hD := fun k => aux_lem_11704 (aux_lem_5230 g k) (aux_lem_10371 h hG (c := False) (aux_lem_5230 g k))
  have hU := hG.zmod_lt_lem_8 h j.le_succ
  rw [finset_lem_60 aux_sym_5913 hA.1, ← hga,
    (aux_eq_lem_13131 (aux_lem_21082 g _)
      (fun k _ => ⟨(hD k).aux_sym_4151, (hD k).fix'⟩) (Finset.mem_range.2 hi)
      (aux_lem_11704 (aux_lem_5230 g i) ⟨hU.1.aux_sym_3123 _ (aux_lem_5230 g i), hU.1.eqv.aux_sym_35 (aux_lem_5230 g i)⟩).symm).1]
  exact hU.2.2.2.2.1 _ (aux_lem_5230 g i)

theorem submodule_zmod_eq_of_finset_lem {a : aux_sym_7019 p j} (ha : zmodDef_53 a ≠ 0) (aux_sym_5150 : a.support ⊆ Finset.range d) :
    auxDef_6216 G (aux_sym_9634 a) ⊞₂ aux_sym_1152 G d = aux_sym_3952 G (Submodule.span (ZMod p) {zmodDef_53 a}) d ⊞₂ G.up (j + 1) (aux_sym_9634 a) := by
  obtain ⟨g, s, i, hA, hi, hga⟩ := finset_lt_lem_16 (AuxStruct50 := ⊥) bot_le ha aux_sym_5150
  have hA1 := submodule_zmod_lem_7 hA.1 hi
  rw [hga] at hA1
  have P := fun (s : Finset ℕ) (c : Prop) [Decidable c] => (aux_eq_lem_13131
    (x := fun k => aux_sym_283 G (k ∈ s) (aux_sym_9634 (aux_sym_53 g k))) (aux_lem_21082 g _)
    (fun k _ => aux_lem_10371 h hG (aux_lem_5230 g k)) (Finset.mem_range.2 hi)
    (aux_lem_3000 h hG (c := i ∈ s) (c' := c) (aux_lem_5230 g i))).2
  rw [aux_eq_lem_9755 h hG hA1, aux_eq_lem_1017 h hG hA.1, finset_eq_lem_14, finset_eq_lem_14, aux_sym_7494 (auxDef_6216 G _), ← hga,
    ← aux_eq_lem_13372 G (Finset.mem_singleton_self i), ← aux_eq_lem_297 G (Finset.notMem_empty i), P, P]
  refine aux_eq_lem_11186 fun k _ => ?_
  unfold aux_sym_283
  by_cases hk : k = i
  · subst hk; simp [aux_sym_7494]
  · simp [hk]

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
