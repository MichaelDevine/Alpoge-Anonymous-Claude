module

public import Proofs.Measure.MeasureMatrixSubmodule4

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ}

namespace aux_sym_7945
abbrev finsetDef_354 (q : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) : Finset aux_sym_247 := s.image fun l => aux_sym_225 q (ι l)
theorem aux_injective_lem_115 (q : ℕ) (ι : ℕ ↪ ℕ) : Function.Injective fun l => aux_sym_225 q (ι l) :=
  fun _ _ e => ι.injective (congrArg Prod.snd e)
theorem of_finset_lem_106 {q : ℕ} {ι : ℕ ↪ ℕ} {s t : Finset ℕ} (h : Disjoint s t) : Disjoint (finsetDef_354 q ι s) (finsetDef_354 q ι t) :=
  (Finset.disjoint_image (aux_injective_lem_115 q ι)).2 h
theorem of_zmod_finset_lem_24 {q : ℕ} (ι : ℕ ↪ ℕ) {a : ℕ →₀ ZMod q} {s : Finset ℕ} (h : a.support ⊆ s) :
    DependsOn (aux_sym_198 q ι a) (finsetDef_354 q ι s : Set aux_sym_247) := fun ω ω' e =>
  Finsupp.sum_congr fun l hl => by
    rw [aux_sym_271, aux_sym_271, e _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (h hl)))]
theorem aux_lem_31701 {Γ : Type} {Z : aux_sym_1797 → Γ} {I : Finset aux_sym_247} (h : DependsOn Z (I : Set aux_sym_247)) : auxDef_10189 Z (aux_sym_9859 I) :=
  fun _ _ e => h fun n hn => congrFun e ⟨n, hn⟩
theorem of_finset_lem_354 (I : Finset aux_sym_247) : DependsOn (aux_sym_9859 I) (I : Set aux_sym_247) := fun _ _ e => funext fun n => e n n.2
theorem eq_of_finset_lem_440 (I : Finset aux_sym_247) : (aux_sym_788.aux_decl_51 I).top W = aux_sym_9505 W (aux_sym_9859 I) := rfl
theorem eq_of_finset_lem_362 (I : Finset aux_sym_247) : (aux_sym_788.aux_decl_51 I).aux_sym_191 W = finsetDef_215 W I := one_smul _ _
theorem iff_of_finset_lem_63 {I : Finset aux_sym_247} {y : W.M.F} : (aux_sym_788.aux_decl_51 I).aux_sym_7508 y ↔ AuxNs6681 I y := by
  rw [aux_sym_788.aux_sym_7508, aux_sym_788.aux_decl_51, inv_one, one_smul]
theorem eq_of_finset_lem_146 {γ : auxDef_4947} {I : Finset aux_sym_247} (h : Renaming γ.1 I) :
    γ • aux_sym_9505 W (aux_sym_9859 I) = aux_sym_9505 W (aux_sym_9859 I) ∧ γ • finsetDef_215 W I = finsetDef_215 W I := by
  refine ⟨?_, (aux_sym_788.aux_eq_lem_13221 (B := ⟨γ, I⟩) (B' := .aux_decl_51 I) h.eq_of_finset_lem_403.2).trans (eq_of_finset_lem_362 I)⟩
  rw [← aux_sym_788.aux_sym_155 ⟨γ, I⟩, aux_sym_788.top, aux_sym_788.aux_sym_353, h.eq_of_finset_lem_403.1]
  rfl

theorem aux_eq_lem_6710 {x : aux_sym_6687 W (j + 1)} (hx : Eqv x) (ι : ℕ ↪ ℕ) (g : aux_sym_2902 p j) {a : aux_sym_7019 p j} (ha : AuxNs2909 (aux_sym_198 _ ι a)) :
    aux_sym_7793 _ ι g • x (aux_sym_198 _ ι a) = x (aux_sym_198 _ ι (g.1 a)) := by rw [hx _ _ ha, eq_of_zmod_lem_98 ι (aux_le_lem_115 p j)]
theorem aux_lem_9358 (ι : ℕ ↪ ℕ) (g : aux_sym_2902 p j) (l : ℕ) : AuxNs2909 (aux_sym_198 _ ι (aux_sym_53 g l)) := by
  rw [← eq_of_zmod_lem_98 ι (aux_le_lem_115 p j), finsupp_eq_lem_8]
  exact ((aux_iff_lem_1763.1 (aux_lem_25377 (aux_le_lem_115 p j) ⟨fun _ : Unit => ι l, fun _ _ _ => rfl⟩)).1 ()).aux_decl_574 _
theorem aux_eq_lem_5095 (ι : ℕ ↪ ℕ) (g : aux_sym_2902 p j) (l : ℕ) : (auxDef_9214 ι g l).top W = aux_sym_9505 W (aux_sym_198 _ ι (aux_sym_53 g l)) := by
  rw [← aux_eq_lem_6710 aux_lem_13833 ι g (a := aux_sym_253 l) (aux_lem_9358 ι 1 l), finsupp_eq_lem_8, ← (aux_lem_19882 (aux_le_lem_115 p j) (ι l)).top,
    ← (aux_sym_788.aux_eq_lem_10598 _ _).1, aux_sym_788.move, aux_sym_788.aux_decl_51, mul_one, auxDef_9214]
theorem eq_of_finset_lem_65 (q : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) :
    aux_sym_9505 W (aux_sym_9859 (finsetDef_354 q ι s)) = aux_sym_4518 s fun l => aux_sym_9505 W (aux_sym_9859 {aux_sym_225 q (ι l)}) := by
  have list : ∀ t : List ℕ, t.Nodup →
      aux_sym_9505 W (aux_sym_9859 (finsetDef_354 q ι t.toFinset)) = (t.map fun l => aux_sym_9505 W (aux_sym_9859 {aux_sym_225 q (ι l)})).foldr (· ⊞₂ ·) 0 := fun t ht => by
    induction t with
    | nil => exact (aux_eq_lem_12077 (fun _ _ _ => funext fun n => absurd n.2 (by simp)) fun _ _ _ => rfl).trans (aux_eq_zero_lem_579 ())
    | cons a t ih =>
      obtain ⟨ha, ht⟩ := List.nodup_cons.1 ht
      rw [List.toFinset_cons, Finset.insert_eq, finsetDef_354, Finset.image_union, aux_eq_lem_4383 (of_finset_lem_106 (by simpa using ha)),
        ih ht, finsetDef_354, Finset.image_singleton]
      rfl
  have := list _ s.nodup_toList
  rwa [Finset.toList_toFinset] at this
theorem eq_of_finset_lem_110 (ι : ℕ ↪ ℕ) (g : aux_sym_2902 p j) (s : Finset ℕ) :
    aux_sym_7793 _ ι g • aux_sym_9505 W (aux_sym_9859 (finsetDef_354 (p ^ (j + 1)) ι s)) = aux_sym_4518 s fun l => aux_sym_9505 W (aux_sym_198 _ ι (aux_sym_53 g l)) := by
  rw [eq_of_finset_lem_65, eq_of_finset_lem_52]
  exact aux_eq_lem_11186 fun l _ => ((auxDef_9214 ι g l).aux_sym_155.symm).trans (aux_eq_lem_5095 ι g l)
theorem finset_lem_60 (ι : ℕ ↪ ℕ) {g : aux_sym_2902 p j} {d : ℕ} (hg : AuxNs4788.AuxStruct101 g d) :
    aux_sym_9505 W (aux_sym_9859 (finsetDef_233 (p ^ (j + 1)) ι d)) = aux_sym_4518 (Finset.range d) fun l => aux_sym_9505 W (aux_sym_198 _ ι (aux_sym_53 g l)) := by
  rw [← eq_of_finset_lem_110, ← (eq_of_finset_lem_146 (of_zmod_lem_116 ι (aux_le_lem_115 p j) hg)).1]
  rfl
theorem eq_of_finset_lem_140 (ι : ℕ ↪ ℕ) (g : aux_sym_2902 p j) {s : Finset ℕ} {β : ℕ →₀ ℝ} (hβ : ∀ i, β i = if i ∈ s then 1 else 0) :
    aux_sym_318 W ι g β = aux_sym_4518 s fun l => aux_sym_9505 W (aux_sym_198 _ ι (aux_sym_53 g l)) := by
  have supp : β.support = s := by
    ext i
    simp [hβ]
  rw [aux_sym_318, supp]
  exact aux_eq_lem_11186 fun l hl => by simp [aux_sym_5807, hβ, hl, aux_eq_lem_5095, Real.toNNReal_of_nonpos]

variable [W.IsDense]
theorem aux_lem_11704 {Γ : Type} [Fintype Γ] {E : aux_sym_1797 → Γ} (hE : AuxNs2909 E) {x : W.M.F} (hx : AuxNs3846 x ∧ aux_sym_34 E x) :
    AuxNs2000 E x (aux_sym_9505 W E) := by
  obtain ⟨E', -, ind⟩ := aux_lem_9289 Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.aux_lem_17258 ind.symm
  refine ⟨hx.1, aux_lem_13361 hE.1, ?_, hx.2, aux_sym_9660 hE.1⟩
  simpa [hB.top] using (of_nnreal_lem_262 B.aux_sym_2786 ⟨B.aux_sym_3123.1, B.aux_lem_7423.1.aux_sym_6757⟩ ⟨B.aux_sym_3123.2, B.aux_lem_7423.2.aux_sym_6757⟩ hx.1
    (aux_sym_788.aux_lem_21342 (hx.2.on hB.ge)) 1).1

variable {D : AuxNs413 W} {η l : ℝ} (h : aux_sym_5591 p η l) {G : aux_sym_6687 W j} (hG : aux_sym_8606 D η l j G)
  {c c' : Prop} [Decidable c] [Decidable c'] {L : aux_sym_1797 → ZMod (p ^ (j + 1))}
include h hG
theorem aux_lem_3000 (hL : AuxNs2909 L) : AuxNs2000 L (aux_sym_283 G c L) (aux_sym_283 G c' L) := by
  have aux_sym_10858 : AuxNs3846 (auxDef_6216 G L ⊞₂ G.up (j + 1) L) := by simpa using (hG.nnreal_eq_zero_lem_8 h hL).2.2 1 1
  refine ⟨(aux_lem_10371 h hG hL).1, (aux_lem_10371 h hG hL).1, ?_, (aux_lem_10371 h hG hL).2, (aux_lem_10371 h hG hL).2⟩
  by_cases e : c ↔ c'
  · rw [show aux_sym_283 G c' L = aux_sym_283 G c L from if_congr e.symm rfl rfl]
    exact (aux_lem_29144 (aux_lem_10371 h hG hL).1 (aux_lem_10371 h hG hL).2).box
  · by_cases hc : c
    · rwa [aux_eq_lem_13372 G hc, aux_eq_lem_297 G (by tauto)]
    · rwa [aux_eq_lem_297 G hc, aux_eq_lem_13372 G (by tauto), aux_sym_7494]
theorem aux_lem_17077 (hL : AuxNs2909 L) : aux_sym_6129 (aux_sym_283 G c L) (aux_sym_283 G c' L) = j * aux_sym_197 η + if c ∧ c' then Real.log p else 0 := by
  have aux_sym_10858 := (hG.nnreal_eq_zero_lem_8 h hL).1
  by_cases hc : c <;> by_cases hc' : c' <;> simp only [aux_sym_283, hc, hc', ite_true, ite_false, and_true, and_false]
  · rw [aux_sym_2604, (hG.log_eq_lem_108 h hL).2, add_comm]
  · rw [aux_sym_10858, add_zero]
  · rw [aux_sym_876, aux_sym_10858, add_zero]
  · rw [aux_sym_2604, hG.aux_sym_9005 h (hL.comp (zmod_lem_146 j.le_succ)), add_zero]
theorem log_eq_lem_64 (hL : AuxNs2909 L) : aux_sym_6129 (aux_sym_283 G c L) (aux_sym_9505 W L) = j * aux_sym_197 η + if c then Real.log p else 0 := by
  by_cases hc : c <;> simp only [aux_sym_283, hc, ite_true, ite_false]
  · rw [aux_sym_876, (hG.log_eq_lem_108 h hL).1, add_comm]
  · rw [aux_sym_876, (hG.zmod_lt_lem_8 h j.le_succ).2.2.2.2.1 L hL, add_zero]

omit h hG [W.IsDense] in
theorem finset_card_eq_lem_44 {d : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range d) (a b : ℝ) :
    ∑ i ∈ Finset.range d, (a + if i ∈ s then b else 0) = d * a + s.card * b := by
  simp [Finset.sum_add_distrib, Finset.inter_eq_right.2 hs]

theorem of_finset_lem_62 (g : aux_sym_2902 p j) (s : Finset ℕ) (c : ℕ → Prop) [DecidablePred c] {t : Finset ℕ}
    (ht : ∀ i ∈ s, (aux_sym_53 g i).support ⊆ t) : AuxNs3846 (aux_sym_4518 s fun i => aux_sym_283 G (c i) (aux_sym_9634 (aux_sym_53 g i))) ∧
      aux_sym_34 (aux_sym_9859 (finsetDef_354 (p ^ (j + 1)) aux_sym_5913 t)) (aux_sym_4518 s fun i => aux_sym_283 G (c i) (aux_sym_9634 (aux_sym_53 g i))) :=
  ⟨(sum_eq_lem_318 (Z := fun i => aux_sym_9634 (aux_sym_53 g i)) (aux_lem_21082 g s) fun i _ => aux_lem_3000 (c' := True) h hG (aux_lem_5230 g i)).1,
    (aux_lem_5172 _).1.aux_sym_4518 fun i hi =>
      (aux_lem_10371 h hG (aux_lem_5230 g i)).2.mono (aux_lem_31701 (of_zmod_finset_lem_24 aux_sym_5913 (ht i hi)))⟩
end aux_sym_7945
open aux_sym_7945

variable [W.IsDense] {D : AuxNs413 W} {η l : ℝ} (h : aux_sym_5591 p η l) {G : aux_sym_6687 W j} (hG : aux_sym_8606 D η l j G)
  {AuxStruct50 h_step_46006 : Submodule (ZMod p) (auxDef_270 p)} {d : ℕ}
include h hG
theorem aux_sym_7945.aux_eq_lem_1017 {g : aux_sym_2902 p j} (hg : AuxNs4788.AuxStruct101 g d) : aux_sym_1152 G d = finsetDef_130 G g ∅ d :=
  eq_of_submodule_zmod_lem_2 h hG (aux_lem_21194 hg) (aux_lem_21194 (aux_lem_851 d))
theorem aux_eq_lem_12005 : aux_sym_3952 G ⊥ d = aux_sym_1152 G d := (aux_eq_lem_9755 h hG (aux_lem_21194 (aux_lem_851 d))).trans rfl
theorem aux_eq_lem_6756 (hB : AuxStruct50 ≤ aux_sym_7833 p d) : aux_sym_3952 G AuxStruct50 (d + 1) = aux_sym_3952 G AuxStruct50 d ⊞₂ G.up (j + 1) (aux_sym_9634 (aux_sym_253 d)) := by
  obtain ⟨g, s, ha⟩ := aux_lem_4458 (j := j) hB
  rw [aux_eq_lem_9755 h hG ha, aux_eq_lem_9755 h hG (ha.mono d.le_succ), finset_eq_lem_14, Finset.range_add_one,
    (of_finset_lem_392 h hG g _ _).aux_lem_218 Finset.notMem_range_self, aux_sym_7494,
    aux_eq_lem_297 G fun hd => Finset.notMem_range_self (ha.2.1 hd), aux_sym_53, ha.1.1 d le_rfl, finset_eq_lem_14]
theorem aux_le_lem_4179 (hB : AuxStruct50 ≤ aux_sym_7833 p d) :
    AuxNs3846 (aux_sym_3952 G AuxStruct50 d) ∧ aux_sym_34 (aux_sym_9859 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d)) (aux_sym_3952 G AuxStruct50 d) ∧ ∀ u, AuxNs3134 u → 0 ≤ aux_sym_6129 (aux_sym_3952 G AuxStruct50 d) u := by
  obtain ⟨g, s, ha⟩ := aux_lem_4458 (j := j) hB
  have basic := of_finset_lem_62 h hG g (Finset.range d) (· ∈ s) fun i hi => ha.1.2 i (Finset.mem_range.1 hi)
  rw [aux_eq_lem_9755 h hG ha]
  refine ⟨basic.1, basic.2, fun u hu => ?_⟩
  rw [aux_sym_876]
  refine le_trans (Finset.sum_nonneg fun i _ => ?_) (sum_lem_175 u _ _)
  rw [aux_sym_876]
  exact aux_le_lem_4315 (aux_lem_14732 (c := i ∈ s) h hG) (aux_sym_3047 h hG id) (aux_lem_5230 g i) hu
theorem aux_eq_lem_1223 (hB : AuxStruct50 ≤ aux_sym_7833 p d) {g : aux_sym_2902 p j} (hg : AuxNs4788.AuxStruct101 g d) (hB' : ∀ a, zmodDef_53 a ∈ AuxStruct50 ↔ zmodDef_53 (g.1 a) ∈ h_step_46006) :
    aux_sym_7793 _ aux_sym_5913 g • aux_sym_3952 G AuxStruct50 d = aux_sym_3952 G h_step_46006 d := by
  obtain ⟨k, s, ha⟩ := aux_lem_4458 (j := j) hB
  rw [aux_eq_lem_9755 h hG ha, aux_eq_lem_9755 h hG (ha.move hg hB'), finset_eq_lem_14, eq_of_finset_lem_52]
  exact aux_eq_lem_11186 fun i _ => aux_eq_lem_6710 (aux_lem_14732 h hG).eqv aux_sym_5913 g (aux_lem_5230 k i)
theorem finrank_submodule_eq_lem_12 (hB : AuxStruct50 ≤ aux_sym_7833 p d) (hB' : h_step_46006 ≤ aux_sym_7833 p d) : aux_sym_6129 (aux_sym_3952 G AuxStruct50 d) (aux_sym_3952 G h_step_46006 d) =
    d * (j * aux_sym_197 η) + Module.finrank (ZMod p) (AuxStruct50 ⊓ h_step_46006 : Submodule (ZMod p) (auxDef_270 p)) * Real.log p ∧
    aux_sym_3952 G AuxStruct50 d ⊞₂ aux_sym_3952 G h_step_46006 d = aux_sym_3952 G (AuxStruct50 ⊔ h_step_46006) d ⊞₂ aux_sym_3952 G (AuxStruct50 ⊓ h_step_46006) d := by
  obtain ⟨g, s, s', a, a', sup, inf⟩ := finset_exists_of_submodule_zmod_lem (j := j) hB hB'
  have prod := fun t t' : Finset ℕ => sum_eq_lem_318 (Z := fun i => aux_sym_9634 (aux_sym_53 g i)) (aux_lem_21082 g (Finset.range d))
    fun i _ => aux_lem_3000 (c := i ∈ t) (c' := i ∈ t') h hG (aux_lem_5230 g i)
  rw [aux_eq_lem_9755 h hG a, aux_eq_lem_9755 h hG a', aux_eq_lem_9755 h hG sup, aux_eq_lem_9755 h hG inf, finset_eq_lem_14, finset_eq_lem_14, finset_eq_lem_14, finset_eq_lem_14, (prod s s').2.1,
    (prod s s').2.2, (prod _ _).2.2, inf.finrank_zmod_eq_lem_2, ← finset_card_eq_lem_44 inf.2.1]
  refine ⟨Finset.sum_congr rfl fun i _ => ?_, aux_eq_lem_11186 fun i _ => ?_⟩
  · simp only [aux_lem_17077 h hG (aux_lem_5230 g i), Finset.mem_inter]
  · by_cases hi : i ∈ s <;> by_cases hi' : i ∈ s' <;> simp [aux_sym_283, hi, hi', aux_sym_7494]
theorem aux_sym_7945.aux_lem_20629 (hB : AuxStruct50 ≤ aux_sym_7833 p d) : aux_sym_6129 (aux_sym_3952 G AuxStruct50 d) (aux_sym_9505 W (aux_sym_9859 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d))) =
    aux_sym_6129 (aux_sym_3952 G AuxStruct50 d) (aux_sym_4576 G d) := by
  rw [aux_sym_4576, (finrank_submodule_eq_lem_12 h hG hB le_rfl).1, inf_eq_left.2 hB]
  obtain ⟨g, s, a⟩ := aux_lem_4458 (j := j) hB
  rw [aux_eq_lem_9755 h hG a, finset_lem_60 aux_sym_5913 a.1, finset_eq_lem_14, a.finrank_zmod_eq_lem_2, ← finset_card_eq_lem_44 a.2.1,
    (sum_eq_lem_318 (Z := fun i => aux_sym_9634 (aux_sym_53 g i)) (aux_lem_21082 g (Finset.range d))
      fun i _ => aux_lem_11704 (aux_lem_5230 g i) (aux_lem_10371 h hG (aux_lem_5230 g i))).2.1]
  exact Finset.sum_congr rfl fun i _ => log_eq_lem_64 h hG (aux_lem_5230 g i)
theorem eq_of_finset_lem_74 (hB : AuxStruct50 ≤ aux_sym_7833 p d) {a : aux_sym_7019 p j} (ha : zmodDef_53 a ≠ 0) (aux_sym_5150 : a.support ⊆ Finset.range d) :
    aux_sym_6129 (aux_sym_3952 G AuxStruct50 d) (G.up (j + 1) (aux_sym_9634 a)) = j * aux_sym_197 η := by
  obtain ⟨g, s, i, ad, hi, rfl⟩ := finset_lt_lem_16 hB ha aux_sym_5150
  rw [aux_eq_lem_9755 h hG ad, finset_eq_lem_14, ← aux_eq_lem_297 G not_false, (aux_eq_lem_13131 (Z := fun i => aux_sym_9634 (aux_sym_53 g i)) (aux_lem_21082 g _)
    (fun i _ => aux_lem_10371 h hG (aux_lem_5230 g i)) (Finset.mem_range.2 hi) (aux_lem_3000 h hG (aux_lem_5230 g i))).1,
    aux_lem_17077 h hG (aux_lem_5230 g i)]
  simp
theorem aux_sym_7945.eq_of_finset_lem_310 {a : aux_sym_7019 p j} (ha : zmodDef_53 a ≠ 0) (aux_sym_5150 : a.support ⊆ Finset.range d) :
    aux_sym_6129 (aux_sym_9505 W (aux_sym_9859 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d))) (G.up (j + 1) (aux_sym_9634 a)) = j * aux_sym_197 η := by
  obtain ⟨g, s, i, ad, hi, rfl⟩ := finset_lt_lem_16 (AuxStruct50 := ⊥) bot_le ha aux_sym_5150
  have u := aux_lem_5230 g
  rw [finset_lem_60 aux_sym_5913 ad.1, ← aux_eq_lem_297 G not_false, (aux_eq_lem_13131 (Z := fun i => aux_sym_9634 (aux_sym_53 g i)) (aux_lem_21082 g _)
    (fun i _ => ⟨aux_lem_13361 (u i).1, aux_sym_9660 (u i).1⟩) (Finset.mem_range.2 hi) (aux_lem_11704 (u i) (aux_lem_10371 h hG (u i))).symm).1,
    aux_sym_876, log_eq_lem_64 h hG (u i)]
  simp
theorem submodule_zmod_eq_of_finset_lem {a : aux_sym_7019 p j} (ha : zmodDef_53 a ≠ 0) (aux_sym_5150 : a.support ⊆ Finset.range d) :
    auxDef_6216 G (aux_sym_9634 a) ⊞₂ aux_sym_1152 G d = aux_sym_3952 G (Submodule.span (ZMod p) {zmodDef_53 a}) d ⊞₂ G.up (j + 1) (aux_sym_9634 a) := by
  obtain ⟨g, s, i, ad, hi, rfl⟩ := finset_lt_lem_16 (AuxStruct50 := ⊥) bot_le ha aux_sym_5150
  have prod := fun (t : Finset ℕ) (c : Prop) [Decidable c] => (aux_eq_lem_13131 (Z := fun i => aux_sym_9634 (aux_sym_53 g i)) (aux_lem_21082 g _)
    (fun i _ => aux_lem_10371 (c := i ∈ t) h hG (aux_lem_5230 g i)) (Finset.mem_range.2 hi)
    (aux_lem_3000 (c' := c) h hG (aux_lem_5230 g i))).2
  rw [aux_eq_lem_9755 h hG (submodule_zmod_lem_7 ad.1 hi), aux_eq_lem_1017 h hG ad.1, aux_sym_7494, ← aux_eq_lem_13372 G trivial, ← aux_eq_lem_297 G not_false,
    finset_eq_lem_14, finset_eq_lem_14, prod, prod]
  refine aux_eq_lem_11186 fun i' _ => ?_
  by_cases e : i' = i <;> simp [aux_sym_283, e, aux_sym_7494]

end aux_sym_4249.aux_sym_1256
