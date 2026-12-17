module

public import Proofs.Measure.MeasureSubmoduleZmodNe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j d : ℕ}

namespace aux_sym_7945
theorem aux_lem_24732 [W.IsDense] {I : Finset aux_sym_247} {y : W.M.F} (hy : AuxNs6681 I y) :
    aux_sym_10020.aux_sym_5591 (finsetDef_215 W I) (aux_sym_9505 W (aux_sym_9859 I)) y := aux_sym_10020.aux_sym_5591.symm (((of_finset_lem_244 I).aux_sym_6701 y).1 hy.aux_sym_10934)
theorem aux_eq_zero_lem_812 (I : Finset aux_sym_247) : finsetDef_215 W I ⊞₂ aux_sym_9505 W (aux_sym_9859 I) = 0 := (aux_sym_7494 _ _).trans (of_finset_lem_244 I)
theorem eq_of_finset_lem_124 [W.IsDense] {I : Finset aux_sym_247} {x y : W.M.F} (hx : AuxNs6681 I x) (hy : AuxNs6681 I y) :
    x ⊞₂ (y ⊞₂ finsetDef_215 W I) = x ⊞₂ y ⊞₂ finsetDef_215 W I := (aux_sym_10020.aux_sym_5591.aux_lem_58 (aux_eq_zero_lem_812 I) (aux_lem_24732 hx) (aux_lem_24732 hy)).symm
theorem finset_lem_83 {g : aux_sym_2902 p j} (hg : AuxNs4788.AuxStruct101 g d) {i : ℕ} (hi : i < d) : (auxDef_9214 aux_sym_5913 g i).aux_sym_191 W =
    aux_sym_4518 ((Finset.range d).erase i) (fun i' => aux_sym_9505 W (aux_sym_9634 (aux_sym_53 g i'))) ⊞₂ finsetDef_215 W (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d) := by
  have names : finsetDef_354 (p ^ (j + 1)) aux_sym_5913 {i} ∪ finsetDef_354 (p ^ (j + 1)) aux_sym_5913 ((Finset.range d).erase i) =
      finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d := by
    rw [← Finset.image_union, ← Finset.insert_eq, Finset.insert_erase (Finset.mem_range.2 hi), finsetDef_233]
  rw [← eq_of_finset_lem_110, ← (eq_of_finset_lem_146 (of_zmod_lem_116 aux_sym_5913 (aux_le_lem_115 p j) hg)).2, ← aux_sym_5795, ← names,
    ← aux_eq_lem_14088 (of_finset_lem_106 (by simp)), finsetDef_354, Finset.image_singleton, aux_sym_788.aux_sym_191, auxDef_9214]

variable [W.IsDense] {D : AuxNs413 W} {η l : ℝ} (h : aux_sym_5591 p η l) {G : aux_sym_6687 W j} (hG : aux_sym_8606 D η l j G) {g : aux_sym_2902 p j}
include h hG
theorem aux_lem_26642 {L : aux_sym_1797 → ZMod (p ^ (j + 1))} (hL : AuxNs2909 L) : AuxNs3846 (aux_sym_7783 D η l j L) ∧ aux_sym_34 L (aux_sym_7783 D η l j L) :=
  ⟨(hG.aux_lem_32039 h).aux_sym_3123 L hL, (hG.aux_lem_32039 h).eqv.aux_sym_35 hL⟩
theorem of_zmod_lem_240 {L : aux_sym_1797 → ZMod (p ^ (j + 1))} (hL : AuxNs2909 L) : AuxNs2000 L (auxDef_6216 G L) (aux_sym_7783 D η l j L) :=
  ⟨(hG.aux_sym_7143 h).aux_sym_3123 L hL, (aux_lem_26642 h hG hL).1, hG.aux_sym_5057 h hL ▸ aux_lem_13361 hL.1, (hG.aux_sym_7143 h).eqv.aux_sym_35 hL,
    (aux_lem_26642 h hG hL).2⟩
theorem of_finset_lem_149 (g : aux_sym_2902 p j) (s : Finset ℕ) {t : Finset ℕ} (ht : ∀ i ∈ s, (aux_sym_53 g i).support ⊆ t) :
    AuxNs3846 (aux_sym_4518 s fun i => aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 g i))) ∧
      aux_sym_34 (aux_sym_9859 (finsetDef_354 (p ^ (j + 1)) aux_sym_5913 t)) (aux_sym_4518 s fun i => aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 g i))) :=
  ⟨(sum_eq_lem_318 (Z := fun i => aux_sym_9634 (aux_sym_53 g i)) (aux_lem_21082 g s) fun i _ => (of_zmod_lem_240 h hG (aux_lem_5230 g i)).symm).1,
    (aux_lem_5172 _).1.aux_sym_4518 fun i hi =>
      (aux_lem_26642 h hG (aux_lem_5230 g i)).2.mono (aux_lem_31701 (of_zmod_finset_lem_24 aux_sym_5913 (ht i hi)))⟩
theorem finset_eq_lem_113 (hg : AuxNs4788.AuxStruct101 g d) : aux_sym_4576 G d = aux_sym_4518 (Finset.range d) fun i => auxDef_6216 G (aux_sym_9634 (aux_sym_53 g i)) :=
  (aux_eq_lem_9755 h hG (finset_lem_72 hg)).trans (aux_eq_lem_11186 fun _ hi => ite_eq_left hi)
theorem finset_lem_75 (hg : AuxNs4788.AuxStruct101 g d) : aux_sym_4576 G d ⊞₂ aux_sym_4518 (Finset.range d) (fun i => aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 g i))) =
    aux_sym_9505 W (aux_sym_9859 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d)) := by
  rw [finset_eq_lem_113 h hG hg, finset_lem_60 aux_sym_5913 hg, (sum_eq_lem_318 (Z := fun i => aux_sym_9634 (aux_sym_53 g i)) (aux_lem_21082 g _)
    fun i _ => of_zmod_lem_240 h hG (aux_lem_5230 g i)).2.2]
  exact aux_eq_lem_11186 fun i _ => hG.aux_sym_5057 h (aux_lem_5230 g i)
theorem of_submodule_zmod_lem_2 {AuxStruct50 : Submodule (ZMod p) (auxDef_270 p)} (hB : AuxStruct50 ≤ aux_sym_7833 p d) :
    AuxNs6681 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d) (aux_sym_3952 G AuxStruct50 d) := (aux_le_lem_4179 h hG hB).2.1.aux_sym_7447 (of_finset_lem_354 _)
end aux_sym_7945
open aux_sym_7945

variable [W.IsDense] {D : AuxNs413 W} {η l : ℝ} (h : aux_sym_5591 p η l) {G : aux_sym_6687 W j} (hG : aux_sym_8606 D η l j G)
include h hG
theorem finset_ne_zero_lem_13 {g : aux_sym_2902 p j} (hg : AuxNs4788.AuxStruct101 g d) : aux_sym_6440.aux_sym_9799 (aux_sym_4576 G d) (finsetDef_52 D η l g d) ∧ AuxNs3846 (finsetDef_52 D η l g d) ∧
    AuxNs6681 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d) (finsetDef_52 D η l g d) ∧
    (∀ AuxStruct50 d', AuxStruct50 ≤ aux_sym_7833 p d → d ≤ d' → aux_sym_6440.AuxNs5301 (aux_sym_4576 G d) (finsetDef_52 D η l g d) (aux_sym_3952 G AuxStruct50 d')) ∧
    ∀ a : aux_sym_7019 p j, zmodDef_53 a ≠ 0 → a.support ⊆ Finset.range d →
      aux_sym_6440.AuxNs5301 (aux_sym_4576 G d) (finsetDef_52 D η l g d) (G.up (j + 1) (aux_sym_9634 a)) := by
  obtain ⟨cN, cF⟩ := of_finset_lem_149 h hG g (Finset.range d) fun i hi => hg.2 i (Finset.mem_range.1 hi)
  have hV : AuxNs3846 (aux_sym_4576 G d) ∧ (aux_sym_788.aux_decl_51 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d)).aux_sym_7508 (aux_sym_4576 G d) :=
    ⟨(aux_le_lem_4179 h hG le_rfl).1, iff_of_finset_lem_63.2 (of_submodule_zmod_lem_2 h hG le_rfl)⟩
  obtain ⟨aux_sym_2786, aux_sym_3123, on, aux_sym_10934⟩ := aux_sym_158 hV ⟨cN, iff_of_finset_lem_63.2 (cF.aux_sym_7447 (of_finset_lem_354 _))⟩ (finset_lem_75 h hG hg)
  rw [eq_of_finset_lem_362] at aux_sym_2786 aux_sym_3123 on aux_sym_10934
  have read := hG.zmod_lt_lem_8 h j.le_succ
  refine ⟨aux_sym_2786, aux_sym_3123, iff_of_finset_lem_63.1 on, fun AuxStruct50 d' hB hd => ?_, fun a ha aux_sym_5150 => ?_⟩
  · induction d', hd using Nat.le_induction with
    | base =>
      refine (aux_sym_10934 _ (iff_of_finset_lem_63.2 (of_submodule_zmod_lem_2 h hG hB))).2 ?_
      rw [eq_of_finset_lem_440, aux_lem_20629 h hG hB]
      exact le_add_of_nonneg_right ((aux_le_lem_4179 h hG hB).2.2 _ ⟨_, cF⟩)
    | succ d' hd ih =>
      have aux_sym_3399 : AuxNs6681 (finsetDef_354 (p ^ (j + 1)) aux_sym_5913 {d'}) (G.up (j + 1) (aux_sym_9634 (aux_sym_253 d'))) :=
        (read.1.eqv.aux_sym_35 (aux_lem_5230 1 d')).aux_sym_7447 (of_zmod_finset_lem_24 aux_sym_5913 Finsupp.support_single_subset)
      have off : (aux_sym_788.aux_decl_51 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d)).aux_sym_10349 W (G.up (j + 1) (aux_sym_9634 (aux_sym_253 d'))) := by
        rw [aux_sym_788.aux_sym_10349, aux_sym_788.aux_decl_51, inv_one, one_smul]
        exact aux_sym_3399.aux_sym_90 (of_finset_lem_106 (by simpa using hd))
      rw [aux_eq_lem_6756 h hG (hB.trans (aux_le_lem_2622 hd))]
      exact (aux_sym_2786.aux_sym_6701 _).2 (aux_sym_10020.aux_sym_5591.box aux_sym_2786 ((aux_sym_2786.aux_sym_6701 _).1 ih)
        ((aux_sym_2786.aux_sym_6701 _).1 (aux_eq_zero_lem_1848 aux_sym_2786 hV ⟨aux_sym_3123, on⟩ off).1))
  · refine (aux_sym_10934 _ (iff_of_finset_lem_63.2 ((read.1.eqv.aux_sym_35 (aux_lem_17204 ha)).aux_sym_7447 (of_zmod_finset_lem_26 aux_sym_5913 aux_sym_5150)))).2 ?_
    rw [eq_of_finset_lem_440, aux_sym_876, eq_of_finset_lem_310 h hG ha aux_sym_5150, aux_sym_876, aux_sym_4576, eq_of_finset_lem_74 h hG le_rfl ha aux_sym_5150]
    exact le_add_of_nonneg_right (aux_le_lem_4315 read.1 read.2.1 (aux_lem_17204 ha) ⟨_, cF⟩)

theorem aux_sym_7945.aux_lem_834 {g : aux_sym_2902 p j} (hg : AuxNs4788.AuxStruct101 g d) {i : ℕ} (hi : i < d) : ∃ c : W.M.F,
    aux_sym_34 (aux_sym_9859 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d)) c ∧
      auxDef_6216 G (aux_sym_9634 (aux_sym_53 g i)) ⊞₂ (auxDef_9214 aux_sym_5913 g i).aux_sym_191 W = (aux_sym_4576 G d ⊞₂ c) ⊞₂ finsetDef_215 W (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d) := by
  have u := aux_lem_5230 g
  have mem := Finset.mem_range.2 hi
  have fixed : ∀ i' ∈ Finset.range d, ∀ y : W.M.F, aux_sym_34 (aux_sym_9634 (aux_sym_53 g i')) y → aux_sym_34 (aux_sym_9859 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d)) y :=
    fun i' hi' y hy => hy.mono (aux_lem_31701 (of_zmod_finset_lem_26 aux_sym_5913 (hg.2 i' (Finset.mem_range.1 hi'))))
  have h_step_38134 : ∀ i', AuxNs2000 (aux_sym_9634 (aux_sym_53 g i')) (auxDef_6216 G (aux_sym_9634 (aux_sym_53 g i'))) (if i' = i then 0 else aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 g i'))) := by
    intro i'
    split_ifs
    exacts [aux_lem_32744 (of_zmod_lem_240 h hG (u i')).aux_sym_3123 (of_zmod_lem_240 h hG (u i')).fix, of_zmod_lem_240 h hG (u i')]
  have prod := (sum_eq_lem_318 (Z := fun i => aux_sym_9634 (aux_sym_53 g i)) (aux_lem_21082 g (Finset.range d)) fun i' _ => h_step_38134 i').2.2
  have flat := aux_lem_18019 (Z := fun i => aux_sym_9634 (aux_sym_53 g i)) (aux_lem_21082 g (Finset.range d)) fun i' _ =>
    ⟨(h_step_38134 i').box, (aux_lem_5172 _).1.box _ (h_step_38134 i').fix _ (h_step_38134 i').fix'⟩
  have aux_sym_5108 : aux_sym_34 (aux_sym_9859 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d)) (aux_sym_4518 ((Finset.range d).erase i) fun i' => aux_sym_9505 W (aux_sym_9634 (aux_sym_53 g i'))) :=
    (aux_lem_5172 _).1.aux_sym_4518 fun i' hi' => fixed i' (Finset.mem_of_mem_erase hi') _ (aux_sym_9660 (u i').1)
  refine ⟨aux_sym_4518 (Finset.range d) fun i' => if i' = i then 0 else aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 g i')),
    (aux_lem_5172 _).1.aux_sym_4518 fun i' hi' => fixed i' hi' _ (h_step_38134 i').fix', ?_⟩
  rw [finset_lem_83 hg hi, eq_of_finset_lem_124 ((fixed i mem _ (h_step_38134 i).fix).aux_sym_7447 (of_finset_lem_354 _))
    (aux_sym_5108.aux_sym_7447 (of_finset_lem_354 _)), finset_eq_lem_113 h hG hg, prod, flat.erase mem, ite_eq_left rfl, aux_sym_4274]
  refine congrArg (fun y => auxDef_6216 G (aux_sym_9634 (aux_sym_53 g i)) ⊞₂ y ⊞₂ finsetDef_215 W (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d)) (aux_eq_lem_11186 fun i' hi' => ?_)
  rw [ite_eq_right (Finset.ne_of_mem_erase hi'), hG.aux_sym_5057 h (u i')]

theorem eventually_filter_eq_zero_lem_3 (g : aux_sym_2902 p j) (i : ℕ) :
    aux_sym_6440.aux_sym_9799 (aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 g i))) (auxDef_6216 G (aux_sym_9634 (aux_sym_53 g i)) ⊞₂ (auxDef_9214 aux_sym_5913 g i).aux_sym_191 W) ∧
    ∀ᶠ d in atTop, ∀ AuxStruct50 ≤ aux_sym_7833 p d, aux_sym_6129 (aux_sym_3952 G AuxStruct50 d) (aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 g i))) = 0 ∧
      aux_sym_6129 (aux_sym_3952 G AuxStruct50 d) (auxDef_6216 G (aux_sym_9634 (aux_sym_53 g i)) ⊞₂ (auxDef_9214 aux_sym_5913 g i).aux_sym_191 W) = 0 := by
  have u := aux_lem_5230 g i
  have h_step_38134 := of_zmod_lem_240 h hG u
  have is := aux_lem_1318 g i
  have aux_sym_2786 := (aux_sym_158 ⟨h_step_38134.aux_sym_4151, h_step_38134.fix'.on is.ge⟩ ⟨h_step_38134.aux_sym_3123, h_step_38134.fix.on is.ge⟩
    (by rw [aux_sym_7494, hG.aux_sym_5057 h u, is.top])).1
  refine ⟨aux_sym_2786, ?_⟩
  filter_upwards [AuxNs4788.eventually_filter_lem_39 g, eventually_gt_atTop i] with d hg hi AuxStruct50 hB
  obtain ⟨c, hc, e⟩ := aux_lem_834 h hG hg hi
  have pos := (aux_le_lem_4179 h hG hB).2.2
  have par := aux_lem_24732 (of_submodule_zmod_lem_2 h hG hB)
  have h₁ := pos _ (h_step_38134.fix'.aux_lem_32935 u.1)
  have h₂ := aux_sym_2786.aux_le_lem_6218 (aux_sym_3952 G AuxStruct50 d)
  have h₃ := aux_lem_27896 (aux_sym_3952 G AuxStruct50 d) (aux_sym_4576 G d) c
  have h₄ := pos c ⟨_, hc⟩
  have h₅ := aux_sym_10020.aux_sym_5591.aux_lem_27896 (aux_eq_zero_lem_812 _) (aux_lem_24732 ((of_finset_lem_31 _).1.box _ (of_submodule_zmod_lem_2 h hG le_rfl) _
    (hc.aux_sym_7447 (of_finset_lem_354 _)))) par
  rw [aux_sym_10020.aux_sym_5591, aux_lem_20629 h hG hB] at par
  rw [← aux_sym_4576, ← e] at h₅
  constructor <;> linarith

end aux_sym_4249.aux_sym_1256
