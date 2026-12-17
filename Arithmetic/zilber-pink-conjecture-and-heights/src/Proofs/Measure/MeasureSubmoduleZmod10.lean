module

public import Proofs.Measure.MeasureSubmoduleZmodNe3

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_788
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_788 (aux_sym_10349)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_788
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_1069
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_1069 (of_finset_lem_126)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_1069
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_34
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_34 (aux_sym_90)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_34
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs5943
export _root_.aux_sym_4249.aux_sym_1256.AuxNs5943 (aux_sym_4518)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs5943
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_mem_lem_1470 eq_of_finset_lem_289)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_7945.AuxNs2000
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_7945.AuxNs2000 (symm)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_7945.AuxNs2000
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_7945
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_7945 (aux_lem_32744)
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

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j d : ℕ}

namespace aux_sym_7945
open _root_.aux_sym_4249.aux_sym_1256.aux_sym_7945

theorem aux_lem_24732 [W.IsDense] {I : Finset aux_sym_247} {y : W.M.F} (hy : AuxNs6681 I y) :
    aux_sym_10020.aux_sym_5591 (finsetDef_215 W I) (aux_sym_9505 W (aux_sym_9859 I)) y := by
  have hk := aux_sym_788.aux_lem_21342 (W := W) (iff_of_finset_lem_63.2 hy)
  rw [eq_of_finset_lem_440, eq_of_finset_lem_362] at hk
  exact ((of_finset_lem_244 I).aux_iff_lem_232.1 hk).symm

theorem aux_eq_zero_lem_812 (I : Finset aux_sym_247) : finsetDef_215 W I ⊞₂ aux_sym_9505 W (aux_sym_9859 I) = 0 :=
  (of_finset_lem_244 I).symm

theorem eq_of_finset_lem_124 [W.IsDense] {I : Finset aux_sym_247} {x y : W.M.F} (hx : AuxNs6681 I x)
    (hy : AuxNs6681 I y) : x ⊞₂ (y ⊞₂ finsetDef_215 W I) = x ⊞₂ y ⊞₂ finsetDef_215 W I :=
  (aux_sym_10020.aux_sym_5591.aux_lem_58 (aux_eq_zero_lem_812 I) (aux_lem_24732 hx) (aux_lem_24732 hy)).symm

theorem finset_lem_83 {g : aux_sym_2902 p j} (hg : AuxNs4788.AuxStruct101 g d) {i : ℕ} (hi : i < d) : (auxDef_9214 aux_sym_5913 g i).aux_sym_191 W =
    aux_sym_4518 ((Finset.range d).erase i) (fun i' => aux_sym_9505 W (aux_sym_9634 (aux_sym_53 g i'))) ⊞₂
      finsetDef_215 W (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d) := by
  have hq := (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow j.succ_ne_zero p)
  have hdis : Disjoint ({aux_sym_225 (p ^ (j + 1)) (aux_sym_5913 i)} : Finset aux_sym_247)
      (finsetDef_354 (p ^ (j + 1)) aux_sym_5913 ((Finset.range d).erase i)) := by
    rw [Finset.disjoint_singleton_left, finsetDef_354, Finset.mem_image]
    rintro ⟨a, ha, e⟩
    exact (Finset.mem_erase.1 ha).1 (aux_sym_5913.injective (by simpa [aux_sym_225] using congrArg Prod.snd e))
  have h_step_51652 : ({aux_sym_225 (p ^ (j + 1)) (aux_sym_5913 i)} : Finset aux_sym_247) ∪
      finsetDef_354 (p ^ (j + 1)) aux_sym_5913 ((Finset.range d).erase i) = finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d := by
    rw [← Finset.insert_eq, finsetDef_233]
    conv_rhs => rw [← Finset.insert_erase (Finset.mem_range.2 hi)]
    rw [Finset.image_insert]
  show (aux_sym_7793 _ aux_sym_5913 g) • finsetDef_215 W {aux_sym_225 (p ^ (j + 1)) (aux_sym_5913 i)} = _
  rw [aux_eq_lem_14088 hdis, h_step_51652, aux_sym_5795, eq_of_finset_lem_110]
  exact congrArg _ (aux_sym_2444.eq_of_finset_lem_134 (of_zmod_lem_116 aux_sym_5913 hq hg))

variable [W.IsDense] {D : AuxNs413 W} {η l : ℝ} (h : aux_sym_5591 p η l) {G : aux_sym_6687 W j}
  (hG : aux_sym_8606 D η l j G) {g : aux_sym_2902 p j}

include h hG

theorem aux_lem_26642 {L : aux_sym_1797 → ZMod (p ^ (j + 1))} (hL : AuxNs2909 L) :
    AuxNs3846 (aux_sym_7783 D η l j L) ∧ aux_sym_34 L (aux_sym_7783 D η l j L) :=
  ⟨(aux_sym_8606.aux_lem_32039 h hG).aux_sym_3123 L hL, Eqv.aux_sym_35 (aux_sym_8606.aux_lem_32039 h hG).eqv hL⟩

theorem of_zmod_lem_240 {L : aux_sym_1797 → ZMod (p ^ (j + 1))} (hL : AuxNs2909 L) : AuxNs2000 L (auxDef_6216 G L) (aux_sym_7783 D η l j L) :=
  ⟨(aux_sym_8606.aux_sym_7143 h hG).aux_sym_3123 L hL, (aux_lem_26642 h hG hL).1,
    by rw [aux_sym_8606.aux_sym_5057 h hG hL]; exact aux_lem_8376.aux_sym_3123 L hL, Eqv.aux_sym_35 (aux_sym_8606.aux_sym_7143 h hG).eqv hL,
    (aux_lem_26642 h hG hL).2⟩

theorem of_finset_lem_149 (g : aux_sym_2902 p j) (s : Finset ℕ) {t : Finset ℕ}
    (ht : ∀ i ∈ s, (aux_sym_53 g i).support ⊆ t) :
    AuxNs3846 (aux_sym_4518 s fun i => aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 g i))) ∧
      aux_sym_34 (aux_sym_9859 (finsetDef_354 (p ^ (j + 1)) aux_sym_5913 t)) (aux_sym_4518 s fun i => aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 g i))) :=
  ⟨(sum_eq_lem_318 (aux_lem_21082 g s) fun i _ => AuxNs2000.symm (of_zmod_lem_240 h hG (aux_lem_5230 g i))).1,
    AuxNs5943.aux_sym_4518 (aux_lem_5172 _).1 fun i hi =>
      aux_sym_34.mono (aux_lem_26642 h hG (aux_lem_5230 g i)).2 (aux_lem_31701 (of_zmod_finset_lem_24 aux_sym_5913 (ht i hi)))⟩

theorem finset_eq_lem_113 (hg : AuxNs4788.AuxStruct101 g d) :
    aux_sym_4576 G d = aux_sym_4518 (Finset.range d) fun i => auxDef_6216 G (aux_sym_9634 (aux_sym_53 g i)) := by
  show aux_sym_3952 G (aux_sym_7833 p d) d = _
  rw [aux_eq_lem_9755 h hG (finset_lem_72 hg), finset_eq_lem_14]
  exact aux_eq_lem_11186 fun i hi => congrFun (aux_eq_lem_13372 G hi) _

theorem finset_lem_75 (hg : AuxNs4788.AuxStruct101 g d) :
    aux_sym_4576 G d ⊞₂ aux_sym_4518 (Finset.range d) (fun i => aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 g i))) =
      aux_sym_9505 W (aux_sym_9859 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d)) := by
  rw [finset_eq_lem_113 h hG hg, finset_lem_60 aux_sym_5913 hg,
    (sum_eq_lem_318 (aux_lem_21082 g _) fun i _ => of_zmod_lem_240 h hG (aux_lem_5230 g i)).2.2]
  exact aux_eq_lem_11186 fun i _ => aux_sym_8606.aux_sym_5057 h hG (aux_lem_5230 g i)

theorem of_submodule_zmod_lem_2 {AuxStruct50 : Submodule (ZMod p) (auxDef_270 p)} (hB : AuxStruct50 ≤ aux_sym_7833 p d) :
    AuxNs6681 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d) (aux_sym_3952 G AuxStruct50 d) :=
  aux_sym_34.aux_sym_7447 (aux_le_lem_4179 h hG hB).2.1 (of_finset_lem_354 _)

end aux_sym_7945

open aux_sym_7945

variable [W.IsDense] {D : AuxNs413 W} {η l : ℝ} (h : aux_sym_5591 p η l) {G : aux_sym_6687 W j}
  (hG : aux_sym_8606 D η l j G)

include h hG

private theorem aux_lem_20704 {n : ℕ} (hn : d ≤ n) :
    aux_sym_788.aux_sym_10349 W (aux_sym_788.aux_decl_51 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d)) (G.up (j + 1) (aux_sym_9634 (aux_sym_253 n))) := by
  have hU : AuxNs2909 (aux_sym_9634 (aux_sym_253 (p := p) (j := j) n)) :=
    aux_lem_17204 (by rw [finsupp_eq_lem_118]; exact Finsupp.single_ne_zero.2 one_ne_zero)
  refine aux_sym_34.aux_sym_90 (Eqv.aux_sym_35 (aux_sym_8606.zmod_lt_lem_8 h hG j.le_succ).1.eqv hU)
    (aux_sym_1069.of_finset_lem_126 ?_ (of_zmod_finset_lem_24 aux_sym_5913 (s := {n}) ?_))
  · simp only [finsetDef_233, finsetDef_354, Finset.disjoint_left, Finset.mem_image, Finset.mem_range,
      Finset.mem_singleton]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, rfl, e⟩
    have := aux_sym_5913.injective (by simpa [aux_sym_225] using congrArg Prod.snd e)
    omega
  · rw [aux_sym_253]; exact Finsupp.support_single_subset

theorem finset_ne_zero_lem_13 {g : aux_sym_2902 p j} (hg : AuxNs4788.AuxStruct101 g d) :
    aux_sym_6440.aux_sym_9799 (aux_sym_4576 G d) (finsetDef_52 D η l g d) ∧ AuxNs3846 (finsetDef_52 D η l g d) ∧
    AuxNs6681 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d) (finsetDef_52 D η l g d) ∧
    (∀ AuxStruct50 d', AuxStruct50 ≤ aux_sym_7833 p d → d ≤ d' → aux_sym_6440.AuxNs5301 (aux_sym_4576 G d) (finsetDef_52 D η l g d) (aux_sym_3952 G AuxStruct50 d')) ∧
    ∀ a : aux_sym_7019 p j, zmodDef_53 a ≠ 0 → a.support ⊆ Finset.range d →
      aux_sym_6440.AuxNs5301 (aux_sym_4576 G d) (finsetDef_52 D η l g d) (G.up (j + 1) (aux_sym_9634 a)) := by
  obtain ⟨h_step_12645, h_step_11520⟩ :=
    of_finset_lem_149 h hG g (Finset.range d) fun i hi => hg.2 i (Finset.mem_range.1 hi)
  have h_step_4081 : AuxNs3846 (aux_sym_4576 G d) ∧ (aux_sym_788.aux_decl_51 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d)).aux_sym_7508 (aux_sym_4576 G d) :=
    ⟨(aux_le_lem_4179 h hG le_rfl).1, iff_of_finset_lem_63.2 (of_submodule_zmod_lem_2 h hG le_rfl)⟩
  have hc := aux_sym_158 h_step_4081 ⟨h_step_12645, iff_of_finset_lem_63.2 (aux_sym_34.aux_sym_7447 h_step_11520 (of_finset_lem_354 _))⟩
    (by rw [eq_of_finset_lem_440]; exact finset_lem_75 h hG hg)
  rw [eq_of_finset_lem_362, eq_of_finset_lem_440] at hc; obtain ⟨h_step_19063, hN, hon, h_step_1592⟩ := hc
  refine ⟨h_step_19063, hN, iff_of_finset_lem_63.1 hon, fun AuxStruct50 d' hB hd => ?_, fun a ha hs => ?_⟩
  · induction d', hd using Nat.le_induction with
    | base => exact (h_step_1592 _ (iff_of_finset_lem_63.2 (of_submodule_zmod_lem_2 h hG hB))).2 (by
        rw [aux_lem_20629 h hG hB]; linarith [(aux_le_lem_4179 h hG hB).2.2 _ ⟨_, h_step_11520⟩])
    | succ n hn ih =>
      rw [aux_eq_lem_6756 h hG (hB.trans (aux_le_lem_2622 hn))]
      exact h_step_19063.aux_lem_29127 ih (aux_eq_zero_lem_1848 h_step_19063 h_step_4081 ⟨hN, hon⟩ (aux_lem_20704 h hG hn)).1
  obtain ⟨g', s', i, aux_sym_5150, hi, rfl⟩ :=
    finset_lt_lem_16 (bot_le : (⊥ : Submodule (ZMod p) (auxDef_270 p)) ≤ aux_sym_7833 p d) ha hs
  have aux_sym_10764 := aux_sym_8606.zmod_lt_lem_8 h hG j.le_succ
  have h_step_36029 := aux_lem_5230 g' i
  have hfix : aux_sym_34 (aux_sym_9634 (aux_sym_53 g' i)) (aux_sym_6687.up (j + 1) G (aux_sym_9634 (aux_sym_53 g' i))) := Eqv.aux_sym_35 aux_sym_10764.1.eqv h_step_36029
  refine (h_step_1592 _ (iff_of_finset_lem_63.2 (aux_sym_34.aux_sym_7447 hfix (of_zmod_finset_lem_24 aux_sym_5913 hs)))).2 ?_
  have htop : aux_sym_10020.aux_sym_6129 (aux_sym_6687.up (j + 1) G (aux_sym_9634 (aux_sym_53 g' i))) (aux_sym_9505 W (aux_sym_9859 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d))) =
      j * aux_sym_197 η := by
    rw [finset_lem_60 aux_sym_5913 aux_sym_5150.1, aux_sym_876,
      (aux_eq_lem_13131 (aux_lem_21082 g' (Finset.range d))
        (fun i' _ => ⟨aux_lem_8376.aux_sym_3123 _ (aux_lem_5230 g' i'), Eqv.aux_sym_35 aux_lem_8376.eqv (aux_lem_5230 g' i')⟩)
        (Finset.mem_range.2 hi) (AuxNs2000.symm (aux_lem_11704 h_step_36029 ⟨aux_sym_10764.1.aux_sym_3123 _ h_step_36029, hfix⟩))).1]
    exact aux_sym_10764.2.2.2.2.1 _ h_step_36029
  have aux_sym_6589 : aux_sym_10020.aux_sym_6129 (aux_sym_4576 G d) (aux_sym_6687.up (j + 1) G (aux_sym_9634 (aux_sym_53 g' i))) = j * aux_sym_197 η :=
    eq_of_finset_lem_74 h hG le_rfl ha hs
  rw [htop, aux_sym_876 _ (aux_sym_4576 G d), aux_sym_6589]
  linarith [aux_le_lem_4315 aux_sym_10764.1 aux_sym_10764.2.1 h_step_36029 (⟨_, h_step_11520⟩ : AuxNs3134 _)]

theorem aux_sym_7945.aux_lem_834 {g : aux_sym_2902 p j} (hg : AuxNs4788.AuxStruct101 g d) {i : ℕ} (hi : i < d) :
    ∃ c : W.M.F, aux_sym_34 (aux_sym_9859 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d)) c ∧
      auxDef_6216 G (aux_sym_9634 (aux_sym_53 g i)) ⊞₂ (auxDef_9214 aux_sym_5913 g i).aux_sym_191 W =
        (aux_sym_4576 G d ⊞₂ c) ⊞₂ finsetDef_215 W (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d) := by
  have hfi := fun i' => of_zmod_lem_240 h hG (aux_lem_5230 g i')
  have h_step_45446 : ∀ i' ∈ Finset.range d, ∀ x : W.M.F, aux_sym_34 (aux_sym_9634 (aux_sym_53 g i')) x →
      aux_sym_34 (aux_sym_9859 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d)) x := fun i' hi' x hx =>
    aux_sym_34.mono hx (aux_lem_31701 (of_zmod_finset_lem_24 aux_sym_5913 (hg.2 i' (Finset.mem_range.1 hi'))))
  let u := fun i' => if i' = i then auxDef_6216 G (aux_sym_9634 (aux_sym_53 g i')) else aux_sym_9505 W (aux_sym_9634 (aux_sym_53 g i'))
  let c' := fun i' => if i' = i then 0 else aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 g i'))
  refine ⟨aux_sym_4518 (Finset.range d) c', AuxNs5943.aux_sym_4518 (aux_lem_5172 _).1 fun i' hi' => ?_, ?_⟩
  · dsimp only [c']; split_ifs
    exacts [(aux_lem_5172 _).1.zero, h_step_45446 i' hi' _ (aux_lem_26642 h hG (aux_lem_5230 g i')).2]
  obtain ⟨K, hK, h_step_38958, -⟩ := aux_mem_lem_1470 (aux_lem_21082 g (Finset.range d)) (x := fun a => u a) fun a => by
    dsimp only [u]; split_ifs
    exacts [⟨(hfi a).aux_sym_3123, (hfi a).fix⟩,
      ⟨aux_lem_8376.aux_sym_3123 _ (aux_lem_5230 g a), Eqv.aux_sym_35 aux_lem_8376.eqv (aux_lem_5230 g a)⟩]
  have h_step_35346 := eq_of_finset_lem_289 hK (Finset.notMem_erase i (Finset.range d)) (u := u) fun i' hi' =>
    h_step_38958 ⟨i', Finset.insert_erase (Finset.mem_range.2 hi) ▸ hi'⟩
  rw [Finset.insert_erase (Finset.mem_range.2 hi)] at h_step_35346
  have hL : AuxNs6681 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d)
      (aux_sym_4518 ((Finset.range d).erase i) fun i' => aux_sym_9505 W (aux_sym_9634 (aux_sym_53 g i'))) :=
    aux_sym_34.aux_sym_7447 (AuxNs5943.aux_sym_4518 (aux_lem_5172 _).1 fun i' hi' => h_step_45446 i' (Finset.mem_of_mem_erase hi') _
      (Eqv.aux_sym_35 aux_lem_8376.eqv (aux_lem_5230 g i'))) (of_finset_lem_354 _)
  rw [finset_lem_83 hg hi,
    eq_of_finset_lem_124 (aux_sym_34.aux_sym_7447 (h_step_45446 i (Finset.mem_range.2 hi) _ (hfi i).fix) (of_finset_lem_354 _)) hL,
    finset_eq_lem_113 h hG hg,
    (sum_eq_lem_318 (Z := fun i' => aux_sym_9634 (aux_sym_53 g i')) (aux_lem_21082 g (Finset.range d)) fun i' _ => ?_).2.2]
  · congr 1
    rw [show (aux_sym_4518 ((Finset.range d).erase i) fun i' => aux_sym_9505 W (aux_sym_9634 (aux_sym_53 g i'))) =
        aux_sym_4518 ((Finset.range d).erase i) u from
      aux_eq_lem_11186 fun i' hi' => by simp [u, Finset.ne_of_mem_erase hi'],
      ← show u i = auxDef_6216 G (aux_sym_9634 (aux_sym_53 g i)) by simp [u], ← h_step_35346]
    exact aux_eq_lem_11186 fun i' _ => by by_cases e : i' = i <;>
      simp [u, c', e, aux_sym_10020.aux_sym_7494 _ (0 : W.M.F), aux_sym_10020.aux_sym_3680,
        aux_sym_8606.aux_sym_5057 h hG (aux_lem_5230 g i')]
  · dsimp only [c']; split_ifs
    exacts [aux_lem_32744 (hfi i').aux_sym_3123 (hfi i').fix, of_zmod_lem_240 h hG (aux_lem_5230 g i')]

theorem eventually_filter_eq_zero_lem_3 (g : aux_sym_2902 p j) (i : ℕ) :
    aux_sym_6440.aux_sym_9799 (aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 g i))) (auxDef_6216 G (aux_sym_9634 (aux_sym_53 g i)) ⊞₂ (auxDef_9214 aux_sym_5913 g i).aux_sym_191 W) ∧
    ∀ᶠ d in atTop, ∀ AuxStruct50 ≤ aux_sym_7833 p d, aux_sym_6129 (aux_sym_3952 G AuxStruct50 d) (aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 g i))) = 0 ∧
      aux_sym_6129 (aux_sym_3952 G AuxStruct50 d) (auxDef_6216 G (aux_sym_9634 (aux_sym_53 g i)) ⊞₂ (auxDef_9214 aux_sym_5913 g i).aux_sym_191 W) = 0 := by
  have aux_sym_875 := of_zmod_lem_240 h hG (aux_lem_5230 g i)
  have aux_sym_9255 := (aux_sym_158 ⟨aux_sym_875.aux_sym_4151, aux_sym_875.fix'.on (aux_lem_1318 g i).ge⟩ ⟨aux_sym_875.aux_sym_3123, aux_sym_875.fix.on (aux_lem_1318 g i).ge⟩
      (by rw [aux_sym_10020.aux_sym_7494, aux_sym_8606.aux_sym_5057 h hG (aux_lem_5230 g i), (aux_lem_1318 g i).top])).1
  refine ⟨aux_sym_9255, ?_⟩
  filter_upwards [AuxNs4788.eventually_filter_lem_39 g, eventually_gt_atTop i] with d hg hi AuxStruct50 hB
  have hz := aux_le_lem_4179 h hG hB
  have hnn : ∀ i' ∈ Finset.range d, 0 ≤ aux_sym_6129 (aux_sym_3952 G AuxStruct50 d) (aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 g i'))) :=
    fun i' _ => hz.2.2 _ ((aux_lem_26642 h hG (aux_lem_5230 g i')).2.aux_lem_32935 (aux_lem_1318 g i').aux_decl_367)
  have hsum := sum_lem_175 (aux_sym_3952 G AuxStruct50 d) (Finset.range d) fun i' => aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 g i'))
  have h2 := aux_sym_10020.aux_lem_27896 (aux_sym_3952 G AuxStruct50 d) (aux_sym_4576 G d)
    (aux_sym_4518 (Finset.range d) fun i' => aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 g i')))
  rw [finset_lem_75 h hG hg, aux_lem_20629 h hG hB] at h2
  have ha := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (by linarith [Finset.sum_nonneg hnn]) i
    (Finset.mem_range.2 hi)
  refine ⟨ha, le_antisymm ?_ ?_⟩
  · have h3 := aux_sym_10020.aux_lem_27896 (aux_sym_3952 G AuxStruct50 d) (aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 g i)))
      (auxDef_6216 G (aux_sym_9634 (aux_sym_53 g i)) ⊞₂ (auxDef_9214 aux_sym_5913 g i).aux_sym_191 W)
    rw [show _ ⊞₂ _ = (0 : W.M.F) from aux_sym_9255, aux_sym_10020.aux_eq_zero_lem_235] at h3; linarith
  · obtain ⟨c, hc, e⟩ := aux_lem_834 h hG hg hi
    have hVc : aux_sym_34 (aux_sym_9859 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d)) (aux_sym_4576 G d ⊞₂ c) :=
      (aux_lem_5172 _).1.box _ (aux_le_lem_4179 h hG le_rfl).2.1 _ hc
    have hp := aux_lem_24732 (W := W) (of_submodule_zmod_lem_2 h hG hB); unfold aux_sym_10020.aux_sym_5591 at hp
    rw [e, aux_sym_10020.aux_sym_5591.aux_lem_27896 (aux_eq_zero_lem_812 _) (aux_lem_24732 (aux_sym_34.aux_sym_7447 hVc (of_finset_lem_354 _)))
      (aux_lem_24732 (of_submodule_zmod_lem_2 h hG hB))]
    linarith [aux_sym_10020.aux_lem_27896 (aux_sym_3952 G AuxStruct50 d) (aux_sym_4576 G d) c, hz.2.2 c ⟨_, hc⟩, aux_lem_20629 h hG hB]

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
