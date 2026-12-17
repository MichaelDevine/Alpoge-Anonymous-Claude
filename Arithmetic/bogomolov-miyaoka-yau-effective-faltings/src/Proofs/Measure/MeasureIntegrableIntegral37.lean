module

public import Proofs.Measure.MeasureZmodPrime33
public import Proofs.Measure.MeasureSubgroupFilter2
import Proofs.ZMod.ZmodPrimeNnreal3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p}

abbrev aux_sym_6687 (W : zmodPrimeDef_17 p) (j : ℕ) : Type := (aux_sym_1797 → ZMod (p ^ j)) → W.M.F
def aux_sym_6141 (W : zmodPrimeDef_17 p) (j : ℕ) : aux_sym_6687 W j := fun E => aux_sym_4518 (Finset.range j) fun i => aux_sym_9505 W (aux_sym_27 p i ∘ E)
def finsetDef_338 (W : zmodPrimeDef_17 p) (j : ℕ) (B : aux_sym_788) : aux_sym_6687 W j := fun E =>
  aux_sym_4518 (Finset.range j) fun i => aux_sym_9505 W (fun ω => (E ω).val / p ^ i) ⊞₂ B.aux_sym_191 W
def nnreal_aux_3 (D : AuxNs413 W) (j : ℕ) (γ : ℕ → ℝ → ℝ≥0) : aux_sym_6687 W j := fun E =>
  aux_sym_4518 (Finset.range j) fun i => D.aux_sym_2265 (γ i) (aux_sym_1611 p i ∘ E)
abbrev aux_sym_6687.up {j : ℕ} (n : ℕ) (x : aux_sym_6687 W j) : aux_sym_6687 W n := fun E => x (aux_sym_27 p j ∘ E)
def auxDef_6216 {j : ℕ} (G : aux_sym_6687 W j) : aux_sym_6687 W (j + 1) := fun L => aux_sym_9505 W (aux_sym_1611 p 0 ∘ L) ⊞₂ G (aux_sym_5456 p j ∘ L)
variable (D : AuxNs413 W) (η l : ℝ)
def aux_sym_8376 (j : ℕ) : aux_sym_6687 W j := nnreal_aux_3 D j fun _ => aux_sym_6937 η l
def AuxStruct245 (j : ℕ) : aux_sym_6687 W j := nnreal_aux_3 D j fun _ => 1 - aux_sym_6937 η l
def aux_sym_7783 (j : ℕ) : aux_sym_6687 W (j + 1) := fun L => AuxStruct245 D η l j (aux_sym_5456 p j ∘ L)
def aux_sym_7499 (j : ℕ) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0) (i : ℕ) : ℝ → ℝ≥0 :=
  (if i < j then ϱ • aux_sym_6937 η l else 0) + (if i = 0 then γ * (1 - aux_sym_6937 η l) else 0) + if i = j then γ * aux_sym_6937 η l else 0
def aux_sym_92 (j : ℕ) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0) : aux_sym_6687 W (j + 1) := nnreal_aux_3 D (j + 1) (aux_sym_7499 η l j ϱ γ)

structure aux_sym_8606 (j : ℕ) (G : aux_sym_6687 W j) : Prop where
  aux_sym_2841 : AuxStruct273 G
  unit : ∀ (β : (ZMod (p ^ j))ˣ) E, AuxNs2909 E → G (fun ω => β * E ω) = G E
  flat : Le G G
  aux_sym_3679 : ∀ E, AuxNs2909 E → aux_sym_7087 (aux_sym_6141 W j E) (G E) (aux_sym_8376 D η l j E)
  mass : ∀ E, AuxNs2909 E → aux_sym_6129 (aux_sym_9505 W E) (G E) = j * aux_sym_197 η
  aux_sym_3049 : Le (G.up (j + 1)) (auxDef_6216 G)

variable {D η l} [W.IsDense]
set_option linter.unusedSectionVars false
open aux_sym_4366
private theorem aux_sym_2659 {i j : ℕ} (h : i ∈ Finset.range j) : Finset.range i ⊆ Finset.range j :=
  Finset.range_subset_range.2 (Finset.mem_range.1 h).le
omit [W.IsDense] in
private theorem aux_sym_9578 {j i : ℕ} {E : aux_sym_1797 → ZMod (p ^ j)} (hE : AuxNs2909 E) (hi : i < j) {γ : ℝ → ℝ≥0}
    (hγ : aux_sym_5666 p γ) : aux_sym_34 (aux_sym_1611 p i ∘ E) (D.aux_sym_2265 γ (aux_sym_1611 p i ∘ E)) := (D.eqv γ hγ).aux_sym_35 (aux_sym_1928 hE hi)
omit [W.IsDense] in
private theorem of_zmod_lem_220 {j : ℕ} {E : aux_sym_1797 → ZMod (p ^ j)} (hE : AuxNs2909 E) : aux_sym_34 E (aux_sym_6141 W j E) :=
  (aux_lem_5172 E).1.aux_sym_4518 fun _ _ => (aux_sym_9660 (hE.1.comp _)).mono (aux_lem_24822 _ E)

theorem nnreal_of_zmod_lem_9 {j : ℕ} {B : aux_sym_788} {E : aux_sym_1797 → ZMod (p ^ j)} (hE : AuxNs2909 E) (hB : B.Is E) :
    aux_sym_6440.aux_sym_9799 (aux_sym_6141 W j E) (finsetDef_338 W j B E) ∧ (AuxNs3846 (aux_sym_6141 W j E) ∧ aux_sym_34 E (aux_sym_6141 W j E)) ∧
      (AuxNs3846 (finsetDef_338 W j B E) ∧ B.aux_sym_7508 (finsetDef_338 W j B E)) ∧
      (∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, aux_sym_5666 p (γ i)) → aux_sym_6440.AuxNs5301 (aux_sym_6141 W j E) (finsetDef_338 W j B E) (nnreal_aux_3 D j γ E)) ∧
      ∀ y, B.aux_sym_10349 W y → aux_sym_6440.AuxNs5301 (aux_sym_6141 W j E) (finsetDef_338 W j B E) y := by
  have aux_sym_8744 := fun i (hi : i ∈ Finset.range j) => eq_zero_of_finset_lem_38 (W := W) hE hB (aux_sym_2659 hi)
    (aux_sym_8835 (Finset.mem_range.1 hi).le) (congrArg (· ⊞₂ B.aux_sym_191 W) (finset_eq_lem_143 (Finset.mem_range.1 hi).le))
  obtain ⟨aux_sym_2786, aux_sym_3123, aux_sym_4151, aux_sym_10934⟩ := eq_zero_of_finset_lem_39 (Finset.range j) (fun i hi => (aux_sym_8744 i hi).1)
    (fun i hi k hk => by
      obtain ⟨aux_sym_2786, -, -, digit, neg, -⟩ := aux_sym_8744 i hi
      have mem := fun s => mem_of_finset_lem_115 hE (s := s) (aux_sym_5697 aux_sym_2786) fun a ha => digit a ha _ (aux_sym_9660 (hE.1.comp _))
      rw [aux_sym_8835 (Finset.mem_range.1 hk).le, finset_eq_lem_143 (Finset.mem_range.1 hk).le]
      exact ⟨mem _ (aux_sym_2659 hk), aux_sym_5591.box aux_sym_2786 (mem _ Finset.sdiff_subset) neg⟩)
    (fun i hi => (aux_sym_8744 i hi).2.1) fun i hi => (aux_sym_8744 i hi).2.2.1
  have aux_sym_1109 : aux_sym_6440.aux_sym_9799 (aux_sym_6141 W j E) (finsetDef_338 W j B E) := aux_sym_2786
  refine ⟨aux_sym_2786, ⟨aux_sym_3123, of_zmod_lem_220 hE⟩, ⟨aux_sym_4151, (aux_sym_6925 B).1.aux_sym_4518 fun i _ => (aux_sym_6925 B).1.box _ ?_ _ B.aux_lem_7423.2⟩,
    fun γ hγ => (aux_sym_1109.aux_sym_6701 _).2 (aux_sym_10934 _ fun i hi => ?_),
    fun y hy => (aux_sym_1109.aux_sym_6701 _).2 (aux_sym_10934 _ fun i hi => (aux_sym_8744 i hi).2.2.2.2.2 y hy)⟩
  · have fn := aux_lem_24822 (fun x : ZMod (p ^ j) => x.val / p ^ i) E
    exact ((aux_sym_9660 (hE.1.aux_decl_1006 fn)).mono fn).on hB.ge
  · exact (aux_sym_5697 (aux_sym_8744 i hi).1).aux_sym_4518 fun a ha => (aux_sym_8744 i hi).2.2.2.1 a (Finset.mem_range.1 ha) _
      (aux_sym_9578 hE (Finset.mem_range.1 ha) (hγ a))
theorem aux_lem_3171 (j : ℕ) : Eqv (aux_sym_6141 W j) := fun g E hE => by
  rw [aux_sym_6141, eq_of_finset_lem_52]
  exact aux_eq_lem_11186 fun i _ => aux_sym_7913 g (hE.1.comp _)

private theorem of_zmod_lem_65 {j : ℕ} {L : aux_sym_1797 → ZMod (p ^ (j + 1))} (hL : AuxNs2909 L) :
    AuxNs2909 (aux_sym_1611 p 0 ∘ L) ∧ AuxNs2909 (aux_sym_5456 p j ∘ L) ∧ Indep (aux_sym_1611 p 0 ∘ L) (aux_sym_5456 p j ∘ L) :=
  aux_sym_3104.1 (aux_lem_29502 hL (zmod_bijective_lem_7 j))
private theorem eq_of_zmod_lem_350 {j : ℕ} (i : ℕ) (L : aux_sym_1797 → ZMod (p ^ (j + 1))) :
    aux_sym_1611 p i ∘ aux_sym_5456 p j ∘ L = aux_sym_1611 p (i + 1) ∘ L := funext fun _ => aux_sym_10377 i j _
omit [W.IsDense] in
private theorem aux_sym_1454 {i j : ℕ} (hi : i ≤ j) {L : aux_sym_1797 → ZMod (p ^ (j + 1))} (hL : AuxNs2909 L) :
    aux_sym_9505 W (aux_sym_27 p (i + 1) ∘ L) = aux_sym_9505 W (aux_sym_1611 p 0 ∘ L) ⊞₂ aux_sym_9505 W (aux_sym_27 p i ∘ aux_sym_5456 p j ∘ L) := by
  rw [← (aux_sym_9780 ((of_zmod_lem_65 hL).2.2.mono (fun _ _ e => e) (aux_lem_24822 _ _))).1]
  refine aux_eq_lem_12077 (fun _ _ e => (aux_sym_10264 (by omega)).2 fun a ha => ?_) fun _ _ e => ?_
  · rcases a with _ | a
    · exact congrArg Prod.fst e
    · simpa only [Function.comp, aux_sym_10377] using (aux_sym_10264 hi).1 (congrArg Prod.snd e) a (by omega)
  · have e := (aux_sym_10264 (by omega)).1 e
    exact Prod.ext (e 0 (by omega)) ((aux_sym_10264 hi).2 fun a ha => by
      simpa only [Function.comp, aux_sym_10377] using e (a + 1) (by omega))
omit [W.IsDense] in
private theorem of_zmod_lem_167 {j : ℕ} {L : aux_sym_1797 → ZMod (p ^ (j + 1))} (hL : AuxNs2909 L) :
    aux_sym_9505 W L = aux_sym_9505 W (aux_sym_1611 p 0 ∘ L) ⊞₂ aux_sym_9505 W (aux_sym_5456 p j ∘ L) := by
  simpa only [Function.comp_def, eq_of_zmod_lem_193] using aux_sym_1454 (W := W) le_rfl hL

theorem nnreal_eq_of_zmod_lem_2 {j : ℕ} {L : aux_sym_1797 → ZMod (p ^ (j + 1))} (hL : AuxNs2909 L) :
    aux_sym_6141 W (j + 1) L = (j : ℝ≥0) • aux_sym_9505 W (aux_sym_1611 p 0 ∘ L) ⊞₂ aux_sym_6141 W j (aux_sym_5456 p j ∘ L) ∧
    aux_sym_6141 W (j + 1) L = aux_sym_6141 W j (aux_sym_27 p j ∘ L) ⊞₂ aux_sym_9505 W (aux_sym_27 p j ∘ L) := by
  obtain ⟨𝒦, flat, digit⟩ := aux_lt_lem_911 (W := W) hL
  have low : ∀ i < j + 1, aux_sym_9505 W (aux_sym_27 p i ∘ L) ∈ 𝒦 := fun i hi =>
    aux_sym_8835 (W := W) (E := L) hi.le ▸ mem_of_finset_lem_115 hL (aux_lem_24856 flat) digit (Finset.range_subset_range.2 hi.le)
  have high : ∀ i ∈ Finset.range j, aux_sym_9505 W (aux_sym_27 p i ∘ aux_sym_5456 p j ∘ L) ∈ 𝒦 := fun i hi => by
    rw [aux_sym_8835 (Finset.mem_range.1 hi).le]
    exact mem_of_finset_lem_115 (of_zmod_lem_65 hL).2.1 (aux_lem_24856 flat)
      (fun a ha => eq_of_zmod_lem_350 a L ▸ digit (a + 1) (by omega)) (aux_sym_2659 hi)
  constructor
  · rw [aux_sym_6141, finset_eq_lem_29 flat low, aux_sym_8835 (Nat.zero_le _), Finset.range_zero, aux_eq_zero_lem_1573, aux_sym_3680,
      aux_eq_lem_11186 fun i hi => aux_sym_1454 (Finset.mem_range.1 hi).le hL,
      aux_sym_8544 flat (fun _ _ => digit 0 (by omega)) high, nnreal_card_eq_of_finset_lem flat (digit 0 (by omega)), Finset.card_range]
    rfl
  · rw [aux_sym_6141, finset_eq_lem_73 flat low]
    refine congrArg (· ⊞₂ _) (aux_eq_lem_11186 fun i hi => congrArg _ (funext fun ω => ?_))
    exact (aux_sym_7056 (Finset.mem_range.1 hi).le j.le_succ _).symm

private theorem lt_of_zmod_lem_7 (D : AuxNs413 W) {j : ℕ} {E : aux_sym_1797 → ZMod (p ^ j)} (hE : AuxNs2909 E) :
    ∃ 𝒦 : Set W.M.F, AuxNs938 𝒦 ∧ (∀ γ, aux_sym_5666 p γ → ∀ i < j, D.aux_sym_2265 γ (aux_sym_1611 p i ∘ E) ∈ 𝒦) ∧ ∀ x ∈ 𝒦, AuxNs3846 x :=
  let ⟨𝒦, flat, mem, aux_sym_3123, _⟩ := D.flat (aux_sym_8692 hE)
  ⟨𝒦, flat, fun γ hγ i hi => mem γ ⟨i, hi⟩ hγ, fun x hx => (aux_sym_3123 x hx).1⟩

theorem of_nnreal_lem_153 {j : ℕ} {γ : ℕ → ℝ → ℝ≥0} (h : ∀ i, aux_sym_5666 p (γ i)) : AuxStruct273 (nnreal_aux_3 D j γ) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · rw [nnreal_aux_3, eq_of_finset_lem_52]
    exact aux_eq_lem_11186 fun i hi => D.eqv _ (h i) g _ (aux_sym_1928 hE (Finset.mem_range.1 hi))
  · obtain ⟨𝒦, flat, mem, aux_sym_3123⟩ := lt_of_zmod_lem_7 D hE
    exact aux_sym_3123 _ ((aux_lem_24856 flat).aux_sym_4518 fun i hi => mem _ (h i) i (Finset.mem_range.1 hi))
theorem integral_finset_eq_of_zmod_lem {j : ℕ} {γ γ' : ℕ → ℝ → ℝ≥0} (h : ∀ i, aux_sym_5666 p (γ i)) (h' : ∀ i, aux_sym_5666 p (γ' i)) (c : ℝ≥0)
    {E : aux_sym_1797 → ZMod (p ^ j)} (hE : AuxNs2909 E) : nnreal_aux_3 D j (γ + γ') E = nnreal_aux_3 D j γ E ⊞₂ nnreal_aux_3 D j γ' E ∧
      nnreal_aux_3 D j (c • γ) E = c • nnreal_aux_3 D j γ E ∧
      aux_sym_6129 (nnreal_aux_3 D j γ E) (nnreal_aux_3 D j γ' E) = ∑ i ∈ Finset.range j, ∫ μ, (γ i μ * γ' i μ : ℝ) ∂D.m := by
  obtain ⟨𝒦, flat, mem, -⟩ := lt_of_zmod_lem_7 D hE
  have m := fun i (hi : i ∈ Finset.range j) => mem _ (h i) i (Finset.mem_range.1 hi)
  have m' := fun i (hi : i ∈ Finset.range j) => mem _ (h' i) i (Finset.mem_range.1 hi)
  have u := fun i (hi : i ∈ Finset.range j) => aux_sym_1928 hE (Finset.mem_range.1 hi)
  unfold nnreal_aux_3
  refine ⟨?_, ?_, ?_⟩
  · rw [← aux_sym_8544 flat m m']
    exact aux_eq_lem_11186 fun i hi => D.add (h i) (h' i) (u i hi)
  · rw [aux_sym_670]
    exact aux_eq_lem_11186 fun i hi => D.smul (h i) (u i hi) c
  · rw [sum_eq_lem_800 flat ((aux_lem_24856 flat).aux_sym_4518 m) m']
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [aux_sym_876, sum_eq_lem_800 flat (m' i hi) m, Finset.sum_eq_single_of_mem i hi, aux_sym_876, D.aux_sym_4277 (h i) (h' i) (u i hi)]
    intro k hk hki
    exact aux_eq_zero_lem_338 (aux_lem_14351 hE (Finset.mem_range.1 hi) (Finset.mem_range.1 hk) hki.symm)
      ((D.aux_sym_2841 (h' i)).aux_sym_3123 _ (u i hi)) ((D.eqv _ (h' i)).aux_sym_35 (u i hi)) ((D.eqv _ (h k)).aux_sym_35 (u k hk))
theorem aux_sym_10185 {j : ℕ} {E : aux_sym_1797 → ZMod (p ^ j)} (hE : AuxNs2909 E) : nnreal_aux_3 D j (fun _ => 1) E = aux_sym_9505 W E := by
  obtain ⟨𝒦, flat, digit⟩ := aux_lt_lem_911 (W := W) hE
  rw [finset_eq_lem_169, eq_of_finset_lem_42 hE flat digit subset_rfl]
  exact aux_eq_lem_11186 fun i hi => D.one _ (aux_sym_1928 hE (Finset.mem_range.1 hi))
theorem lt_of_zmod_nnreal_lem_3 {j n : ℕ} (h : j ≤ n) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, aux_sym_5666 p (γ i)) {E : aux_sym_1797 → ZMod (p ^ n)}
    (hE : AuxNs2909 E) : (nnreal_aux_3 D j γ).up n E = nnreal_aux_3 D n (fun i => if i < j then γ i else 0) E := by
  obtain ⟨𝒦, flat, mem, -⟩ := lt_of_zmod_lem_7 D hE
  unfold aux_sym_6687.up nnreal_aux_3
  beta_reduce
  rw [finset_eq_lem_12 flat h (fun i hi => by rw [ite_eq_left hi]; exact mem _ (hγ i) i (hi.trans_le h))
    fun i hi hi' => by rw [ite_eq_right hi.not_gt, D.aux_sym_256 (aux_sym_1928 hE hi')]]
  refine aux_eq_lem_11186 fun i hi => ?_
  rw [ite_eq_left (Finset.mem_range.1 hi)]
  exact congrArg _ (funext fun ω => eq_of_zmod_lem_174 (Finset.mem_range.1 hi) h _)
private theorem of_zmod_nnreal_lem_37 {j : ℕ} {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, aux_sym_5666 p (γ i)) {L : aux_sym_1797 → ZMod (p ^ (j + 1))}
    (hL : AuxNs2909 L) : nnreal_aux_3 D (j + 1) γ L =
      D.aux_sym_2265 (γ 0) (aux_sym_1611 p 0 ∘ L) ⊞₂ nnreal_aux_3 D j (fun i => γ (i + 1)) (aux_sym_5456 p j ∘ L) := by
  obtain ⟨𝒦, flat, mem, -⟩ := lt_of_zmod_lem_7 D hL
  unfold nnreal_aux_3
  simp only [eq_of_zmod_lem_350]
  exact finset_eq_lem_29 flat fun i hi => mem _ (hγ i) i hi
theorem aux_lem_20880 {j n : ℕ} (h : j ≤ n) {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) {x x' : W.M.F}
    (hx : aux_sym_34 (aux_sym_27 p j ∘ E) x) (hx' : aux_sym_34 (aux_sym_27 p j ∘ E) x') (hn : aux_sym_7087 (aux_sym_6141 W j (aux_sym_27 p j ∘ E)) x x') :
    aux_sym_7087 (aux_sym_6141 W n E) x x' := by
  induction n, h using Nat.le_induction with
  | base => simpa only [Function.comp_def, eq_of_zmod_lem_193] using hn
  | succ n h ih =>
    have h_step_42058 : AuxNs2909 (aux_sym_27 p n ∘ E) := hE.comp (zmod_lem_146 n.le_succ)
    have e : aux_sym_27 p j ∘ E = aux_sym_27 p j ∘ aux_sym_27 p n ∘ E := funext fun ω => (aux_sym_7056 h n.le_succ _).symm
    rw [e] at hx hx' hn
    obtain ⟨B, hB⟩ := aux_exists_lem_448 h_step_42058
    have aux_sym_10934 : ∀ {y : W.M.F}, aux_sym_34 (aux_sym_27 p n ∘ E) y → aux_sym_6440.AuxNs5301 (B.top W) (B.aux_sym_191 W) y := fun hy =>
      aux_sym_788.aux_lem_21342 (hy.on hB.ge)
    rw [(nnreal_eq_of_zmod_lem_2 hE).2, ← hB.top]
    exact aux_lem_24499 (ih h_step_42058 hx hx' hn) B.aux_sym_2786 B.aux_sym_2786 (aux_sym_10934 (hx.mono (aux_lem_24822 _ _))) (aux_sym_10934 (of_zmod_lem_220 h_step_42058))
      (aux_sym_10934 (hx'.mono (aux_lem_24822 _ _))) (aux_sym_10934 (of_zmod_lem_220 h_step_42058))
theorem aux_sym_7087.aux_sym_1611 {j : ℕ} {E : aux_sym_1797 → ZMod (p ^ j)} (hE : AuxNs2909 E) (hp : 3 ≤ p) {γ : ℕ → ℝ → ℝ≥0}
    (hγ : ∀ i, aux_sym_5666 p (γ i)) {x : W.M.F} (h : aux_sym_7087 (aux_sym_6141 W j E) x (nnreal_aux_3 D j γ E)) :
    (∀ t : ℝ≥0, AuxNs3846 (x ⊞₂ t • aux_sym_6141 W j E)) ∧ AuxNs3858 x := by
  obtain ⟨B, hB⟩ := aux_exists_lem_448 hE
  obtain ⟨aux_sym_2786, n, n', aux_sym_10934, -⟩ := nnreal_of_zmod_lem_9 (D := D) hE hB
  refine ⟨aux_sym_7087.aux_sym_3123 aux_sym_2786 (aux_sym_10934 γ hγ) h ((of_nnreal_lem_153 hγ).aux_sym_3123 E hE) fun q hq => ?_, ?_⟩
  · exact (aux_eq_zero_lem_277 aux_sym_2786 ⟨n.1, n.2.aux_sym_6757 hE.1⟩ ⟨n'.1, n'.2.aux_sym_6757⟩ hq).imp_right And.left
  · obtain ⟨𝒦, flat, mem, -⟩ := lt_of_zmod_lem_7 D hE
    have sub := D.aux_sym_11003 hp (aux_sym_8692 hE) (fun i => γ i) fun i => hγ i
    rw [← finset_eq_lem_106 flat fun i hi => mem _ (hγ i) i hi] at sub
    rw [AuxNs3858, h.aux_decl_3.1, h.aux_decl_3.2.1]
    exact sub

omit [Fact p.Prime] in
private theorem aux_sym_10579 (η l μ : ℝ) : aux_sym_6937 η l μ = 0 ∨ aux_sym_6937 η l μ = 1 := by
  by_cases h : μ ∈ aux_sym_3054 η l <;> simp [aux_sym_6937, h]
private theorem aux_lem_24873 : aux_sym_5666 p 1 := aux_sym_5666.const 1
private theorem aux_sym_8207 (η l : ℝ) : aux_sym_5666 p (1 - aux_sym_6937 η l) := aux_lem_24873.aux_sym_60 (aux_sym_9561 (p := p) η l).1
private theorem aux_eq_lem_6830 (η l : ℝ) : aux_sym_6937 η l + (1 - aux_sym_6937 η l) = 1 :=
  funext fun μ => by rcases aux_sym_10579 η l μ with h | h <;> simp [h]
theorem aux_sym_10382 {j : ℕ} {ϱ : ℝ≥0} {γ} (hγ : aux_sym_5666 p γ) (i : ℕ) : aux_sym_5666 p (aux_sym_7499 η l j ϱ γ i) := by
  have ite : ∀ (c : Prop) [Decidable c] {γ : ℝ → ℝ≥0}, aux_sym_5666 p γ → aux_sym_5666 p (if c then γ else 0) := fun c _ γ h => by
    split_ifs
    exacts [h, aux_sym_5666.const 0]
  exact ((ite _ ((aux_sym_9561 η l).smul ϱ)).add (ite _ (hγ.mul (aux_sym_8207 η l)))).add
    (ite _ (hγ.mul (aux_sym_9561 η l)))
private theorem integrable_lem_95 (D : AuxNs413 W) {γ : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) :
    Integrable (fun μ => (γ μ : ℝ)) D.m := by
  obtain ⟨fin, supp, -⟩ := D.log_eq_zero_lem_7
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ?_
  filter_upwards [show Set.Ico 1 (p : ℝ) ∈ ae D.m from supp] with μ hμ
  simpa using hC ⟨μ, hμ, rfl⟩
private theorem aux_sym_75 (D : AuxNs413 W) {γ γ' : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ') :
    Integrable (fun μ => (γ μ * γ' μ : ℝ)) D.m := integrable_lem_95 D (hγ.mul hγ')
private theorem finset_sum_mem_of_nnreal_lem_6 (j : ℕ) (ϱ h_step_25787 : ℝ≥0) (γ γ' : ℝ → ℝ≥0) (μ : ℝ) :
    ∑ i ∈ Finset.range (j + 1), (aux_sym_7499 η l j ϱ γ i μ * aux_sym_7499 η l j h_step_25787 γ' i μ : ℝ) =
      ϱ * h_step_25787 * (j * aux_sym_6937 η l μ) + γ μ * γ' μ := by
  rcases aux_sym_10579 η l μ with h | h
  · rw [Finset.sum_eq_single_of_mem 0 (by simp) fun i _ hi => by simp [aux_sym_7499, ite_apply, h, hi]]
    simp [aux_sym_7499, ite_apply, h]
  · rw [Finset.sum_range_succ, Finset.sum_congr rfl (g := fun _ => (ϱ * h_step_25787 : ℝ)) fun i hi => by
      simp [aux_sym_7499, ite_apply, h, Finset.mem_range.1 hi, (Finset.mem_range.1 hi).ne]]
    simp [aux_sym_7499, ite_apply, h, mul_comm]
omit [Fact p.Prime] in
private theorem aux_sym_5591.aux_sym_162 (h : aux_sym_5591 p η l) : 3 ≤ p := le_trans (by norm_num) h.aux_sym_9678
theorem integral_of_zmod_nnreal_lem_2 (h : aux_sym_5591 p η l) {j : ℕ} {ϱ h_step_25787 : ℝ≥0} {γ γ'} (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ')
    {L : aux_sym_1797 → ZMod (p ^ (j + 1))} (hL : AuxNs2909 L) : aux_sym_6129 (aux_sym_92 D η l j ϱ γ L) (aux_sym_92 D η l j h_step_25787 γ' L) =
      ϱ * h_step_25787 * (j * aux_sym_197 η) + ∫ μ, (γ μ * γ' μ : ℝ) ∂measureEnnrealDef p := by
  rw [aux_sym_92, aux_sym_92, (integral_finset_eq_of_zmod_lem (aux_sym_10382 hγ) (aux_sym_10382 hγ') 0 hL).2.2, ← integral_finsetSum _ fun i _ =>
    aux_sym_75 D (aux_sym_10382 hγ i) (aux_sym_10382 hγ' i)]
  simp only [finset_sum_mem_of_nnreal_lem_6]
  rw [integral_add (((integrable_lem_95 D (aux_sym_9561 η l)).const_mul _).const_mul _) (aux_sym_75 D hγ hγ'),
    integral_const_mul, integral_const_mul, D.aux_sym_3515 h.aux_sym_162, h.integral_eq_lem_21.1]

section h_step_10129
variable {j : ℕ} {E : aux_sym_1797 → ZMod (p ^ j)}
private theorem aux_lem_4690 : AuxStruct273 (aux_sym_8376 D η l j) := of_nnreal_lem_153 fun _ => aux_sym_9561 η l
private theorem aux_lem_27818 : AuxStruct273 (AuxStruct245 D η l j) := of_nnreal_lem_153 fun _ => aux_sym_8207 η l
private theorem aux_eq_lem_12547 (hE : AuxNs2909 E) : aux_sym_8376 D η l j E ⊞₂ AuxStruct245 D η l j E = aux_sym_9505 W E := by
  rw [← aux_sym_10185 (D := D) hE, ← aux_eq_lem_6830 η l]
  exact (integral_finset_eq_of_zmod_lem (fun _ => aux_sym_9561 η l) (fun _ => aux_sym_8207 η l) 0 hE).1.symm
private theorem aux_eq_zero_lem_1514 (hE : AuxNs2909 E) : aux_sym_6129 (aux_sym_8376 D η l j E) (AuxStruct245 D η l j E) = 0 := by
  rw [aux_sym_8376, AuxStruct245, (integral_finset_eq_of_zmod_lem (fun _ => aux_sym_9561 η l) (fun _ => aux_sym_8207 η l) 0 hE).2.2]
  refine Finset.sum_eq_zero fun i _ => integral_eq_zero_of_ae (.of_forall fun μ => ?_)
  rcases aux_sym_10579 η l μ with h | h <;> simp [h]
private theorem aux_eq_lem_7304 (h : aux_sym_5591 p η l) (hE : AuxNs2909 E) : aux_sym_2804 (aux_sym_8376 D η l j E) ^ 2 = j * aux_sym_197 η := by
  have sq : ∀ μ, (aux_sym_6937 η l μ * aux_sym_6937 η l μ : ℝ) = aux_sym_6937 η l μ := fun μ => by
    rcases aux_sym_10579 η l μ with h | h <;> simp [h]
  rw [← aux_sym_2604, aux_sym_8376, (integral_finset_eq_of_zmod_lem (fun _ => aux_sym_9561 η l) (fun _ => aux_sym_9561 η l) 0 hE).2.2]
  simp [sq, D.aux_sym_3515 h.aux_sym_162, h.integral_eq_lem_21.1]
private theorem aux_eq_lem_509 (hE : AuxNs2909 E) : aux_sym_6129 (aux_sym_9505 W E) (AuxStruct245 D η l j E) = aux_sym_2804 (AuxStruct245 D η l j E) ^ 2 := by
  have compl := fun _ : ℕ => aux_sym_8207 (p := p) η l
  rw [← aux_sym_2604, ← aux_sym_10185 (D := D) hE, AuxStruct245, (integral_finset_eq_of_zmod_lem (fun _ => aux_lem_24873) compl 0 hE).2.2,
    (integral_finset_eq_of_zmod_lem compl compl 0 hE).2.2]
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (.of_forall fun μ => ?_)
  rcases aux_sym_10579 η l μ with h | h <;> simp [h]
end h_step_10129

section F
variable {j : ℕ} {A A' : aux_sym_6687 W j}
private theorem aux_lem_14538 (hA : AuxStruct273 A) : AuxStruct273 (auxDef_6216 A) := by
  refine ⟨fun g L hL => ?_, fun L hL => ?_⟩ <;> obtain ⟨e, L₁, ind⟩ := of_zmod_lem_65 hL
  · rw [auxDef_6216, aux_sym_5795, aux_sym_7913 g e.1, hA.eqv g _ L₁]
    rfl
  · exact (aux_eq_lem_716 ind (aux_lem_13361 e.1) (aux_sym_9660 e.1) (hA.eqv.aux_sym_35 L₁)).2 (hA.aux_sym_3123 _ L₁)
omit [W.IsDense] in
private theorem aux_eq_lem_1407 {n : ℕ} (h : j ≤ n) (A : aux_sym_6687 W j) : (auxDef_6216 A).up (n + 1) = auxDef_6216 (A.up n) := funext fun L => by
  have e₁ : aux_sym_1611 p 0 ∘ aux_sym_27 p (j + 1) ∘ L = aux_sym_1611 p 0 ∘ L := funext fun ω => eq_of_zmod_lem_174 (by omega) (by omega) _
  have e₂ : aux_sym_5456 p j ∘ aux_sym_27 p (j + 1) ∘ L = aux_sym_27 p j ∘ aux_sym_5456 p n ∘ L := funext fun ω => (eq_of_zmod_lem_232 h _).symm
  simp only [aux_sym_6687.up, auxDef_6216, e₁, e₂]
private theorem of_zmod_lem_264 {L L' : aux_sym_1797 → ZMod (p ^ (j + 1))} (hL : AuxNs2909 (aux_sym_352 L L')) {x y : W.M.F}
    (hx : aux_sym_34 (aux_sym_5456 p j ∘ L) x) (hy : aux_sym_34 (aux_sym_5456 p j ∘ L') y) :
    (aux_sym_9505 W (aux_sym_1611 p 0 ∘ L) ⊞₂ x) ⊞₂ (aux_sym_9505 W (aux_sym_1611 p 0 ∘ L') ⊞₂ y) = aux_sym_9505 W (aux_sym_352 (aux_sym_1611 p 0 ∘ L) (aux_sym_1611 p 0 ∘ L')) ⊞₂ (x ⊞₂ y) ∧
    aux_sym_9505 W (aux_sym_352 (aux_sym_1611 p 0 ∘ L) (aux_sym_1611 p 0 ∘ L')) ⊞₂ (x ⊞₂ y) = (aux_sym_9505 W (aux_sym_352 (aux_sym_1611 p 0 ∘ L) (aux_sym_1611 p 0 ∘ L')) ⊞₂ x) ⊞₂ y ∧
    AuxNs2909 (aux_sym_352 (aux_sym_5456 p j ∘ L) (aux_sym_5456 p j ∘ L')) ∧
    Indep (aux_sym_352 (aux_sym_1611 p 0 ∘ L) (aux_sym_1611 p 0 ∘ L')) (aux_sym_352 (aux_sym_5456 p j ∘ L) (aux_sym_5456 p j ∘ L')) := by
  have all : AuxNs2909 (aux_sym_352 (aux_sym_352 (aux_sym_1611 p 0 ∘ L) (aux_sym_1611 p 0 ∘ L')) (aux_sym_352 (aux_sym_5456 p j ∘ L) (aux_sym_5456 p j ∘ L'))) :=
    (aux_lem_29502 hL ((zmod_bijective_lem_7 j).prodMap (zmod_bijective_lem_7 j))).comp
      (aux_lem_18682 (Equiv.prodProdProdComm _ _ _ _))
  obtain ⟨low, high, ind⟩ := aux_sym_3104.1 all
  obtain ⟨e, e', aux_sym_6283⟩ := aux_sym_3104.1 low
  have hx := hx.mono (aux_sym_10186 _ (aux_sym_5456 p j ∘ L'))
  have hy := hy.mono (aux_sym_2975 (aux_sym_5456 p j ∘ L) _)
  refine ⟨?_, (dist_eq_lem_62 ind (aux_lem_13361 low.1) (aux_sym_9660 low.1) hx hy).2, high, ind⟩
  rw [(aux_sym_9780 aux_sym_6283).1]
  exact (dist_eq_lem_155 ind (aux_lem_13361 e.1) (aux_lem_13361 e'.1) ((aux_sym_9780 (W := W) aux_sym_6283).1 ▸ aux_lem_13361 low.1)
    ((aux_sym_9660 e.1).mono (aux_sym_10186 _ _)) ((aux_sym_9660 e'.1).mono (aux_sym_2975 _ _)) hx hy).2.2
private theorem aux_lem_32161 (hA : Eqv A) (hF : Le A (aux_sym_9505 W)) (hA' : Eqv A') (h : Le A A') : Le (auxDef_6216 A) (auxDef_6216 A') := by
  intro L L' hL
  obtain ⟨κ, hκ⟩ := zmod_eq_lem_19 (p := p) j
  have hS := aux_lem_3356 hL
  have high := fun {M : aux_sym_1797 → ZMod (p ^ (j + 1))} (hM : AuxNs2909 (aux_sym_352 M L')) =>
    aux_sym_3104.1 (aux_lem_18343 hM (aux_lem_21441 j) (aux_lem_21441 j))
  have fix' := hA'.aux_sym_35 (high hL).2.1
  obtain ⟨s₁, s₂, -, -⟩ := of_zmod_lem_264 hS (hA.aux_sym_35 (high hS).1) fix'
  obtain ⟨t₁, -, u, ind⟩ := of_zmod_lem_264 hL (hA.aux_sym_35 (high hL).1) fix'
  have sum := (aux_sym_3104.1 (aux_lem_3356 u)).1
  have fn : auxDef_10189 (fun ω => (aux_sym_5456 p j ∘ L) ω + (aux_sym_5456 p j ∘ L') ω) (aux_sym_352 (aux_sym_5456 p j ∘ L) (aux_sym_5456 p j ∘ L')) :=
    aux_lem_24822 (fun c : _ × _ => c.1 + c.2) _
  have low : aux_sym_9505 W (aux_sym_352 (aux_sym_1611 p 0 ∘ fun ω => L ω + L' ω) (aux_sym_1611 p 0 ∘ L')) = aux_sym_9505 W (aux_sym_352 (aux_sym_1611 p 0 ∘ L) (aux_sym_1611 p 0 ∘ L')) := by
    refine aux_eq_lem_12077 (fun _ _ e => ?_) fun _ _ e => ?_ <;> simp only [Prod.mk.injEq, Function.comp, aux_sym_1907] at e ⊢
    exacts [⟨by rw [e.1, e.2], e.2⟩, ⟨add_right_cancel (e.2 ▸ e.1), e.2⟩]
  have carry := aux_sym_4861 hA hF sum (ind.symm.mono fn fun _ _ e => e) fun c => κ c.1 c.2
  have loc := ind.1
  rw [auxDef_6216, auxDef_6216, auxDef_6216, s₁, s₂, t₁, low, ← h _ _ u, (dist_eq_lem_62 ind (aux_lem_13361 loc) (aux_sym_9660 loc)
    ((hA.aux_sym_35 sum).mono fn) (fix'.mono (aux_sym_2975 _ _))).2, ← carry]
  simp only [Function.comp_def, hκ]
end F

set_option linter.unusedVariables false in
theorem aux_lem_3329 (h : aux_sym_5591 p η l) : aux_sym_8606 D η l 0 fun _ => 0 where
  aux_sym_2841 := ⟨fun g _ _ => aux_sym_9332 g, fun _ _ => aux_sym_610⟩
  unit _ _ _ := rfl
  flat _ _ _ := rfl
  aux_sym_3679 _ _ := aux_sym_10229 (t := 0) (congrArg (· ⊞₂ _) (aux_sym_8059 _).symm)
  mass _ _ := by simp
  aux_sym_3049 _ _ _ := rfl
namespace aux_sym_8606
variable (h : aux_sym_5591 p η l) {j : ℕ} {G : aux_sym_6687 W j} (hG : aux_sym_8606 D η l j G)
include h hG
theorem aux_sym_9005 {E} (hE : AuxNs2909 E) : aux_sym_2804 (G E) ^ 2 = j * aux_sym_197 η := by rw [(hG.aux_sym_3679 E hE).aux_decl_3.2.1, aux_eq_lem_7304 h hE]
theorem aux_sym_292 {E} (hE : AuxNs2909 E) : G E ⊞₂ AuxStruct245 D η l j E = aux_sym_9505 W E ∧ aux_sym_6129 (G E) (AuxStruct245 D η l j E) = 0 := by
  obtain ⟨B, hB⟩ := aux_exists_lem_448 hE
  obtain ⟨aux_sym_2786, -, -, aux_sym_10934, -⟩ := nnreal_of_zmod_lem_9 (D := D) hE hB
  have le := aux_le_lem_7215 (x := G E) aux_sym_2786 (aux_sym_10934 _ fun _ => aux_sym_9561 η l) (aux_sym_10934 _ fun _ => aux_sym_8207 η l)
  change aux_sym_6129 (G E) (AuxStruct245 D η l j E) ≤ aux_sym_6129 (aux_sym_8376 D η l j E) (AuxStruct245 D η l j E) + distNnrealIInfDef _ _ (aux_sym_8376 D η l j E) * _ at le
  rw [hG.aux_sym_3679 E hE, zero_mul, add_zero, aux_eq_zero_lem_1514 hE] at le
  have top := aux_eq_lem_15214 (aux_sym_8376 D η l j E) (AuxStruct245 D η l j E)
  rw [aux_eq_lem_12547 hE, aux_eq_zero_lem_1514 hE, aux_eq_lem_7304 h hE] at top
  have sq := dist_lem (aux_sym_9505 W E) (G E ⊞₂ AuxStruct245 D η l j E)
  rw [aux_eq_lem_5648 hE (hG.aux_sym_2841.eqv.aux_sym_35 hE) (aux_lem_27818.eqv.aux_sym_35 hE), aux_eq_lem_15214, hG.aux_sym_9005 h hE, hG.mass E hE, aux_eq_lem_509 hE,
    top] at sq
  have nonneg := sq_nonneg (dist (aux_sym_9505 W E) (G E ⊞₂ AuxStruct245 D η l j E))
  exact ⟨(dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))).symm, by linarith⟩
theorem aux_sym_10656 : Le G (aux_sym_9505 W) :=
  aux_lem_33379 (aux_lem_17272 hG.aux_sym_2841 hG.aux_sym_2841.eqv aux_lem_27818.eqv hG.flat) (fun _ _ => rfl) fun _ hE => (hG.aux_sym_292 h hE).1
theorem zmod_lt_lem_8 {n : ℕ} (hn : j ≤ n) : AuxStruct273 (G.up n) ∧ Le (G.up n) (G.up n) ∧ Le (G.up n) (aux_sym_9505 W) ∧
    (∀ (β : (ZMod (p ^ n))ˣ) E, AuxNs2909 E → G.up n (fun ω => β * E ω) = G.up n E) ∧
    (∀ E, AuxNs2909 E → aux_sym_6129 (aux_sym_9505 W E) (G.up n E) = j * aux_sym_197 η) ∧
    ∀ E, AuxNs2909 E → aux_sym_7087 (aux_sym_6141 W n E) (G.up n E) (nnreal_aux_3 D n (fun i => if i < j then aux_sym_6937 η l else 0) E) := by
  have low := fun {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) => hE.comp (zmod_lem_146 hn)
  refine ⟨aux_lem_20412 hG.aux_sym_2841 (zmod_lem_146 hn), aux_lem_6171 hG.flat (zmod_lem_146 hn) (aux_sym_3771 hn), fun E E' hE => ?_,
    fun β E hE => ?_, fun E hE => ?_, fun E hE => ?_⟩
  · obtain ⟨u, -, ind⟩ := aux_sym_3104.1 hE
    have := aux_sym_4861 hG.aux_sym_2841.eqv (hG.aux_sym_10656 h) (low u) (ind.mono (aux_lem_24822 _ _) fun _ _ e => e) (aux_sym_27 p j)
    rw [aux_sym_7494, aux_sym_7494 (G.up n E)]
    simpa only [aux_sym_6687.up, Function.comp_def, aux_sym_3771 hn] using this
  · obtain ⟨β', hβ⟩ := of_zmod_lem_94 hn β.isUnit
    simpa only [aux_sym_6687.up, Function.comp_def, aux_sym_6601 hn, hβ] using hG.unit β' _ (low hE)
  · obtain ⟨B, hB⟩ := aux_exists_lem_448 hE
    obtain ⟨B₁, B₂, split, h₁, h₂⟩ := finset_exists_lem_4 hE hB (Finset.range_subset_range.2 hn)
    obtain ⟨u, u', ind⟩ := aux_sym_3104.1 (finset_lem_33 hE (Finset.range_subset_range.2 hn))
    have fix : aux_sym_34 (aux_sym_7883 p (Finset.range j) E) (G.up n E) := (hG.aux_sym_2841.eqv.aux_sym_35 (low hE)).mono
      (aux_lem_27010 fun _ _ e => (aux_sym_10264 hn).2 (by simpa using e))
    rw [← hB.top, split.aux_sym_1207.1, h₁.top, h₂.top, aux_sym_7494, aux_eq_lem_10659 ind.symm (aux_lem_13361 u'.1) (aux_sym_9660 u'.1)
      (aux_sym_9660 u.1) fix, ← aux_sym_8835 hn, hG.mass _ (low hE)]
  · rw [← lt_of_zmod_nnreal_lem_3 hn (fun _ => aux_sym_9561 η l) hE]
    exact aux_lem_20880 hn hE (hG.aux_sym_2841.eqv.aux_sym_35 (low hE)) (aux_lem_4690.eqv.aux_sym_35 (low hE)) (hG.aux_sym_3679 _ (low hE))
theorem aux_sym_7143 : AuxStruct273 (auxDef_6216 G) := aux_lem_14538 hG.aux_sym_2841
theorem aux_sym_5057 {L} (hL : AuxNs2909 L) : auxDef_6216 G L ⊞₂ aux_sym_7783 D η l j L = aux_sym_9505 W L := by
  obtain ⟨e, L₁, ind⟩ := of_zmod_lem_65 hL
  rw [auxDef_6216, aux_sym_7783, ← (dist_eq_lem_62 ind (aux_lem_13361 e.1) (aux_sym_9660 e.1) (hG.aux_sym_2841.eqv.aux_sym_35 L₁) (aux_lem_27818.eqv.aux_sym_35 L₁)).2,
    (hG.aux_sym_292 h L₁).1, of_zmod_lem_167 hL]
theorem log_eq_lem_108 {L} (hL : AuxNs2909 L) : aux_sym_6129 (aux_sym_9505 W L) (auxDef_6216 G L) = Real.log p + j * aux_sym_197 η ∧
    aux_sym_2804 (auxDef_6216 G L) ^ 2 = Real.log p + j * aux_sym_197 η := by
  obtain ⟨e, L₁, ind⟩ := of_zmod_lem_65 hL
  have prod := fun {y : W.M.F} (hy : aux_sym_34 (aux_sym_5456 p j ∘ L) y) =>
    (eq_of_nnreal_lem_205 ind (aux_lem_13361 e.1) (aux_sym_9660 e.1) hy (hG.aux_sym_2841.eqv.aux_sym_35 L₁) 1 1).1
  simp only [one_smul, NNReal.coe_one, one_mul, aux_eq_lem_12804 e.1, e.H, ZMod.card] at prod
  rw [of_zmod_lem_167 hL, ← aux_sym_2604, auxDef_6216, prod (aux_sym_9660 L₁.1), prod (hG.aux_sym_2841.eqv.aux_sym_35 L₁), hG.mass _ L₁, aux_sym_2604,
    hG.aux_sym_9005 h L₁]
  exact ⟨rfl, rfl⟩
theorem aux_lem_22668 (β : (ZMod (p ^ (j + 1)))ˣ) {L} (hL : AuxNs2909 L) : auxDef_6216 G (fun ω => β * L ω) = auxDef_6216 G L := by
  obtain ⟨e, L₁, ind⟩ := of_zmod_lem_65 hL
  obtain ⟨κ, hκ⟩ := zmod_eq_lem_162 j (β : ZMod (p ^ (j + 1)))
  obtain ⟨β', hβ⟩ := of_zmod_lem_94 j.le_succ β.isUnit
  obtain ⟨u, aux_sym_6283⟩ := ind.symm.aux_sym_4519 L₁ fun _ => β'.mulLeft
  have low : aux_sym_9505 W (aux_sym_1611 p 0 ∘ fun ω => (β : ZMod (p ^ (j + 1))) * L ω) = aux_sym_9505 W (aux_sym_1611 p 0 ∘ L) := by
    refine aux_eq_lem_12077 (fun _ _ e => ?_) fun _ _ e => ?_ <;> simp only [Function.comp, aux_sym_2518] at e ⊢
    exacts [by rw [e], mul_left_cancel₀ ((aux_sym_8872 _).1 β.isUnit) e]
  have carry := aux_sym_4861 hG.aux_sym_2841.eqv (hG.aux_sym_10656 h) u aux_sym_6283 κ
  rw [auxDef_6216, auxDef_6216, low, ← hG.unit β' _ L₁]
  simpa only [Function.comp_def, hκ, ← hβ, Units.mulLeft_apply] using carry
theorem aux_sym_8879 : Le (auxDef_6216 G) (auxDef_6216 G) := aux_lem_32161 hG.aux_sym_2841.eqv (hG.aux_sym_10656 h) hG.aux_sym_2841.eqv hG.flat
theorem aux_sym_3726 : Le (auxDef_6216 G) (aux_sym_9505 W) :=
  aux_lem_33379 (aux_lem_32161 hG.aux_sym_2841.eqv (hG.aux_sym_10656 h) aux_lem_13833 (hG.aux_sym_10656 h)) (fun _ _ => rfl) fun _ hL => (of_zmod_lem_167 hL).symm
theorem aux_sym_2203 {L L' : aux_sym_1797 → ZMod (p ^ (j + 1))} (hL : AuxNs2909 (aux_sym_352 L L')) :
    auxDef_6216 G (fun ω => L ω + p * L' ω) ⊞₂ G.up (j + 1) L' = auxDef_6216 G L ⊞₂ G.up (j + 1) L' := by
  obtain ⟨u, -, h_step_11791⟩ := aux_sym_3104.1 hL
  obtain ⟨e, L₁, ind⟩ := of_zmod_lem_65 u
  have high := aux_lem_18343 hL (aux_lem_21441 j) (zmod_lem_146 j.le_succ)
  obtain ⟨-, low, aux_sym_6283⟩ := aux_sym_3104.1 high
  have h_step_9126 : Indep (aux_sym_1611 p 0 ∘ L) (aux_sym_352 (aux_sym_5456 p j ∘ L) (aux_sym_27 p j ∘ L')) :=
    ((h_step_11791.symm.mono (aux_lem_24822 (aux_sym_27 p j) L') (aux_lem_24822 (fun x => (aux_sym_1611 p 0 x, aux_sym_5456 p j x)) L)).aux_lem_58 ind).2.mono
      (fun _ _ e => e) fun _ _ e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  have cancel := fun {y : W.M.F} hy => (dist_eq_lem_62 (y := y) h_step_9126 (aux_lem_13361 e.1) (aux_sym_9660 e.1) hy
    ((hG.aux_sym_2841.eqv.aux_sym_35 low).mono (aux_sym_2975 _ _))).2
  have shift : auxDef_6216 G (fun ω => L ω + p * L' ω) =
      aux_sym_9505 W (aux_sym_1611 p 0 ∘ L) ⊞₂ G fun ω => (aux_sym_5456 p j ∘ L) ω + (aux_sym_27 p j ∘ L') ω := by
    simp only [auxDef_6216, Function.comp_def, ← aux_sym_4322, aux_sym_2557]
  rw [shift, auxDef_6216, aux_sym_6687.up, ← cancel ((hG.aux_sym_2841.eqv.aux_sym_35 L₁).mono (aux_sym_10186 _ _)), ← hG.flat _ _ high,
    cancel ((hG.aux_sym_2841.eqv.aux_sym_35 (aux_sym_3104.1 (aux_lem_3356 high)).1).mono (aux_lem_24822 (fun c : _ × _ => c.1 + c.2) _))]
omit h hG in
private theorem aux_lem_25536 : AuxStruct273 (aux_sym_7783 D η l j) := aux_lem_20412 aux_lem_27818 (aux_lem_21441 j)
theorem nnreal_eq_zero_lem_8 {L} (hL : AuxNs2909 L) : aux_sym_6129 (auxDef_6216 G L) (G.up (j + 1) L) = j * aux_sym_197 η ∧
    aux_sym_6129 (aux_sym_7783 D η l j L) (G.up (j + 1) L) = 0 ∧
    ∀ a b : ℝ≥0, AuxNs3846 (a • auxDef_6216 G L ⊞₂ b • G.up (j + 1) L) := by
  obtain ⟨aux_sym_2841, flat, le, -, mass, -⟩ := hG.zmod_lt_lem_8 h j.le_succ
  have fix := (hG.aux_sym_7143 h).eqv.aux_sym_35 hL
  have aux_sym_10901 := (aux_lem_25536 (D := D) (η := η) (l := l)).eqv.aux_sym_35 hL
  have h₂ := le_of_nnreal_lem_94 aux_sym_2841 (ϱ := 1) (by simpa only [one_smul] using le) hL.1 (f := id) hL fix (aux_lem_31052 hG.aux_sym_3049 hL)
  rw [Function.id_comp, zero_mul, sub_zero, aux_sym_6687.up, hG.aux_sym_9005 h (hL.comp (zmod_lem_146 j.le_succ))] at h₂
  have h₀ := aux_le_lem_4315 aux_sym_2841 flat hL (aux_sym_10901.aux_lem_32935 hL.1)
  have h₁ := aux_lem_27896 (G.up (j + 1) L) (auxDef_6216 G L) (aux_sym_7783 D η l j L)
  rw [hG.aux_sym_5057 h hL, aux_sym_876 _ (aux_sym_9505 W L), mass L hL] at h₁
  have e₁ : aux_sym_6129 (G.up (j + 1) L) (auxDef_6216 G L) = j * aux_sym_197 η := by linarith
  have e₂ : aux_sym_6129 (G.up (j + 1) L) (aux_sym_7783 D η l j L) = 0 := by linarith
  refine ⟨(aux_sym_876 _ _).trans e₁, (aux_sym_876 _ _).trans e₂, fun a b => ?_⟩
  obtain ⟨B, hB⟩ := aux_exists_lem_448 hL
  obtain ⟨aux_sym_2786, aux_sym_3123, on, aux_sym_10934⟩ := aux_sym_158 ⟨(hG.aux_sym_7143 h).aux_sym_3123 L hL, fix.on hB.ge⟩ ⟨aux_lem_25536.aux_sym_3123 L hL, aux_sym_10901.on hB.ge⟩
    ((hG.aux_sym_5057 h hL).trans hB.top.symm)
  have aux_sym_4773 := (aux_sym_10934 _ ((aux_sym_2841.eqv.aux_sym_35 hL).on hB.ge)).2 (by rw [hB.top, aux_sym_876, mass L hL, e₁, e₂, add_zero])
  rw [aux_sym_7494]
  exact (of_nnreal_lem_262 aux_sym_2786 ⟨(hG.aux_sym_7143 h).aux_sym_3123 L hL, fix.aux_sym_6757 hL.1⟩ ⟨aux_sym_3123, on.aux_sym_6757⟩ ((aux_sym_2841.aux_sym_3123 L hL).smul b)
    ((aux_sym_2786.aux_sym_6701 _).2 (aux_sym_5591.smul ((aux_sym_2786.aux_sym_6701 _).1 aux_sym_4773) b)) a).1
theorem aux_lem_32039 : AuxStruct273 (aux_sym_7783 D η l j) := aux_lem_25536
theorem aux_lem_12730 {L} (hL : AuxNs2909 L) : aux_sym_7087 (aux_sym_6141 W (j + 1) L) (auxDef_6216 G L) (aux_sym_92 D η l j 1 1 L) ∧
    aux_sym_7087 (aux_sym_6141 W (j + 1) L) (G.up (j + 1) L) (aux_sym_92 D η l j 1 0 L) := by
  obtain ⟨e, L₁, ind⟩ := of_zmod_lem_65 hL
  constructor
  · have first : aux_sym_7499 η l j 1 1 0 = 1 := by
      refine Eq.trans ?_ (aux_eq_lem_6830 η l)
      rcases j with _ | j <;> simp [aux_sym_7499, add_comm]
    have aux_sym_5108 : nnreal_aux_3 D j (fun i => aux_sym_7499 η l j 1 1 (i + 1)) (aux_sym_5456 p j ∘ L) = aux_sym_8376 D η l j (aux_sym_5456 p j ∘ L) := by
      refine aux_eq_lem_11186 fun i hi => congrArg (D.aux_sym_2265 · _) ?_
      rcases (Nat.succ_le_of_lt (Finset.mem_range.1 hi)).lt_or_eq with hj | hj
      · simp [aux_sym_7499, hj, hj.ne]
      · simp [aux_sym_7499, ← hj]
    rw [aux_sym_92, of_zmod_nnreal_lem_37 (aux_sym_10382 aux_lem_24873) hL, first, aux_sym_5108, D.one _ e, (nnreal_eq_of_zmod_lem_2 hL).1]
    exact aux_lem_14911 ind (aux_lem_13361 e.1) (aux_sym_9660 e.1) (of_zmod_lem_220 L₁) (hG.aux_sym_2841.eqv.aux_sym_35 L₁) (aux_lem_4690.eqv.aux_sym_35 L₁) j
      (hG.aux_sym_3679 _ L₁)
  · have aux_sym_8338 : aux_sym_7499 η l j 1 0 = fun i => if i < j then aux_sym_6937 η l else 0 := funext fun i => by simp [aux_sym_7499]
    rw [aux_sym_92, aux_sym_8338]
    exact (hG.zmod_lt_lem_8 h j.le_succ).2.2.2.2.2 L hL
set_option linter.unusedVariables false in
theorem aux_lem_17071 {G' : aux_sym_6687 W (j + 1)} (hG' : AuxStruct273 G') (hF : Le G' (aux_sym_9505 W)) (h₁ : Le (G.up (j + 1)) G')
    (h₂ : Le G' (auxDef_6216 G)) : Le (G'.up (j + 2)) (auxDef_6216 G') := by
  obtain ⟨aux_sym_2841, -, le, -⟩ := hG.zmod_lt_lem_8 h j.le_succ
  have up : Le (G'.up (j + 2)) ((auxDef_6216 G).up (j + 2)) :=
    aux_lem_6171 h₂ (zmod_lem_146 (j + 1).le_succ) (aux_sym_3771 (j + 1).le_succ)
  rw [aux_eq_lem_1407 j.le_succ] at up
  exact Le.trans (hG'.eqv.comp (zmod_lem_146 (j + 1).le_succ)) (aux_lem_14538 aux_sym_2841) (aux_lem_14538 hG').eqv up
    (aux_lem_32161 aux_sym_2841.eqv le hG'.eqv h₁)
end aux_sym_8606

end aux_sym_4249.aux_sym_1256
