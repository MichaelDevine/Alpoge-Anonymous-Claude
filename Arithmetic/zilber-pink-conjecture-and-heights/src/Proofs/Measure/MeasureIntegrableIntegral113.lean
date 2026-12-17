module

public import Proofs.Measure.MeasureZmodPrime183
public import Proofs.Measure.MeasureFilterDist21
import Proofs.ZMod.ZmodPrimeNnreal25

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_788
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_788 (aux_lem_21342)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_788
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_4366
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_4366 (aux_lem_24856)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_4366
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Indep
export _root_.aux_sym_4249.aux_sym_1256.Indep (aux_sym_4519)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Indep
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_5666
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_5666 (add)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_5666
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Le
export _root_.aux_sym_4249.aux_sym_1256.Le (trans)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Le
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (AuxNs1285 aux_eq_lem_716 dist_eq_lem_62 dist_eq_lem_155 aux_eq_zero_lem_338 aux_sym_7087)
export _root_.aux_sym_4249.aux_sym_1256 (AuxNs3858 aux_lem_21441 zmod_lem_146 zmod_bijective_lem_7 aux_sym_158 aux_lem_5172)
export _root_.aux_sym_4249.aux_sym_1256 (aux_sym_1611 aux_sym_10377 eq_of_zmod_lem_174 aux_sym_1907 aux_sym_2518 aux_lem_13833)
export _root_.aux_sym_4249.aux_sym_1256 (eq_of_finset_lem_52 aux_sym_5456 zmod_eq_lem_19 aux_sym_2557 zmod_eq_lem_162 aux_le_lem_4315)
export _root_.aux_sym_4249.aux_sym_1256 (aux_sym_8872 of_zmod_lem_94 aux_lem_24499 aux_le_lem_9550 aux_sym_10229 le_of_nnreal_lem_94)
export _root_.aux_sym_4249.aux_sym_1256 (aux_sym_27 aux_sym_3771 aux_sym_6601 aux_sym_7056 eq_of_zmod_lem_193 aux_sym_4322)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs6681
export _root_.aux_sym_4249.aux_sym_1256.AuxNs6681 (aux_sym_90)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs6681
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_7087
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_7087 (aux_sym_3123)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_7087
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
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p}

abbrev aux_sym_6687 (W : zmodPrimeDef_17 p) (j : ℕ) : Type := (aux_sym_1797 → ZMod (p ^ j)) → W.M.F
def aux_sym_6141 (W : zmodPrimeDef_17 p) (j : ℕ) : aux_sym_6687 W j := fun E => aux_sym_4518 (Finset.range j) fun i => aux_sym_9505 W (aux_sym_27 p i ∘
    E)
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
  (if i < j then ϱ • aux_sym_6937 η l else 0) + (if i = 0 then γ * (1 - aux_sym_6937 η l) else 0) + if i = j then γ
      * aux_sym_6937 η l else 0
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
  Finset.range_mono (Finset.mem_range.1 h).le
private theorem aux_sym_9578 {j i : ℕ} {E : aux_sym_1797 → ZMod (p ^ j)} (hE : AuxNs2909 E) (hi : i < j) {γ : ℝ → ℝ≥0}
    (hγ : aux_sym_5666 p γ) : aux_sym_34 (aux_sym_1611 p i ∘ E) (D.aux_sym_2265 γ (aux_sym_1611 p i ∘ E)) :=
  (D.eqv γ hγ).aux_sym_35 (aux_sym_1928 hE hi)
private theorem of_zmod_lem_220 {j : ℕ} {E : aux_sym_1797 → ZMod (p ^ j)} (hE : AuxNs2909 E) : aux_sym_34 E (aux_sym_6141 W j E) :=
  (aux_lem_5172 E).1.aux_sym_4518 fun i _ ↦ (aux_sym_9660 (hE.1.comp _)).mono fun _ _ e ↦ congrArg (aux_sym_27 p i) e
theorem nnreal_of_zmod_lem_9 {j : ℕ} {B : aux_sym_788} {E : aux_sym_1797 → ZMod (p ^ j)} (hE : AuxNs2909 E) (hB : B.Is E) :
    aux_sym_6440.aux_sym_9799 (aux_sym_6141 W j E) (finsetDef_338 W j B E) ∧ (AuxNs3846 (aux_sym_6141 W j E) ∧ aux_sym_34 E (aux_sym_6141 W j E)) ∧
      (AuxNs3846 (finsetDef_338 W j B E) ∧ B.aux_sym_7508 (finsetDef_338 W j B E)) ∧
      (∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, aux_sym_5666 p (γ i)) → aux_sym_6440.AuxNs5301 (aux_sym_6141 W j E) (finsetDef_338 W j B E) (nnreal_aux_3 D j
          γ E)) ∧
      ∀ y, B.aux_sym_10349 W y → aux_sym_6440.AuxNs5301 (aux_sym_6141 W j E) (finsetDef_338 W j B E) y := by
  have aux_sym_8744 := fun i (hi : i ∈ Finset.range j) ↦ eq_zero_of_finset_lem_38 (W := W) hE hB (aux_sym_2659 hi)
    (aux_sym_8835 (Finset.mem_range.1 hi).le) (congrArg (· ⊞₂ B.aux_sym_191 W) (finset_eq_lem_143 (Finset.mem_range.1
        hi).le))
  have pc := fun i hi ↦ aux_sym_5697 (aux_sym_8744 i hi).1
  have pm := fun i hi s (hs : s ⊆ Finset.range j) ↦ mem_of_finset_lem_115 hE (pc i hi)
    (fun k hk ↦ (aux_sym_8744 i hi).2.2.2.1 k hk _ (aux_sym_9660 (hE.1.comp (aux_sym_1611 p k)))) hs
  obtain ⟨o, aux_sym_10766, h_step_18419, bp⟩ := eq_zero_of_finset_lem_39 (Finset.range j) (fun i hi ↦ (aux_sym_8744 i hi).1)
    (fun i hi l hl ↦ ⟨by rw [aux_sym_8835 (Finset.mem_range.1 hl).le]; exact pm i hi _ (aux_sym_2659 hl),
      (pc i hi).box _
        (by rw [finset_eq_lem_143 (Finset.mem_range.1 hl).le]; exact pm i hi _ Finset.sdiff_subset) _
        (aux_sym_8744 i hi).2.2.2.2.1⟩)
    (fun i hi ↦ (aux_sym_8744 i hi).2.1) fun i hi ↦ (aux_sym_8744 i hi).2.2.1
  refine ⟨o, ⟨aux_sym_10766, of_zmod_lem_220 hE⟩, ⟨h_step_18419, (aux_sym_6925 B).1.aux_sym_4518 fun i _ ↦ (aux_sym_6925 B).1.box _
    (((aux_sym_9660 (hE.1.comp fun x : ZMod (p ^ j) ↦ x.val / p ^ i)).mono fun _ _ e ↦
        by simp [e]).on
      hB.ge) _ B.aux_lem_7423.2⟩, fun γ hγ ↦ (aux_sym_6440.aux_sym_9799.aux_sym_6701 o _).2 (bp _ fun i hi ↦ (pc i hi).aux_sym_4518
          fun k hk ↦
    (aux_sym_8744 i hi).2.2.2.1 k (Finset.mem_range.1 hk) _ (aux_sym_9578 hE (Finset.mem_range.1 hk) (hγ k))),
    fun y hy ↦ (aux_sym_6440.aux_sym_9799.aux_sym_6701 o _).2 (bp _ fun i hi ↦ (aux_sym_8744 i hi).2.2.2.2.2 y hy)⟩
theorem aux_lem_3171 (j : ℕ) : Eqv (aux_sym_6141 W j) := by
  intro g E hE
  simp only [aux_sym_6141, eq_of_finset_lem_52]
  exact aux_eq_lem_11186 fun i _ ↦ aux_sym_7913 g (hE.1.comp _)
private theorem of_zmod_lem_65 {j : ℕ} {L : aux_sym_1797 → ZMod (p ^ (j + 1))} (hL : AuxNs2909 L) :
    AuxNs2909 (aux_sym_1611 p 0 ∘ L) ∧ AuxNs2909 (aux_sym_5456 p j ∘ L) ∧ Indep (aux_sym_1611 p 0 ∘ L) (aux_sym_5456 p j ∘ L) :=
  aux_sym_3104.1 (aux_lem_29502 hL (zmod_bijective_lem_7 j))
omit [W.IsDense] in
private theorem finset_eq_of_zmod_lem_4 {i j : ℕ} (hi : i ≤ j) (L : aux_sym_1797 → ZMod (p ^ (j + 1))) :
    aux_sym_9505 W (aux_sym_27 p i ∘ aux_sym_5456 p j ∘ L) = aux_sym_9505 W (aux_sym_7883 p (Finset.Ico 1 (i + 1)) L) := by
  refine aux_eq_lem_12077 (aux_lem_27010 fun ω ω' h ↦ (aux_sym_10264 hi).2 fun l hl ↦ by
    simpa [aux_sym_10377] using h (l + 1) (by simp; omega)) (aux_iff_lem_352.2 fun ω ω' h k hk ↦ ?_)
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by simp at hk; omega⟩
  simpa [aux_sym_10377] using (aux_sym_10264 hi).1 h l (by simp at hk; omega)
omit [W.IsDense] in
private theorem aux_sym_1454 {i j : ℕ} (hi : i ≤ j) {L : aux_sym_1797 → ZMod (p ^ (j + 1))} (hL : AuxNs2909 L) :
    aux_sym_9505 W (aux_sym_27 p (i + 1) ∘ L) = aux_sym_9505 W (aux_sym_1611 p 0 ∘ L) ⊞₂ aux_sym_9505 W (aux_sym_27 p i ∘ aux_sym_5456 p j ∘ L) := by
  rw [finset_eq_of_zmod_lem_4 hi, aux_sym_8835 (by omega : i + 1 ≤ j + 1), ← eq_of_finset_lem_211 (s := Finset.Ico
      1 (i + 1)) hL
    (by simp) fun x ↦ by simp; omega, show Finset.range (i + 1) = insert 0 (Finset.Ico 1 (i + 1))
        by ext; simp; omega]
omit [W.IsDense] in
private theorem of_zmod_lem_167 {j : ℕ} {L : aux_sym_1797 → ZMod (p ^ (j + 1))} (hL : AuxNs2909 L) :
    aux_sym_9505 W L = aux_sym_9505 W (aux_sym_1611 p 0 ∘ L) ⊞₂ aux_sym_9505 W (aux_sym_5456 p j ∘ L) := by
  simpa [eq_of_zmod_lem_193, Function.comp_def] using aux_sym_1454 le_rfl hL
theorem nnreal_eq_of_zmod_lem_2 {j : ℕ} {L : aux_sym_1797 → ZMod (p ^ (j + 1))} (hL : AuxNs2909 L) :
    aux_sym_6141 W (j + 1) L = (j : ℝ≥0) • aux_sym_9505 W (aux_sym_1611 p 0 ∘ L) ⊞₂ aux_sym_6141 W j (aux_sym_5456 p j ∘ L) ∧
    aux_sym_6141 W (j + 1) L = aux_sym_6141 W j (aux_sym_27 p j ∘ L) ⊞₂ aux_sym_9505 W (aux_sym_27 p j ∘ L) := by
  obtain ⟨𝒦, h_step_11735, hd⟩ := aux_lt_lem_911 (W := W) hL
  have m := fun s (hs : s ⊆ Finset.range (j + 1)) ↦ mem_of_finset_lem_115 hL (aux_lem_24856 h_step_11735) hd hs
  have hr : ∀ i ≤ j + 1, aux_sym_9505 W (aux_sym_27 p i ∘ L) ∈ 𝒦 := fun i hi ↦ by
    rw [aux_sym_8835 hi]; exact m _ fun x ↦ by simp; omega
  unfold aux_sym_6141
  refine ⟨?_, ?_⟩
  · rw [finset_eq_lem_29 h_step_11735 fun i hi ↦ hr i hi.le, aux_sym_8835 (Nat.zero_le _), Finset.range_zero,
      aux_eq_zero_lem_1573, aux_sym_3680, aux_eq_lem_11186 fun i hi ↦ aux_sym_1454 (Finset.mem_range.1 hi).le hL,
      aux_sym_8544 h_step_11735 (fun _ _ ↦ hd 0 (by omega)) fun i hi ↦ by
        rw [finset_eq_of_zmod_lem_4 (Finset.mem_range.1 hi).le]; exact m _ fun x ↦ by simp at hi ⊢; omega,
      nnreal_card_eq_of_finset_lem h_step_11735 (hd 0 (by omega)), Finset.card_range]
  · rw [finset_eq_lem_73 h_step_11735 fun i hi ↦ hr i hi.le]
    exact congrArg (· ⊞₂ _) (aux_eq_lem_11186 fun i hi ↦ congrArg (aux_sym_9505 W)
      (funext fun ω ↦ (aux_sym_7056 (Finset.mem_range.1 hi).le (Nat.le_succ j) (L ω)).symm))
private theorem lt_of_zmod_lem_7 (D : AuxNs413 W) {j : ℕ} {E : aux_sym_1797 → ZMod (p ^ j)} (hE : AuxNs2909 E) :
    ∃ 𝒦 : Set W.M.F, AuxNs938 𝒦 ∧ (∀ γ, aux_sym_5666 p γ → ∀ i < j, D.aux_sym_2265 γ (aux_sym_1611 p i ∘ E) ∈ 𝒦) ∧ ∀ x
        ∈ 𝒦, AuxNs3846 x := by
  obtain ⟨𝒦, h_step_11735, hb, hN, -⟩ := D.flat (σ := Fin j) (E := fun i ↦ aux_sym_1611 p i ∘ E) (aux_sym_8692 hE)
  exact ⟨𝒦, h_step_11735, fun γ hγ i hi ↦ hb γ ⟨i, hi⟩ hγ, fun x hx ↦ (hN x hx).1⟩
theorem of_nnreal_lem_153 {j : ℕ} {γ : ℕ → ℝ → ℝ≥0} (h : ∀ i, aux_sym_5666 p (γ i)) : AuxStruct273 (nnreal_aux_3 D j γ) := by
  refine ⟨fun g E hE ↦ ?_, fun E hE ↦ ?_⟩
  · simp only [nnreal_aux_3, eq_of_finset_lem_52]
    exact aux_eq_lem_11186 fun i hi ↦ D.eqv _ (h i) g _ (aux_sym_1928 hE (Finset.mem_range.1 hi))
  · obtain ⟨𝒦, h_step_11735, hb, hN⟩ := lt_of_zmod_lem_7 D hE
    exact hN _ ((aux_sym_4366.aux_lem_24856 h_step_11735).aux_sym_4518 fun i hi ↦ hb _ (h i) i (Finset.mem_range.1 hi))
theorem integral_finset_eq_of_zmod_lem {j : ℕ} {γ γ' : ℕ → ℝ → ℝ≥0} (h : ∀ i, aux_sym_5666 p (γ i)) (h' : ∀ i, aux_sym_5666 p (γ'
    i)) (c : ℝ≥0)
    {E : aux_sym_1797 → ZMod (p ^ j)} (hE : AuxNs2909 E) : nnreal_aux_3 D j (γ + γ') E = nnreal_aux_3 D j γ E ⊞₂ nnreal_aux_3 D j γ'
        E ∧
      nnreal_aux_3 D j (c • γ) E = c • nnreal_aux_3 D j γ E ∧
      aux_sym_6129 (nnreal_aux_3 D j γ E) (nnreal_aux_3 D j γ' E) = ∑ i ∈ Finset.range j, ∫ μ, (γ i μ * γ' i μ : ℝ)
               ∂D.m := by
  obtain ⟨𝒦, h_step_11735, hb, -⟩ := lt_of_zmod_lem_7 D hE
  have m := fun {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, aux_sym_5666 p (γ i)) i (hi : i ∈ Finset.range j) ↦
    hb _ (hγ i) i (Finset.mem_range.1 hi)
  have u := fun i (hi : i ∈ Finset.range j) ↦ aux_sym_1928 hE (Finset.mem_range.1 hi)
  unfold nnreal_aux_3
  refine ⟨(aux_eq_lem_11186 fun i hi ↦ D.add (h i) (h' i) (u i hi)).trans (aux_sym_8544 h_step_11735 (m h) (m h')),
    (aux_eq_lem_11186 fun i hi ↦ D.smul (h i) (u i hi) c).trans (aux_sym_670 _ _ _).symm, ?_⟩
  rw [sum_eq_lem_800 h_step_11735 ((aux_lem_24856 h_step_11735).aux_sym_4518 (m h)) (m h')]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [aux_sym_876, sum_eq_lem_800 h_step_11735 (m h' k hk) (m h), Finset.sum_eq_single k (fun i hi hik ↦
    aux_eq_zero_lem_338 (aux_lem_14351 hE (Finset.mem_range.1 hk) (Finset.mem_range.1 hi) (Ne.symm hik))
      ((D.aux_sym_2841 (h' k)).aux_sym_3123 _ (u k hk)) (aux_sym_9578 hE (Finset.mem_range.1 hk) (h' k))
      (aux_sym_9578 hE (Finset.mem_range.1 hi) (h i))) (absurd hk), aux_sym_876]
  exact D.aux_sym_4277 (h k) (h' k) (u k hk)
theorem aux_sym_10185 {j : ℕ} {E : aux_sym_1797 → ZMod (p ^ j)} (hE : AuxNs2909 E) : nnreal_aux_3 D j (fun _ => 1) E = aux_sym_9505 W
    E := by
  obtain ⟨𝒦, h_step_11735, hb, -⟩ := lt_of_zmod_lem_7 D hE
  have hd : ∀ i < j, aux_sym_9505 W (aux_sym_1611 p i ∘ E) ∈ 𝒦 := fun i hi ↦ D.one _ (aux_sym_1928 hE hi) ▸ hb 1
      (aux_sym_5666.const 1) i hi
  rw [finset_eq_lem_169, eq_of_finset_lem_42 hE h_step_11735 hd subset_rfl]
  exact aux_eq_lem_11186 fun i hi ↦ D.one _ (aux_sym_1928 hE (Finset.mem_range.1 hi))
theorem lt_of_zmod_nnreal_lem_3 {j n : ℕ} (h : j ≤ n) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, aux_sym_5666 p (γ i)) {E : aux_sym_1797 → ZMod
    (p ^ n)}
    (hE : AuxNs2909 E) : (nnreal_aux_3 D j γ).up n E = nnreal_aux_3 D n (fun i => if i < j then γ i else 0) E := by
  obtain ⟨𝒦, h_step_11735, hb, -⟩ := lt_of_zmod_lem_7 D hE
  unfold aux_sym_6687.up nnreal_aux_3
  rw [finset_eq_lem_12 h_step_11735 h
    (fun i hi ↦ hb _ (by simp [hi, hγ i]) i (hi.trans_le h)) fun i hi aux_sym_7472 ↦ by
      simp [not_lt.2 hi, D.aux_sym_256 (aux_sym_1928 hE aux_sym_7472)]]
  exact aux_eq_lem_11186 fun i hi ↦ by
    simp [Finset.mem_range.1 hi, Function.comp_def, eq_of_zmod_lem_174 (Finset.mem_range.1 hi) h]
private theorem of_zmod_nnreal_lem_37 {j : ℕ} {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, aux_sym_5666 p (γ i)) {L : aux_sym_1797 → ZMod (p
    ^ (j + 1))}
    (hL : AuxNs2909 L) : nnreal_aux_3 D (j + 1) γ L =
      D.aux_sym_2265 (γ 0) (aux_sym_1611 p 0 ∘ L) ⊞₂ nnreal_aux_3 D j (fun i => γ (i + 1)) (aux_sym_5456 p j ∘ L) := by
  obtain ⟨𝒦, h_step_11735, hb, -⟩ := lt_of_zmod_lem_7 D hL
  refine (finset_eq_lem_29 h_step_11735 fun i hi ↦ hb _ (hγ i) i hi).trans ?_
  congr 1
  refine aux_eq_lem_11186 fun i _ ↦ ?_
  congr 1
  exact funext fun ω ↦ (aux_sym_10377 i j (L ω)).symm
theorem aux_lem_20880 {j n : ℕ} (h : j ≤ n) {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) {x x' : W.M.F}
    (hx : aux_sym_34 (aux_sym_27 p j ∘ E) x) (hx' : aux_sym_34 (aux_sym_27 p j ∘ E) x') (hn : aux_sym_7087 (aux_sym_6141 W j (aux_sym_27 p j ∘ E)) x x')
        :
    aux_sym_7087 (aux_sym_6141 W n E) x x' := by
  have key : ∀ m, j ≤ m → m ≤ n → aux_sym_7087 (aux_sym_6141 W m (aux_sym_27 p m ∘ E)) x x' := fun m hjm ↦ by
    induction m, hjm using Nat.le_induction with
    | base => exact fun _ => hn
    | succ m hjm ih =>
      intro hmn
      have hm := Nat.le_of_succ_le hmn
      obtain ⟨B', hB'⟩ := aux_exists_lem_448 (hE.comp (zmod_lem_146 hm))
      have aux_sym_4243 : auxDef_10189 (aux_sym_27 p j ∘ E) (aux_sym_27 p m ∘ E) := fun ω ω' e ↦ by
        simpa [aux_sym_7056 hjm hm] using congrArg (aux_sym_27 p j) e
      have aux_sym_3657 := aux_sym_788.aux_lem_21342 ((of_zmod_lem_220 (W := W) (hE.comp (zmod_lem_146 hm))).on hB'.ge)
      rw [(nnreal_eq_of_zmod_lem_2 (hE.comp (zmod_lem_146 hmn))).2, show aux_sym_27 p m ∘ aux_sym_27 p (m + 1) ∘ E = aux_sym_27
          p m ∘ E from
        funext fun ω ↦ aux_sym_7056 (Nat.le_succ m) hmn (E ω), ← hB'.top]
      exact aux_lem_24499 (ih hm) B'.aux_sym_2786 B'.aux_sym_2786 (aux_sym_788.aux_lem_21342 ((hx.mono aux_sym_4243).on hB'.ge)) aux_sym_3657
        (aux_sym_788.aux_lem_21342 ((hx'.mono aux_sym_4243).on hB'.ge)) aux_sym_3657
  simpa [Function.comp_def, eq_of_zmod_lem_193] using key n h le_rfl
theorem aux_sym_7087.aux_sym_1611 {j : ℕ} {E : aux_sym_1797 → ZMod (p ^ j)} (hE : AuxNs2909 E) (hp : 3 ≤ p) {γ : ℕ → ℝ → ℝ≥0}
    (hγ : ∀ i, aux_sym_5666 p (γ i)) {x : W.M.F} (h : aux_sym_7087 (aux_sym_6141 W j E) x (nnreal_aux_3 D j γ E)) :
    (∀ t : ℝ≥0, AuxNs3846 (x ⊞₂ t • aux_sym_6141 W j E)) ∧ AuxNs3858 x := by
  obtain ⟨B, hB⟩ := aux_exists_lem_448 hE
  obtain ⟨ho, ⟨aux_sym_10766, aux_sym_6232⟩, -, hk, hoff⟩ := nnreal_of_zmod_lem_9 (D := D) hE hB
  obtain ⟨𝒦, h_step_11735, hb, -⟩ := lt_of_zmod_lem_7 D hE
  refine ⟨aux_sym_7087.aux_sym_3123 ho (hk γ hγ) h ((of_nnreal_lem_153 hγ).aux_sym_3123 E hE)
    fun q hq ↦ ⟨hoff q ?_, aux_sym_10766.aux_sym_6021 (aux_sym_6232.aux_sym_6757 hE.1) hq⟩, ?_⟩
  · show AuxNs1285 W B.I (B.g⁻¹ • q)
    rw [hq]; exact AuxNs6681.aux_sym_90 (fun g _ _ _ ↦ hq g) (Finset.disjoint_empty_right _)
  have hy : AuxNs3858 (nnreal_aux_3 D j γ E) :=
    (show nnreal_aux_3 D j γ E = _ from finset_eq_lem_106 h_step_11735 fun i hi ↦ hb _ (hγ i) i hi) ▸
    D.aux_sym_11003 hp (aux_sym_8692 hE) (γ ·) fun i ↦ hγ i
  unfold AuxNs3858 at hy ⊢
  rwa [h.aux_decl_3.1, h.aux_decl_3.2.1]
private theorem aux_sym_10579 (η l μ : ℝ) : aux_sym_6937 η l μ = 0 ∨ aux_sym_6937 η l μ = 1 := by
  unfold aux_sym_6937
  by_cases h : μ ∈ aux_sym_3054 η l <;> simp [h]
private theorem aux_sym_8207 (η l : ℝ) : aux_sym_5666 p (1 - aux_sym_6937 η l) :=
  (aux_sym_5666.const 1).aux_sym_60 (aux_sym_9561 (p := p) η l).1
theorem aux_sym_10382 {j : ℕ} {ϱ : ℝ≥0} {γ} (hγ : aux_sym_5666 p γ) (i : ℕ) : aux_sym_5666 p (aux_sym_7499 η l j ϱ
    γ i) := by
  unfold aux_sym_7499
  refine aux_sym_5666.add (aux_sym_5666.add ?_ ?_) ?_ <;> split_ifs
  exacts [(aux_sym_9561 η l).smul ϱ, aux_sym_5666.const 0, hγ.mul (aux_sym_8207 η l), aux_sym_5666.const 0,
    hγ.mul (aux_sym_9561 η l), aux_sym_5666.const 0]
private theorem integrable_lem_95 (D : AuxNs413 W) {γ : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) :
    Integrable (fun μ => (γ μ : ℝ)) D.m := by
  obtain ⟨hfin, hsupp, -⟩ := D.log_eq_zero_lem_7
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ?_
  have hae : ∀ᵐ μ ∂D.m, μ ∈ Set.Ico (1 : ℝ) p := by rw [ae_iff]; exact hsupp
  filter_upwards [hae] with μ hμ
  simpa using hC ⟨μ, hμ, rfl⟩
private theorem aux_sym_75 (D : AuxNs413 W) {γ γ' : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p
    γ') :
    Integrable (fun μ => (γ μ * γ' μ : ℝ)) D.m := by
  simpa [Pi.mul_apply, NNReal.coe_mul] using integrable_lem_95 D (hγ.mul hγ')
private theorem finset_sum_mem_of_nnreal_lem_6 (j : ℕ) (ϱ h_step_25787 : ℝ≥0) (γ γ' : ℝ → ℝ≥0) (μ : ℝ) :
    ∑ i ∈ Finset.range (j + 1), (aux_sym_7499 η l j ϱ γ i μ * aux_sym_7499 η l j h_step_25787 γ' i μ : ℝ) =
      ϱ * h_step_25787 * (j * aux_sym_6937 η l μ) + γ μ * γ' μ := by
  have key : ∀ i ∈ Finset.range (j + 1), (aux_sym_7499 η l j ϱ γ i μ * aux_sym_7499 η l j h_step_25787 γ' i μ : ℝ) =
      (if i < j then (ϱ : ℝ) * h_step_25787 * aux_sym_6937 η l μ else 0) +
        ((if i = 0 then (γ μ : ℝ) * γ' μ * (1 - aux_sym_6937 η l μ) else 0) +
          if i = j then (γ μ : ℝ) * γ' μ * aux_sym_6937 η l μ else 0) := by
    intro i hi
    rw [Finset.mem_range] at hi
    simp only [aux_sym_7499, Pi.add_apply]
    rcases aux_sym_10579 η l μ with h | h <;> split_ifs <;> simp_all <;> omega
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq', Finset.sum_range_succ, if_neg (lt_irrefl j), add_zero,
    Finset.sum_congr rfl fun i hi ↦ if_pos (Finset.mem_range.1 hi)]
  simp
  ring
private theorem aux_sym_5591.aux_sym_162 (h : aux_sym_5591 p η l) : 3 ≤ p := by
  have := h.aux_sym_9678
  omega
theorem integral_of_zmod_nnreal_lem_2 (h : aux_sym_5591 p η l) {j : ℕ} {ϱ h_step_25787 : ℝ≥0} {γ γ'} (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ')
    {L : aux_sym_1797 → ZMod (p ^ (j + 1))} (hL : AuxNs2909 L) : aux_sym_6129 (aux_sym_92 D η l j ϱ γ L) (aux_sym_92 D η l j h_step_25787 γ' L) =
      ϱ * h_step_25787 * (j * aux_sym_197 η) + ∫ μ, (γ μ * γ' μ : ℝ) ∂measureEnnrealDef p := by
  have hA := integrable_lem_95 D (aux_sym_9561 η l)
  unfold aux_sym_92
  rw [(integral_finset_eq_of_zmod_lem (aux_sym_10382 hγ) (aux_sym_10382 (j := j) hγ') 0
      hL).2.2,
    ← integral_finset_sum _ fun i _ ↦ aux_sym_75 D (aux_sym_10382 hγ i) (aux_sym_10382 hγ' i)]
  simp_rw [finset_sum_mem_of_nnreal_lem_6]
  rw [integral_add ((hA.const_mul (j : ℝ)).const_mul ((ϱ : ℝ) * h_step_25787)) (aux_sym_75 D hγ hγ'),
    integral_const_mul, integral_const_mul, D.aux_sym_3515 (aux_sym_5591.aux_sym_162 h), (aux_sym_5591.integral_eq_lem_21 h).1]
section h_step_10129
variable {j : ℕ} {E : aux_sym_1797 → ZMod (p ^ j)}
private theorem aux_lem_4690 (D : AuxNs413 W) (η l : ℝ) : AuxStruct273 (aux_sym_8376 D η l j) :=
  of_nnreal_lem_153 fun _ ↦ aux_sym_9561 η l
private theorem aux_lem_27818 (D : AuxNs413 W) (η l : ℝ) : AuxStruct273 (AuxStruct245 D η l j) :=
  of_nnreal_lem_153 fun _ ↦ aux_sym_8207 η l
private theorem aux_eq_lem_12547 (hE : AuxNs2909 E) : aux_sym_8376 D η l j E ⊞₂ AuxStruct245 D η l j E = aux_sym_9505 W E := by
  unfold aux_sym_8376 AuxStruct245
  rw [← (integral_finset_eq_of_zmod_lem (fun _ ↦ aux_sym_9561 η l) (fun _ ↦ aux_sym_8207 η l) 0 hE).1,
    show ((fun _ : ℕ ↦ aux_sym_6937 η l) + fun _ ↦ 1 - aux_sym_6937 η l) = fun _ ↦ 1 from funext fun _ ↦ funext
        fun μ ↦ by
      rcases aux_sym_10579 η l μ with h | h <;> simp [h], aux_sym_10185 hE]
private theorem aux_eq_zero_lem_1514 (hE : AuxNs2909 E) : aux_sym_6129 (aux_sym_8376 D η l j E) (AuxStruct245 D η l j E) = 0 := by
  unfold aux_sym_8376 AuxStruct245
  rw [(integral_finset_eq_of_zmod_lem (fun _ ↦ aux_sym_9561 η l) (fun _ ↦ aux_sym_8207 η l) 0 hE).2.2]
  refine Finset.sum_eq_zero fun i _ ↦ integral_eq_zero_of_ae (Filter.Eventually.of_forall fun μ ↦
      ?_)
  rcases aux_sym_10579 η l μ with h | h <;> simp [h]
private theorem aux_eq_lem_7304 (h : aux_sym_5591 p η l) (hE : AuxNs2909 E) : aux_sym_2804 (aux_sym_8376 D η l j E) ^ 2 = j * aux_sym_197 η := by
  rw [← aux_sym_2604]
  unfold aux_sym_8376
  rw [(integral_finset_eq_of_zmod_lem (fun _ ↦ aux_sym_9561 η l) (fun _ ↦ aux_sym_9561 η l) 0 hE).2.2, D.aux_sym_3515 (aux_sym_5591.aux_sym_162
      h)]
  have e : ∀ μ, (aux_sym_6937 η l μ : ℝ) * aux_sym_6937 η l μ = aux_sym_6937 η l μ := fun μ ↦ by
    rcases aux_sym_10579 η l μ with h | h <;> simp [h]
  simp only [e, (aux_sym_5591.integral_eq_lem_21 h).1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
private theorem aux_eq_lem_509 (D : AuxNs413 W) (η l : ℝ) (hE : AuxNs2909 E) : aux_sym_6129 (aux_sym_9505 W E) (AuxStruct245 D η l j E) = aux_sym_2804
    (AuxStruct245 D η l j E) ^ 2 := by
  rw [← aux_sym_2604, ← aux_sym_10185 (D := D) hE]
  unfold AuxStruct245
  rw [(integral_finset_eq_of_zmod_lem (γ := fun _ ↦ 1) (fun _ ↦ aux_sym_5666.const 1) (fun _ ↦ aux_sym_8207 η l) 0 hE).2.2,
    (integral_finset_eq_of_zmod_lem (fun _ ↦ aux_sym_8207 η l) (fun _ ↦ aux_sym_8207 η l) 0 hE).2.2]
  refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (Filter.Eventually.of_forall fun μ ↦ ?_)
  rcases aux_sym_10579 η l μ with h | h <;> simp [h]
end h_step_10129

section F
variable {j : ℕ} {A A' : aux_sym_6687 W j}
private theorem aux_lem_14538 (hA : AuxStruct273 A) : AuxStruct273 (auxDef_6216 A) := by
  refine ⟨fun g L hL ↦ ?_, fun L hL ↦ ?_⟩ <;> obtain ⟨h0, h1, hi⟩ := of_zmod_lem_65 hL
  · simp only [auxDef_6216, aux_sym_5795, aux_sym_7913 g h0.1, hA.eqv g _ h1] <;> rfl
  · exact (aux_eq_lem_716 hi (aux_lem_13361 h0.1) (aux_sym_9660 h0.1) (hA.eqv.aux_sym_35 h1)).2 (hA.aux_sym_3123 _ h1)
private theorem aux_eq_lem_1407 {n : ℕ} (h : j ≤ n) (A : aux_sym_6687 W j) : (auxDef_6216 A).up (n + 1) = auxDef_6216 (A.up n) := by
  funext L
  show aux_sym_9505 W (aux_sym_1611 p 0 ∘ aux_sym_27 p (j + 1) ∘ L) ⊞₂ A (aux_sym_5456 p j ∘ aux_sym_27 p (j + 1) ∘ L) =
    aux_sym_9505 W (aux_sym_1611 p 0 ∘ L) ⊞₂ A (aux_sym_27 p j ∘ aux_sym_5456 p n ∘ L)
  simp only [Function.comp_def, eq_of_zmod_lem_174 (Nat.succ_pos j) (by omega : j + 1 ≤ n + 1), eq_of_zmod_lem_232 h]
private theorem of_zmod_lem_264 {L L' : aux_sym_1797 → ZMod (p ^ (j + 1))} (hL : AuxNs2909 (aux_sym_352 L L')) {x y : W.M.F}
    (hx : aux_sym_34 (aux_sym_5456 p j ∘ L) x) (hy : aux_sym_34 (aux_sym_5456 p j ∘ L') y) :
    (aux_sym_9505 W (aux_sym_1611 p 0 ∘ L) ⊞₂ x) ⊞₂ (aux_sym_9505 W (aux_sym_1611 p 0 ∘ L') ⊞₂ y) =
      aux_sym_9505 W (aux_sym_352 (aux_sym_1611 p 0 ∘ L) (aux_sym_1611 p 0 ∘ L')) ⊞₂ (x ⊞₂ y) ∧
    AuxNs2909 (aux_sym_352 (aux_sym_5456 p j ∘ L) (aux_sym_5456 p j ∘ L')) ∧
    Indep (aux_sym_352 (aux_sym_1611 p 0 ∘ L) (aux_sym_1611 p 0 ∘ L')) (aux_sym_352 (aux_sym_5456 p j ∘ L) (aux_sym_5456 p j ∘ L')) := by
  let e := Equiv.ofBijective _ (zmod_bijective_lem_7 (p := p) j)
  obtain ⟨hd, hh, hi⟩ := (aux_sym_3104 (E := aux_sym_352 (aux_sym_1611 p 0 ∘ L) (aux_sym_1611 p 0 ∘ L'))
    (E' := aux_sym_352 (aux_sym_5456 p j ∘ L) (aux_sym_5456 p j ∘ L'))).1
    (aux_lem_29502 hL ((e.prodCongr e).trans (Equiv.prodProdProdComm _ _ _ _)).bijective)
  have h_step_12493 := (aux_sym_3104.1 hd).2.2
  have fx := hx.mono (aux_sym_10186 _ (aux_sym_5456 p j ∘ L'))
  have aux_sym_10730 := hy.mono (aux_sym_2975 (aux_sym_5456 p j ∘ L) _)
  refine ⟨?_, hh, hi⟩
  rw [(aux_sym_9780 h_step_12493).1]
  exact (dist_eq_lem_155 hi (aux_lem_13361 h_step_12493.1) (aux_lem_13361 h_step_12493.2.1) ((aux_sym_9780 (W := W) h_step_12493).1 ▸ aux_lem_13361 hd.1)
    ((aux_sym_9660 h_step_12493.1).mono (aux_sym_10186 _ _)) ((aux_sym_9660 h_step_12493.2.1).mono (aux_sym_2975 _ _)) fx aux_sym_10730).2.2
private theorem aux_lem_32161 (hA : Eqv A) (hF : Le A (aux_sym_9505 W)) (hA' : Eqv A') (h : Le A A') : Le (auxDef_6216 A)
    (auxDef_6216 A') := by
  intro L L' h_step_14446
  obtain ⟨κ, hκ⟩ := zmod_eq_lem_19 (p := p) j
  have u := of_zmod_lem_65 (aux_sym_3104.1 h_step_14446).1
  have aux_sym_10730 := hA'.aux_sym_35 (of_zmod_lem_65 (aux_sym_3104.1 h_step_14446).2.1).2.1
  have aux_sym_829 := of_zmod_lem_264 h_step_14446 (hA.aux_sym_35 u.2.1) aux_sym_10730
  have hUV := aux_sym_3104.1 aux_sym_829.2.1
  have hU := (aux_sym_829.2.2.aux_lem_58 hUV.2.2).2
  obtain ⟨h1, h2⟩ := Indep.aux_sym_4519 hUV.1 hU fun w ↦ Equiv.addRight (κ w.1.1 w.1.2)
  replace h1 : AuxNs2909 fun ω ↦ aux_sym_5456 p j (L ω) + κ (aux_sym_1611 p 0 (L ω)) (aux_sym_1611 p 0 (L' ω)) := h1
  have aux_sym_5944 := aux_sym_829.2.2.mono (fun _ _ ↦ id) (aux_sym_2975 _ (aux_sym_5456 p j ∘ L'))
  unfold auxDef_6216
  rw [(of_zmod_lem_264 (aux_lem_3356 h_step_14446) (hA.aux_sym_35 (of_zmod_lem_65 (aux_sym_3104.1 (aux_lem_3356 h_step_14446)).1).2.1)
      aux_sym_10730).1, aux_sym_829.1,
    aux_eq_lem_12077 (Z := aux_sym_352 (aux_sym_1611 p 0 ∘ fun ω ↦ L ω + L' ω) (aux_sym_1611 p 0 ∘ L')) (Z' := aux_sym_352 (aux_sym_1611 p 0 ∘ L)
        (aux_sym_1611 p 0 ∘ L'))
      (fun _ _ e ↦ by simp_all [aux_sym_352, aux_sym_1907]) fun _ _ e ↦ by
        simp only [aux_sym_352, Prod.mk.injEq, Function.comp_apply, aux_sym_1907] at e ⊢
        exact ⟨by simpa [e.2] using e.1, e.2⟩,
    show aux_sym_5456 p j ∘ (fun ω ↦ L ω + L' ω) = fun ω ↦ (aux_sym_5456 p j (L ω) + κ (aux_sym_1611 p 0 (L ω)) (aux_sym_1611 p 0 (L'
        ω))) +
      (aux_sym_5456 p j ∘ L') ω from funext fun ω ↦ (hκ _ _).trans (add_right_comm _ _ _),
    h _ _ (aux_sym_3104.2 ⟨h1, hUV.2.1, h2.mono (fun _ _ ↦ id) (aux_sym_2975 _ _)⟩),
    (dist_eq_lem_62 (h2.aux_lem_58 aux_sym_5944).2 (aux_lem_13361 aux_sym_5944.1) (aux_sym_9660 aux_sym_5944.1) ((hA.aux_sym_35 h1).mono (aux_sym_10186 _ _))
      (aux_sym_10730.mono (aux_sym_2975 _ _))).2,
    (dist_eq_lem_62 aux_sym_829.2.2 (aux_lem_13361 aux_sym_5944.1) (aux_sym_9660 aux_sym_5944.1) ((hA.aux_sym_35 u.2.1).mono (aux_sym_10186 _ _)) (aux_sym_10730.mono
        (aux_sym_2975 _ _))).2]
  exact congrArg (· ⊞₂ _) (aux_sym_4861 hA hF u.2.1 (hU.mono (fun _ _ ↦ id) (aux_sym_10186 _ _)) fun z ↦ κ
      z.1 z.2)
end F

set_option linter.unusedVariables false in
theorem aux_lem_3329 (h : aux_sym_5591 p η l) : aux_sym_8606 D η l 0 fun _ => 0 := by
  refine ⟨⟨fun g E _ ↦ aux_sym_9332 g, fun _ _ ↦ aux_sym_610⟩, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
    fun E _ ↦ ?_, fun E _ ↦ ?_, fun _ _ _ ↦ rfl⟩
  · have e : aux_sym_8376 D η l 0 E = 0 := by unfold aux_sym_8376 nnreal_aux_3; rw [Finset.range_zero, aux_sym_8059]
    rw [e]; exact aux_sym_10229 (t := 0)        rfl
  · simp
namespace aux_sym_8606
variable (h : aux_sym_5591 p η l) {j : ℕ} {G : aux_sym_6687 W j} (hG : aux_sym_8606 D η l j G)
include h hG
theorem aux_sym_9005 {E} (hE : AuxNs2909 E) : aux_sym_2804 (G E) ^ 2 = j * aux_sym_197 η := by
  rw [(hG.aux_sym_3679 E hE).aux_decl_3.2.1]; exact aux_eq_lem_7304 h hE
theorem aux_sym_292 {E} (hE : AuxNs2909 E) : G E ⊞₂ AuxStruct245 D η l j E = aux_sym_9505 W E ∧ aux_sym_6129 (G E) (AuxStruct245 D η l j E) = 0 := by
  obtain ⟨B, hB⟩ := aux_exists_lem_448 hE
  have X := nnreal_of_zmod_lem_9 (D := D) hE hB
  have h0 : aux_sym_6129 (G E) (AuxStruct245 D η l j E) = 0 := le_antisymm ((aux_le_lem_9550 X.1 (X.2.2.2.1 _ fun _ ↦
      aux_sym_9561 η l)
    (X.2.2.2.1 _ fun _ ↦ aux_sym_8207 η l) (hG.aux_sym_3679 E hE) (aux_sym_10229 (t := 0) rfl)).1.trans_eq
        (aux_eq_zero_lem_1514 hE))
    (aux_le_lem_4315 hG.aux_sym_2841 hG.flat hE (((aux_lem_27818 D η l).eqv.aux_sym_35 hE).aux_lem_32935 hE.1))
  have e1 := aux_eq_lem_15214 (G E) (AuxStruct245 D η l j E)
  have e2 := aux_eq_lem_15214 (aux_sym_8376 D η l j E) (AuxStruct245 D η l j E)
  rw [aux_eq_lem_12547 hE, aux_eq_zero_lem_1514 hE, aux_eq_lem_7304 h hE] at e2
  rw [hG.aux_sym_9005 h hE, h0] at e1
  refine ⟨(aux_eq_lem_16131 ?_ ?_).symm, h0⟩
  · nlinarith [aux_sym_6881 (aux_sym_9505 W E), aux_sym_6881 (G E ⊞₂ AuxStruct245 D η l j E)]
  · linarith [hG.mass E hE, aux_eq_lem_509 D η l hE]
theorem aux_sym_10656 : Le G (aux_sym_9505 W) :=
  aux_lem_33379 (aux_lem_17272 hG.aux_sym_2841 hG.aux_sym_2841.eqv (aux_lem_27818 D η l).eqv hG.flat)
    (fun _ _ ↦ rfl) fun E hE ↦ (hG.aux_sym_292 h hE).1
omit h hG in
private theorem zmod_lem_81 {n : ℕ} (hn : j ≤ n) :
    Le (fun E : aux_sym_1797 → ZMod (p ^ n) => aux_sym_9505 W (aux_sym_27 p j ∘ E)) (aux_sym_9505 W) := by
  intro E E' h
  show aux_sym_9505 W (aux_sym_27 p j ∘ fun ω ↦ E ω + E' ω) ⊞₂ aux_sym_9505 W E' = aux_sym_9505 W (aux_sym_27 p j ∘ E) ⊞₂ aux_sym_9505 W E'
  rw [← (aux_sym_9780 ((aux_sym_3104.1 (aux_lem_3356 h)).2.2.mono (Y := aux_sym_27 p j ∘ fun ω ↦ E ω + E' ω)
      (fun _ _ e ↦ congrArg (aux_sym_27 p j) e) fun _ _ e ↦ e)).1, ← (aux_sym_9780 ((aux_sym_3104.1 h).2.2.mono
      (Y := aux_sym_27 p j ∘ E) (fun _ _ e ↦ congrArg (aux_sym_27 p j) e) fun _ _ e ↦ e)).1]
  exact aux_eq_lem_12077 (fun _ _ e ↦ by simp_all [aux_sym_352, aux_sym_3771 hn]) fun _ _ e ↦ by
    simp only [aux_sym_352, Prod.mk.injEq, Function.comp_apply, aux_sym_3771 hn] at e ⊢
    exact ⟨by simpa [e.2] using e.1, e.2⟩
omit h hG in
private theorem finset_eq_of_zmod_lem_9 {n : ℕ} (hn : j ≤ n) {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) :
    aux_sym_9505 W E = aux_sym_9505 W (aux_sym_7883 p (Finset.range n \ Finset.range j) E) ⊞₂ aux_sym_9505 W (aux_sym_27 p j ∘ E) ∧
      Indep (aux_sym_7883 p (Finset.range n \ Finset.range j) E) (aux_sym_27 p j ∘ E) := by
  have hi := (of_finset_lem_42 (t := Finset.range j) hE Finset.sdiff_subset
    (fun x hx ↦ by simp at hx ⊢; omega) Finset.sdiff_disjoint).mono (fun _ _ e ↦ e)
    (aux_lem_27010 fun ω ω' h ↦ (aux_sym_10264 hn).2 fun l hl ↦ h l (by simpa using hl))
  refine ⟨(aux_eq_lem_12077 (Z' := aux_sym_352 (aux_sym_7883 p (Finset.range n \ Finset.range j) E) (aux_sym_27 p j ∘ E))
    (fun ω ω' e ↦ aux_sym_8638 fun i hi' ↦ ?_) fun _ _ e ↦ by unfold aux_sym_7883; simp [e]).trans (aux_sym_9780
        hi).1, hi⟩
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 e
  by_cases hij : i < j
  · exact (aux_sym_10264 hn).1 h2 i hij
  · exact congrFun h1 ⟨i, by simp; omega⟩
theorem zmod_lt_lem_8 {n : ℕ} (hn : j ≤ n) : AuxStruct273 (G.up n) ∧ Le (G.up n) (G.up n) ∧ Le (G.up n) (aux_sym_9505 W) ∧
    (∀ (β : (ZMod (p ^ n))ˣ) E, AuxNs2909 E → G.up n (fun ω => β * E ω) = G.up n E) ∧
    (∀ E, AuxNs2909 E → aux_sym_6129 (aux_sym_9505 W E) (G.up n E) = j * aux_sym_197 η) ∧
    ∀ E, AuxNs2909 E → aux_sym_7087 (aux_sym_6141 W n E) (G.up n E) (nnreal_aux_3 D n (fun i => if i < j then aux_sym_6937 η l else 0)
        E) := by
  have b := zmod_lem_146 (p := p) hn
  have hr : ∀ {E : aux_sym_1797 → ZMod (p ^ n)}, AuxNs2909 E → AuxNs2909 (aux_sym_27 p j ∘ E) := (·.comp b)
  refine ⟨aux_lem_20412 hG.aux_sym_2841 b, aux_lem_6171 hG.flat b (aux_sym_3771 hn), (aux_lem_6171 (hG.aux_sym_10656 h) b (aux_sym_3771
      hn)).trans
    (hG.aux_sym_2841.eqv.comp b) (aux_lem_20412 aux_lem_8376 b) aux_lem_13833 (zmod_lem_81 hn), fun β E hE ↦ ?_, fun E hE ↦ ?_,
    fun E hE ↦ ?_⟩
  · unfold aux_sym_6687.up
    rw [← hG.unit (of_zmod_lem_94 hn β.isUnit).unit _ (hr hE)]
    congr 1; funext ω; simp [aux_sym_6601 hn]
  · obtain ⟨e, hi⟩ := finset_eq_of_zmod_lem_9 (W := W) hn hE
    rw [e, aux_eq_lem_10659 hi (aux_lem_13361 hi.1) (aux_sym_9660 hi.1) (aux_sym_9660 hi.2.1) (hG.aux_sym_2841.eqv.aux_sym_35 (hr hE))]
    exact hG.mass _ (hr hE)
  · have := aux_lem_20880 hn hE (hG.aux_sym_2841.eqv.aux_sym_35 (hr hE)) ((aux_lem_4690 D η l).eqv.aux_sym_35 (hr hE)) (hG.aux_sym_3679 _ (hr
      hE))
    rwa [show aux_sym_8376 D η l j (aux_sym_27 p j ∘ E) = _ from lt_of_zmod_nnreal_lem_3 hn (fun _ ↦ aux_sym_9561 η l) hE] at this
theorem aux_sym_7143 : AuxStruct273 (auxDef_6216 G) :=
  aux_lem_14538 hG.aux_sym_2841
theorem aux_sym_5057 {L} (hL : AuxNs2909 L) : auxDef_6216 G L ⊞₂ aux_sym_7783 D η l j L = aux_sym_9505 W L := by
  obtain ⟨h0, h1, hi⟩ := of_zmod_lem_65 hL
  unfold auxDef_6216 aux_sym_7783
  rw [← (dist_eq_lem_62 hi (aux_lem_13361 h0.1) (aux_sym_9660 h0.1) (hG.aux_sym_2841.eqv.aux_sym_35 h1)
      ((aux_lem_27818 D η l).eqv.aux_sym_35 h1)).2, (hG.aux_sym_292 h h1).1, of_zmod_lem_167 hL]
theorem log_eq_lem_108 {L} (hL : AuxNs2909 L) : aux_sym_6129 (aux_sym_9505 W L) (auxDef_6216 G L) = Real.log p + j * aux_sym_197 η ∧
    aux_sym_2804 (auxDef_6216 G L) ^ 2 = Real.log p + j * aux_sym_197 η := by
  obtain ⟨h0, h1, hi⟩ := of_zmod_lem_65 hL
  have hH : aux_sym_2804 (aux_sym_9505 W (aux_sym_1611 p 0 ∘ L)) ^ 2 = Real.log p := by rw [aux_eq_lem_12804 h0.1, h0.H, ZMod.card]
  have hN := aux_eq_zero_lem_338 hi (aux_lem_13361 h0.1) (aux_sym_9660 h0.1) (hG.aux_sym_2841.eqv.aux_sym_35 h1)
  have h2 : AuxNs3846 (aux_sym_9505 W (aux_sym_1611 p 0 ∘ L) ⊞₂ aux_sym_9505 W (aux_sym_1611 p 0 ∘ L)) := by
    rw [← one_smul ℝ≥0 (aux_sym_9505 W (aux_sym_1611 p 0 ∘ L)), aux_sym_2792]; exact (aux_lem_13361 h0.1).smul _
  unfold auxDef_6216
  constructor
  · rw [of_zmod_lem_167 hL, (dist_eq_lem_155 hi (aux_lem_13361 h0.1) (aux_lem_13361 h0.1) h2 (aux_sym_9660 h0.1) (aux_sym_9660 h0.1)
      (aux_sym_9660 h1.1) (hG.aux_sym_2841.eqv.aux_sym_35 h1)).2.1, aux_sym_2604, hH, hG.mass _ h1]
  · rw [aux_eq_lem_15214, hH, hG.aux_sym_9005 h h1, hN]; ring
theorem aux_lem_22668 (β : (ZMod (p ^ (j + 1)))ˣ) {L} (hL : AuxNs2909 L) : auxDef_6216 G (fun ω => β * L ω) = auxDef_6216 G
    L := by
  obtain ⟨h0, h1, hi⟩ := of_zmod_lem_65 hL
  obtain ⟨κ, hκ⟩ := zmod_eq_lem_162 j β.1
  let u := (of_zmod_lem_94 (Nat.le_succ j) β.isUnit).unit
  unfold auxDef_6216
  rw [show aux_sym_1611 p 0 ∘ (fun ω ↦ β.1 * L ω) = fun ω ↦ aux_sym_1611 p 0 (β : ZMod (p ^ (j +
      1))) * (aux_sym_1611 p 0 ∘ L) ω from
      funext fun _ ↦ aux_sym_2518 _ _, aux_sym_2444.aux_sym_1269 ((aux_sym_8872 _).1 β.isUnit),
    show aux_sym_5456 p j ∘ (fun ω ↦ β.1 * L ω) = fun ω ↦ u.1 * aux_sym_5456 p j (L ω) + κ ((aux_sym_1611
        p 0 ∘ L) ω) from
      funext fun ω ↦ hκ (L ω), aux_sym_4861 hG.aux_sym_2841.eqv (hG.aux_sym_10656 h) (E := fun ω ↦ u.1 * aux_sym_5456 p j (L ω))
          (aux_lem_29502 h1 (Units.mulLeft u).bijective)
      (hi.symm.mono (fun _ _ e ↦ congrArg (u.1 * ·) e) fun _ _ e ↦ e) κ]
  exact congrArg (_ ⊞₂ ·) (hG.unit u _ h1)
theorem aux_sym_8879 : Le (auxDef_6216 G) (auxDef_6216 G) :=
  aux_lem_32161 hG.aux_sym_2841.eqv (hG.aux_sym_10656 h) hG.aux_sym_2841.eqv hG.flat
omit h hG in
private theorem aux_lem_25536 (D : AuxNs413 W) (η l : ℝ) (j : ℕ) : AuxStruct273 (aux_sym_7783 D η l j) :=
  aux_lem_20412 (aux_lem_27818 D η l) (aux_lem_21441 j)
theorem aux_sym_3726 : Le (auxDef_6216 G) (aux_sym_9505 W) :=
  aux_lem_33379 (aux_lem_17272 (hG.aux_sym_7143 h) (hG.aux_sym_7143 h).eqv
    (aux_lem_25536 D η l j).eqv
    (hG.aux_sym_8879 h)) (fun _ _ ↦ rfl) fun L hL ↦ hG.aux_sym_5057 h hL
theorem aux_sym_2203 {L L' : aux_sym_1797 → ZMod (p ^ (j + 1))} (hL : AuxNs2909 (aux_sym_352 L L')) :
    auxDef_6216 G (fun ω => L ω + p * L' ω) ⊞₂ G.up (j + 1) L' =
      auxDef_6216 G L ⊞₂ G.up (j + 1) L' := by
  obtain ⟨-, h_step_12802, aux_sym_10537⟩ := (aux_sym_3104 (E := aux_sym_1611 p 0 ∘ L) (E' := aux_sym_352 (aux_sym_5456 p j ∘ L) (aux_sym_27 p j ∘
      L'))).1
    (aux_lem_29502 (aux_lem_18343 hL (aux_lem_18682 (.ofBijective _ (zmod_bijective_lem_7 j)))
      (zmod_lem_146 (Nat.le_succ j))) (Equiv.prodAssoc _ _ _).bijective)
  have u := aux_sym_3104.1 h_step_12802
  have aux_sym_10732 := (hG.aux_sym_2841.eqv.aux_sym_35 u.2.1).mono (aux_sym_2975 (aux_sym_5456 p j ∘ L) _)
  unfold auxDef_6216 aux_sym_6687.up
  rw [show aux_sym_1611 p 0 ∘ (fun ω ↦ L ω + (p : ZMod _) * L' ω) = aux_sym_1611 p 0 ∘ L from
      funext fun ω ↦ by rw [Function.comp_apply, ← aux_sym_4322, (aux_sym_2557 j _ _).2]; rfl,
    show aux_sym_5456 p j ∘ (fun ω ↦ L ω + (p : ZMod _) * L' ω) =
      fun ω ↦ (aux_sym_5456 p j ∘ L) ω + (aux_sym_27 p j ∘ L') ω from
      funext fun ω ↦ by rw [Function.comp_apply, ← aux_sym_4322, (aux_sym_2557 j _ _).1]; rfl,
    ← (dist_eq_lem_62 aux_sym_10537 (aux_lem_13361 aux_sym_10537.1) (aux_sym_9660 aux_sym_10537.1) ((hG.aux_sym_2841.eqv.aux_sym_35 (aux_sym_3104.1 (aux_lem_3356
        h_step_12802)).1).mono
      fun _ _ e ↦ congrArg (fun q ↦ q.1 + q.2) e) aux_sym_10732).2, hG.flat _ _ h_step_12802,
    (dist_eq_lem_62 aux_sym_10537 (aux_lem_13361 aux_sym_10537.1) (aux_sym_9660 aux_sym_10537.1) ((hG.aux_sym_2841.eqv.aux_sym_35 u.1).mono (aux_sym_10186 _ _)) aux_sym_10732).2]
theorem nnreal_eq_zero_lem_8 {L} (hL : AuxNs2909 L) : aux_sym_6129 (auxDef_6216 G L) (G.up (j + 1) L) = j * aux_sym_197 η ∧
    aux_sym_6129 (aux_sym_7783 D η l j L) (G.up (j + 1) L) = 0 ∧
    ∀ a b : ℝ≥0, AuxNs3846 (a • auxDef_6216 G L ⊞₂ b • G.up (j + 1) L) := by
  obtain ⟨aux_sym_1009, aux_sym_8801, aux_sym_4399, -, aux_sym_5985, -⟩ := hG.zmod_lt_lem_8 h (Nat.le_succ j)
  have fN := hG.aux_sym_7143 h
  have cN := aux_lem_25536 D η l j
  have h1 := le_of_nnreal_lem_94 (δ := 0) (f := id) aux_sym_1009
    (aux_lem_33379 aux_sym_4399 (fun _ _ ↦ rfl) fun E _ ↦ (one_smul ℝ≥0 (aux_sym_9505 W E)).symm)
    hL.1 hL (fN.eqv.aux_sym_35 hL) (aux_lem_31052 hG.aux_sym_3049 hL)
  have h2 := aux_le_lem_4315 aux_sym_1009 aux_sym_8801 hL ((cN.eqv.aux_sym_35 hL).aux_lem_32935 hL.1)
  have h3 := aux_lem_27896 (G.up (j + 1) L) (auxDef_6216 G L) (aux_sym_7783 D η l j L)
  rw [hG.aux_sym_5057 h hL, aux_sym_876 _ (aux_sym_9505 W L), aux_sym_5985 L hL] at h3
  rw [zero_mul, sub_zero, Function.id_comp, show aux_sym_2804 (G.up (j + 1) L) ^ 2 = j * aux_sym_197 η from
    hG.aux_sym_9005 h (hL.comp (zmod_lem_146 (Nat.le_succ j)))] at h1
  obtain ⟨B, hB⟩ := aux_exists_lem_448 hL
  have aux_sym_2492 := (fN.eqv.aux_sym_35 hL).on hB.ge
  obtain ⟨ho, h_step_7475, h_step_29086, hk⟩ := aux_sym_158 ⟨fN.aux_sym_3123 L hL, aux_sym_2492⟩ ⟨cN.aux_sym_3123 L hL, (cN.eqv.aux_sym_35 hL).on hB.ge⟩
    ((hG.aux_sym_5057 h hL).trans hB.top.symm)
  refine ⟨by rw [aux_sym_876]; linarith, by rw [aux_sym_876]; linarith, fun a b ↦ ?_⟩
  rw [aux_sym_7494]
  refine (of_nnreal_lem_262 ho ⟨fN.aux_sym_3123 L hL, aux_sym_2492.aux_sym_6757⟩ ⟨h_step_7475, h_step_29086.aux_sym_6757⟩ ((aux_sym_1009.aux_sym_3123 L hL).smul b)
    ((hk _ ((aux_sym_6925 B).1.smul b _ ((aux_sym_1009.eqv.aux_sym_35 hL).on hB.ge))).2 ?_) a).1
  rw [hB.top, aux_sym_1725, aux_sym_1725, aux_sym_1725, aux_sym_876 _ (aux_sym_9505 W L), aux_sym_5985 L hL]
  nlinarith [mul_nonneg b.2 (sub_nonneg.2 h1), mul_nonneg b.2 h2]
theorem aux_lem_32039 : AuxStruct273 (aux_sym_7783 D η l j) :=
  aux_lem_25536 D η l j
theorem aux_lem_12730 {L} (hL : AuxNs2909 L) : aux_sym_7087 (aux_sym_6141 W (j + 1) L) (auxDef_6216 G L) (aux_sym_92 D η l j 1 1 L) ∧
    aux_sym_7087 (aux_sym_6141 W (j + 1) L) (G.up (j + 1) L) (aux_sym_92 D η l j 1 0 L) := by
  obtain ⟨h0, h1, hi⟩ := of_zmod_lem_65 hL
  refine ⟨?_, ?_⟩
  · rw [(nnreal_eq_of_zmod_lem_2 hL).1, show aux_sym_92 D η l j 1 1 L = aux_sym_9505 W (aux_sym_1611 p 0 ∘ L) ⊞₂ aux_sym_8376 D η l j (aux_sym_5456 p j ∘ L) by
      rw [aux_sym_92, of_zmod_nnreal_lem_37 (aux_sym_10382 (γ := 1) (.const 1)) hL, show aux_sym_7499 η l j 1 1
          0 = 1 by
        funext μ; simp only [aux_sym_7499, Pi.add_apply]; rcases aux_sym_10579 η l μ with h | h <;>
            split_ifs <;> simp_all,
        D.one _ h0]
      congr 1
      exact aux_eq_lem_11186 fun i hi ↦ congrArg (D.aux_sym_2265 · _) (funext fun μ ↦ by
        simp only [aux_sym_7499, Pi.add_apply]; split_ifs <;> simp_all <;> omega)]
    exact aux_lem_14911 hi (aux_lem_13361 h0.1) (aux_sym_9660 h0.1) (of_zmod_lem_220 h1) (hG.aux_sym_2841.eqv.aux_sym_35 h1) ((aux_lem_4690 D η
        l).eqv.aux_sym_35 h1) _
      (hG.aux_sym_3679 _ h1)
  · convert (hG.zmod_lt_lem_8 h (Nat.le_add_right j 1)).2.2.2.2.2 L hL using 2
    unfold aux_sym_92; congr 1; funext i μ; simp only [aux_sym_7499, Pi.add_apply]; split_ifs <;> simp_all <;>
        omega
set_option linter.unusedVariables false in
theorem aux_lem_17071 {G' : aux_sym_6687 W (j + 1)} (hG' : AuxStruct273 G') (hF : Le G' (aux_sym_9505 W)) (h₁ : Le (G.up (j + 1)) G')
    (h₂ : Le G' (auxDef_6216 G)) : Le (G'.up (j + 2)) (auxDef_6216 G') := by
  obtain ⟨aux_sym_1009, -, aux_sym_4399, -⟩ := hG.zmod_lt_lem_8 h (Nat.le_succ j)
  have h' : Le ((auxDef_6216 G).up (j + 1 + 1)) (auxDef_6216 G') := by
    rw [aux_eq_lem_1407 (Nat.le_succ j) G]; exact aux_lem_32161 aux_sym_1009.eqv aux_sym_4399 hG'.eqv h₁
  exact Le.trans (hG'.eqv.comp (zmod_lem_146 (Nat.le_succ (j + 1))))
    (aux_lem_20412 (hG.aux_sym_7143 h) (zmod_lem_146 (Nat.le_succ (j + 1)))) (aux_lem_14538 hG').eqv
    (aux_lem_6171 h₂ (zmod_lem_146 (Nat.le_succ (j + 1))) (aux_sym_3771 (Nat.le_succ (j + 1)))) h'
end aux_sym_8606

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
