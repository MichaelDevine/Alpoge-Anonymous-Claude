module

public import Proofs.Prime.PrimeNnrealFinset5
public import Proofs.Metric.DistNnrealFinsetEq12

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs4970
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256
open aux_sym_10020
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def nnrealDef_20 (η l : ℝ) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then aux_sym_6937 η l else 0
def nnrealFinsetSumDef_2 (η : ℝ) (Λ : Finset ℝ) : ℝ → ℝ≥0 := 1 - ∑ l ∈ Λ, aux_sym_6937 η l

theorem aux_lem_25878 : aux_sym_5666 p 0 := aux_sym_5666.const 0
theorem aux_lem_24873 : aux_sym_5666 p 1 := aux_sym_5666.const 1
theorem sum_mem_of_nnreal_finset_lem_2 {ι : Type} {s : Finset ι} {γ : ι → ℝ → ℝ≥0}
    (h : ∀ i ∈ s, aux_sym_5666 p (γ i)) :
    aux_sym_5666 p (∑ i ∈ s, γ i) :=
  Finset.sum_induction _ (aux_sym_5666 p) (fun _ _ => aux_sym_5666.add) aux_lem_25878 h
theorem aux_lem_30232 (l : ℝ) (j i : ℕ) : aux_sym_5666 p (nnrealDef_20 η l j i) := by
  unfold nnrealDef_20
  split_ifs
  exacts [aux_sym_9561 η l, aux_lem_25878]
theorem aux_lem_3161 : aux_sym_5666 p (nnrealFinsetSumDef_2 η Λ) :=
  aux_lem_24873.aux_sym_60 (sum_mem_of_nnreal_finset_lem_2 (p := p) fun l _ => aux_sym_9561 η l).1
theorem aux_eq_lem_6640 (l μ : ℝ) : aux_sym_6937 η l μ * aux_sym_6937 η l μ = aux_sym_6937 η l μ := by
  by_cases h : μ ∈ aux_sym_3054 η l <;> simp [aux_sym_6937, h]
theorem aux_eq_zero_lem_790 {l : ℝ} (hl : l ∈ Λ) (μ : ℝ) : aux_sym_6937 η l μ * nnrealFinsetSumDef_2 η Λ μ = 0 := by
  by_cases h : μ ∈ aux_sym_3054 η l
  · simpa [aux_sym_6937, nnrealFinsetSumDef_2, h, tsub_eq_zero_iff_le] using
      Finset.single_le_sum (f := (aux_sym_6937 η · μ)) (fun _ _ => zero_le) hl
  · simp [aux_sym_6937, h]
section Disjoint
variable (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → aux_sym_231 η l ≤ lo η l')
include hd
theorem aux_eq_lem_4621 {l l' μ : ℝ} (hl : l ∈ Λ) (hl' : l' ∈ Λ) (hμ : μ ∈ aux_sym_3054 η l)
    (hμ' : μ ∈ aux_sym_3054 η l') : l = l' :=
  le_antisymm (not_lt.1 fun e => lt_asymm (hμ'.2.trans_le (hd l' hl' l hl e)) hμ.1)
    (not_lt.1 fun e => lt_asymm (hμ.2.trans_le (hd l hl l' hl' e)) hμ'.1)
theorem aux_eq_zero_lem_1889 {l l' : ℝ} (hl : l ∈ Λ) (hl' : l' ∈ Λ) (e : l ≠ l') (μ : ℝ) :
    aux_sym_6937 η l μ * aux_sym_6937 η l' μ = 0 := by
  by_cases h : μ ∈ aux_sym_3054 η l
  · have h' : μ ∉ aux_sym_3054 η l' := fun h' => e (aux_eq_lem_4621 hd hl hl' h h')
    simp [aux_sym_6937, h']
  · simp [aux_sym_6937, h]
theorem sum_eq_lem_745 : ∑ l ∈ Λ, aux_sym_6937 η l + nnrealFinsetSumDef_2 η Λ = 1 :=
  add_tsub_cancel_of_le fun μ => by
    by_cases hex : ∃ l ∈ Λ, μ ∈ aux_sym_3054 η l
    · obtain ⟨l, hl, hμ⟩ := hex
      rw [Finset.sum_apply, Finset.sum_eq_single_of_mem l hl fun l' hl' e => by
        simpa [aux_sym_6937, hμ] using aux_eq_zero_lem_1889 hd hl hl' e.symm μ]
      simp [aux_sym_6937, hμ]
    · rw [Finset.sum_apply, Finset.sum_eq_zero fun l hl => by
        simpa [aux_sym_6937] using fun h => hex ⟨l, hl, h⟩]
      exact zero_le
end Disjoint

theorem aux_sym_8692 {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → aux_sym_1797 → ZMod (p ^ n)}
    (hE : AuxNs2909 fun ω α => E α ω) : AuxNs2909 fun ω (q : σ × Fin n) => aux_sym_1611 p q.2 (E q.1 ω) :=
  hE.comp (aux_lem_18682 (((Equiv.refl σ).arrowCongr (.ofBijective _ (zmod_bijective_lem_5 n))).trans
    (Equiv.curry _ _ _).symm))
variable (D) in
def zmodDef_190 (E : aux_sym_1797 → ZMod (p ^ n)) : Set W.M.F :=
  {y | ∃ γ, (∀ i, aux_sym_5666 p (γ i)) ∧ y = nnreal_aux_3 D n γ E}

theorem aux_eq_lem_4841 : finsetSumDef_101 D n η Λ = nnreal_aux_3 D n fun _ => nnrealFinsetSumDef_2 η Λ := rfl
theorem aux_eq_lem_1282 {γ γ' : ℕ → ℝ → ℝ≥0} (h : ∀ i < n, γ i = γ' i) (E : aux_sym_1797 → ZMod (p ^ n)) :
    nnreal_aux_3 D n γ E = nnreal_aux_3 D n γ' E :=
  aux_eq_lem_11186 fun i hi => by rw [h i (Finset.mem_range.1 hi)]
variable [W.IsDense] {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E)
include hE
theorem eq_of_nnreal_lem_90 {γ : ℕ → ℝ → ℝ≥0} (h : ∀ i, aux_sym_5666 p (γ i)) (c : ℝ≥0) :
    nnreal_aux_3 D n (c • γ) E = c • nnreal_aux_3 D n γ E :=
  (integral_finset_eq_of_zmod_lem h h c hE).2.1
theorem aux_eq_zero_lem_521 : nnreal_aux_3 D n 0 E = 0 := by
  simpa [aux_sym_10020.nnreal_eq_zero_lem_2] using eq_of_nnreal_lem_90 (D := D) hE (fun _ => aux_lem_25878) 0
theorem aux_lem_26008 : AuxNs938 (zmodDef_190 D E) := by
  obtain ⟨𝒦, h_step_11735, mem, -⟩ :=
    D.flat (E := fun i : Fin n => aux_sym_1611 p i ∘ E)
      (hE.comp (aux_lem_18682 (.ofBijective _ (zmod_bijective_lem_5 n))))
  refine h_step_11735.aux_decl_843 ⟨⟨0, fun _ => aux_lem_25878, (aux_eq_zero_lem_521 hE).symm⟩, ?_, ?_⟩ ?_
  · rintro a _ ⟨γ, hγ, rfl⟩
    exact ⟨a • γ, fun i => (hγ i).smul a, (eq_of_nnreal_lem_90 hE hγ a).symm⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨γ + γ', fun i => (hγ i).add (hγ' i), (integral_finset_eq_of_zmod_lem hγ hγ' 0 hE).1.symm⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact h_step_11735.aux_mem_lem_868 fun i hi => mem (γ i) ⟨i, Finset.mem_range.1 hi⟩ (hγ i)
theorem sum_eq_of_nnreal_finset_lem_5 {ι : Type} (s : Finset ι) {γ : ι → ℕ → ℝ → ℝ≥0} (h : ∀ q i, aux_sym_5666 p (γ q i)) :
    aux_sym_4518 s (fun q => nnreal_aux_3 D n (γ q) E) = nnreal_aux_3 D n (∑ q ∈ s, γ q) E := by
  classical
  have hf := aux_lem_26008 (D := D) hE
  induction s using Finset.induction_on with
  | empty => simpa using (aux_eq_zero_lem_521 (D := D) hE).symm
  | insert a s ha ih =>
    have hs : ∀ i, aux_sym_5666 p ((∑ q ∈ s, γ q) i) := fun i => by
      rw [Finset.sum_apply]; exact sum_mem_of_nnreal_finset_lem_2 fun q _ => h q i
    rw [eq_of_finset_lem_289 hf ha fun q _ => ⟨γ q, h q, rfl⟩, ih, Finset.sum_insert ha]
    exact ((integral_finset_eq_of_zmod_lem (h a) hs 0 hE).1).symm
theorem aux_lem_11699 {l : ℝ} {j : ℕ} (hj : j ≤ n) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, aux_sym_5666 p (γ i)) :
    aux_sym_6129 (nnreal_aux_3 D n (nnrealDef_20 η l j) E) (nnreal_aux_3 D n γ E) =
      ∑ i ∈ Finset.range j, ∫ μ, ((aux_sym_6937 η l μ * γ i μ : ℝ≥0) : ℝ) ∂D.m := by
  rw [(integral_finset_eq_of_zmod_lem (D := D) (fun i => aux_lem_30232 l j i) hγ 0 hE).2.2,
    ← Finset.sum_subset (Finset.range_mono hj)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp [nnrealDef_20, Finset.mem_range.1 hi]
  · intro i _ hi
    simp [nnrealDef_20, Finset.mem_range.not.1 hi]
omit hE in
theorem integral_eq_lem_21 {l : ℝ} (h : aux_sym_5591 p η l) : ∫ μ, (aux_sym_6937 η l μ : ℝ) ∂D.m = aux_sym_197 η := by
  rw [D.aux_sym_3515 (le_trans (by norm_num) h.aux_sym_9678)]
  exact h.integral_eq_lem_21.1
theorem aux_eq_lem_10891 {l : ℝ} (h : aux_sym_5591 p η l) {j : ℕ} (hj : j ≤ n) :
    aux_sym_6129 (nnreal_aux_3 D n (nnrealDef_20 η l j) E) (aux_sym_9505 W E) = j * aux_sym_197 η := by
  rw [← aux_sym_10185 (D := D) hE, aux_lem_11699 (D := D) hE hj fun _ => aux_lem_24873]
  simp [integral_eq_lem_21 h]
theorem aux_eq_lem_12818 {l : ℝ} (h : aux_sym_5591 p η l) {j j' : ℕ} (hj : j ≤ j') (hj' : j' ≤ n) :
    aux_sym_6129 (nnreal_aux_3 D n (nnrealDef_20 η l j) E) (nnreal_aux_3 D n (nnrealDef_20 η l j') E) = j * aux_sym_197 η := by
  rw [aux_lem_11699 (D := D) hE (hj.trans hj') fun i => aux_lem_30232 l j' i,
    Finset.sum_eq_card_nsmul (b := aux_sym_197 η) fun i hi => ?_]
  · simp
  simp only [nnrealDef_20, if_pos ((Finset.mem_range.1 hi).trans_le hj), aux_eq_lem_6640, integral_eq_lem_21 h]
theorem aux_eq_zero_lem_756 {l : ℝ} (hl : l ∈ Λ) {j : ℕ} (hj : j ≤ n) :
    aux_sym_6129 (nnreal_aux_3 D n (nnrealDef_20 η l j) E) (finsetSumDef_101 D n η Λ E) = 0 := by
  rw [aux_eq_lem_4841, aux_lem_11699 (D := D) hE hj fun _ => aux_lem_3161]
  simp [aux_eq_zero_lem_790 hl]
theorem aux_lem_2193 (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → aux_sym_231 η l ≤ lo η l') {l l' : ℝ} (hl : l ∈ Λ)
    (hl' : l' ∈ Λ) (e : l ≠ l') {j : ℕ} (hj : j ≤ n) (j' : ℕ) :
    aux_sym_6129 (nnreal_aux_3 D n (nnrealDef_20 η l j) E) (nnreal_aux_3 D n (nnrealDef_20 η l' j') E) = 0 := by
  rw [aux_lem_11699 (D := D) hE hj fun i => aux_lem_30232 l' j' i]
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold nnrealDef_20
  split_ifs <;> simp [aux_eq_zero_lem_1889 hd hl hl' e]
theorem finset_eq_lem_84 (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → aux_sym_231 η l ≤ lo η l') :
    aux_sym_4518 Finset.univ (fun l : Λ => nnreal_aux_3 D n (nnrealDef_20 η l n) E) ⊞₂ finsetSumDef_101 D n η Λ E = aux_sym_9505 W E := by
  rw [sum_eq_of_nnreal_finset_lem_5 (D := D) hE _ fun q : Λ => aux_lem_30232 (η := η) q n, aux_eq_lem_4841,
    ← (integral_finset_eq_of_zmod_lem (D := D) ?_ (fun _ => aux_lem_3161) 0 hE).1, ← aux_sym_10185 (D := D) hE]
  · refine aux_eq_lem_1282 (fun i hi => ?_) E
    simp only [Pi.add_apply, Finset.sum_apply, nnrealDef_20, if_pos hi, Finset.sum_coe_sort Λ (aux_sym_6937 η)]
    exact sum_eq_lem_745 hd
  · exact fun i => by rw [Finset.sum_apply]; exact sum_mem_of_nnreal_finset_lem_2 fun q _ => aux_lem_30232 _ _ _
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs4970
