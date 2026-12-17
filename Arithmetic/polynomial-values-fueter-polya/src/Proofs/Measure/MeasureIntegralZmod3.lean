module

public import Proofs.Prime.PrimeNnrealFinset2
public import Proofs.Finset.NnrealFinsetListEqZero

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs4970
open aux_sym_10020
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def nnrealDef_20 (η l : ℝ) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then aux_sym_6937 η l else 0
def nnrealFinsetSumDef_2 (η : ℝ) (Λ : Finset ℝ) : ℝ → ℝ≥0 := 1 - ∑ l ∈ Λ, aux_sym_6937 η l

theorem aux_lem_25878 : aux_sym_5666 p 0 := aux_sym_5666.const 0
theorem aux_lem_24873 : aux_sym_5666 p 1 := aux_sym_5666.const 1
theorem sum_mem_of_nnreal_finset_lem_2 {ι : Type} {s : Finset ι} {γ : ι → ℝ → ℝ≥0} (h : ∀ i ∈ s, aux_sym_5666 p (γ i)) :
    aux_sym_5666 p (∑ i ∈ s, γ i) := Finset.sum_induction γ _ (fun _ _ => aux_sym_5666.add) aux_lem_25878 h
theorem aux_lem_30232 (l : ℝ) (j i : ℕ) : aux_sym_5666 p (nnrealDef_20 η l j i) := by
  unfold nnrealDef_20
  split_ifs
  exacts [aux_sym_9561 η l, aux_lem_25878]
theorem aux_lem_3161 : aux_sym_5666 p (nnrealFinsetSumDef_2 η Λ) :=
  aux_lem_24873.aux_sym_60 (sum_mem_of_nnreal_finset_lem_2 (p := p) fun l _ => aux_sym_9561 η l).1

theorem aux_eq_lem_6640 (l μ : ℝ) : aux_sym_6937 η l μ * aux_sym_6937 η l μ = aux_sym_6937 η l μ := by
  by_cases hμ : μ ∈ aux_sym_3054 η l <;> simp [aux_sym_6937, hμ]
theorem aux_eq_zero_lem_790 {l : ℝ} (hl : l ∈ Λ) (μ : ℝ) : aux_sym_6937 η l μ * nnrealFinsetSumDef_2 η Λ μ = 0 := by
  by_cases hμ : μ ∈ aux_sym_3054 η l
  · have : aux_sym_6937 η l μ ≤ ∑ l ∈ Λ, aux_sym_6937 η l μ :=
      Finset.single_le_sum (f := (aux_sym_6937 η · μ)) (fun _ _ => zero_le) hl
    rw [aux_sym_6937, Set.indicator_of_mem hμ, Pi.one_apply] at this
    rw [nnrealFinsetSumDef_2, Pi.sub_apply, Finset.sum_apply, Pi.one_apply, tsub_eq_zero_of_le this, mul_zero]
  · rw [aux_sym_6937, Set.indicator_of_notMem hμ, zero_mul]

section Disjoint
variable (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → aux_sym_231 η l ≤ lo η l')
include hd
theorem aux_eq_lem_4621 {l l' μ : ℝ} (hl : l ∈ Λ) (hl' : l' ∈ Λ) (hμ : μ ∈ aux_sym_3054 η l) (hμ' : μ ∈ aux_sym_3054 η l') : l = l' := by
  rcases lt_trichotomy l l' with h | h | h
  exacts [absurd ((hμ.2.trans_le (hd l hl l' hl' h)).trans hμ'.1) (lt_irrefl μ), h,
    absurd ((hμ'.2.trans_le (hd l' hl' l hl h)).trans hμ.1) (lt_irrefl μ)]
theorem aux_eq_zero_lem_1889 {l l' : ℝ} (hl : l ∈ Λ) (hl' : l' ∈ Λ) (e : l ≠ l') (μ : ℝ) : aux_sym_6937 η l μ * aux_sym_6937 η l' μ = 0 := by
  by_cases hμ : μ ∈ aux_sym_3054 η l
  · rw [aux_sym_6937, aux_sym_6937, Set.indicator_of_notMem fun hμ' => e (aux_eq_lem_4621 hd hl hl' hμ hμ'), mul_zero]
  · rw [aux_sym_6937, Set.indicator_of_notMem hμ, zero_mul]
theorem sum_eq_lem_745 : ∑ l ∈ Λ, aux_sym_6937 η l + nnrealFinsetSumDef_2 η Λ = 1 := by
  funext μ
  rw [nnrealFinsetSumDef_2, Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
  refine add_tsub_cancel_of_le ?_
  by_cases hμ : ∃ l ∈ Λ, μ ∈ aux_sym_3054 η l
  · obtain ⟨l, hl, hμ⟩ := hμ
    rw [Finset.sum_eq_single_of_mem (f := (aux_sym_6937 η · μ)) l hl fun l' hl' e =>
      Set.indicator_of_notMem (fun hμ' => e (aux_eq_lem_4621 hd hl' hl hμ' hμ)) _]
    exact (Set.indicator_of_mem hμ _).le
  · rw [Finset.sum_eq_zero (f := (aux_sym_6937 η · μ)) fun l hl =>
      Set.indicator_of_notMem (fun hμ' => hμ ⟨l, hl, hμ'⟩) _]
    exact zero_le
end Disjoint

theorem aux_sym_8692 {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → aux_sym_1797 → ZMod (p ^ n)}
    (hE : AuxNs2909 fun ω α => E α ω) : AuxNs2909 fun ω (q : σ × Fin n) => aux_sym_1611 p q.2 (E q.1 ω) :=
  hE.comp (aux_lem_18682 ((Equiv.piCongrRight fun _ => Equiv.ofBijective _ (zmod_bijective_lem_5 (p := p) n)).trans
    (Equiv.curry σ (Fin n) (ZMod p)).symm))

variable (D) in
def zmodDef_190 (E : aux_sym_1797 → ZMod (p ^ n)) : Set W.M.F := {y | ∃ γ, (∀ i, aux_sym_5666 p (γ i)) ∧ y = nnreal_aux_3 D n γ E}

theorem aux_eq_lem_4841 : finsetSumDef_101 D n η Λ = nnreal_aux_3 D n fun _ => nnrealFinsetSumDef_2 η Λ := rfl
theorem aux_eq_lem_1282 {γ γ' : ℕ → ℝ → ℝ≥0} (h : ∀ i < n, γ i = γ' i) (E : aux_sym_1797 → ZMod (p ^ n)) :
    nnreal_aux_3 D n γ E = nnreal_aux_3 D n γ' E := aux_eq_lem_11186 fun i hi => by rw [h i (Finset.mem_range.1 hi)]

variable [W.IsDense] {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E)
include hE
theorem eq_of_nnreal_lem_90 {γ : ℕ → ℝ → ℝ≥0} (h : ∀ i, aux_sym_5666 p (γ i)) (c : ℝ≥0) :
    nnreal_aux_3 D n (c • γ) E = c • nnreal_aux_3 D n γ E := (integral_finset_eq_of_zmod_lem h h c hE).2.1
theorem aux_eq_zero_lem_521 : nnreal_aux_3 D n 0 E = 0 := by
  simpa using eq_of_nnreal_lem_90 (D := D) hE (γ := 0) (fun _ => aux_lem_25878) 0

theorem aux_lem_26008 : AuxNs938 (zmodDef_190 D E) := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun i : Fin n => aux_sym_1611 p i ∘ E)
    (hE.comp (aux_lem_18682 (Equiv.ofBijective _ (zmod_bijective_lem_5 (p := p) n))))
  refine flat.aux_decl_843 ⟨⟨0, fun _ => aux_lem_25878, (aux_eq_zero_lem_521 hE).symm⟩, ?_, ?_⟩ ?_
  · rintro c _ ⟨γ, hγ, rfl⟩
    exact ⟨c • γ, fun i => (hγ i).smul c, (eq_of_nnreal_lem_90 hE hγ c).symm⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨γ + γ', fun i => (hγ i).add (hγ' i), (integral_finset_eq_of_zmod_lem hγ hγ' 1 hE).1.symm⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact flat.aux_mem_lem_868 fun i hi => mem _ ⟨i, Finset.mem_range.1 hi⟩ (hγ i)

theorem sum_eq_of_nnreal_finset_lem_5 {ι : Type} (s : Finset ι) {γ : ι → ℕ → ℝ → ℝ≥0} (h : ∀ q i, aux_sym_5666 p (γ q i)) :
    aux_sym_4518 s (fun q => nnreal_aux_3 D n (γ q) E) = nnreal_aux_3 D n (∑ q ∈ s, γ q) E := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [aux_sym_8059, Finset.sum_empty, aux_eq_zero_lem_521 hE]
  | insert a s ha ih =>
    rw [eq_of_finset_lem_289 (aux_lem_26008 hE) ha fun q _ => ⟨γ q, h q, rfl⟩, ih, Finset.sum_insert ha,
      (integral_finset_eq_of_zmod_lem (h a) (fun i => Finset.sum_apply i s γ ▸ sum_mem_of_nnreal_finset_lem_2 fun q _ => h q i) 1 hE).1]

theorem aux_lem_11699 {l : ℝ} {j : ℕ} (hj : j ≤ n) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, aux_sym_5666 p (γ i)) :
    aux_sym_6129 (nnreal_aux_3 D n (nnrealDef_20 η l j) E) (nnreal_aux_3 D n γ E) =
      ∑ i ∈ Finset.range j, ∫ μ, ((aux_sym_6937 η l μ * γ i μ : ℝ≥0) : ℝ) ∂D.m := by
  rw [(integral_finset_eq_of_zmod_lem (aux_lem_30232 l j) hγ 1 hE).2.2, ← Finset.sum_subset (Finset.range_mono hj) fun i _ hi => by
    simp [nnrealDef_20, Finset.mem_range.not.1 hi]]
  exact Finset.sum_congr rfl fun i hi => by simp [nnrealDef_20, Finset.mem_range.1 hi]

omit hE in
theorem integral_eq_lem_21 {l : ℝ} (h : aux_sym_5591 p η l) : ∫ μ, (aux_sym_6937 η l μ : ℝ) ∂D.m = aux_sym_197 η := by
  rw [D.aux_sym_3515 (le_trans (by norm_num) h.aux_sym_9678), h.integral_eq_lem_21.1]

theorem aux_eq_lem_10891 {l : ℝ} (h : aux_sym_5591 p η l) {j : ℕ} (hj : j ≤ n) :
    aux_sym_6129 (nnreal_aux_3 D n (nnrealDef_20 η l j) E) (aux_sym_9505 W E) = j * aux_sym_197 η := by
  rw [← aux_sym_10185 (D := D) hE, aux_lem_11699 hE hj fun _ => aux_lem_24873]
  simp [integral_eq_lem_21 h]
theorem aux_eq_lem_12818 {l : ℝ} (h : aux_sym_5591 p η l) {j j' : ℕ} (hj : j ≤ j') (hj' : j' ≤ n) :
    aux_sym_6129 (nnreal_aux_3 D n (nnrealDef_20 η l j) E) (nnreal_aux_3 D n (nnrealDef_20 η l j') E) = j * aux_sym_197 η := by
  rw [aux_lem_11699 hE (hj.trans hj') (aux_lem_30232 l j'), Finset.sum_congr rfl fun i hi => by
    rw [nnrealDef_20, ite_eq_left ((Finset.mem_range.1 hi).trans_le hj)]]
  simp only [aux_eq_lem_6640, integral_eq_lem_21 h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
theorem aux_eq_zero_lem_756 {l : ℝ} (hl : l ∈ Λ) {j : ℕ} (hj : j ≤ n) :
    aux_sym_6129 (nnreal_aux_3 D n (nnrealDef_20 η l j) E) (finsetSumDef_101 D n η Λ E) = 0 := by
  rw [aux_eq_lem_4841, aux_lem_11699 hE hj fun _ => aux_lem_3161]
  simp [aux_eq_zero_lem_790 hl]
theorem aux_lem_2193 (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → aux_sym_231 η l ≤ lo η l') {l l' : ℝ} (hl : l ∈ Λ) (hl' : l' ∈ Λ)
    (e : l ≠ l') {j : ℕ} (hj : j ≤ n) (j' : ℕ) :
    aux_sym_6129 (nnreal_aux_3 D n (nnrealDef_20 η l j) E) (nnreal_aux_3 D n (nnrealDef_20 η l' j') E) = 0 := by
  rw [aux_lem_11699 hE hj (aux_lem_30232 l' j')]
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold nnrealDef_20
  split_ifs <;> simp [aux_eq_zero_lem_1889 hd hl hl' e]

theorem finset_eq_lem_84 (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → aux_sym_231 η l ≤ lo η l') :
    aux_sym_4518 Finset.univ (fun l : Λ => nnreal_aux_3 D n (nnrealDef_20 η l n) E) ⊞₂ finsetSumDef_101 D n η Λ E = aux_sym_9505 W E := by
  rw [sum_eq_of_nnreal_finset_lem_5 hE _ fun (l : Λ) => aux_lem_30232 l n, aux_eq_lem_4841, ← (integral_finset_eq_of_zmod_lem (fun i => Finset.sum_apply i _
    (fun l : Λ => nnrealDef_20 η l n) ▸ sum_mem_of_nnreal_finset_lem_2 fun l _ => aux_lem_30232 l n i) (fun _ => aux_lem_3161) 1 hE).1,
    ← aux_sym_10185 (D := D) hE]
  refine aux_eq_lem_1282 (fun i hi => ?_) E
  rw [Pi.add_apply, Finset.sum_apply, ← sum_eq_lem_745 hd, ← Finset.sum_coe_sort Λ]
  simp only [nnrealDef_20, ite_eq_left hi]

end aux_sym_4249.aux_sym_1256.AuxNs4970
