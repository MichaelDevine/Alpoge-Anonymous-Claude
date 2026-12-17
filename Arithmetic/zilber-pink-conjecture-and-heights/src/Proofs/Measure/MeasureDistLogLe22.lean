module
public import Proofs.Metric.DistLogNnreal11
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureLogFinsetEq2
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureSubgroupFinsetEq
public import Proofs.Measure.MeasureZmodPrimeNonempty12
public import Proofs.Measure.MeasureFilterDistEqZero3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020

variable {K : Type} [Field K] (W : AuxStruct53 K)

theorem dist_le_of_log_card_lem_3 {Γ : Type} [Fintype Γ] {Z Z' : aux_sym_1797 → Γ} (h : Loc Z) (h' : Loc Z') {τ T : ℝ}
    (hτ : aux_sym_297 (fun ω => Z ω ≠ Z' ω) ≤ τ) (hτ2 : τ ≤ 1 / 2) (hT : Real.log (Fintype.card Γ) ≤ T) :
    dist (aux_sym_9505 W Z) (aux_sym_9505 W Z') ≤ 2 * aux_sym_2300 τ T := by
  set aux_sym_9551 := aux_sym_297 (fun ω => Z ω ≠ Z' ω) with hpe
  have h_step_36230 : 0 ≤ aux_sym_9551 := by simp only [hpe, aux_sym_297]; exact MeasureTheory.measureReal_nonneg
  have h_step_31128 : 0 ≤ τ := h_step_36230.trans hτ
  have hcard : ∀ Y : aux_sym_1797 → Γ, (Set.range Y).ncard ≤ Fintype.card Γ := fun Y =>
    (Set.ncard_le_ncard (Set.subset_univ _)).trans (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])
  have h1 := log_le_lem_851 h h' (hcard Z)
  have h2 := log_le_lem_851 h' h (hcard Z')
  have hsym : aux_sym_297 (fun ω => Z' ω ≠ Z ω) = aux_sym_9551 := by simp only [hpe, ne_comm]
  have h_step_16059 : H (aux_sym_352 Z' Z) = H (aux_sym_352 Z Z') := by
    apply le_antisymm
    · exact aux_le_lem_9674 (h.aux_sym_352 h') fun ω ω' e => by
        simp only [Prod.ext_iff] at e ⊢; exact ⟨e.2, e.1⟩
    · exact aux_le_lem_9674 (h'.aux_sym_352 h) fun ω ω' e => by
        simp only [Prod.ext_iff] at e ⊢; exact ⟨e.2, e.1⟩
  have h_step_24100 : Real.binEntropy aux_sym_9551 ≤ Real.binEntropy τ :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨h_step_36230, by linarith⟩ ⟨h_step_31128, by linarith⟩ hτ
  have aux_sym_5417 : aux_sym_9551 * Real.log (Fintype.card Γ) ≤ τ * T :=
    mul_le_mul hτ hT (Real.log_natCast_nonneg _) h_step_31128
  have hA : H (aux_sym_352 Z Z') - H Z' ≤ Real.binEntropy τ + τ * T := by linarith
  have hB : H (aux_sym_352 Z Z') - H Z ≤ Real.binEntropy τ + τ * T := by
    rw [← h_step_16059]; rw [hsym] at h2; linarith
  calc dist (aux_sym_9505 W Z) (aux_sym_9505 W Z') ≤ √(H (aux_sym_352 Z Z') - H Z') + √(H (aux_sym_352 Z Z') - H Z) := dist_le_lem_249 h h'
    _ ≤ aux_sym_2300 τ T + aux_sym_2300 τ T := add_le_add (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB)
    _ = 2 * aux_sym_2300 τ T := by ring

section Box

variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {σ : Type}

theorem aux_sym_670 (c : ℝ≥0) (s : Finset σ) (u : σ → X) : c • aux_sym_4518 s u = aux_sym_4518 s fun i => c • u i := by
  unfold aux_sym_4518
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, aux_sym_10020.aux_sym_7451, ih]

theorem eq_of_finset_lem_228 [DecidableEq σ] (s : Finset σ) (u : σ → X) {j : σ} (hj : j ∈ s)
    (h0 : ∀ i ∈ s, i ≠ j → u i = 0) : aux_sym_4518 s u = u j := by
  unfold aux_sym_4518
  have key : ∀ l : List σ, l.Nodup → (∀ i ∈ l, i ≠ j → u i = 0) →
      List.foldr (· ⊞₂ ·) 0 (l.map u) = if j ∈ l then u j else 0 := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons a l ih =>
      intro hnd hz
      rw [List.nodup_cons] at hnd
      have ih' := ih hnd.2 fun i hi hij => hz i (List.mem_cons_of_mem a hi) hij
      simp only [List.map_cons, List.foldr_cons, ih']
      by_cases ha : a = j
      · subst ha
        simp [hnd.1]
      · rw [hz a (by simp) ha, aux_sym_10020.aux_sym_3680]
        simp [List.mem_cons, Ne.symm ha]
  rw [key s.toList s.nodup_toList fun i hi hij => h0 i (Finset.mem_toList.1 hi) hij]
  simp [hj]

theorem list_mem_lem_7 {𝒦 : Set X} (h : AuxNs938 𝒦) (l : List σ) {u : σ → X} (hu : ∀ i, u i ∈ 𝒦) :
    List.foldr (· ⊞₂ ·) 0 (l.map u) ∈ 𝒦 := by
  induction l with
  | nil => exact h.zero
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.box _ (hu a) _ ih

theorem aux_mem_lem_868 {𝒦 : Set X} (h : AuxNs938 𝒦) (s : Finset σ) {u : σ → X} (hu : ∀ i, u i ∈ 𝒦) :
    aux_sym_4518 s u ∈ 𝒦 :=
  list_mem_lem_7 h _ hu

theorem aux_eq_lem_2624 {𝒦 : Set X} (h : AuxNs938 𝒦) {a A b B : X} (ha : a ∈ 𝒦) (hA : A ∈ 𝒦) (hb : b ∈ 𝒦)
    (hB : B ∈ 𝒦) : a ⊞₂ A ⊞₂ (b ⊞₂ B) = a ⊞₂ b ⊞₂ (A ⊞₂ B) := by
  rw [h.aux_lem_58 ha hA (h.box _ hb _ hB), ← h.aux_lem_58 hA hb hB, aux_sym_7494 A b, h.aux_lem_58 hb hA hB,
    ← h.aux_lem_58 ha hb (h.box _ hA _ hB)]

theorem aux_eq_lem_3692 {𝒦 : Set X} (h : AuxNs938 𝒦) (s : Finset σ) {u v : σ → X} (hu : ∀ i, u i ∈ 𝒦)
    (aux_sym_6589 : ∀ i, v i ∈ 𝒦) : aux_sym_4518 s u ⊞₂ aux_sym_4518 s v = aux_sym_4518 s fun i => u i ⊞₂ v i := by
  unfold aux_sym_4518
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [← ih, aux_eq_lem_2624 h (hu a) (list_mem_lem_7 h l hu) (aux_sym_6589 a) (list_mem_lem_7 h l aux_sym_6589)]

theorem sum_eq_lem_800 {𝒦 : Set X} (h : AuxNs938 𝒦) {z : X} (hz : z ∈ 𝒦) (s : Finset σ) {u : σ → X}
    (hu : ∀ i, u i ∈ 𝒦) : aux_sym_6129 z (aux_sym_4518 s u) = ∑ i ∈ s, aux_sym_6129 z (u i) := by
  rw [← Finset.sum_map_toList]
  unfold aux_sym_4518
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    rw [h.add _ (hu a) _ (list_mem_lem_7 h l hu) _ hz, ih]

end Box

variable {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, aux_sym_1797 → Γ j}

omit [Fintype ι] in
theorem list_eq_of_finset_lem_6 {I : ι → Finset aux_sym_247} (h_step_32633 : ∀ j, DependsOn (Z j) (I j : Set aux_sym_247))
    (hd : Pairwise fun j k => Disjoint (I j) (I k)) (l : List ι) (hl : l.Nodup) :
    aux_sym_9505 W (fun ω (j : {j // j ∈ l}) => Z j.1 ω) = List.foldr (· ⊞₂ ·) 0 (l.map fun j => aux_sym_9505 W (Z j)) := by
  classical
  induction l with
  | nil =>
    rw [List.map_nil, List.foldr_nil, ← aux_eq_zero_lem_579 (W := W) ()]
    exact aux_eq_lem_12077 (fun _ _ _ => funext fun j => absurd j.2 (by simp)) fun _ _ _ => rfl
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have hdl : DependsOn (fun ω (j : {j // j ∈ l}) => Z j.1 ω) (l.toFinset.biUnion I : Set aux_sym_247) := by
      intro x y hxy
      funext j
      exact h_step_32633 j.1 fun i hi => hxy i (Finset.mem_coe.2 (Finset.mem_biUnion.2
        ⟨j.1, List.mem_toFinset.2 j.2, Finset.mem_coe.1 hi⟩))
    have hdis : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hd fun h => hl.1 (h ▸ List.mem_toFinset.1 hj)
    rw [List.map_cons, List.foldr_cons, ← ih hl.2, ← (aux_sym_9780 (W := W) (of_finset_lem_76 (h_step_32633 a) hdl hdis)).1]
    apply aux_eq_lem_12077
    · intro ω ω' e
      simp only [aux_sym_352, Prod.ext_iff] at e
      funext ⟨j, hj⟩
      rcases List.mem_cons.1 hj with rfl | hj'
      · exact e.1
      · exact congrFun e.2 ⟨j, hj'⟩
    · intro ω ω' e
      exact Prod.ext (congrFun e ⟨a, by simp⟩) (funext fun j => congrFun e ⟨j.1, List.mem_cons_of_mem a j.2⟩)

theorem finset_eq_lem_125 {I : ι → Finset aux_sym_247} (h_step_32633 : ∀ j, DependsOn (Z j) (I j : Set aux_sym_247))
    (hd : Pairwise fun j k => Disjoint (I j) (I k)) :
    aux_sym_9505 W (fun ω j => Z j ω) = aux_sym_4518 Finset.univ fun j => aux_sym_9505 W (Z j) := by
  unfold aux_sym_4518
  rw [← list_eq_of_finset_lem_6 W h_step_32633 hd _ (Finset.nodup_toList _)]
  apply aux_eq_lem_12077
  · intro ω ω' e
    funext j
    exact congrFun e ⟨j, Finset.mem_toList.2 (Finset.mem_univ j)⟩
  · intro ω ω' e
    funext j
    exact congrFun e j.1

theorem aux_lem_10195 (hL : ∀ j, Loc (Z j)) : Loc fun ω j => Z j ω := by
  classical
  choose I hI using hL
  refine ⟨Finset.univ.biUnion I, fun x y hxy => funext fun j => hI j fun i hi => hxy i ?_⟩
  exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finset.mem_coe.1 hi⟩)

theorem aux_eq_zero_lem_2120 (aux_sym_5944 : AuxNs2970 Z) (hL : ∀ j, Loc (Z j)) {j k : ι} (hjk : j ≠ k) :
    aux_sym_6129 (aux_sym_9505 W (Z j)) (aux_sym_9505 W (Z k)) = 0 := by
  obtain ⟨g, I, hd, h_step_32633⟩ := aux_sym_5944.aux_lem_24768
  rw [← aux_sym_5245 g, aux_sym_7913 g (hL j), aux_sym_7913 g (hL k)]
  exact (aux_sym_9780 (of_finset_lem_76 (h_step_32633 j) (h_step_32633 k) (hd hjk))).2

private theorem eq_of_finset_lem_235 (c : Core W) {σ : Type} (s : Finset σ) (u : σ → c.W'.M.F) :
    c.aux_decl_62 (aux_sym_4518 s u) = aux_sym_4518 s fun i => c.aux_decl_62 (u i) := by
  unfold aux_sym_4518
  generalize s.toList = l
  induction l with
  | nil =>
    simp only [List.map_nil, List.foldr_nil]
    exact c.aux_eq_zero_lem_633
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, c.aux_eq_lem_1073, ih]

theorem eq_of_nnreal_lem_73 (c : Core W) (hL : ∀ j, Loc (Z j)) (t : ι → ℝ≥0) : c.aux_decl_62 (aux_sym_4646 c.W' Z t) = aux_sym_4646 W Z t := by
  unfold aux_sym_4646
  rw [eq_of_finset_lem_235]
  congr 1
  funext j
  rw [c.eq_of_nnreal_lem_250, c.aux_eq_lem_12468 (hL j)]

theorem aux_mem_lem_527 (c : Core W) (aux_sym_5944 : AuxNs2970 Z) (hL : ∀ j, Loc (Z j)) :
    ∃ 𝒦 : Set c.W'.M.F, AuxNs938 𝒦 ∧ ∀ j, aux_sym_9505 c.W' (Z j) ∈ 𝒦 := by
  obtain ⟨𝒦, h_step_11735, hmem, -⟩ := aux_mem_lem_1470 (W := c.W') aux_sym_5944 (x := fun j => aux_sym_9505 c.W' (Z j))
    fun j => ⟨aux_lem_13361 (hL j), aux_sym_9660 (hL j)⟩
  exact ⟨𝒦, h_step_11735, hmem⟩

theorem sum_eq_of_nnreal_lem_17 {𝒦 : Set W.M.F} (h_step_11735 : AuxNs938 𝒦) (hmem : ∀ j, aux_sym_9505 W (Z j) ∈ 𝒦) {z : W.M.F} (hz : z ∈ 𝒦)
    (s : ι → ℝ≥0) : aux_sym_6129 z (aux_sym_4646 W Z s) = ∑ j, (s j : ℝ) * aux_sym_6129 z (aux_sym_9505 W (Z j)) := by
  unfold aux_sym_4646
  rw [sum_eq_lem_800 h_step_11735 hz _ fun i => h_step_11735.smul _ _ (hmem i)]
  simp only [aux_sym_10020.eq_of_nnreal_lem_359]

theorem eq_of_nnreal_lem_318 (c : ℝ≥0) (t : ι → ℝ≥0) : aux_sym_4646 W Z (c • t) = c • aux_sym_4646 W Z t := by
  simp only [aux_sym_4646, aux_sym_670, Pi.smul_apply, smul_eq_mul, mul_smul]

theorem eq_of_nnreal_lem_437 [DecidableEq ι] (j : ι) (c : ℝ≥0) : aux_sym_4646 W Z (Pi.single j c) = c • aux_sym_9505 W (Z j) := by
  unfold aux_sym_4646
  rw [eq_of_finset_lem_228 _ _ (Finset.mem_univ j) fun i _ hij => by simp [Pi.single_apply, hij]]
  simp

theorem aux_eq_lem_13344 (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (aux_sym_5944 : AuxNs2970 Z) (hL : ∀ j, Loc (Z j)) (t t' : ι → ℝ≥0) :
    aux_sym_4646 W Z (t + t') = aux_sym_4646 W Z t ⊞₂ aux_sym_4646 W Z t' := by
  obtain ⟨c⟩ := aux_lem_16577 hK W
  obtain ⟨𝒦, h_step_11735, hmem⟩ := aux_mem_lem_527 W c aux_sym_5944 hL
  rw [← eq_of_nnreal_lem_73 W c hL, ← eq_of_nnreal_lem_73 W c hL, ← eq_of_nnreal_lem_73 W c hL, ← c.aux_eq_lem_1073]
  congr 1
  unfold aux_sym_4646
  rw [aux_eq_lem_3692 h_step_11735 _ (fun i => h_step_11735.smul _ _ (hmem i)) fun i => h_step_11735.smul _ _ (hmem i)]
  congr 1
  funext j
  rw [Pi.add_apply, aux_sym_10020.aux_sym_2792]

theorem eq_of_nnreal_lem_197 (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (aux_sym_5944 : AuxNs2970 Z) (hL : ∀ j, Loc (Z j)) (t t' : ι → ℝ≥0) :
    aux_sym_6129 (aux_sym_4646 W Z t) (aux_sym_4646 W Z t') = ∑ j, (t j : ℝ) * t' j * H (Z j) := by
  obtain ⟨c⟩ := aux_lem_16577 hK W
  obtain ⟨𝒦, h_step_11735, hmem⟩ := aux_mem_lem_527 W c aux_sym_5944 hL
  rw [← eq_of_nnreal_lem_73 W c hL, ← eq_of_nnreal_lem_73 W c hL, (c.aux_eq_lem_14581 _ _).1]
  have hm : aux_sym_4646 c.W' Z t ∈ 𝒦 := aux_mem_lem_868 h_step_11735 _ fun i => h_step_11735.smul _ _ (hmem i)
  rw [sum_eq_of_nnreal_lem_17 c.W' h_step_11735 hmem hm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [aux_sym_10020.aux_sym_876, sum_eq_of_nnreal_lem_17 c.W' h_step_11735 hmem (hmem k), Finset.sum_eq_single k]
  · rw [aux_sym_10020.aux_sym_2604, aux_eq_lem_12804 (hL k)]
    ring
  · intro j _ hjk
    rw [aux_eq_zero_lem_2120 c.W' aux_sym_5944 hL (Ne.symm hjk), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ k) h

theorem aux_eq_lem_4154 (aux_sym_5944 : AuxNs2970 Z) (hL : ∀ j, Loc (Z j)) : aux_sym_4646 W Z 1 = aux_sym_9505 W (fun ω j => Z j ω) := by
  obtain ⟨g, I, hd, h_step_32633⟩ := aux_sym_5944.aux_lem_24768
  apply MulAction.injective g
  simp only [aux_sym_4646, eq_of_finset_lem_52, Pi.one_apply, one_smul]
  rw [aux_sym_7913 g (aux_lem_10195 hL)]
  have h1 : (fun j => g • aux_sym_9505 W (Z j)) = fun j => aux_sym_9505 W (aux_decl_574 g (Z j)) := funext fun j => aux_sym_7913 g (hL j)
  rw [h1]
  exact (finset_eq_lem_125 W (Z := fun j => aux_decl_574 g (Z j)) h_step_32633 hd).symm

end aux_sym_9833
