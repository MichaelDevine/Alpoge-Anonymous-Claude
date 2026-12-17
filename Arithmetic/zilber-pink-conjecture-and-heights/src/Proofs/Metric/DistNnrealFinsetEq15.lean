module
public import Proofs.Measure.MeasureDistLogLe22

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020

variable {K : Type} [Field K] (W : AuxStruct53 K) {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, aux_sym_1797 → Γ j}

theorem list_eq_lem_43 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {σ : Type} [DecidableEq σ]
    (u : σ → X) {i j : σ} (hij : i ≠ j) (hu : ∀ k, k ≠ i → k ≠ j → u k = 0) :
    ∀ l : List σ, l.Nodup →
      (l.map u).foldr (· ⊞₂ ·) 0 = (if i ∈ l then u i else 0) ⊞₂ (if j ∈ l then u j else 0)
  | [], _ => by simp
  | a :: t, hl => by
    have ha : a ∉ t := (List.nodup_cons.1 hl).1
    have ih := list_eq_lem_43 u hij hu t (List.nodup_cons.1 hl).2
    simp only [List.map_cons, List.foldr_cons, List.mem_cons]
    rw [ih]
    by_cases hai : a = i
    · subst hai
      have h_step_6138 : j ≠ a := Ne.symm hij
      simp [ha, h_step_6138]
    · by_cases haj : a = j
      · subst haj
        have hia : i ≠ a := Ne.symm hai
        simp only [ha, hia, false_or, if_false, true_or, if_true, aux_sym_4274]
        exact aux_sym_7494 _ _
      · have hia : i ≠ a := Ne.symm hai
        have h_step_6138 : j ≠ a := Ne.symm haj
        simp [hu a hai haj, hia, h_step_6138]

theorem sum_eq_of_nnreal_finset_lem_13 (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (aux_sym_5944 : AuxNs2970 Z) (hL : ∀ j, Loc (Z j)) {κ : Type} (s : Finset κ) (τ : κ → ι → ℝ≥0) :
    aux_sym_4518 s (fun i => aux_sym_4646 W Z (τ i)) = aux_sym_4646 W Z (∑ i ∈ s, τ i) := by
  have h0 : aux_sym_4646 W Z 0 = 0 := by simpa using eq_of_nnreal_lem_318 W (Z := Z) (0 : ℝ≥0) (0 : ι → ℝ≥0)
  have key : ∀ l : List κ, (l.map fun i => aux_sym_4646 W Z (τ i)).foldr (· ⊞₂ ·) 0 = aux_sym_4646 W Z (l.map τ).sum := by
    intro l
    induction l with
    | nil => simp [h0]
    | cons a t ih => simp only [List.map_cons, List.foldr_cons, List.sum_cons, ih, aux_eq_lem_13344 W hK aux_sym_5944 hL]
  unfold aux_sym_4518
  rw [key]
  congr 1
  exact Finset.sum_map_toList s τ

theorem aux_eq_lem_14283 [DecidableEq ι] (aux_sym_5944 : AuxNs2970 Z) (hL : ∀ j, Loc (Z j)) {i j : ι} (hij : i ≠ j) :
    aux_sym_9505 W (aux_sym_352 (Z i) (Z j)) = aux_sym_4646 W Z (Pi.single i 1 + Pi.single j 1) := by
  have hR : aux_sym_4646 W Z (Pi.single i 1 + Pi.single j 1) = aux_sym_9505 W (Z i) ⊞₂ aux_sym_9505 W (Z j) := by
    unfold aux_sym_4646 aux_sym_4518
    rw [list_eq_lem_43 _ hij ?_ _ (Finset.nodup_toList _)]
    · simp [Pi.single_apply, hij, Ne.symm hij]
    · intro k hki hkj
      simp [Pi.single_apply, hki, hkj]
  rw [hR]
  obtain ⟨g, I, hd, h_step_32633⟩ := aux_sym_5944.aux_lem_24768
  have key := (aux_sym_9780 (W := W) (of_finset_lem_76 (h_step_32633 i) (h_step_32633 j) (hd hij))).1
  have aux_sym_6589 : aux_decl_574 g (aux_sym_352 (Z i) (Z j)) = aux_sym_352 (aux_decl_574 g (Z i)) (aux_decl_574 g (Z j)) := rfl
  rw [← aux_sym_6589, ← aux_sym_7913 g ((hL i).aux_sym_352 (hL j)), ← aux_sym_7913 g (hL i), ← aux_sym_7913 g (hL j), ← aux_sym_5795] at key
  exact MulAction.injective g key

theorem sum_eq_lem_546 [DecidableEq ι] (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (aux_sym_5944 : AuxNs2970 Z) (hL : ∀ j, Loc (Z j)) {κ : Type} [Fintype κ]
    (e : κ → ι) (he : Function.Injective e) :
    aux_sym_9505 W (fun ω k => Z (e k) ω) = aux_sym_4646 W Z (∑ k, Pi.single (e k) 1) := by
  obtain ⟨g, I, hd, h_step_32633⟩ := aux_sym_5944.aux_lem_24768
  have h_step_22339 : ∀ j, Loc (aux_decl_574 g (Z j)) := fun j => (hL j).aux_decl_574 g
  have hY : AuxNs2970 fun j => aux_decl_574 g (Z j) := aux_sym_1069.of_finset_lem_367 h_step_32633 hd
  have h_step_28320 : AuxNs2970 fun k => aux_decl_574 g (Z (e k)) :=
    aux_sym_1069.of_finset_lem_367 (fun k => h_step_32633 (e k)) fun a b hab => hd (he.ne hab)
  have aux_sym_10209 : aux_sym_9505 W (fun ω k => aux_decl_574 g (Z (e k)) ω) =
      aux_sym_4646 W (fun j => aux_decl_574 g (Z j)) (∑ k, Pi.single (e k) 1) := by
    rw [← sum_eq_of_nnreal_finset_lem_13 W hK hY h_step_22339 Finset.univ,
      show aux_sym_9505 W (fun ω k => aux_decl_574 g (Z (e k)) ω) = aux_sym_4646 W (fun k => aux_decl_574 g (Z (e k))) 1 from
        (aux_eq_lem_4154 W h_step_28320 fun k => h_step_22339 (e k)).symm]
    simp only [eq_of_nnreal_lem_437]
    unfold aux_sym_4646
    simp
  have h_step_39879 : aux_sym_9505 W (fun ω k => aux_decl_574 g (Z (e k)) ω) = g • aux_sym_9505 W (fun ω k => Z (e k) ω) :=
    (aux_sym_7913 g (Loc.aux_decl_151 fun k => hL (e k))).symm
  have h_step_14397 : ∀ t : ι → ℝ≥0, aux_sym_4646 W (fun j => aux_decl_574 g (Z j)) t = g • aux_sym_4646 W Z t := by
    intro t
    unfold aux_sym_4646
    rw [eq_of_finset_lem_52]
    congr 1
    funext j
    rw [smul_comm, aux_sym_7913 g (hL j)]
  refine MulAction.injective g ?_
  show g • _ = g • _
  rw [← h_step_39879, ← h_step_14397]
  exact aux_sym_10209

theorem dist_sum_le_of_nnreal_lem (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) {Z' : ∀ j, aux_sym_1797 → Γ j} (h_step_29256 : AuxNs2970 fun j => aux_sym_352 (Z j) (Z' j)) (hL : ∀ j, Loc (Z j))
    (hL' : ∀ j, Loc (Z' j)) (t : ι → ℝ≥0) :
    dist (aux_sym_4646 W Z t) (aux_sym_4646 W Z' t) ^ 2 ≤ ∑ j, (t j : ℝ) ^ 2 * dist (aux_sym_9505 W (Z j)) (aux_sym_9505 W (Z' j)) ^ 2 := by
  obtain ⟨g, I, hd, h_step_32633⟩ := h_step_29256.aux_lem_24768
  have h1 : ∀ j, DependsOn (aux_decl_574 g (Z j)) (I j : Set aux_sym_247) := fun j _ _ h => congrArg Prod.fst (h_step_32633 j h)
  have h2 : ∀ j, DependsOn (aux_decl_574 g (Z' j)) (I j : Set aux_sym_247) := fun j _ _ h => congrArg Prod.snd (h_step_32633 j h)
  have h_step_22339 : ∀ j, Loc (aux_decl_574 g (Z j)) := fun j => (hL j).aux_decl_574 g
  have h_step_6018 : ∀ j, Loc (aux_decl_574 g (Z' j)) := fun j => (hL' j).aux_decl_574 g
  have h_step_23325 : AuxNs2970 fun j => aux_decl_574 g (Z j) := aux_sym_1069.of_finset_lem_367 h1 hd
  have h_step_15296 : AuxNs2970 fun j => aux_decl_574 g (Z' j) := aux_sym_1069.of_finset_lem_367 h2 hd
  have h_step_14397 : ∀ V : ∀ j, aux_sym_1797 → Γ j, (∀ j, Loc (V j)) → aux_sym_4646 W (fun j => aux_decl_574 g (V j)) t = g • aux_sym_4646 W V t := by
    intro V hV
    unfold aux_sym_4646
    rw [eq_of_finset_lem_52]
    congr 1
    funext j
    rw [smul_comm, aux_sym_7913 g (hV j)]
  have hF : ∀ j, dist (aux_sym_9505 W (Z j)) (aux_sym_9505 W (Z' j)) = dist (aux_sym_9505 W (aux_decl_574 g (Z j))) (aux_sym_9505 W (aux_decl_574 g (Z' j))) := by
    intro j
    rw [← aux_sym_7913 g (hL j), ← aux_sym_7913 g (hL' j), _root_.dist_smul]
  rw [← _root_.dist_smul g (aux_sym_4646 W Z t) (aux_sym_4646 W Z' t), ← h_step_14397 Z hL, ← h_step_14397 Z' hL']
  simp only [hF]
  have h_step_9400 : ∀ j, (t j : ℝ) * aux_sym_6129 (aux_sym_9505 W (aux_decl_574 g (Z j))) (aux_sym_9505 W (aux_decl_574 g (Z' j))) ≤
      aux_sym_6129 (aux_sym_9505 W (aux_decl_574 g (Z j))) (aux_sym_4646 W (fun j => aux_decl_574 g (Z' j)) t) := by
    intro j
    have hsum : ∑ k, aux_sym_6129 (aux_sym_9505 W (aux_decl_574 g (Z j))) (t k • aux_sym_9505 W (aux_decl_574 g (Z' k))) =
        (t j : ℝ) * aux_sym_6129 (aux_sym_9505 W (aux_decl_574 g (Z j))) (aux_sym_9505 W (aux_decl_574 g (Z' j))) := by
      rw [Finset.sum_eq_single j]
      · rw [eq_of_nnreal_lem_359]
      · intro k _ hkj
        rw [eq_of_nnreal_lem_359, (aux_sym_9780 (W := W) (of_finset_lem_76 (h1 j) (h2 k) (hd (Ne.symm hkj)))).2, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ j) h
    rw [← hsum]
    unfold aux_sym_4646
    exact sum_lem_175 _ _ _
  have hab : ∑ j, (t j : ℝ) ^ 2 * aux_sym_6129 (aux_sym_9505 W (aux_decl_574 g (Z j))) (aux_sym_9505 W (aux_decl_574 g (Z' j))) ≤
      aux_sym_6129 (aux_sym_4646 W (fun j => aux_decl_574 g (Z j)) t) (aux_sym_4646 W (fun j => aux_decl_574 g (Z' j)) t) := by
    have hb : ∑ j, aux_sym_6129 (aux_sym_4646 W (fun j => aux_decl_574 g (Z' j)) t) (t j • aux_sym_9505 W (aux_decl_574 g (Z j))) ≤
        aux_sym_6129 (aux_sym_4646 W (fun j => aux_decl_574 g (Z' j)) t) (aux_sym_4646 W (fun j => aux_decl_574 g (Z j)) t) := by
      conv_rhs => rw [show aux_sym_4646 W (fun j => aux_decl_574 g (Z j)) t =
        aux_sym_4518 Finset.univ (fun j => t j • aux_sym_9505 W (aux_decl_574 g (Z j))) from rfl]
      exact sum_lem_175 _ _ _
    calc ∑ j, (t j : ℝ) ^ 2 * aux_sym_6129 (aux_sym_9505 W (aux_decl_574 g (Z j))) (aux_sym_9505 W (aux_decl_574 g (Z' j)))
        = ∑ j, (t j : ℝ) * ((t j : ℝ) * aux_sym_6129 (aux_sym_9505 W (aux_decl_574 g (Z j))) (aux_sym_9505 W (aux_decl_574 g (Z' j)))) :=
          Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j, (t j : ℝ) * aux_sym_6129 (aux_sym_9505 W (aux_decl_574 g (Z j))) (aux_sym_4646 W (fun j => aux_decl_574 g (Z' j)) t) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h_step_9400 j) (t j).2
      _ = ∑ j, aux_sym_6129 (aux_sym_4646 W (fun j => aux_decl_574 g (Z' j)) t) (t j • aux_sym_9505 W (aux_decl_574 g (Z j))) :=
          Finset.sum_congr rfl fun j _ => by rw [eq_of_nnreal_lem_359, aux_sym_876]
      _ ≤ _ := hb
      _ = _ := aux_sym_876 _ _
  have hna : aux_sym_2804 (aux_sym_4646 W (fun j => aux_decl_574 g (Z j)) t) ^ 2 = ∑ j, (t j : ℝ) * t j * H (aux_decl_574 g (Z j)) := by
    rw [← aux_sym_2604, eq_of_nnreal_lem_197 W hK h_step_23325 h_step_22339]
  have hnb : aux_sym_2804 (aux_sym_4646 W (fun j => aux_decl_574 g (Z' j)) t) ^ 2 = ∑ j, (t j : ℝ) * t j * H (aux_decl_574 g (Z' j)) := by
    rw [← aux_sym_2604, eq_of_nnreal_lem_197 W hK h_step_15296 h_step_6018]
  have hr : ∀ j, (t j : ℝ) ^ 2 * dist (aux_sym_9505 W (aux_decl_574 g (Z j))) (aux_sym_9505 W (aux_decl_574 g (Z' j))) ^ 2 =
      (t j : ℝ) * t j * H (aux_decl_574 g (Z j)) + (t j : ℝ) * t j * H (aux_decl_574 g (Z' j)) -
        2 * ((t j : ℝ) ^ 2 * aux_sym_6129 (aux_sym_9505 W (aux_decl_574 g (Z j))) (aux_sym_9505 W (aux_decl_574 g (Z' j)))) := by
    intro j
    rw [dist_lem, aux_eq_lem_12804 (h_step_22339 j), aux_eq_lem_12804 (h_step_6018 j)]
    ring
  rw [dist_lem, hna, hnb, Finset.sum_congr rfl fun j _ => hr j, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith [hab]

end aux_sym_9833
