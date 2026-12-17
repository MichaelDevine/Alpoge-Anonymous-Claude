module

public import Proofs.Measure.MeasureGaloisNumberField23

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs6460.NnrealFinsetNs
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355

variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {𝒦 : Set X}

theorem aux_eq_lem_75 (h : AuxNs938 𝒦) {x y z : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (hz : z ∈ 𝒦) :
    x ⊞₂ (y ⊞₂ z) = y ⊞₂ (x ⊞₂ z) := by
  rw [← h.aux_lem_58 hx hy hz, aux_sym_7494 x y, h.aux_lem_58 hy hx hz]

theorem aux_mem_lem_2314 (h : AuxNs938 𝒦) : ∀ {l : List X}, (∀ x ∈ l, x ∈ 𝒦) → l.foldr (· ⊞₂ ·) 0 ∈ 𝒦
  | [], _ => h.zero
  | x :: _, hl => h.box _ (hl x List.mem_cons_self) _ (aux_mem_lem_2314 h fun y hy => hl y (List.mem_cons_of_mem _ hy))

theorem eq_of_list_lem_19 (h : AuxNs938 𝒦) {l₁ l₂ : List X} (hp : l₁.Perm l₂) :
    (∀ x ∈ l₁, x ∈ 𝒦) → l₁.foldr (· ⊞₂ ·) 0 = l₂.foldr (· ⊞₂ ·) 0 := by
  induction hp with
  | nil => intro _; rfl
  | cons x _ ih =>
    intro hl
    simp only [List.foldr_cons]
    rw [ih fun y hy => hl y (List.mem_cons_of_mem _ hy)]
  | swap x y _ =>
    intro hl
    simp only [List.foldr_cons]
    exact aux_eq_lem_75 h (hl y (by simp)) (hl x (by simp)) (aux_mem_lem_2314 h fun z hz => hl z (by simp [hz]))
  | trans p₁ _ ih₁ ih₂ =>
    intro hl
    exact (ih₁ hl).trans (ih₂ fun z hz => hl z (p₁.symm.subset hz))

theorem aux_mem_lem_868 {σ : Type} (h : AuxNs938 𝒦) {s : Finset σ} {u : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    aux_sym_4518 s u ∈ 𝒦 := by
  unfold aux_sym_4518
  refine aux_mem_lem_2314 h fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact hu i (Finset.mem_toList.1 hi)

theorem eq_of_finset_lem_289 {σ : Type} [DecidableEq σ] (h : AuxNs938 𝒦) {s : Finset σ} {a : σ} (ha : a ∉ s)
    {u : σ → X} (hu : ∀ i ∈ insert a s, u i ∈ 𝒦) : aux_sym_4518 (insert a s) u = u a ⊞₂ aux_sym_4518 s u := by
  unfold aux_sym_4518
  rw [eq_of_list_lem_19 h ((Finset.toList_insert ha).map u) fun x hx => ?_]
  · rfl
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact hu i (Finset.mem_toList.1 hi)

def aux_sym_378 {ι : Type} [Fintype ι] (b : ι → X) (c : ι → ℝ≥0) : X := aux_sym_4518 Finset.univ fun α => c α • b α

variable {ι : Type} [Fintype ι] {b : ι → X}

theorem aux_mem_lem_1601 (h : AuxNs938 𝒦) (hb : ∀ α, b α ∈ 𝒦) (c : ι → ℝ≥0) : aux_sym_378 b c ∈ 𝒦 :=
  aux_mem_lem_868 h fun α _ => h.smul _ _ (hb α)

theorem aux_sym_4866 (h : AuxNs938 𝒦) (hb : ∀ α, b α ∈ 𝒦) (c c' : ι → ℝ≥0) :
    aux_sym_378 b c ⊞₂ aux_sym_378 b c' = aux_sym_378 b (c + c') := by
  unfold aux_sym_378
  rw [← aux_sym_4366.aux_sym_8544 h (fun α _ => h.smul _ _ (hb α)) (fun α _ => h.smul _ _ (hb α))]
  exact aux_sym_4366.aux_eq_lem_11186 fun α _ => by rw [aux_sym_2792]; rfl

theorem eq_of_nnreal_lem_471 (a : ℝ≥0) (c : ι → ℝ≥0) : a • aux_sym_378 b c = aux_sym_378 b (a • c) := by
  unfold aux_sym_378
  rw [aux_sym_4366.aux_sym_670]
  exact aux_sym_4366.aux_eq_lem_11186 fun α _ => by rw [smul_smul]; rfl

theorem aux_lem_11381 (h : AuxNs938 𝒦) : aux_sym_378 b (0 : ι → ℝ≥0) = 0 := by
  unfold aux_sym_378
  rw [aux_sym_4366.aux_eq_lem_11186 (v := fun _ => (0 : X)) fun α _ => by simp,
    aux_sym_4366.nnreal_card_eq_of_finset_lem h h.zero, aux_sym_10020.eq_zero_of_nnreal_lem]

theorem aux_eq_lem_9184 {σ : Type} [DecidableEq σ] (h : AuxNs938 𝒦) (hb : ∀ α, b α ∈ 𝒦) (s : Finset σ)
    (c : σ → ι → ℝ≥0) : aux_sym_4518 s (fun j => aux_sym_378 b (c j)) = aux_sym_378 b (∑ j ∈ s, c j) := by
  induction s using Finset.induction_on with
  | empty => rw [aux_sym_4366.aux_sym_8059, Finset.sum_empty, aux_lem_11381 h]
  | insert a s ha ih =>
    rw [eq_of_finset_lem_289 h ha fun i _ => aux_mem_lem_1601 h hb _, ih, aux_sym_4866 h hb, Finset.sum_insert ha]

theorem aux_eq_lem_16126 [DecidableEq ι] (h : AuxNs938 𝒦) (hb : ∀ α, b α ∈ 𝒦) (α : ι) : aux_sym_378 b (Pi.single α 1) = b α := by
  unfold aux_sym_378
  rw [← Finset.insert_erase (Finset.mem_univ α),
    eq_of_finset_lem_289 h (Finset.notMem_erase α _) fun i _ => h.smul _ _ (hb i),
    aux_sym_4366.aux_eq_lem_11186 (v := fun _ => (0 : X)) fun i hi => by
      rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), aux_sym_10020.nnreal_eq_zero_lem_2],
    aux_sym_4366.nnreal_card_eq_of_finset_lem h h.zero, aux_sym_10020.eq_zero_of_nnreal_lem, aux_sym_4274, Pi.single_eq_same, one_smul]

theorem sum_eq_lem_900 (σ : ℕ → ℝ) (hσ : Antitone σ) {r : ℕ} (h0 : ∀ j, r ≤ j → σ j = 0) {i : ℕ} (hi : i ≤ r) :
    ∑ j ∈ Finset.Ico i r, (σ j - σ (j + 1)).toNNReal = (σ i).toNNReal := by
  rw [← Real.toNNReal_sum_of_nonneg fun j _ => sub_nonneg.2 (hσ (Nat.le_succ j)),
    Finset.sum_Ico_eq_sum_range]
  have e := Finset.sum_range_sub' (fun k => σ (i + k)) (r - i)
  simp only [Nat.add_sub_cancel' hi, h0 r le_rfl, sub_zero, add_zero] at e
  rw [← e]
  rfl

theorem abel (h : AuxNs938 𝒦) {d : ℕ → X} (hd : ∀ i, d i ∈ 𝒦) (a : ℕ → ℝ≥0) (n : ℕ) :
    aux_sym_4518 (Finset.range n) (fun j => a j • aux_sym_4518 (Finset.range (j + 1)) d) =
      aux_sym_4518 (Finset.range n) (fun i => (∑ j ∈ Finset.Ico i n, a j) • d i) := by
  have hD : ∀ m, aux_sym_4518 (Finset.range m) d ∈ 𝒦 := fun m => aux_mem_lem_868 h fun i _ => hd i
  induction n with
  | zero => simp
  | succ n ih =>
    rw [aux_sym_4366.finset_eq_lem_73 h (fun i _ => h.smul _ _ (hD _)), ih,
      aux_sym_4366.finset_eq_lem_73 h (fun i _ => h.smul _ _ (hd i))]
    have e1 : aux_sym_4518 (Finset.range n) (fun i => (∑ j ∈ Finset.Ico i (n + 1), a j) • d i) =
        aux_sym_4518 (Finset.range n) (fun i => (∑ j ∈ Finset.Ico i n, a j) • d i) ⊞₂
          aux_sym_4518 (Finset.range n) (fun i => a n • d i) := by
      rw [← aux_sym_4366.aux_sym_8544 h (fun i _ => h.smul _ _ (hd i)) (fun i _ => h.smul _ _ (hd i))]
      refine aux_sym_4366.aux_eq_lem_11186 fun i hi => ?_
      rw [aux_sym_2792, Finset.sum_Ico_succ_top (Nat.le_of_lt (Finset.mem_range.1 hi))]
    have e2 : a n • aux_sym_4518 (Finset.range (n + 1)) d = aux_sym_4518 (Finset.range n) (fun i => a n • d i) ⊞₂ a n • d n := by
      rw [aux_sym_4366.finset_eq_lem_73 h (fun i _ => hd i), aux_sym_7451, aux_sym_4366.aux_sym_670]
    rw [e1, e2, Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, zero_add]
    exact (h.aux_lem_58 (aux_mem_lem_868 h fun i _ => h.smul _ _ (hd i)) (aux_mem_lem_868 h fun i _ => h.smul _ _ (hd i))
      (h.smul _ _ (hd n))).symm

theorem sum_eq_of_nnreal_finset_lem_12 {σ : Type} [DecidableEq σ] (h : AuxNs938 𝒦) {y : X} (hy : y ∈ 𝒦) (a : σ → ℝ≥0)
    (s : Finset σ) : aux_sym_4518 s (fun j => a j • y) = (∑ j ∈ s, a j) • y := by
  induction s using Finset.induction_on with
  | empty => rw [aux_sym_4366.aux_sym_8059, Finset.sum_empty, aux_sym_10020.nnreal_eq_zero_lem_2]
  | insert b s hb ih =>
    rw [eq_of_finset_lem_289 h hb fun i _ => h.smul _ _ hy, ih, aux_sym_2792, Finset.sum_insert hb]

theorem finset_lem_18 (h : AuxNs938 𝒦) {d e : ℕ → X} (hd : ∀ i, d i ∈ 𝒦) (he : ∀ i, e i ∈ 𝒦) {c : X} (hc : c ∈ 𝒦)
    (σ : ℕ → ℝ) (hσ : Antitone σ) {r : ℕ} (h0 : ∀ j, r ≤ j → σ j = 0) :
    (aux_sym_4518 (Finset.range r) fun j => (σ j).toNNReal • (d j ⊞₂ e j)) ⊞₂
        ((aux_sym_4518 (Finset.range r) fun j => (σ 0 - σ j).toNNReal • e j) ⊞₂ (σ 0).toNNReal • c) =
      aux_sym_4518 (Finset.range r) fun j =>
        (σ j - σ (j + 1)).toNNReal • (aux_sym_4518 (Finset.range (j + 1)) d ⊞₂ (aux_sym_4518 (Finset.range r) e ⊞₂ c)) := by
  have hE : aux_sym_4518 (Finset.range r) e ∈ 𝒦 := aux_mem_lem_868 h fun i _ => he i
  have hY : aux_sym_4518 (Finset.range r) e ⊞₂ c ∈ 𝒦 := h.box _ hE _ hc
  have hD : ∀ m, aux_sym_4518 (Finset.range m) d ∈ 𝒦 := fun m => aux_mem_lem_868 h fun i _ => hd i
  have hpos : ∀ j, 0 ≤ σ j := fun j => by
    rcases le_total r j with hj | hj
    · rw [h0 j hj]
    · exact (h0 r le_rfl).symm.le.trans (hσ hj)
  have aux_sym_3783 : (aux_sym_4518 (Finset.range r) fun j =>
        (σ j - σ (j + 1)).toNNReal • (aux_sym_4518 (Finset.range (j + 1)) d ⊞₂ (aux_sym_4518 (Finset.range r) e ⊞₂ c))) =
      (aux_sym_4518 (Finset.range r) fun i => (σ i).toNNReal • d i) ⊞₂
        (σ 0).toNNReal • (aux_sym_4518 (Finset.range r) e ⊞₂ c) := by
    rw [aux_sym_4366.aux_eq_lem_11186 (v := fun j => (σ j - σ (j + 1)).toNNReal • aux_sym_4518 (Finset.range (j + 1)) d ⊞₂
        (σ j - σ (j + 1)).toNNReal • (aux_sym_4518 (Finset.range r) e ⊞₂ c)) fun j _ => aux_sym_7451 _ _ _,
      aux_sym_4366.aux_sym_8544 h (fun j _ => h.smul _ _ (hD _)) (fun j _ => h.smul _ _ hY), abel h hd,
      sum_eq_of_nnreal_finset_lem_12 h hY, Finset.range_eq_Ico, sum_eq_lem_900 σ hσ h0 (Nat.zero_le r), ← Finset.range_eq_Ico]
    congr 1
    exact aux_sym_4366.aux_eq_lem_11186 fun i hi =>
      by rw [sum_eq_lem_900 σ hσ h0 (Nat.le_of_lt (Finset.mem_range.1 hi))]
  rw [aux_sym_3783, aux_sym_7451, aux_sym_4366.aux_sym_670]
  rw [aux_sym_4366.aux_eq_lem_11186 (v := fun j => (σ j).toNNReal • d j ⊞₂ (σ j).toNNReal • e j) fun j _ => aux_sym_7451 _ _ _,
    aux_sym_4366.aux_sym_8544 h (fun j _ => h.smul _ _ (hd j)) (fun j _ => h.smul _ _ (he j))]
  have aux_sym_2954 : (aux_sym_4518 (Finset.range r) fun j => (σ j).toNNReal • e j) ⊞₂
      (aux_sym_4518 (Finset.range r) fun j => (σ 0 - σ j).toNNReal • e j) =
      aux_sym_4518 (Finset.range r) fun j => (σ 0).toNNReal • e j := by
    rw [← aux_sym_4366.aux_sym_8544 h (fun j _ => h.smul _ _ (he j)) (fun j _ => h.smul _ _ (he j))]
    refine aux_sym_4366.aux_eq_lem_11186 fun j _ => ?_
    rw [aux_sym_2792, ← Real.toNNReal_add (hpos j) (sub_nonneg.2 (hσ (Nat.zero_le j))), add_sub_cancel]
  have hA : (aux_sym_4518 (Finset.range r) fun j => (σ j).toNNReal • d j) ∈ 𝒦 := aux_mem_lem_868 h fun j _ => h.smul _ _ (hd j)
  have hB : (aux_sym_4518 (Finset.range r) fun j => (σ j).toNNReal • e j) ∈ 𝒦 := aux_mem_lem_868 h fun j _ => h.smul _ _ (he j)
  have hC : (aux_sym_4518 (Finset.range r) fun j => (σ 0 - σ j).toNNReal • e j) ∈ 𝒦 :=
    aux_mem_lem_868 h fun j _ => h.smul _ _ (he j)
  rw [h.aux_lem_58 hA hB (h.box _ hC _ (h.smul _ _ hc)), ← h.aux_lem_58 hB hC (h.smul _ _ hc), aux_sym_2954]

end aux_sym_10207.AuxNs3964.AuxNs6460.NnrealFinsetNs

end
