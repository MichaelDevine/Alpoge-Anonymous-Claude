module

public import Proofs.ArtinGalois.ArtinGaloisNs2948ArtinGalois568

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2948.CoreArithmeticNs368
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176

variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {𝒦 : Set X}

theorem core_arithmetic_eq_lem_86 (h : CoreArithmeticNs488 𝒦) {x y z : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (hz : z ∈ 𝒦) :
    x ⊞₂ (y ⊞₂ z) = y ⊞₂ (x ⊞₂ z) := by
  rw [← h.convex_measure_eq_lem_18 hx hy hz, convex_measure_eq_lem_5090 x y, h.convex_measure_eq_lem_18 hy hx hz]

theorem core_arithmetic_mem_lem_1108 (h : CoreArithmeticNs488 𝒦) : ∀ {l : List X}, (∀ x ∈ l, x ∈ 𝒦) → l.foldr (· ⊞₂ ·) 0 ∈ 𝒦
  | [], _ => h.zero
  | x :: _, hl => h.box _ (hl x List.mem_cons_self) _ (core_arithmetic_mem_lem_1108 h fun y hy => hl y (List.mem_cons_of_mem _ hy))

theorem core_arithmetic_eq_lem_2768 (h : CoreArithmeticNs488 𝒦) {l₁ l₂ : List X} (hp : l₁.Perm l₂) :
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
    exact core_arithmetic_eq_lem_86 h (hl y (by simp)) (hl x (by simp)) (core_arithmetic_mem_lem_1108 h fun z hz => hl z (by simp [hz]))
  | trans p₁ _ ih₁ ih₂ =>
    intro hl
    exact (ih₁ hl).trans (ih₂ fun z hz => hl z (p₁.symm.subset hz))

theorem core_arithmetic_mem_lem_430 {σ : Type} (h : CoreArithmeticNs488 𝒦) {s : Finset σ} {u : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    core_arithmetic_prop_lem_1546 s u ∈ 𝒦 := by
  unfold core_arithmetic_prop_lem_1546
  refine core_arithmetic_mem_lem_1108 h fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact hu i (Finset.mem_toList.1 hi)

theorem convex_measure_eq_lem_5106 {σ : Type} [DecidableEq σ] (h : CoreArithmeticNs488 𝒦) {s : Finset σ} {a : σ} (ha : a ∉ s)
    {u : σ → X} (hu : ∀ i ∈ insert a s, u i ∈ 𝒦) : core_arithmetic_prop_lem_1546 (insert a s) u = u a ⊞₂ core_arithmetic_prop_lem_1546 s u := by
  unfold core_arithmetic_prop_lem_1546
  rw [core_arithmetic_eq_lem_2768 h ((Finset.toList_insert ha).map u) fun x hx => ?_]
  · rfl
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact hu i (Finset.mem_toList.1 hi)

def matrix_linear_prop_of_mvpoly_poly_lem_16 {ι : Type} [Fintype ι] (b : ι → X) (c : ι → ℝ≥0) : X := core_arithmetic_prop_lem_1546 Finset.univ fun α => c α • b α

variable {ι : Type} [Fintype ι] {b : ι → X}

theorem convex_measure_mem_lem_322 (h : CoreArithmeticNs488 𝒦) (hb : ∀ α, b α ∈ 𝒦) (c : ι → ℝ≥0) : matrix_linear_prop_of_mvpoly_poly_lem_16 b c ∈ 𝒦 :=
  core_arithmetic_mem_lem_430 h fun α _ => h.smul _ _ (hb α)

theorem polynomial_rings_eq_lem_3152 (h : CoreArithmeticNs488 𝒦) (hb : ∀ α, b α ∈ 𝒦) (c c' : ι → ℝ≥0) :
    matrix_linear_prop_of_mvpoly_poly_lem_16 b c ⊞₂ matrix_linear_prop_of_mvpoly_poly_lem_16 b c' = matrix_linear_prop_of_mvpoly_poly_lem_16 b (c + c') := by
  unfold matrix_linear_prop_of_mvpoly_poly_lem_16
  rw [← CombinatoricsGraphVarNs.convex_measure_eq_lem_5844 h (fun α _ => h.smul _ _ (hb α)) (fun α _ => h.smul _ _ (hb α))]
  exact CombinatoricsGraphVarNs.convex_measure_eq_lem_5068 fun α _ => by rw [convex_measure_mem_lem_142]; rfl

theorem core_arithmetic_eq_zero_lem_928 (a : ℝ≥0) (c : ι → ℝ≥0) : a • matrix_linear_prop_of_mvpoly_poly_lem_16 b c = matrix_linear_prop_of_mvpoly_poly_lem_16 b (a • c) := by
  unfold matrix_linear_prop_of_mvpoly_poly_lem_16
  rw [CombinatoricsGraphVarNs.convex_measure_eq_lem_336]
  exact CombinatoricsGraphVarNs.convex_measure_eq_lem_5068 fun α _ => by rw [smul_smul]; rfl

theorem schemes_curves_eq_zero_of_submodule_lem (h : CoreArithmeticNs488 𝒦) : matrix_linear_prop_of_mvpoly_poly_lem_16 b (0 : ι → ℝ≥0) = 0 := by
  unfold matrix_linear_prop_of_mvpoly_poly_lem_16
  rw [CombinatoricsGraphVarNs.convex_measure_eq_lem_5068 (v := fun _ => (0 : X)) fun α _ => by simp,
    CombinatoricsGraphVarNs.card_eq_lem_654 h h.zero, CoreArithmeticNs3666.convex_measure_eq_zero_lem_2]

theorem matrix_linear_eq_of_matrix_zmod_lem_40 {σ : Type} [DecidableEq σ] (h : CoreArithmeticNs488 𝒦) (hb : ∀ α, b α ∈ 𝒦) (s : Finset σ)
    (c : σ → ι → ℝ≥0) : core_arithmetic_prop_lem_1546 s (fun j => matrix_linear_prop_of_mvpoly_poly_lem_16 b (c j)) = matrix_linear_prop_of_mvpoly_poly_lem_16 b (∑ j ∈ s, c j) := by
  induction s using Finset.induction_on with
  | empty => rw [CombinatoricsGraphVarNs.convex_measure_eq_zero_lem_830, Finset.sum_empty, schemes_curves_eq_zero_of_submodule_lem h]
  | insert a s ha ih =>
    rw [convex_measure_eq_lem_5106 h ha fun i _ => convex_measure_mem_lem_322 h hb _, ih, polynomial_rings_eq_lem_3152 h hb, Finset.sum_insert ha]

theorem matrix_linear_eq_lem_13622 [DecidableEq ι] (h : CoreArithmeticNs488 𝒦) (hb : ∀ α, b α ∈ 𝒦) (α : ι) : matrix_linear_prop_of_mvpoly_poly_lem_16 b (Pi.single α 1) = b α := by
  unfold matrix_linear_prop_of_mvpoly_poly_lem_16
  rw [← Finset.insert_erase (Finset.mem_univ α),
    convex_measure_eq_lem_5106 h (Finset.notMem_erase α _) fun i _ => h.smul _ _ (hb i),
    CombinatoricsGraphVarNs.convex_measure_eq_lem_5068 (v := fun _ => (0 : X)) fun i hi => by
      rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), CoreArithmeticNs3666.convex_measure_eq_zero_lem_22],
    CombinatoricsGraphVarNs.card_eq_lem_654 h h.zero, CoreArithmeticNs3666.convex_measure_eq_zero_lem_2, convex_measure_eq_lem_2852, Pi.single_eq_same, one_smul]

theorem sum_mem_lem_2082 (σ : ℕ → ℝ) (hσ : Antitone σ) {r : ℕ} (h0 : ∀ j, r ≤ j → σ j = 0) {i : ℕ} (hi : i ≤ r) :
    ∑ j ∈ Finset.Ico i r, (σ j - σ (j + 1)).toNNReal = (σ i).toNNReal := by
  rw [← Real.toNNReal_sum_of_nonneg fun j _ => sub_nonneg.2 (hσ (Nat.le_succ j)),
    Finset.sum_Ico_eq_sum_range]
  have e := Finset.sum_range_sub' (fun k => σ (i + k)) (r - i)
  simp only [Nat.add_sub_cancel' hi, h0 r le_rfl, sub_zero, add_zero] at e
  rw [← e]
  rfl

theorem abel (h : CoreArithmeticNs488 𝒦) {d : ℕ → X} (hd : ∀ i, d i ∈ 𝒦) (a : ℕ → ℝ≥0) (n : ℕ) :
    core_arithmetic_prop_lem_1546 (Finset.range n) (fun j => a j • core_arithmetic_prop_lem_1546 (Finset.range (j + 1)) d) =
      core_arithmetic_prop_lem_1546 (Finset.range n) (fun i => (∑ j ∈ Finset.Ico i n, a j) • d i) := by
  have hD : ∀ m, core_arithmetic_prop_lem_1546 (Finset.range m) d ∈ 𝒦 := fun m => core_arithmetic_mem_lem_430 h fun i _ => hd i
  induction n with
  | zero => simp
  | succ n ih =>
    rw [CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_2848 h (fun i _ => h.smul _ _ (hD _)), ih,
      CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_2848 h (fun i _ => h.smul _ _ (hd i))]
    have e1 : core_arithmetic_prop_lem_1546 (Finset.range n) (fun i => (∑ j ∈ Finset.Ico i (n + 1), a j) • d i) =
        core_arithmetic_prop_lem_1546 (Finset.range n) (fun i => (∑ j ∈ Finset.Ico i n, a j) • d i) ⊞₂
          core_arithmetic_prop_lem_1546 (Finset.range n) (fun i => a n • d i) := by
      rw [← CombinatoricsGraphVarNs.convex_measure_eq_lem_5844 h (fun i _ => h.smul _ _ (hd i)) (fun i _ => h.smul _ _ (hd i))]
      refine CombinatoricsGraphVarNs.convex_measure_eq_lem_5068 fun i hi => ?_
      rw [convex_measure_mem_lem_142, Finset.sum_Ico_succ_top (Nat.le_of_lt (Finset.mem_range.1 hi))]
    have e2 : a n • core_arithmetic_prop_lem_1546 (Finset.range (n + 1)) d = core_arithmetic_prop_lem_1546 (Finset.range n) (fun i => a n • d i) ⊞₂ a n • d n := by
      rw [CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_2848 h (fun i _ => hd i), convex_measure_eq_lem_5054, CombinatoricsGraphVarNs.convex_measure_eq_lem_336]
    rw [e1, e2, Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, zero_add]
    exact (h.convex_measure_eq_lem_18 (core_arithmetic_mem_lem_430 h fun i _ => h.smul _ _ (hd i)) (core_arithmetic_mem_lem_430 h fun i _ => h.smul _ _ (hd i))
      (h.smul _ _ (hd n))).symm

theorem sum_mem_lem_1430 {σ : Type} [DecidableEq σ] (h : CoreArithmeticNs488 𝒦) {y : X} (hy : y ∈ 𝒦) (a : σ → ℝ≥0)
    (s : Finset σ) : core_arithmetic_prop_lem_1546 s (fun j => a j • y) = (∑ j ∈ s, a j) • y := by
  induction s using Finset.induction_on with
  | empty => rw [CombinatoricsGraphVarNs.convex_measure_eq_zero_lem_830, Finset.sum_empty, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]
  | insert b s hb ih =>
    rw [convex_measure_eq_lem_5106 h hb fun i _ => h.smul _ _ hy, ih, convex_measure_mem_lem_142, Finset.sum_insert hb]

theorem core_arithmetic_eq_lem_4284 (h : CoreArithmeticNs488 𝒦) {d e : ℕ → X} (hd : ∀ i, d i ∈ 𝒦) (he : ∀ i, e i ∈ 𝒦) {c : X} (hc : c ∈ 𝒦)
    (σ : ℕ → ℝ) (hσ : Antitone σ) {r : ℕ} (h0 : ∀ j, r ≤ j → σ j = 0) :
    (core_arithmetic_prop_lem_1546 (Finset.range r) fun j => (σ j).toNNReal • (d j ⊞₂ e j)) ⊞₂
        ((core_arithmetic_prop_lem_1546 (Finset.range r) fun j => (σ 0 - σ j).toNNReal • e j) ⊞₂ (σ 0).toNNReal • c) =
      core_arithmetic_prop_lem_1546 (Finset.range r) fun j =>
        (σ j - σ (j + 1)).toNNReal • (core_arithmetic_prop_lem_1546 (Finset.range (j + 1)) d ⊞₂ (core_arithmetic_prop_lem_1546 (Finset.range r) e ⊞₂ c)) := by
  have hE : core_arithmetic_prop_lem_1546 (Finset.range r) e ∈ 𝒦 := core_arithmetic_mem_lem_430 h fun i _ => he i
  have hY : core_arithmetic_prop_lem_1546 (Finset.range r) e ⊞₂ c ∈ 𝒦 := h.box _ hE _ hc
  have hD : ∀ m, core_arithmetic_prop_lem_1546 (Finset.range m) d ∈ 𝒦 := fun m => core_arithmetic_mem_lem_430 h fun i _ => hd i
  have hpos : ∀ j, 0 ≤ σ j := fun j => by
    rcases le_total r j with hj | hj
    · rw [h0 j hj]
    · exact (h0 r le_rfl).symm.le.trans (hσ hj)
  have coreArithmeticDef_1016 : (core_arithmetic_prop_lem_1546 (Finset.range r) fun j =>
        (σ j - σ (j + 1)).toNNReal • (core_arithmetic_prop_lem_1546 (Finset.range (j + 1)) d ⊞₂ (core_arithmetic_prop_lem_1546 (Finset.range r) e ⊞₂ c))) =
      (core_arithmetic_prop_lem_1546 (Finset.range r) fun i => (σ i).toNNReal • d i) ⊞₂
        (σ 0).toNNReal • (core_arithmetic_prop_lem_1546 (Finset.range r) e ⊞₂ c) := by
    rw [CombinatoricsGraphVarNs.convex_measure_eq_lem_5068 (v := fun j => (σ j - σ (j + 1)).toNNReal • core_arithmetic_prop_lem_1546 (Finset.range (j + 1)) d ⊞₂
        (σ j - σ (j + 1)).toNNReal • (core_arithmetic_prop_lem_1546 (Finset.range r) e ⊞₂ c)) fun j _ => convex_measure_eq_lem_5054 _ _ _,
      CombinatoricsGraphVarNs.convex_measure_eq_lem_5844 h (fun j _ => h.smul _ _ (hD _)) (fun j _ => h.smul _ _ hY), abel h hd,
      sum_mem_lem_1430 h hY, Finset.range_eq_Ico, sum_mem_lem_2082 σ hσ h0 (Nat.zero_le r), ← Finset.range_eq_Ico]
    congr 1
    exact CombinatoricsGraphVarNs.convex_measure_eq_lem_5068 fun i hi =>
      by rw [sum_mem_lem_2082 σ hσ h0 (Nat.le_of_lt (Finset.mem_range.1 hi))]
  rw [coreArithmeticDef_1016, convex_measure_eq_lem_5054, CombinatoricsGraphVarNs.convex_measure_eq_lem_336]
  rw [CombinatoricsGraphVarNs.convex_measure_eq_lem_5068 (v := fun j => (σ j).toNNReal • d j ⊞₂ (σ j).toNNReal • e j) fun j _ => convex_measure_eq_lem_5054 _ _ _,
    CombinatoricsGraphVarNs.convex_measure_eq_lem_5844 h (fun j _ => h.smul _ _ (hd j)) (fun j _ => h.smul _ _ (he j))]
  have coreArithmeticDef_776 : (core_arithmetic_prop_lem_1546 (Finset.range r) fun j => (σ j).toNNReal • e j) ⊞₂
      (core_arithmetic_prop_lem_1546 (Finset.range r) fun j => (σ 0 - σ j).toNNReal • e j) =
      core_arithmetic_prop_lem_1546 (Finset.range r) fun j => (σ 0).toNNReal • e j := by
    rw [← CombinatoricsGraphVarNs.convex_measure_eq_lem_5844 h (fun j _ => h.smul _ _ (he j)) (fun j _ => h.smul _ _ (he j))]
    refine CombinatoricsGraphVarNs.convex_measure_eq_lem_5068 fun j _ => ?_
    rw [convex_measure_mem_lem_142, ← Real.toNNReal_add (hpos j) (sub_nonneg.2 (hσ (Nat.zero_le j))), add_sub_cancel]
  have hA : (core_arithmetic_prop_lem_1546 (Finset.range r) fun j => (σ j).toNNReal • d j) ∈ 𝒦 := core_arithmetic_mem_lem_430 h fun j _ => h.smul _ _ (hd j)
  have hB : (core_arithmetic_prop_lem_1546 (Finset.range r) fun j => (σ j).toNNReal • e j) ∈ 𝒦 := core_arithmetic_mem_lem_430 h fun j _ => h.smul _ _ (he j)
  have hC : (core_arithmetic_prop_lem_1546 (Finset.range r) fun j => (σ 0 - σ j).toNNReal • e j) ∈ 𝒦 :=
    core_arithmetic_mem_lem_430 h fun j _ => h.smul _ _ (he j)
  rw [h.convex_measure_eq_lem_18 hA hB (h.box _ hC _ (h.smul _ _ hc)), ← h.convex_measure_eq_lem_18 hB hC (h.smul _ _ hc), coreArithmeticDef_776]

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2948.CoreArithmeticNs368

end
