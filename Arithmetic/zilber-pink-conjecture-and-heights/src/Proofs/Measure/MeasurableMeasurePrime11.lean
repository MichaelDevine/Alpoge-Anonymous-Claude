module
public import Proofs.Measure.MeasureZmodPrime172
public import Proofs.Finset.NnrealFinsetCard19
public import Proofs.Measure.MeasureIntegralZmod15
public import Proofs.Measure.MeasureIntegrableIntegral113
public import Proofs.Measure.MeasurableMeasureIntegral114
public import Proofs.Measure.MeasureMatrixTendsto13
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureZmodFinsetIff2
public import Proofs.Measure.MeasurableMeasureFinsetLe2
public import Proofs.Topology.TendstoNhdsFilter25
public import Proofs.Measure.MeasureFilterContinuousEq3
public import Proofs.Measure.MeasureMatrixZmodEq21
public import Proofs.Measure.MeasurableMeasureIntegrableNe4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone.AuxNs2022
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {n : ℕ}

def nnrealDef_93 (p : ℕ) (a : ℕ → ℝ → ℝ≥0) (m : ℕ) : ℝ → ℝ≥0 := aux_sym_9833.aux_sym_23 p (a m - a (m + 1))

def low (p : ℕ) (a : ℕ → ℝ → ℝ≥0) (m i : ℕ) : ℝ → ℝ≥0 := if i < m + 1 then nnrealDef_93 p a m else 0

theorem of_measurable_nnreal_lem_3 {f : ℝ → ℝ≥0} (hf : Measurable f) {B : ℝ≥0} (hB : ∀ μ, f μ ≤ B) : aux_sym_8188 p (aux_sym_9833.aux_sym_23 p f) := by
  refine ⟨⟨hf.indicator (show MeasurableSet (aux_decl_165 p) from measurableSet_Ioo), ⟨B, ?_⟩⟩,
    fun μ hμ => Set.indicator_of_notMem hμ f⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (Set.indicator_le_self _ f μ).trans (hB μ)

theorem sum_mem_of_nnreal_finset_lem_2 (s : Finset ℕ) {f : ℕ → ℝ → ℝ≥0} (h : ∀ q, aux_sym_5666 p (f q)) :
    aux_sym_5666 p (∑ q ∈ s, f q) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact aux_sym_5666.const (p := p) 0
  | insert q s hq ih => rw [Finset.sum_insert hq]; exact (h q).add ih

omit [Fact p.Prime] in
theorem finset_sum_lem_10 {a : ℕ → ℝ → ℝ≥0} (hanti : ∀ m μ, a (m + 1) μ ≤ a m μ) (aux_sym_6647 : ∀ m, n ≤ m → a m = 0)
    {i : ℕ} (hi : i < n) (μ : ℝ) : ∑ m ∈ Finset.range n, low p a m i μ = aux_sym_9833.aux_sym_23 p (a i) μ := by
  have h_step_51017 : ∀ m, low p a m i μ = if i ≤ m then aux_sym_9833.aux_sym_23 p (a m - a (m + 1)) μ else 0 := by
    intro m
    unfold low nnrealDef_93
    by_cases h : i < m + 1
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
      rfl
  simp only [h_step_51017]
  by_cases hμ : μ ∈ aux_decl_165 p
  · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ, Pi.sub_apply]
    have hA : Antitone fun m => a m μ := antitone_nat_of_succ_le fun m => hanti m μ
    have step : ∀ N, i ≤ N →
        ∑ m ∈ Finset.range N, (if i ≤ m then a m μ - a (m + 1) μ else 0) = a i μ - a N μ := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base =>
        rw [tsub_self]
        exact Finset.sum_eq_zero fun m hm => if_neg (by simp at hm; omega)
      | succ N hN ih =>
        rw [Finset.sum_range_succ, ih, if_pos hN, tsub_add_tsub_cancel (hA hN) (hA (Nat.le_succ N))]
    rw [step n hi.le, aux_sym_6647 n le_rfl]
    simp
  · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ, ite_self, Finset.sum_const_zero]

theorem finset_sum_lt_lem_9 {𝒦 : Set W.M.F} (h : AuxNs938 𝒦) {u : ℕ → W.M.F} {z : W.M.F} (hz : z ∈ 𝒦) :
    ∀ k, (∀ i < k, u i ∈ 𝒦) →
      aux_sym_4518 (Finset.range k) u ∈ 𝒦 ∧ aux_sym_6129 z (aux_sym_4518 (Finset.range k) u) = ∑ m ∈ Finset.range k, aux_sym_6129 z (u m)
  | 0, _ => by simp [aux_sym_4366.aux_sym_8059, h.zero, aux_sym_6129, aux_sym_2804]
  | k + 1, hu => by
    obtain ⟨hm, hs⟩ := finset_sum_lt_lem_9 h hz k fun i hi => hu i (by omega)
    rw [aux_sym_4366.finset_eq_lem_73 h hu, Finset.sum_range_succ, h.add _ hm _ (hu k (by omega)) _ hz, hs]
    exact ⟨h.box _ hm _ (hu k (by omega)), rfl⟩

variable {W' : zmodPrimeDef_17 p}

theorem aux_eq_lem_2416 {𝒦 : Set W'.M.F} (h : AuxNs938 𝒦) {x y z : W'.M.F} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦)
    (hz : z ∈ 𝒦) : (x ⊞₂ y) ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  have e := aux_sym_4366.aux_eq_lem_11881 h hy hz hx h.zero
  simp only [aux_sym_10020.aux_sym_4274] at e
  rw [aux_sym_10020.aux_sym_7494 x (y ⊞₂ z), e, aux_sym_10020.aux_sym_7494 y x]

theorem aux_eq_lem_12084 {𝒦 : Set W'.M.F} (h : AuxNs938 𝒦) {x y r : W'.M.F} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦)
    (hr : r ∈ 𝒦) : x ⊞₂ (y ⊞₂ r) = y ⊞₂ (x ⊞₂ r) := by
  rw [← aux_eq_lem_2416 h hx hy hr, aux_sym_10020.aux_sym_7494 x y, aux_eq_lem_2416 h hy hx hr]

theorem aux_mem_lem_2314 {𝒦 : Set W'.M.F} (h : AuxNs938 𝒦) :
    ∀ {l : List W'.M.F}, (∀ x ∈ l, x ∈ 𝒦) → l.foldr (· ⊞₂ ·) 0 ∈ 𝒦
  | [], _ => h.zero
  | x :: l, hl => h.box _ (hl x List.mem_cons_self) _ (aux_mem_lem_2314 h fun y hy => hl y (List.mem_cons_of_mem _ hy))

theorem eq_of_list_lem_19 {𝒦 : Set W'.M.F} (h : AuxNs938 𝒦) {l₁ l₂ : List W'.M.F} (hp : l₁.Perm l₂) :
    (∀ x ∈ l₁, x ∈ 𝒦) → l₁.foldr (· ⊞₂ ·) 0 = l₂.foldr (· ⊞₂ ·) 0 := by
  induction hp with
  | nil => intro _; rfl
  | cons x _ ih =>
    intro hl
    simp only [List.foldr_cons]
    rw [ih fun y hy => hl y (List.mem_cons_of_mem _ hy)]
  | swap x y l =>
    intro hl
    simp only [List.foldr_cons]
    exact aux_eq_lem_12084 h (hl y (by simp)) (hl x (by simp)) (aux_mem_lem_2314 h fun z hz => hl z (by simp [hz]))
  | trans p₁ _ ih₁ ih₂ =>
    intro hl
    exact (ih₁ hl).trans (ih₂ fun z hz => hl z (p₁.symm.subset hz))

theorem aux_mem_lem_868 {σ : Type} {𝒦 : Set W'.M.F} (h : AuxNs938 𝒦) {s : Finset σ} {u : σ → W'.M.F}
    (hu : ∀ i ∈ s, u i ∈ 𝒦) : aux_sym_4518 s u ∈ 𝒦 := by
  unfold aux_sym_4518
  refine aux_mem_lem_2314 h fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact hu i (Finset.mem_toList.1 hi)

theorem eq_of_finset_lem_113 {σ : Type} [DecidableEq σ] {𝒦 : Set W'.M.F} (h : AuxNs938 𝒦) {s : Finset σ} {a : σ}
    (ha : a ∉ s) {u : σ → W'.M.F} (hu : ∀ i ∈ insert a s, u i ∈ 𝒦) : aux_sym_4518 (insert a s) u = u a ⊞₂ aux_sym_4518 s u := by
  unfold aux_sym_4518
  rw [eq_of_list_lem_19 h ((Finset.toList_insert ha).map u) fun x hx => ?_]
  · rfl
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact hu i (Finset.mem_toList.1 hi)

theorem eq_of_finset_lem_103 {σ : Type} [DecidableEq σ] {𝒦 : Set W'.M.F} (h : AuxNs938 𝒦) {s t : Finset σ}
    (hd : Disjoint s t) {u : σ → W'.M.F} (hu : ∀ i ∈ s ∪ t, u i ∈ 𝒦) : aux_sym_4518 (s ∪ t) u = aux_sym_4518 s u ⊞₂ aux_sym_4518 t u := by
  induction s using Finset.induction_on with
  | empty => simp [aux_sym_4366.aux_sym_8059]
  | insert a s ha ih =>
    have hat : a ∉ t := Finset.disjoint_left.1 hd (Finset.mem_insert_self a s)
    have hd' : Disjoint s t := Finset.disjoint_of_subset_left (Finset.subset_insert a s) hd
    have hs : ∀ i ∈ s ∪ t, u i ∈ 𝒦 := fun i hi =>
      hu i (Finset.mem_union.2 ((Finset.mem_union.1 hi).imp_left (Finset.mem_insert_of_mem)))
    rw [Finset.insert_union, eq_of_finset_lem_113 h (by simp [ha, hat]) fun i hi => hu i (by rwa [Finset.insert_union]),
      ih hd' hs, eq_of_finset_lem_113 h ha fun i hi => hu i (Finset.mem_union_left _ hi)]
    exact (aux_eq_lem_2416 h (hu a (by simp)) (aux_mem_lem_868 h fun i hi => hs i (Finset.mem_union_left _ hi))
      (aux_mem_lem_868 h fun i hi => hs i (Finset.mem_union_right _ hi))).symm

theorem eq_of_finset_lem_400 {σ τ : Type} [DecidableEq σ] [DecidableEq τ] {𝒦 : Set W'.M.F} (h : AuxNs938 𝒦)
    (s : Finset σ) (t : Finset τ) {u : σ × τ → W'.M.F} (hu : ∀ q, u q ∈ 𝒦) :
    aux_sym_4518 (s ×ˢ t) u = aux_sym_4518 s fun α => aux_sym_4518 t fun β => u (α, β) := by
  induction s using Finset.induction_on with
  | empty => simp [aux_sym_4366.aux_sym_8059]
  | insert a s ha ih =>
    let f : τ ↪ σ × τ := ⟨fun b => (a, b), fun b b' e => (Prod.mk.inj e).2⟩
    have hf : ∀ b, f b = (a, b) := fun _ => rfl
    have h_step_10179 : insert a s ×ˢ t = t.map f ∪ s ×ˢ t := by
      ext ⟨x, y⟩
      simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_union, Finset.mem_map, hf, Prod.mk.injEq]
      aesop
    have hd : Disjoint (t.map f) (s ×ˢ t) := by
      rw [Finset.disjoint_left]
      rintro q hq hq'
      obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 hq
      exact ha (Finset.mem_product.1 hq').1
    rw [h_step_10179, eq_of_finset_lem_103 h hd fun q _ => hu q, aux_sym_4366.eq_of_finset_lem_98 h f fun i _ => hu (f i), ih,
      eq_of_finset_lem_113 h ha fun α _ => aux_mem_lem_868 h fun β _ => hu (α, β)]
    rfl

end aux_sym_9833.Cone.AuxNs2022
