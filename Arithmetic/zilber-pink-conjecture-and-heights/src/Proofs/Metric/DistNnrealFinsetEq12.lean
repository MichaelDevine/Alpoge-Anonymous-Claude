module

public import Proofs.Measure.MeasureSubgroupTendstoDefs2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020
variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {σ : Type} {s : Finset σ} {u v : σ → X}

private theorem eq_of_nnreal_list_lem_2 (c : ℝ≥0) (l : List X) :
    c • l.foldr (· ⊞₂ ·) 0 = (l.map (c • ·)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => simp
  | cons x l ih => simp [aux_sym_10020.aux_sym_7451, ih]

@[simp] theorem aux_sym_8059 (u : σ → X) : aux_sym_4518 ∅ u = 0 := by simp [aux_sym_4518]
@[simp] theorem aux_eq_lem_1467 (a : σ) (u : σ → X) : aux_sym_4518 {a} u = u a := by simp [aux_sym_4518]
theorem aux_eq_lem_11186 (h : ∀ i ∈ s, u i = v i) : aux_sym_4518 s u = aux_sym_4518 s v := by
  unfold aux_sym_4518
  rw [List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem aux_sym_670 (c : ℝ≥0) (s : Finset σ) (u : σ → X) :
    c • aux_sym_4518 s u = aux_sym_4518 s fun i => c • u i := by
  simp only [aux_sym_4518, eq_of_nnreal_list_lem_2, List.map_map]
  rfl
theorem aux_eq_zero_lem_1626 (h : ∀ i ∈ s, u i = 0) : aux_sym_4518 s u = 0 := by
  rw [aux_eq_lem_11186 (v := fun i => (0 : ℝ≥0) • u i) fun i hi => by simp [h i hi], ← aux_sym_670,
    aux_sym_10020.nnreal_eq_zero_lem_2]

end aux_sym_4249.aux_sym_1256

namespace aux_sym_4249.aux_sym_10020.AuxNs938
open aux_sym_1256
variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {σ : Type} {s : Finset σ} {u v : σ → X}
  {𝒦 : Set X} (h : AuxNs938 𝒦)
include h

theorem aux_lem_24856 : AuxNs5943 𝒦 := ⟨h.zero, h.smul, h.box⟩
theorem aux_mem_lem_868 (hu : ∀ i ∈ s, u i ∈ 𝒦) : aux_sym_4518 s u ∈ 𝒦 := h.aux_lem_24856.aux_sym_4518 hu
theorem aux_decl_843 {h_step_50515 : Set X} (h' : AuxNs5943 h_step_50515) (sub : h_step_50515 ⊆ 𝒦) : AuxNs938 h_step_50515 :=
  ⟨h'.zero, h'.smul, h'.box, fun x hx y hy z hz => h.add x (sub hx) y (sub hy) z (sub hz)⟩
theorem ext {x y : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (e : ∀ z ∈ 𝒦, aux_sym_6129 z x = aux_sym_6129 z y) : x = y := by
  have hxy : dist x y ^ 2 = 0 := by
    linarith [e x hx, e y hy, dist_lem x y, aux_sym_2604 x, aux_sym_2604 y, aux_sym_876 y x]
  simpa using hxy
theorem sum_lem_175 {z : X} (hz : z ∈ 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    aux_sym_6129 z (aux_sym_4518 s u) = ∑ i ∈ s, aux_sym_6129 z (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    rw [eq_of_finset_lem_289 h ha hu, h.add _ (hu a (Finset.mem_insert_self a s)) _ (h.aux_mem_lem_868 hs) z hz,
      ih hs, Finset.sum_insert ha]
theorem aux_sym_8544 (hu : ∀ i ∈ s, u i ∈ 𝒦) (aux_sym_6589 : ∀ i ∈ s, v i ∈ 𝒦) :
    aux_sym_4518 s (fun i => u i ⊞₂ v i) = aux_sym_4518 s u ⊞₂ aux_sym_4518 s v := by
  have hw : ∀ i ∈ s, u i ⊞₂ v i ∈ 𝒦 := fun i hi => h.box _ (hu i hi) _ (aux_sym_6589 i hi)
  refine h.ext (h.aux_mem_lem_868 hw) (h.box _ (h.aux_mem_lem_868 hu) _ (h.aux_mem_lem_868 aux_sym_6589)) fun z hz => ?_
  rw [h.sum_lem_175 hz hw, h.add _ (h.aux_mem_lem_868 hu) _ (h.aux_mem_lem_868 aux_sym_6589) z hz, h.sum_lem_175 hz hu,
    h.sum_lem_175 hz aux_sym_6589, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => h.add _ (hu i hi) _ (aux_sym_6589 i hi) z hz
theorem aux_eq_lem_3505 {a : σ} (ha : a ∈ s) (hu : u a ∈ 𝒦) (h0 : ∀ i ∈ s, i ≠ a → u i = 0) :
    aux_sym_4518 s u = u a := by
  have hu' : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => by
    by_cases hia : i = a
    · rw [hia]; exact hu
    · rw [h0 i hi hia]; exact h.zero
  refine h.ext (h.aux_mem_lem_868 hu') hu fun z hz => ?_
  rw [h.sum_lem_175 hz hu']
  exact Finset.sum_eq_single_of_mem a ha fun i hi aux_sym_8036 => by rw [h0 i hi aux_sym_8036, aux_eq_zero_lem_235]
theorem finset_eq_lem_2 {τ : Type} [Fintype σ] [Fintype τ] {w : σ × τ → X} (hw : ∀ q, w q ∈ 𝒦) :
    aux_sym_4518 Finset.univ w = aux_sym_4518 Finset.univ fun a => aux_sym_4518 Finset.univ fun b => w (a, b) := by
  have aux_sym_7472 : ∀ a ∈ (Finset.univ : Finset σ), aux_sym_4518 Finset.univ (fun b : τ => w (a, b)) ∈ 𝒦 :=
    fun a _ => h.aux_mem_lem_868 fun b _ => hw (a, b)
  refine h.ext (h.aux_mem_lem_868 fun q _ => hw q) (h.aux_mem_lem_868 aux_sym_7472) fun z hz => ?_
  rw [h.sum_lem_175 hz fun q _ => hw q, h.sum_lem_175 hz aux_sym_7472, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => (h.sum_lem_175 hz fun b _ => hw (a, b)).symm
theorem finset_eq_lem_163 {n : ℕ} {w : ℕ → X} (hw : ∀ i < n, w i ∈ 𝒦) :
    aux_sym_4518 (Finset.range n) w = aux_sym_4518 Finset.univ fun i : Fin n => w i := by
  have h1 : ∀ i ∈ Finset.range n, w i ∈ 𝒦 := fun i hi => hw i (Finset.mem_range.1 hi)
  have h2 : ∀ i ∈ (Finset.univ : Finset (Fin n)), w i ∈ 𝒦 := fun i _ => hw i i.2
  refine h.ext (h.aux_mem_lem_868 h1) (h.aux_mem_lem_868 h2) fun z hz => ?_
  rw [h.sum_lem_175 hz h1, h.sum_lem_175 hz h2, Fin.sum_univ_eq_sum_range (fun i => aux_sym_6129 z (w i))]
theorem finset_eq_lem_158 {τ : Type} [Fintype σ] [Fintype τ] (i : τ ↪ σ) (hu : ∀ a, u a ∈ 𝒦)
    (h0 : ∀ a ∉ Set.range i, u a = 0) : aux_sym_4518 Finset.univ u = aux_sym_4518 Finset.univ (u ∘ i) := by
  refine h.ext (h.aux_mem_lem_868 fun a _ => hu a) (h.aux_mem_lem_868 fun b _ => hu (i b)) fun z hz => ?_
  rw [h.sum_lem_175 hz fun a _ => hu a, h.sum_lem_175 (u := u ∘ i) hz fun b _ => hu (i b)]
  have hs : ∑ a ∈ Finset.univ.map i, aux_sym_6129 z (u a) = ∑ a, aux_sym_6129 z (u a) :=
    Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by
      rw [h0 a (by simpa using ha), aux_eq_zero_lem_235]
  rw [← hs]
  exact Finset.sum_map _ _ _
theorem aux_eq_lem_10110 {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦) (hc : c ∈ 𝒦) (hd : d ∈ 𝒦) :
    (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  have m := h.box
  refine h.ext (m _ (m _ ha _ hb) _ (m _ hc _ hd)) (m _ (m _ ha _ hc) _ (m _ hb _ hd))
    fun z hz => ?_
  rw [h.add _ (m _ ha _ hb) _ (m _ hc _ hd) z hz, h.add _ (m _ ha _ hc) _ (m _ hb _ hd) z hz,
    h.add _ ha _ hb z hz, h.add _ hc _ hd z hz, h.add _ ha _ hc z hz, h.add _ hb _ hd z hz]
  ring
theorem finset_eq_lem_94 [Fintype σ] [DecidableEq σ] {a b : σ} (hab : a ≠ b) (hu : ∀ i, u i ∈ 𝒦) :
    aux_sym_4518 Finset.univ u = (u a ⊞₂ u b) ⊞₂ aux_sym_4518 ((Finset.univ.erase a).erase b) u := by
  have hm : ∀ i ∈ (Finset.univ : Finset σ), u i ∈ 𝒦 := fun i _ => hu i
  have hr : ∀ i ∈ (Finset.univ.erase a).erase b, u i ∈ 𝒦 := fun i _ => hu i
  have hab' := h.box _ (hu a) _ (hu b)
  refine h.ext (h.aux_mem_lem_868 hm) (h.box _ hab' _ (h.aux_mem_lem_868 hr)) fun z hz => ?_
  rw [h.sum_lem_175 hz hm, h.add _ hab' _ (h.aux_mem_lem_868 hr) z hz, h.add _ (hu a) _ (hu b) z hz,
    h.sum_lem_175 hz hr, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩)]
  ring

end aux_sym_4249.aux_sym_10020.AuxNs938
