module

public import Proofs.Measure.MeasureMatrixTendsto5
public import Proofs.Finset.NnrealFinsetListEqZero

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355 aux_sym_1256
variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {σ τ : Type}

namespace aux_sym_10020.AuxNs938
variable {𝒦 : Set X} (h : AuxNs938 𝒦)
include h
theorem eq_of_finset_sum_lem_3 {s : Finset σ} {t : Finset τ} {u : σ → X} {v : τ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (aux_sym_6589 : ∀ i ∈ t, v i ∈ 𝒦) (e : ∀ z ∈ 𝒦, ∑ i ∈ s, aux_sym_6129 z (u i) = ∑ i ∈ t, aux_sym_6129 z (v i)) : aux_sym_4518 s u = aux_sym_4518 t v :=
  h.ext (h.aux_mem_lem_868 hu) (h.aux_mem_lem_868 aux_sym_6589) fun z hz => by rw [h.sum_lem_175 hz hu, h.sum_lem_175 hz aux_sym_6589, e z hz]
theorem eq_of_finset_lem_68 {s : Finset σ} {t : Finset τ} {u : σ → τ → X} (hu : ∀ i ∈ s, ∀ k ∈ t, u i k ∈ 𝒦) :
    (aux_sym_4518 s fun i => aux_sym_4518 t fun k => u i k) = aux_sym_4518 t fun k => aux_sym_4518 s fun i => u i k := by
  refine h.eq_of_finset_sum_lem_3 (fun i hi => h.aux_mem_lem_868 (hu i hi)) (fun k hk => h.aux_mem_lem_868 fun i hi => hu i hi k hk) fun z hz => ?_
  rw [Finset.sum_congr rfl fun i hi => h.sum_lem_175 hz (hu i hi),
    Finset.sum_congr rfl fun k hk => h.sum_lem_175 hz fun i hi => hu i hi k hk, Finset.sum_comm]
theorem eq_of_finset_lem_148 [DecidableEq σ] {s t : Finset σ} (hd : Disjoint s t) {u : σ → X} (hu : ∀ i ∈ s ∪ t, u i ∈ 𝒦) :
    aux_sym_4518 (s ∪ t) u = aux_sym_4518 s u ⊞₂ aux_sym_4518 t u := by
  have hs : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_union_left t hi)
  have ht : ∀ i ∈ t, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_union_right s hi)
  refine h.ext (h.aux_mem_lem_868 hu) (h.box _ (h.aux_mem_lem_868 hs) _ (h.aux_mem_lem_868 ht)) fun z hz => ?_
  rw [h.add _ (h.aux_mem_lem_868 hs) _ (h.aux_mem_lem_868 ht) _ hz, h.sum_lem_175 hz hu, h.sum_lem_175 hz hs, h.sum_lem_175 hz ht,
    Finset.sum_union hd]
theorem eq_of_finset_lem_98 (f : τ ↪ σ) {t : Finset τ} {u : σ → X} (hu : ∀ i ∈ t, u (f i) ∈ 𝒦) :
    aux_sym_4518 (t.map f) u = aux_sym_4518 t fun i => u (f i) :=
  h.eq_of_finset_sum_lem_3 (by simpa using hu) hu fun z _ => Finset.sum_map t f fun i => aux_sym_6129 z (u i)
theorem sum_eq_lem_423 {s : Finset σ} {t : Finset τ} {u : σ → X} {v : τ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (aux_sym_6589 : ∀ i ∈ t, v i ∈ 𝒦) : aux_sym_6129 (aux_sym_4518 s u) (aux_sym_4518 t v) = ∑ i ∈ s, ∑ k ∈ t, aux_sym_6129 (u i) (v k) := by
  rw [aux_sym_876, h.sum_lem_175 (h.aux_mem_lem_868 aux_sym_6589) hu]
  exact Finset.sum_congr rfl fun i hi => by rw [aux_sym_876, h.sum_lem_175 (hu i hi) aux_sym_6589]
end aux_sym_10020.AuxNs938

namespace aux_sym_1256
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}
theorem nnreal_card_eq_of_finset_lem (s : Finset σ) (x : M.F) : (aux_sym_4518 s fun _ => x) = (s.card : ℝ≥0) • x := by
  have flat := nnreal_eq_lem_69 x x
  have mem : x ∈ {y | ∃ a b : ℝ≥0, y = a • x ⊞₂ b • x} := ⟨1, 0, by simp⟩
  refine flat.ext (flat.aux_mem_lem_868 fun _ _ => mem) (flat.smul _ _ mem) fun z hz => ?_
  rw [flat.sum_lem_175 hz fun _ _ => mem, eq_of_nnreal_lem_359]
  simp
theorem finset_eq_lem_70 (u : Fin 2 → M.F) : aux_sym_4518 Finset.univ u = u 0 ⊞₂ u 1 := by
  have flat := nnreal_eq_lem_69 (u 0) (u 1)
  have m₀ : u 0 ∈ {y | ∃ a b : ℝ≥0, y = a • u 0 ⊞₂ b • u 1} := ⟨1, 0, by simp⟩
  have m₁ : u 1 ∈ {y | ∃ a b : ℝ≥0, y = a • u 0 ⊞₂ b • u 1} := ⟨0, 1, by simp⟩
  have mem := fun (i : Fin 2) (_ : i ∈ Finset.univ) => (Fin.forall_fin_two (p := fun i => u i ∈ _)).2 ⟨m₀, m₁⟩ i
  refine flat.ext (flat.aux_mem_lem_868 mem) (flat.box _ m₀ _ m₁) fun z hz => ?_
  rw [flat.sum_lem_175 hz mem, flat.add _ m₀ _ m₁ _ hz, Fin.sum_univ_two]
end aux_sym_1256

end aux_sym_4249
