module

public import Proofs.Galois.GaloisNumberFieldAlgHom29

@[expose] public section

noncomputable section
namespace aux_sym_10207.AuxNs316.FinsetCardNs14
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem finset_card_eq_lem_41 {α : Type} (s : Finset α) :
    ∃ σ : Fin s.card → α, (Finset.univ : Finset (Fin s.card)).toList.map σ = s.toList := by
  have hl : (Finset.univ : Finset (Fin s.card)).toList.Nodup := Finset.nodup_toList _
  have hlen : (Finset.univ : Finset (Fin s.card)).toList.length = s.toList.length := by
    simp [Finset.length_toList]
  refine ⟨fun i => s.toList[(Finset.univ : Finset (Fin s.card)).toList.idxOf i]'(by
    rw [← hlen]; exact List.idxOf_lt_length_of_mem (Finset.mem_toList.2 (Finset.mem_univ i))), ?_⟩
  refine List.ext_getElem (by simp [Finset.length_toList]) fun j h1 h2 => ?_
  simp only [List.getElem_map, hl.idxOf_getElem]

theorem finset_eq_lem_119 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {α : Type} {s : Finset α} {n : ℕ}
    {σ : Fin n → α} (h : (Finset.univ : Finset (Fin n)).toList.map σ = s.toList) (u : α → X) :
    aux_sym_4518 s u = aux_sym_4518 Finset.univ (u ∘ σ) := by
  unfold aux_sym_4518
  rw [← List.map_map, h]

theorem injective_of_finset_lem_2 {α : Type} {s : Finset α} {n : ℕ} {σ : Fin n → α}
    (h : (Finset.univ : Finset (Fin n)).toList.map σ = s.toList) : Function.Injective σ := by
  intro i j hij
  have hd : ((Finset.univ : Finset (Fin n)).toList.map σ).Nodup := h ▸ Finset.nodup_toList s
  exact List.inj_on_of_nodup_map hd (Finset.mem_toList.2 (Finset.mem_univ i))
    (Finset.mem_toList.2 (Finset.mem_univ j)) hij

theorem mem_of_finset_lem_98 {α : Type} {s : Finset α} {n : ℕ} {σ : Fin n → α}
    (h : (Finset.univ : Finset (Fin n)).toList.map σ = s.toList) (i : Fin n) : σ i ∈ s := by
  rw [← Finset.mem_toList, ← h]
  exact List.mem_map_of_mem (Finset.mem_toList.2 (Finset.mem_univ i))

theorem eq_of_finset_lem_365 {α : Type} {s : Finset α} {n : ℕ} {σ : Fin n → α}
    (h : (Finset.univ : Finset (Fin n)).toList.map σ = s.toList) {a : α} (ha : a ∈ s) : ∃ i, σ i = a := by
  rw [← Finset.mem_toList, ← h, List.mem_map] at ha
  obtain ⟨i, -, hi⟩ := ha
  exact ⟨i, hi⟩

end aux_sym_10207.AuxNs316.FinsetCardNs14
