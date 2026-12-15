module

public import Proofs.ArtinGalois.ArtinGaloisNs1824ArtinGalois720

@[expose] public section

noncomputable section
namespace ArtinDedekindLSeries.ArtinGaloisNs66.CoreArithmeticNs3136
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem card_eq_lem_620 {α : Type} (s : Finset α) :
    ∃ σ : Fin s.card → α, (Finset.univ : Finset (Fin s.card)).toList.map σ = s.toList := by
  have hl : (Finset.univ : Finset (Fin s.card)).toList.Nodup := Finset.nodup_toList _
  have hlen : (Finset.univ : Finset (Fin s.card)).toList.length = s.toList.length := by
    simp [Finset.length_toList]
  refine ⟨fun i => s.toList[(Finset.univ : Finset (Fin s.card)).toList.idxOf i]'(by
    rw [← hlen]; exact List.idxOf_lt_length_of_mem (Finset.mem_toList.2 (Finset.mem_univ i))), ?_⟩
  refine List.ext_getElem (by simp [Finset.length_toList]) fun j h1 h2 => ?_
  simp only [List.getElem_map, hl.idxOf_getElem]

theorem core_arithmetic_eq_lem_17270 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {α : Type} {s : Finset α} {n : ℕ}
    {σ : Fin n → α} (h : (Finset.univ : Finset (Fin n)).toList.map σ = s.toList) (u : α → X) :
    core_arithmetic_prop_lem_1546 s u = core_arithmetic_prop_lem_1546 Finset.univ (u ∘ σ) := by
  unfold core_arithmetic_prop_lem_1546
  rw [← List.map_map, h]

theorem inj_prop_lem_68 {α : Type} {s : Finset α} {n : ℕ} {σ : Fin n → α}
    (h : (Finset.univ : Finset (Fin n)).toList.map σ = s.toList) : Function.Injective σ := by
  intro i j hij
  have hd : ((Finset.univ : Finset (Fin n)).toList.map σ).Nodup := h ▸ Finset.nodup_toList s
  exact List.inj_on_of_nodup_map hd (Finset.mem_toList.2 (Finset.mem_univ i))
    (Finset.mem_toList.2 (Finset.mem_univ j)) hij

theorem core_arithmetic_mem_lem_1098 {α : Type} {s : Finset α} {n : ℕ} {σ : Fin n → α}
    (h : (Finset.univ : Finset (Fin n)).toList.map σ = s.toList) (i : Fin n) : σ i ∈ s := by
  rw [← Finset.mem_toList, ← h]
  exact List.mem_map_of_mem (Finset.mem_toList.2 (Finset.mem_univ i))

theorem core_arithmetic_exists_lem_1124 {α : Type} {s : Finset α} {n : ℕ} {σ : Fin n → α}
    (h : (Finset.univ : Finset (Fin n)).toList.map σ = s.toList) {a : α} (ha : a ∈ s) : ∃ i, σ i = a := by
  rw [← Finset.mem_toList, ← h, List.mem_map] at ha
  obtain ⟨i, -, hi⟩ := ha
  exact ⟨i, hi⟩

end ArtinDedekindLSeries.ArtinGaloisNs66.CoreArithmeticNs3136
