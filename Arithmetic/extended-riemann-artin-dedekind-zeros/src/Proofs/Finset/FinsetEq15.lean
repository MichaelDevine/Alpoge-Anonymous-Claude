module

public import Proofs.Finset.NnrealFinsetListMem

@[expose] public section

noncomputable section
namespace aux_sym_10207.AuxNs404.AuxNs6828
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833

variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {K : Set X}

theorem finset_eq_lem_24 (h : AuxNs938 K) {β : Type} [Fintype β] [DecidableEq β] {σ : β → Type}
    [∀ b, Fintype (σ b)] [∀ b, DecidableEq (σ b)] (u : (Σ b, σ b) → X) (hu : ∀ k, u k ∈ K) :
    aux_sym_4518 Finset.univ u = aux_sym_4518 Finset.univ fun b => aux_sym_4518 Finset.univ fun α => u ⟨b, α⟩ := by
  have key : ∀ t : Finset β, aux_sym_4518 (t.sigma fun _ => Finset.univ) u =
      aux_sym_4518 t fun b => aux_sym_4518 Finset.univ fun α => u ⟨b, α⟩ := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      have he : (∅ : Finset β).sigma (fun b => (Finset.univ : Finset (σ b))) = ∅ := by ext x; simp
      rw [he, finset_eq_zero_lem_4, finset_eq_zero_lem_4]
    | @insert b t hb ih =>
      have hsplit : (insert b t).sigma (fun _ => (Finset.univ : Finset (σ _))) =
          (Finset.univ : Finset (σ b)).map (Function.Embedding.sigmaMk b) ∪
            t.sigma fun _ => Finset.univ := by
        ext ⟨a, α⟩
        simp only [Finset.mem_union, Finset.mem_sigma, Finset.mem_insert, Finset.mem_univ, and_true,
          Finset.mem_map, Function.Embedding.sigmaMk_apply, true_and]
        constructor
        · rintro (rfl | ha)
          · exact Or.inl ⟨α, rfl⟩
          · exact Or.inr ha
        · rintro (⟨x, hx⟩ | ha)
          · exact Or.inl (congrArg Sigma.fst hx).symm
          · exact Or.inr ha
      have hd : Disjoint ((Finset.univ : Finset (σ b)).map (Function.Embedding.sigmaMk b))
          (t.sigma fun _ => Finset.univ) := by
        rw [Finset.disjoint_left]
        rintro ⟨a, α⟩ h1 h2
        obtain ⟨x, -, hx⟩ := Finset.mem_map.mp h1
        have hab : b = a := congrArg Sigma.fst hx
        rw [Finset.mem_sigma] at h2
        exact hb (hab ▸ h2.1)
      rw [hsplit, eq_of_finset_lem_24 h hd (fun k _ => hu k), ih,
        eq_of_finset_lem_402 h _ _ (fun k _ => hu k),
        eq_of_finset_lem_289 h hb (fun j _ => mem_of_finset_lem_69 h _ fun α _ => hu ⟨j, α⟩)]
      rfl
  rw [← key Finset.univ, Finset.univ_sigma_univ]

end aux_sym_10207.AuxNs404.AuxNs6828
