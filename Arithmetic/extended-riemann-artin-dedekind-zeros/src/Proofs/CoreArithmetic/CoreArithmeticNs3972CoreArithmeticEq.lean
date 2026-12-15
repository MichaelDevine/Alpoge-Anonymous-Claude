module

public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticMem

@[expose] public section

noncomputable section
namespace ArtinDedekindLSeries.CoreArithmeticNs202.CoreArithmeticNs3972
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree

variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {K : Set X}

theorem core_arithmetic_eq_lem_3968 (h : CoreArithmeticNs488 K) {β : Type} [Fintype β] [DecidableEq β] {σ : β → Type}
    [∀ b, Fintype (σ b)] [∀ b, DecidableEq (σ b)] (u : (Σ b, σ b) → X) (hu : ∀ k, u k ∈ K) :
    core_arithmetic_prop_lem_1546 Finset.univ u = core_arithmetic_prop_lem_1546 Finset.univ fun b => core_arithmetic_prop_lem_1546 Finset.univ fun α => u ⟨b, α⟩ := by
  have key : ∀ t : Finset β, core_arithmetic_prop_lem_1546 (t.sigma fun _ => Finset.univ) u =
      core_arithmetic_prop_lem_1546 t fun b => core_arithmetic_prop_lem_1546 Finset.univ fun α => u ⟨b, α⟩ := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      have he : (∅ : Finset β).sigma (fun b => (Finset.univ : Finset (σ b))) = ∅ := by ext x; simp
      rw [he, disjoint_eq_zero_lem_2, disjoint_eq_zero_lem_2]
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
      rw [hsplit, core_arithmetic_eq_of_disjoint_lem_2 h hd (fun k _ => hu k), ih,
        core_arithmetic_eq_lem_23300 h _ _ (fun k _ => hu k),
        convex_measure_eq_lem_5106 h hb (fun j _ => core_arithmetic_mem_lem_690 h _ fun α _ => hu ⟨j, α⟩)]
      rfl
  rw [← key Finset.univ, Finset.univ_sigma_univ]

end ArtinDedekindLSeries.CoreArithmeticNs202.CoreArithmeticNs3972
