import Proofs.Galois.GaloisIntermediateFieldValuation6

namespace aux_sym_5167.AuxNs6291

open scoped NNReal

namespace ValuationSubmoduleNs2

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {r s : ℕ}

theorem finset_sum_of_valuation_lem {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {e : Fin r → V} {e' : Fin s → V}
    (h : AuxNs3290 b ν (Fin.append e e')) (c : Fin r → Ω) (d : Fin s → Ω) :
    ν (∑ i, c i • e i + ∑ j, d j • e' j) =
      (Finset.univ.sup fun i => b (c i)) ⊔ Finset.univ.sup fun j => b (d j) := by
  have hsum : ∑ i, Fin.append c d i • Fin.append e e' i = ∑ i, c i • e i + ∑ j, d j • e' j := by
    simp [Fin.sum_univ_add]
  rw [← hsum, h (Fin.append c d)]
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    induction i using Fin.addCases with
    | left i =>
      simpa using le_sup_of_le_left (Finset.le_sup (f := fun i => b (c i)) (Finset.mem_univ i))
    | right j =>
      simpa using le_sup_of_le_right (Finset.le_sup (f := fun j => b (d j)) (Finset.mem_univ j))
  · refine sup_le (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun j _ => ?_)
    · simpa using Finset.le_sup (f := fun k => b (Fin.append c d k)) (Finset.mem_univ (Fin.castAdd s i))
    · simpa using Finset.le_sup (f := fun k => b (Fin.append c d k)) (Finset.mem_univ (Fin.natAdd r j))

end ValuationSubmoduleNs2

open ValuationSubmoduleNs2 in
theorem aux_lem_12030 : auxDef_12176 := by
  intro hS Ω V V' _ _ _ _ _ b ν f W hW
  obtain ⟨r, s, e, e', aux_sym_7598, h_step_12165, h_step_2341⟩ := hS Ω V b ν W (W ⊓ LinearMap.ker f) hW inf_le_left
  have h_step_10424 : ∀ i, e i ∈ W ⊓ LinearMap.ker f := fun i => aux_sym_7598 ▸ Submodule.subset_span ⟨i, rfl⟩
  have h_step_52918 : ∀ j, e' j ∈ W := fun j => h_step_12165 ▸ Submodule.subset_span ⟨Fin.natAdd r j, by simp⟩
  have h_step_26873 : Submodule.span Ω (Set.range fun j => f (e' j)) = W.map f := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨e' j, h_step_52918 j, rfl⟩
    · rw [Submodule.map_le_iff_le_comap, ← h_step_12165, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      induction i using Fin.addCases with
      | left i =>
        have h0 : f (e i) = 0 := LinearMap.mem_ker.1 (Submodule.mem_inf.1 (h_step_10424 i)).2
        simp [h0]
      | right j =>
        simpa using Submodule.subset_span (R := Ω) (s := Set.range fun j => f (e' j)) ⟨j, rfl⟩
  have h_step_2030 : ∀ a : Fin s → Ω, ∑ j, a j • e' j ∈ W ∧ f (∑ j, a j • e' j) = ∑ j, a j • f (e' j) ∧
      ν (∑ j, a j • e' j) = aux_decl_310 ν f W (∑ j, a j • f (e' j)) ∧
      ν (∑ j, a j • e' j) = Finset.univ.sup fun j => b (a j) := by
    intro a
    have h_step_27040 : ∑ j, a j • e' j ∈ W := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (h_step_52918 j)
    have h_step_6982 : f (∑ j, a j • e' j) = ∑ j, a j • f (e' j) := by simp
    have hnorm : ν (∑ j, a j • e' j) = Finset.univ.sup fun j => b (a j) := by
      simpa using finset_sum_of_valuation_lem h_step_2341 (fun _ => 0) a
    refine ⟨h_step_27040, h_step_6982, ?_, hnorm⟩
    symm
    refine IsLeast.csInf_eq ⟨⟨_, h_step_27040, h_step_6982, rfl⟩, ?_⟩
    rintro _ ⟨v, h_step_144, hfv, rfl⟩
    have hmem : v - ∑ j, a j • e' j ∈ W ⊓ LinearMap.ker f :=
      ⟨Submodule.sub_mem _ h_step_144 h_step_27040, by simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hfv, h_step_6982, sub_self]⟩
    rw [← aux_sym_7598] at hmem
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hmem
    have aux_sym_6589 : v = ∑ i, c i • e i + ∑ j, a j • e' j := by rw [hc, sub_add_cancel]
    rw [aux_sym_6589, finset_sum_of_valuation_lem h_step_2341, hnorm]
    exact le_sup_right
  refine ⟨⟨s, fun j => f (e' j), h_step_26873, fun a => ?_⟩, fun y hy => ?_⟩
  · obtain ⟨-, -, h1, h2⟩ := h_step_2030 a
    rw [← h1, h2]
  · rw [← h_step_26873] at hy
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hy
    obtain ⟨hW', hf, h1, -⟩ := h_step_2030 a
    exact ⟨_, hW', hf, h1⟩

end aux_sym_5167.AuxNs6291
