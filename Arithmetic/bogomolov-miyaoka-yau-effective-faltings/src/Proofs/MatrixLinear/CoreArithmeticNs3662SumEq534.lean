import Proofs.ArtinGalois.CoreArithmeticNs3662SubmoduleStruct8

namespace Arithmetic2.CoreArithmeticNs3662

open scoped NNReal

namespace MatrixLinearNs644

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {r s : ℕ}

theorem sum_eq_lem_534 {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {e : Fin r → V} {e' : Fin s → V}
    (h : MatrixLinearNs1310 b ν (Fin.append e e')) (c : Fin r → Ω) (d : Fin s → Ω) :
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

end MatrixLinearNs644

open MatrixLinearNs644 in
theorem matrix_linear_eq_lem_5034 : IsArtinGaloisEqPred1922 := by
  intro hS Ω V V' _ _ _ _ _ b ν f W hW
  obtain ⟨r, s, e, e', artin_galois_eq_lem_7136, h_step_hyp_13802, h_step_hyp_2712⟩ := hS Ω V b ν W (W ⊓ LinearMap.ker f) hW inf_le_left
  have h_le_hyp_2834 : ∀ i, e i ∈ W ⊓ LinearMap.ker f := fun i => artin_galois_eq_lem_7136 ▸ Submodule.subset_span ⟨i, rfl⟩
  have h_mem_hyp_4118 : ∀ j, e' j ∈ W := fun j => h_step_hyp_13802 ▸ Submodule.subset_span ⟨Fin.natAdd r j, by simp⟩
  have h_mem_hyp_2074 : Submodule.span Ω (Set.range fun j => f (e' j)) = W.map f := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨e' j, h_mem_hyp_4118 j, rfl⟩
    · rw [Submodule.map_le_iff_le_comap, ← h_step_hyp_13802, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      induction i using Fin.addCases with
      | left i =>
        have h0 : f (e i) = 0 := LinearMap.mem_ker.1 (Submodule.mem_inf.1 (h_le_hyp_2834 i)).2
        simp [h0]
      | right j =>
        simpa using Submodule.subset_span (R := Ω) (s := Set.range fun j => f (e' j)) ⟨j, rfl⟩
  have h_eq_hyp_322 : ∀ a : Fin s → Ω, ∑ j, a j • e' j ∈ W ∧ f (∑ j, a j • e' j) = ∑ j, a j • f (e' j) ∧
      ν (∑ j, a j • e' j) = coreArithmeticDef_68 ν f W (∑ j, a j • f (e' j)) ∧
      ν (∑ j, a j • e' j) = Finset.univ.sup fun j => b (a j) := by
    intro a
    have h_sum_mem_hyp_76 : ∑ j, a j • e' j ∈ W := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (h_mem_hyp_4118 j)
    have h_step_hyp_7946 : f (∑ j, a j • e' j) = ∑ j, a j • f (e' j) := by simp
    have hnorm : ν (∑ j, a j • e' j) = Finset.univ.sup fun j => b (a j) := by
      simpa using sum_eq_lem_534 h_step_hyp_2712 (fun _ => 0) a
    refine ⟨h_sum_mem_hyp_76, h_step_hyp_7946, ?_, hnorm⟩
    symm
    refine IsLeast.csInf_eq ⟨⟨_, h_sum_mem_hyp_76, h_step_hyp_7946, rfl⟩, ?_⟩
    rintro _ ⟨v, h_step_hyp_192, hfv, rfl⟩
    have hmem : v - ∑ j, a j • e' j ∈ W ⊓ LinearMap.ker f :=
      ⟨Submodule.sub_mem _ h_step_hyp_192 h_sum_mem_hyp_76, by simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hfv, h_step_hyp_7946, sub_self]⟩
    rw [← artin_galois_eq_lem_7136] at hmem
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hmem
    have core_arithmetic_eq_lem_15176 : v = ∑ i, c i • e i + ∑ j, a j • e' j := by rw [hc, sub_add_cancel]
    rw [core_arithmetic_eq_lem_15176, sum_eq_lem_534 h_step_hyp_2712, hnorm]
    exact le_sup_right
  refine ⟨⟨s, fun j => f (e' j), h_mem_hyp_2074, fun a => ?_⟩, fun y hy => ?_⟩
  · obtain ⟨-, -, h1, h2⟩ := h_eq_hyp_322 a
    rw [← h1, h2]
  · rw [← h_mem_hyp_2074] at hy
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hy
    obtain ⟨hW', hf, h1, -⟩ := h_eq_hyp_322 a
    exact ⟨_, hW', hf, h1⟩

end Arithmetic2.CoreArithmeticNs3662
