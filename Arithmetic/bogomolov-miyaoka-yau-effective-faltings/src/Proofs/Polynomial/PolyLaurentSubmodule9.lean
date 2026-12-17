import Proofs.Polynomial.PolyLaurentLinearMapEq

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

private theorem coeff_of_laurent_linear_map_lem {M : Type} [AddCommGroup M] [Module ℂ M] (ι : M →ₗ[ℂ] ℂ⸨X⸩) {y : M} {m : ℕ}
    (hy : AuxNs3860 m (ι y)) (hc : (ι y).coeff (-m) ≠ 0) : AuxNs2916 m (ι (((ι y).coeff (-m))⁻¹ • y)) := by
  rw [map_smul]
  exact ⟨by rw [HahnSeries.coeff_smul, smul_eq_mul, inv_mul_cancel₀ hc], hy.smul _⟩

theorem complex_mem_of_laurent_submodule_lem {M : Type} [AddCommGroup M] [Module ℂ M] (ι : M →ₗ[ℂ] ℂ⸨X⸩) (N : Submodule ℂ M)
    (h0 : ∀ y, AuxNs3860 (-1) (ι y) → y ∈ N) : Module.rank ℂ (M ⧸ N) =
      Cardinal.mk ↥({j : ℕ | ∃ y, AuxNs2916 j (ι y)} \ {j : ℕ | ∃ y ∈ N, AuxNs2916 j (ι y)}) := by
  classical
  set S := {j : ℕ | ∃ y, AuxNs2916 j (ι y)} \ {j : ℕ | ∃ y ∈ N, AuxNs2916 j (ι y)}
  choose v aux_sym_6589 using fun j : S => j.2.1
  have hli : LinearIndependent ℂ fun j => N.mkQ (v j) := by
    refine linearIndependent_iff'.2 fun s c hc => ?_
    by_contra aux_sym_8036
    push Not at aux_sym_8036
    obtain ⟨i, hi, hmax⟩ := (s.filter fun i => c i ≠ 0).exists_max_image Subtype.val
      (let ⟨i, h⟩ := aux_sym_8036; ⟨i, Finset.mem_filter.2 h⟩)
    obtain ⟨hi, hci⟩ := Finset.mem_filter.1 hi
    have htop : ∀ j ∈ s, i.1 < j.1 → c j = 0 := fun j hj hlt => by_contra fun h =>
      absurd (hmax j (Finset.mem_filter.2 ⟨hj, h⟩)) (not_le.2 hlt)
    have hz : ∑ j ∈ s, c j • v j ∈ N := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
      simpa only [map_smul] using hc
    have hι : ι (∑ j ∈ s, c j • v j) = ∑ j ∈ s, c j • ι (v j) := by simp only [map_sum, map_smul]
    refine i.2.2 ⟨_, N.smul_mem _ hz, coeff_of_laurent_linear_map_lem ι ?_ ?_⟩
    · rw [hι]
      exact sum_mem_lem_28 (fun j _ => aux_sym_6589 j) fun j hj h => htop j hj (by exact_mod_cast h)
    · rwa [hι, coeff_sum_eq_lem_7 Subtype.val_injective.injOn (fun j _ => aux_sym_6589 j) hi htop]
  have aux_sym_2720 : ∀ (m : ℕ) y, AuxNs3860 (m - 1) (ι y) → N.mkQ y ∈ Submodule.span ℂ (range fun j => N.mkQ (v j)) := by
    intro m
    induction m with
    | zero =>
      intro y hy
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).2 (h0 y (by simpa using hy))]
      exact Submodule.zero_mem _
    | succ m ih =>
      intro y hy
      replace hy : AuxNs3860 m (ι y) := by simpa using hy
      by_cases hc : (ι y).coeff (-m) = 0
      · exact ih y (hy.aux_lem_478 hc)
      obtain ⟨z, hz, hs⟩ : ∃ z, AuxNs2916 m (ι z) ∧ N.mkQ z ∈ Submodule.span ℂ (range fun j => N.mkQ (v j)) := by
        by_cases hm : ∃ z ∈ N, AuxNs2916 m (ι z)
        · obtain ⟨z, h_step_46842, hz⟩ := hm
          exact ⟨z, hz, by
            rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).2 h_step_46842]; exact Submodule.zero_mem _⟩
        · exact ⟨v ⟨m, ⟨_, coeff_of_laurent_linear_map_lem ι hy hc⟩, hm⟩, aux_sym_6589 _, Submodule.subset_span ⟨_, rfl⟩⟩
      have := ih (y - (ι y).coeff (-m) • z) (by rw [map_sub, map_smul]; exact hz.coeff_lem_25 hy)
      rw [map_sub, map_smul] at this
      simpa using Submodule.add_mem _ this (Submodule.smul_mem _ ((ι y).coeff (-m)) hs)
  refine (Module.Basis.mk hli fun q _ => ?_).mk_eq_rank''.symm
  obtain ⟨y, rfl⟩ := N.mkQ_surjective q
  obtain ⟨m, hm⟩ := exists_of_laurent_lem_2 (ι y)
  exact aux_sym_2720 (m + 1) y (by simpa using hm)

end aux_sym_5167.aux_sym_7962.AuxNs5282
