import Proofs.CoreArithmetic.LinearRecurrenceNs130EchelonDerivEq10

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

private theorem coeff_prop_lem_16 {M : Type} [AddCommGroup M] [Module ℂ M] (ι : M →ₗ[ℂ] ℂ⸨X⸩) {y : M} {m : ℕ}
    (hy : CoreArithmeticEchelonNs4 m (ι y)) (hc : (ι y).coeff (-m) ≠ 0) : CoreArithmeticEchelonNs2 m (ι (((ι y).coeff (-m))⁻¹ • y)) := by
  rw [map_smul]
  exact ⟨by rw [HahnSeries.coeff_smul, smul_eq_mul, inv_mul_cancel₀ hc], hy.smul _⟩

theorem abs_exists_of_submodule_lem {M : Type} [AddCommGroup M] [Module ℂ M] (ι : M →ₗ[ℂ] ℂ⸨X⸩) (N : Submodule ℂ M)
    (h0 : ∀ y, CoreArithmeticEchelonNs4 (-1) (ι y) → y ∈ N) : Module.rank ℂ (M ⧸ N) =
      Cardinal.mk ↥({j : ℕ | ∃ y, CoreArithmeticEchelonNs2 j (ι y)} \ {j : ℕ | ∃ y ∈ N, CoreArithmeticEchelonNs2 j (ι y)}) := by
  classical
  set S := {j : ℕ | ∃ y, CoreArithmeticEchelonNs2 j (ι y)} \ {j : ℕ | ∃ y ∈ N, CoreArithmeticEchelonNs2 j (ι y)}
  choose v core_arithmetic_eq_lem_15176 using fun j : S => j.2.1
  have hli : LinearIndependent ℂ fun j => N.mkQ (v j) := by
    refine linearIndependent_iff'.2 fun s c hc => ?_
    by_contra coeff_ne_zero_of_val_lem
    push Not at coeff_ne_zero_of_val_lem
    obtain ⟨i, hi, hmax⟩ := (s.filter fun i => c i ≠ 0).exists_max_image Subtype.val
      (let ⟨i, h⟩ := coeff_ne_zero_of_val_lem; ⟨i, Finset.mem_filter.2 h⟩)
    obtain ⟨hi, hci⟩ := Finset.mem_filter.1 hi
    have htop : ∀ j ∈ s, i.1 < j.1 → c j = 0 := fun j hj hlt => by_contra fun h =>
      absurd (hmax j (Finset.mem_filter.2 ⟨hj, h⟩)) (not_le.2 hlt)
    have hz : ∑ j ∈ s, c j • v j ∈ N := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
      simpa only [map_smul] using hc
    have hι : ι (∑ j ∈ s, c j • v j) = ∑ j ∈ s, c j • ι (v j) := by simp only [map_sum, map_smul]
    refine i.2.2 ⟨_, N.smul_mem _ hz, coeff_prop_lem_16 ι ?_ ?_⟩
    · rw [hι]
      exact sum_mem_lem_1272 (fun j _ => core_arithmetic_eq_lem_15176 j) fun j hj h => htop j hj (by exact_mod_cast h)
    · rwa [hι, coeff_sum_mem_lem_14 Subtype.val_injective.injOn (fun j _ => core_arithmetic_eq_lem_15176 j) hi htop]
  have mvpoly_poly_submodule_exists_lem_6 : ∀ (m : ℕ) y, CoreArithmeticEchelonNs4 (m - 1) (ι y) → N.mkQ y ∈ Submodule.span ℂ (range fun j => N.mkQ (v j)) := by
    intro m
    induction m with
    | zero =>
      intro y hy
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).2 (h0 y (by simpa using hy))]
      exact Submodule.zero_mem _
    | succ m ih =>
      intro y hy
      replace hy : CoreArithmeticEchelonNs4 m (ι y) := by simpa using hy
      by_cases hc : (ι y).coeff (-m) = 0
      · exact ih y (hy.abs_eq_lem_28 hc)
      obtain ⟨z, hz, hs⟩ : ∃ z, CoreArithmeticEchelonNs2 m (ι z) ∧ N.mkQ z ∈ Submodule.span ℂ (range fun j => N.mkQ (v j)) := by
        by_cases hm : ∃ z ∈ N, CoreArithmeticEchelonNs2 m (ι z)
        · obtain ⟨z, h_le_hyp_13008, hz⟩ := hm
          exact ⟨z, hz, by
            rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).2 h_le_hyp_13008]; exact Submodule.zero_mem _⟩
        · exact ⟨v ⟨m, ⟨_, coeff_prop_lem_16 ι hy hc⟩, hm⟩, core_arithmetic_eq_lem_15176 _, Submodule.subset_span ⟨_, rfl⟩⟩
      have := ih (y - (ι y).coeff (-m) • z) (by rw [map_sub, map_smul]; exact hz.coeff_eq_lem_314 hy)
      rw [map_sub, map_smul] at this
      simpa using Submodule.add_mem _ this (Submodule.smul_mem _ ((ι y).coeff (-m)) hs)
  refine (Module.Basis.mk hli fun q _ => ?_).mk_eq_rank''.symm
  obtain ⟨y, rfl⟩ := N.mkQ_surjective q
  obtain ⟨m, hm⟩ := core_arithmetic_iff_lem_604 (ι y)
  exact mvpoly_poly_submodule_exists_lem_6 (m + 1) y (by simpa using hm)

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
