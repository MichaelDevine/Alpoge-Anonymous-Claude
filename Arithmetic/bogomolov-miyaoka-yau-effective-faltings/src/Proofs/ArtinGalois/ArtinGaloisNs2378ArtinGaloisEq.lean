import Proofs.WittSubspace.ArtinGaloisNs2378SchemesCurves8

noncomputable section
namespace Arithmetic2.SmoothCurve.ArtinGaloisNs2378
open Module IntermediateField

theorem artin_galois_eq_lem_8916 : IsWittSubspaceEqPred756 := by
  rintro F K F' K' _ _ _ _ _ _ σ ψ u n hψ htop matrix_linear_mem_lem_1702 ⟨-, hfin, hn⟩
  have hF : ∀ c : F, ψ (algebraMap F K c) = algebraMap F' K' (σ c) := fun c => RingHom.congr_fun hψ c
  have hmem : ∀ x ∈ F⟮u⟯, ψ x ∈ F'⟮ψ u⟯ := by
    intro x hx
    induction hx using adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact mem_adjoin_simple_self F' _
    | algebraMap c => rw [hF]; exact IntermediateField.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  let b := finBasis F⟮u⟯ K
  let V : Submodule F'⟮ψ u⟯ K' := Submodule.span _ (Set.range fun i => ψ (b i))
  have hV : ∀ x, ψ x ∈ V := by
    intro x
    rw [← b.sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [Algebra.smul_def, map_mul]
    exact V.smul_mem (⟨ψ (b.repr x i : K), hmem _ (b.repr x i).2⟩ : F'⟮ψ u⟯) (Submodule.subset_span ⟨i, rfl⟩)
  have hA : (Algebra.adjoin F'⟮ψ u⟯ (Set.range ψ)).toSubmodule = V := by
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · rw [Algebra.adjoin_eq_span, Submodule.span_le]
      intro x hx
      obtain ⟨y, rfl⟩ : x ∈ MonoidHom.mrange (ψ : K →* K') :=
        (Submonoid.closure_le (S := MonoidHom.mrange (ψ : K →* K'))).2 (fun _ h => h) hx
      exact hV y
    · rintro _ ⟨i, rfl⟩
      exact Algebra.subset_adjoin ⟨_, rfl⟩
  have hfg : V.FG := Submodule.fg_span (Set.finite_range _)
  have halg : ∀ x ∈ Set.range ψ, IsAlgebraic F'⟮ψ u⟯ x := fun x hx =>
    (IsIntegral.of_mem_of_fg _ (hA ▸ hfg) x (Algebra.subset_adjoin hx)).isAlgebraic
  have h_step_hyp_13262 : V = ⊤ := by
    rw [← hA, ← adjoin_toSubalgebra_of_isAlgebraic halg, eq_top_iff]
    intro x _
    have hle : adjoin F' (Set.range ψ) ≤ (adjoin F'⟮ψ u⟯ (Set.range ψ)).restrictScalars F' :=
      adjoin_le_iff.2 (subset_adjoin F'⟮ψ u⟯ _)
    exact hle (htop ▸ mem_top)
  have h_prod_hyp_16 : FiniteDimensional F'⟮ψ u⟯ K' := ⟨h_step_hyp_13262 ▸ hfg⟩
  refine ⟨fun h => ?_, h_prod_hyp_16, ?_⟩
  · have := adjoin.finiteDimensional h.isIntegral
    have : FiniteDimensional F' K' := Module.Finite.trans F'⟮ψ u⟯ K'
    obtain ⟨x, hx⟩ := matrix_linear_mem_lem_1702
    exact hx (Algebra.IsAlgebraic.isAlgebraic x)
  · have h : finrank F'⟮ψ u⟯ V ≤ Fintype.card (Fin (finrank F⟮u⟯ K)) := finrank_range_le_card _
    rw [h_step_hyp_13262, finrank_top, Fintype.card_fin] at h
    exact h.trans hn

end Arithmetic2.SmoothCurve.ArtinGaloisNs2378
