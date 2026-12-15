module
public import Proofs.ArtinGalois.MatrixLinearNs1396DiscrFinrankStruct

public section

namespace Arithmetic2.CurveReduction.MatrixLinearNs1396

open NumberField Module

variable {K : Type*} [Field K] [NumberField K] {E : Type*} [AddCommGroup E] [Module K E]

namespace WittSubspaceNs750

private lemma witt_subspace_eq_zero_lem_2 (N : WittSubspaceNs750 K E) (w : InfinitePlace K) : N.toFun w 0 = 0 := by
  simpa using N.smul w 0 0

private lemma witt_subspace_eq_lem_28 (N : WittSubspaceNs750 K E) (w : InfinitePlace K) (s : E) :
    N.toFun w (-s) = N.toFun w s := by
  have h := N.smul w (-1) s
  rwa [neg_one_smul, ← InfinitePlace.norm_embedding_eq, map_neg, map_one, norm_neg, norm_one,
    one_mul] at h

private lemma witt_subspace_le_lem_1188 (N : WittSubspaceNs750 K E) (w : InfinitePlace K) (s : E) :
    0 ≤ N.toFun w s := by
  have h := N.add_le w s (-s)
  rw [add_neg_cancel, witt_subspace_eq_zero_lem_2, witt_subspace_eq_lem_28] at h
  linarith

end WittSubspaceNs750

open WittSubspaceNs750

private noncomputable def infPlaceSubmoduleDef (N : WittSubspaceNs750 K E) (f : E) (w : InfinitePlace K)
    (x : E ⧸ Submodule.span K {f}) : ℝ :=
  sInf (N.toFun w '' {s | (Submodule.span K {f}).mkQ s = x})

variable (N : WittSubspaceNs750 K E) (f : E) (w : InfinitePlace K)

private lemma submodule_abs_eq_lem (x : E ⧸ Submodule.span K {f}) :
    (N.toFun w '' {s | (Submodule.span K {f}).mkQ s = x}).Nonempty := by
  obtain ⟨s, hs⟩ := Submodule.mkQ_surjective _ x
  exact ⟨_, s, hs, rfl⟩

private lemma witt_subspace_le_of_submodule_lem_2 {x : E ⧸ Submodule.span K {f}} {s : E}
    (hs : (Submodule.span K {f}).mkQ s = x) : infPlaceSubmoduleDef N f w x ≤ N.toFun w s :=
  csInf_le ⟨0, by rintro _ ⟨t, -, rfl⟩; exact witt_subspace_le_lem_1188 N w t⟩ ⟨s, hs, rfl⟩

private lemma witt_subspace_le_of_submodule_lem_12 {x : E ⧸ Submodule.span K {f}} {y c : ℝ} (hc : 0 ≤ c)
    (h : ∀ s, (Submodule.span K {f}).mkQ s = x → y ≤ c * N.toFun w s) :
    y ≤ c * infPlaceSubmoduleDef N f w x := by
  rcases hc.eq_or_lt with rfl | hc
  · obtain ⟨s, hs⟩ := Submodule.mkQ_surjective _ x
    simpa using h s hs
  · rw [← div_le_iff₀' hc]
    refine le_csInf (submodule_abs_eq_lem N f w x) ?_
    rintro _ ⟨s, hs, rfl⟩
    rw [div_le_iff₀' hc]
    exact h s hs

private lemma witt_subspace_le_of_submodule_lem {x : E ⧸ Submodule.span K {f}} {y : ℝ}
    (h : ∀ s, (Submodule.span K {f}).mkQ s = x → y ≤ N.toFun w s) :
    y ≤ infPlaceSubmoduleDef N f w x := by
  simpa using witt_subspace_le_of_submodule_lem_12 N f w zero_le_one (c := 1) (by simpa using h)

private lemma witt_subspace_le_of_submodule_lem_18 (a : K) (x : E ⧸ Submodule.span K {f}) :
    infPlaceSubmoduleDef N f w (a • x) ≤ w a * infPlaceSubmoduleDef N f w x :=
  witt_subspace_le_of_submodule_lem_12 N f w (apply_nonneg w a) fun s hs => by
    rw [← N.smul]
    exact witt_subspace_le_of_submodule_lem_2 N f w (by rw [map_smul, hs])

private noncomputable def submoduleDef_306 : WittSubspaceNs750 K (E ⧸ Submodule.span K {f}) where
  toFun := infPlaceSubmoduleDef N f
  add_le w x y := by
    rw [← sub_le_iff_le_add]
    refine witt_subspace_le_of_submodule_lem N f w fun s hs => ?_
    rw [sub_le_comm]
    refine witt_subspace_le_of_submodule_lem N f w fun t ht => ?_
    rw [sub_le_iff_le_add']
    exact (witt_subspace_le_of_submodule_lem_2 N f w (by rw [map_add, hs, ht])).trans (N.add_le w s t)
  smul w a x := by
    rcases eq_or_ne a 0 with rfl | ha
    · rw [zero_smul, map_zero, zero_mul]
      exact le_antisymm ((witt_subspace_le_of_submodule_lem_2 N f w (map_zero _)).trans_eq (witt_subspace_eq_zero_lem_2 N w))
        (witt_subspace_le_of_submodule_lem N f w fun s _ => witt_subspace_le_lem_1188 N w s)
    refine le_antisymm (witt_subspace_le_of_submodule_lem_18 N f w a x) ?_
    have h := witt_subspace_le_of_submodule_lem_18 N f w a⁻¹ (a • x)
    rwa [inv_smul_smul₀ ha, map_inv₀, le_inv_mul_iff₀ (w.pos_iff.mpr ha)] at h
  bounded g w := by
    obtain ⟨B, hB⟩ := N.bounded (g ∘ₗ (Submodule.span K {f}).mkQ) w
    refine ⟨max B 0, fun x => witt_subspace_le_of_submodule_lem_12 N f w (le_max_right _ _) ?_⟩
    rintro s rfl
    exact (hB s).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (witt_subspace_le_lem_1188 N w s))

theorem submodule_abs_exists_lem_2 : SubmoduleStruct76 := by
  intro K _ _ E _ _ N f
  refine ⟨submoduleDef_306 N f, fun w s => witt_subspace_le_of_submodule_lem_2 N f w rfl, fun w s => ?_⟩
  change ∃ t : K, _ ≤ 2 * infPlaceSubmoduleDef N f w _
  rcases (witt_subspace_le_of_submodule_lem N f w fun t _ => witt_subspace_le_lem_1188 N w t).eq_or_lt with h | h
  · have hs : s ∈ Submodule.span K {f} := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
      by_contra hx
      obtain ⟨g, hg⟩ : ∃ g : Module.Dual K (E ⧸ Submodule.span K {f}),
          g ((Submodule.span K {f}).mkQ s) ≠ 0 := by
        by_contra! H
        exact hx ((Module.forall_dual_apply_eq_zero_iff K _).mp H)
      obtain ⟨C, hC⟩ := (submoduleDef_306 N f).bounded g w
      have hle : w (g ((Submodule.span K {f}).mkQ s)) ≤ C * infPlaceSubmoduleDef N f w _ := hC _
      rw [← h, mul_zero] at hle
      exact (w.pos_iff.mpr hg).not_ge hle
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hs
    refine ⟨t, ?_⟩
    rw [sub_self, witt_subspace_eq_zero_lem_2, ← h, mul_zero]
  · obtain ⟨_, ⟨s₀, hs₀, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt (submodule_abs_eq_lem N f w _) (by linarith : infPlaceSubmoduleDef N f w
        ((Submodule.span K {f}).mkQ s) < 2 * infPlaceSubmoduleDef N f w _)
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.eq _).mp hs₀.symm)
    exact ⟨t, by rw [ht, sub_sub_cancel]; exact hlt.le⟩

end Arithmetic2.CurveReduction.MatrixLinearNs1396
