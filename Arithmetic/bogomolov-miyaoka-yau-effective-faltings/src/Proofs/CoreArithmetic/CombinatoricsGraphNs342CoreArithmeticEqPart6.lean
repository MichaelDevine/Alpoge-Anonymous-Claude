import Proofs.ArtinGalois.CombinatoricsGraphNs342SchemesCurvesEq
import Proofs.CombinatoricsGraph.CoreArithmeticNs3662DenseContAbsLe

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342

open Module
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_19568 : IsArtinGaloisEqPred434 := by
  intro h_step_hyp_24530 hH h_step_hyp_3070 L Ω F _ _ _ _ _ _ t hB X b S M hM q
  let s := S.convexMeasureDef_14.filter fun β => q (S.d β.1) ∧ q (S.d (S.matrix_linear_eq_lem_3368 β).1)
  have matrix_linear_le_lem_1054 : ∀ β ∈ s, S.matrix_linear_eq_lem_3368 β ∈ s := fun β hβ => Finset.mem_filter.mpr
    ⟨S.artin_galois_ne_zero_lem_92.mpr (Finset.mem_filter.mp hβ).1, by rw [S.prop_fld_1118]; exact (Finset.mem_filter.mp hβ).2.symm⟩
  obtain ⟨E, hs, e1, -⟩ := coreArithmeticDef_2784 S.matrix_linear_eq_lem_3368 s matrix_linear_le_lem_1054 (fun β _ => S.prop_fld_1118 β)
    (fun β h => S.inj_iff_lem_34.mp (Finset.mem_filter.mp h).1) (fun _ => True) fun _ _ => .inl trivial
  have hE : S.IsAbsMemPred20 E := fun β hβ => ⟨(Finset.mem_filter.mp (hs hβ)).1, (e1 β (hs hβ)).mp hβ⟩
  have hq : ∀ β ∈ S.convexMeasureDef_14, β ∈ E ∨ S.matrix_linear_eq_lem_3368 β ∈ E ↔ q (S.d β.1) ∧ q (S.d (S.matrix_linear_eq_lem_3368 β).1) := fun β hβ =>
    ⟨fun h => (Finset.mem_filter.mp (h.elim (fun h => hs h) fun h => S.prop_fld_1118 β ▸ matrix_linear_le_lem_1054 _ (hs h))).2,
      fun h => or_iff_not_imp_right.mpr (e1 β (Finset.mem_filter.mpr ⟨hβ, h⟩)).mpr⟩
  have H := hH L Ω F t hB X b S M hM
  choose! c c0 c1 using fun β hβ => (H β hβ).1
  obtain ⟨S', M', e, new, h', R, hm⟩ := h_step_hyp_24530 L Ω F t hB X b S M hM E c hE fun β hβ =>
    (H β (hE β hβ).1).2.1 _ (c0 β (hE β hβ).1) (c1 β (hE β hβ).1)
  have det_eq_lem_278 : ∀ β ∈ E, M.IsCoreArithmeticExistsPred338 b.1 β (M'.v (new β)) := fun β hβ =>
    ⟨c β, c0 β (hE β hβ).1, c1 β (hE β hβ).1, hm β hβ⟩
  refine ⟨E, S', M', e, new, hE, hq, h', R, fun j hj h i' => ?_⟩
  obtain ⟨π, ρ, h1, h2⟩ := h_step_hyp_3070 L Ω F t hB X b S M hM j hj h
  rcases R.all i' with ⟨i, rfl⟩ | ⟨β, hβ, rfl⟩
  · exact ⟨e.ι (π i), fun f => by rw [e.v, e.v, (h1 i).2]⟩
  have n1 := (hE β hβ).1
  have polynomial_rings_not_lem_24 : ρ β ∈ S.convexMeasureDef_14 := S.inj_iff_lem_34.mpr fun h => S.inj_iff_lem_34.mp n1 (ρ.injective ((h2 β).2.1.trans h))
  rcases (hq _ polynomial_rings_not_lem_24).mpr (by
    rw [← (h2 β).2.1, (h2 _).1, (h2 _).1, (h1 _).1, (h1 _).1]
    exact (hq β n1).mp (.inl hβ)) with h3 | h3
  · exact ⟨_, (h2 β).2.2 n1 _ _ (det_eq_lem_278 β hβ) (det_eq_lem_278 _ h3)⟩
  · exact ⟨_, (h2 β).2.2 n1 _ _ (det_eq_lem_278 β hβ) (S.prop_fld_1118 (ρ β) ▸ (H _ (hE _ h3).1).2.2.2 _ (det_eq_lem_278 _ h3))⟩

end Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342
