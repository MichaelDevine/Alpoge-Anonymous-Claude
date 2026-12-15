import Proofs.MatrixLinear.CoreArithmeticNs3662Ground
import Proofs.CombinatoricsGraph.CoreArithmeticNs3662DenseContAbsLe

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Local2

open Module
open scoped NNReal Classical

theorem combinatorics_graph_iff_lem_78 {L : Type} [Field L] (S : MatrixLinearNs2202 L) {β : S.CoreArithmeticNs3758} (hβ : β ∈ S.convexMeasureDef_14) (h : S.val (S.matrix_linear_eq_lem_3368 β).1 = 2) :
    S.log_eventually_lem_8 β ∈ S.convexMeasureDef_14 ∧ S.log_eventually_lem_8 β ≠ β ∧ ∀ γ ∈ S.convexMeasureDef_14, γ.1 = (S.matrix_linear_eq_lem_3368 β).1 ↔ γ = S.matrix_linear_eq_lem_3368 β ∨ γ = S.matrix_linear_eq_lem_3368 (S.log_eventually_lem_8 β) := by
  have ex : ∃ β' ∈ S.convexMeasureDef_14, β' ≠ β ∧ (S.matrix_linear_eq_lem_3368 β').1 = (S.matrix_linear_eq_lem_3368 β).1 := by
    obtain ⟨γ, h1, h2⟩ := Finset.exists_mem_ne (show 1 < S.val (S.matrix_linear_eq_lem_3368 β).1 by omega) (S.matrix_linear_eq_lem_3368 β)
    exact ⟨S.matrix_linear_eq_lem_3368 γ, S.artin_galois_ne_zero_lem_92.mpr (Finset.mem_filter.mp h1).1, fun e => h2 (by rw [← e, S.prop_fld_1118]),
      by rw [S.prop_fld_1118]; exact (Finset.mem_filter.mp h1).2⟩
  obtain ⟨f1, f2, linear_recurrence_eq_lem_228⟩ := ex.choose_spec
  rw [show ex.choose = S.log_eventually_lem_8 β from (dif_pos ex).symm] at f1 f2 linear_recurrence_eq_lem_228
  have e : ({S.matrix_linear_eq_lem_3368 β, S.matrix_linear_eq_lem_3368 (S.log_eventually_lem_8 β)} : Finset S.CoreArithmeticNs3758) = S.convexMeasureDef_14.filter fun γ => γ.1 = (S.matrix_linear_eq_lem_3368 β).1 := by
    refine Finset.eq_of_subset_of_card_le (Finset.insert_subset ?_ (Finset.singleton_subset_iff.mpr ?_)) ?_
    · exact Finset.mem_filter.mpr ⟨S.artin_galois_ne_zero_lem_92.mpr hβ, rfl⟩
    · exact Finset.mem_filter.mpr ⟨S.artin_galois_ne_zero_lem_92.mpr f1, linear_recurrence_eq_lem_228⟩
    · rw [Finset.card_pair fun e => f2 (S.inj_bij_eq_lem_2 e).symm]
      exact h.le
  exact ⟨f1, f2, fun γ hγ => by simpa [hγ] using (Finset.ext_iff.mp e γ).symm⟩

theorem combinatorics_graph_eq_lem_562 : IsMatrixLinearEqPred604 := by
  intro hC hA L _ S
  obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128⟩ := hA L S
  refine ⟨a1, a2, a3, fun β hβ h => ?_, fun hS β hβ => ?_, polynomial_rings_le_lem_1128, fun S' I => ?_⟩
  · obtain ⟨f1, f2, linear_recurrence_eq_lem_228⟩ := combinatorics_graph_iff_lem_78 S hβ h
    have tt := (linear_recurrence_eq_lem_228 _ (S.artin_galois_ne_zero_lem_92.mpr f1)).mpr (.inr rfl)
    exact ⟨f1, f2, (S.inj_bij_eq_lem_2 ((((combinatorics_graph_iff_lem_78 S f1 (tt ▸ h)).2.2 _ (S.artin_galois_ne_zero_lem_92.mpr hβ)).mp
      tt.symm).resolve_left fun e => f2 (S.inj_bij_eq_lem_2 e).symm)).symm, linear_recurrence_eq_lem_228⟩
  · have polynomial_rings_not_lem_24 := S.artin_galois_ne_zero_lem_92.mpr hβ
    have h1 := hS.2 β hβ
    have h2 := (hS.1 β.1).1
    simp only [MatrixLinearNs2202.coreArithmeticDef_324, Finset.mem_filter, hβ, polynomial_rings_not_lem_24, true_and]
    refine ⟨by omega, fun h => ?_⟩
    have d0 : S.d (S.matrix_linear_eq_lem_3368 β).1 = 0 := by
      have := (hS.1 (S.matrix_linear_eq_lem_3368 β).1).1
      omega
    have v2 : S.val (S.matrix_linear_eq_lem_3368 β).1 = 2 := by
      have := a1 (S.matrix_linear_eq_lem_3368 β).1
      rw [d0, (hS.1 _).2 d0] at this
      omega
    obtain ⟨f1, -, linear_recurrence_eq_lem_228⟩ := combinatorics_graph_iff_lem_78 S hβ v2
    have convexMeasureDef_106 := S.artin_galois_ne_zero_lem_92.mpr f1
    exact ⟨v2, f1, S.prop_fld_1118 (S.log_eventually_lem_8 β) ▸ (hS.2 _ convexMeasureDef_106).mp ((linear_recurrence_eq_lem_228 _ convexMeasureDef_106).mpr (.inr rfl) ▸ d0)⟩
  have bij : Function.Bijective I.matrix_linear_le_of_matrix_lem_2 :=
    have tb := fun i => Place.bij_eq_lem_30 ⟨(I.φ i).toRingEquiv, .refl L, (I.φ i).commutes⟩
    ⟨I.π.injective.sigma_map (β₂ := fun i => Place L (S'.K i)) fun i => (tb i).1,
      I.π.surjective.sigma_map (β₂ := fun i => Place L (S'.K i)) fun i => (tb i).2⟩
  refine ⟨bij, fun h => ?_⟩
  have nd : ∀ β, I.matrix_linear_le_of_matrix_lem_2 β ∈ S'.convexMeasureDef_14 ↔ β ∈ S.convexMeasureDef_14 := fun β => by
    rw [S.inj_iff_lem_34, S'.inj_iff_lem_34, ← h, bij.1.ne_iff]
  refine ⟨nd, fun i => ?_⟩
  have g := (hC.val_fld_2928 _ _ _ ⟨(I.φ i).toRingEquiv, .refl L, (I.φ i).commutes⟩).2
  have v : S'.val (I.π i) = S.val i := (Finset.card_bijective _ bij fun β => by
    rw [Finset.mem_filter, Finset.mem_filter, nd]
    exact and_congr_right' I.π.injective.eq_iff.symm).symm
  exact ⟨by rw [(hA L S').1, a1, g, v], v, g⟩

end Arithmetic2.CoreArithmeticNs3662.Local2
