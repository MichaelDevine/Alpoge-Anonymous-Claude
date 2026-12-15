import Proofs.ArtinGalois.CombinatoricsGraphNs342SchemesCurvesEq
import Proofs.CoreArithmetic.CoreArithmeticNs3662ValuesLogIff4

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342

open Module
open scoped NNReal Classical

theorem combinatorics_graph_eq_lem_946 : IsArtinGaloisEqPred1478 := by
  intro h L Ω F _ _ _ _ S S' M M' e E new hE R
  refine ⟨fun i => by rw [(h L S').1, (h L S).1, e.genus, R.val], ?_, fun β hβ => ⟨?_, ?_⟩⟩
  · have h1 : (Finset.univ : Finset S'.ι) = Finset.univ.map e.ι ∪ E.image new := by
      ext i'
      simpa using R.all i'
    have h2 : Disjoint (Finset.univ.map e.ι) (E.image new) := by
      rw [Finset.disjoint_left]
      intro i' h1 h2
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨β, hβ, h3⟩ := Finset.mem_image.mp h2
      exact (R.core_arithmetic_eq_lem_5888 β hβ).1 i h3.symm
    change Finset.univ.card = Finset.univ.card + _
    rw [h1, Finset.card_union_of_disjoint h2, Finset.card_map, Finset.card_image_of_injOn R.inj]
  · rw [(h L S').1, (R.core_arithmetic_eq_lem_5888 β hβ).2.1, (R.core_arithmetic_eq_lem_5888 β hβ).2.2]
    rfl
  · have n1 := (hE β hβ).1
    have ne : S'.matrix_linear_eq_lem_3368 (e.up β) ≠ S'.matrix_linear_eq_lem_3368 (e.up (S.matrix_linear_eq_lem_3368 β)) := fun h =>
      S.inj_iff_lem_34.mp n1 (e.up.injective (S'.inj_bij_eq_lem_2 h)).symm
    have h1 : ({S'.matrix_linear_eq_lem_3368 (e.up β), S'.matrix_linear_eq_lem_3368 (e.up (S.matrix_linear_eq_lem_3368 β))} : Finset S'.CoreArithmeticNs3758) = S'.convexMeasureDef_14.filter fun γ => γ.1 = new β := by
      refine Finset.eq_of_subset_of_card_le (fun γ hγ => ?_) ?_
      · rcases Finset.mem_insert.mp hγ with rfl | hγ
        · exact Finset.mem_filter.mpr ⟨S'.artin_galois_ne_zero_lem_92.mpr ((R.nodes β).mpr n1), (R.cut β hβ).1⟩
        · rw [Finset.mem_singleton.mp hγ]
          exact Finset.mem_filter.mpr
            ⟨S'.artin_galois_ne_zero_lem_92.mpr ((R.nodes _).mpr (S.artin_galois_ne_zero_lem_92.mpr n1)), (R.cut β hβ).2⟩
      · rw [Finset.card_pair ne]
        exact (R.core_arithmetic_eq_lem_5888 β hβ).2.2.le
    intro γ hγ
    have := Finset.ext_iff.mp h1 γ
    simpa [hγ] using this.symm

end Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342
