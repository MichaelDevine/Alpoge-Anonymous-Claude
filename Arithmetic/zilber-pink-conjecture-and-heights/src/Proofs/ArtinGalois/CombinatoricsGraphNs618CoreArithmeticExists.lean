module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618WittSubspaceNs622
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SumEq804

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NumberField
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

theorem Ext.core_arithmetic_exists_lem_872 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (A : MatrixLinearNs110) (deg : ConvexMeasureNs62 A)
    (witt_subspace_eq_of_mvpoly_poly_lem_350 : deg.IsLogLePred30 2000) (exact : IsPrimeMemPred4 A) (frob : IsMatrixPrimeEqPred4 A) (input : GaloisFinrankStruct4) :
    ∃ h : Ext L, h.A = A ∧ HEq h.deg deg := by
  classical
  let ω : Module.Basis (Fin (Module.finrank ℚ L)) ℤ (𝓞 L) :=
    Module.finBasisOfFinrankEq ℤ (𝓞 L) (NumberField.RingOfIntegers.rank L)
  obtain ⟨b, hb, core_arithmetic_eq_lem_16174, hwe, hwx, hd, mvpoly_poly_supp_mem_lem_114, h_step_hyp_26672⟩ := input L A ω
  refine ⟨
    { D := Fin (Module.finrank ℚ L)
      ω := ω
      b := b
      b_eq := hb
      A := A
      deg := deg
      witt_subspace_eq_of_mvpoly_poly_lem_350 := witt_subspace_eq_of_mvpoly_poly_lem_350
      exact := exact
      frob := frob
      W := core_arithmetic_eq_lem_16174.W
      dense := fun κ _ S ε hε => hd S ε hε
      e := core_arithmetic_eq_lem_16174.e
      e_inj := core_arithmetic_eq_lem_16174.e_inj
      card_eq_fld := core_arithmetic_eq_lem_16174.card_eq_fld
      e_map := core_arithmetic_eq_lem_16174.e_map
      matrix_fld_14 := core_arithmetic_eq_lem_16174.matrix_fld_14
      prop_fld_246 := core_arithmetic_eq_lem_16174.prop_fld_246
      complex_analytic_mem_lem_154 := core_arithmetic_eq_lem_16174.complex_analytic_mem_lem_154
      ext := core_arithmetic_eq_lem_16174.ext
      matrix_linear_eq_lem_2918 := core_arithmetic_eq_lem_16174.matrix_linear_eq_lem_2918
      prop_fld_1536 := core_arithmetic_eq_lem_16174.prop_fld_1536
      finrank_prop_lem_20 := fun S hS => hwe S hS
      combinatorics_graph_prop_lem_1656 := fun U hU => hwx U hU
      galois_mem_lem_4 := fun σ κ _ S => by
        letI := Classical.decEq κ
        exact (core_arithmetic_eq_lem_16174.matrix_exists_lem_146 σ S).choose
      prop_fld_336 := by
        intro σ κ _ inst S
        obtain rfl : inst = Classical.decEq κ := Subsingleton.elim _ _
        exact (core_arithmetic_eq_lem_16174.matrix_exists_lem_146 σ S).choose_spec
      scalar := by
        intro ℓ κ _ _ S a ha
        exact mvpoly_poly_supp_mem_lem_114 ℓ S a ha
      convex_measure_eq_zero_lem_36 := by
        intro P hP ι g κ _ _ S
        exact (h_step_hyp_26672 P hP ι).1 g S
      matrix_linear_eq_of_finrank_lem_2 := by
        intro P hP ι κ κ' _ _ _ _ S S'
        exact (h_step_hyp_26672 P hP ι).2.1 S S'
      convex_measure_le_of_matrix_lem_34 := by
        intro P hP ι κ κ' _ _ _ _ t S
        exact (h_step_hyp_26672 P hP ι).2.2.1 t S
      prop_fld_58 := by
        intro P hP ι U
        exact (h_step_hyp_26672 P hP ι).2.2.2 U }, rfl, HEq.rfl⟩

end AnalyticZeroFree.Field
