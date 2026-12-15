import Proofs.MatrixLinear.SchemesCurvesNs8MatrixLinearNs2546

noncomputable section

open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.SchemesCurvesNs8

private lemma matrix_linear_finite_of_poly_ideal_lem {K R : Type} [Field K] [CommRing R] [Algebra K R] (y : R)
    (hy : Algebra.adjoin K {y} = ⊤) (J : Ideal R) (p : Polynomial K) (hp : p ≠ 0)
    (h_le_hyp_14680 : Polynomial.aeval y p ∈ J) : Module.Finite K (R ⧸ J) := by
  set z := Ideal.Quotient.mkₐ K J y
  have hz : IsIntegral K z := by
    refine (IsAlgebraic.isIntegral ⟨p, hp, ?_⟩)
    rw [Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact h_le_hyp_14680
  have htop : Algebra.adjoin K {z} = ⊤ := by
    rw [show ({z} : Set (R ⧸ J)) = Ideal.Quotient.mkₐ K J '' {y} by simp [z], Algebra.adjoin_image, hy,
      Algebra.map_top, AlgHom.range_eq_top]
    exact Ideal.Quotient.mkₐ_surjective K J
  have : Module.Finite K (Algebra.adjoin K {z}) := hz.fg_adjoin_singleton |> Module.Finite.iff_fg.mpr
  rw [htop] at this
  exact Module.Finite.equiv (Subalgebra.topEquiv (R := K) (A := R ⧸ J)).toLinearEquiv

private lemma matrix_linear_finite_of_ideal_lem_4 {K A : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A]
    (y : A) [Module.Finite (Algebra.adjoin K {y}) A] (I : Ideal A) (hI : I ≠ ⊥) : Module.Finite K (A ⧸ I) := by
  set S := Algebra.adjoin K {y}
  set J : Ideal S := I.comap (algebraMap S A)
  have matrix_eq_zero_lem_168 : J ≠ ⊥ := by
    obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    exact Ideal.under_ne_bot_of_integral_mem hx0 hxI (Algebra.IsIntegral.isIntegral x)
  obtain ⟨c, h_step_hyp_17692, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot matrix_eq_zero_lem_168
  have h_mem_hyp_4048 : (c : A) ∈ Set.range (Polynomial.aeval (R := K) y) := by
    rw [← AlgHom.coe_range, ← Algebra.adjoin_singleton_eq_range_aeval]
    exact c.2
  obtain ⟨p, hp⟩ := h_mem_hyp_4048
  set y' : S := ⟨y, Algebra.self_mem_adjoin_singleton K y⟩
  have hpc : Polynomial.aeval y' p = c := by
    apply Subtype.val_injective
    rw [← hp]
    exact (Polynomial.aeval_algHom_apply S.val y' p).symm
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hc0 (by rw [← hpc, map_zero])
  have hy' : Algebra.adjoin K {y'} = ⊤ := by
    apply Subalgebra.map_injective (f := S.val) Subtype.val_injective
    rw [← Algebra.adjoin_image, Set.image_singleton, Algebra.map_top, Subalgebra.range_val]
    rfl
  have : Module.Finite K (S ⧸ J) := matrix_linear_finite_of_poly_ideal_lem y' hy' J p hp0 (hpc ▸ h_step_hyp_17692)
  have : I.LiesOver J := ⟨rfl⟩
  exact Module.Finite.trans (S ⧸ J) (A ⧸ I)

theorem combinatorics_graph_eq_lem_3814 : IsMatrixLinearEqPred1972 := by
  intro cells F _ g A I hA hI
  obtain ⟨-, h_step_hyp_30152, val_fld_2332⟩ := hA
  have h_step_hyp_56470 := cells.core_arithmetic_eq_lem_24118.val_fld_5536 F g A
  obtain ⟨C, hC, -, h_eq_hyp_6194⟩ := h_step_hyp_56470.1 h_step_hyp_30152 val_fld_2332
  have h_step_hyp_18768 : Genus.CoreArithmeticEchelonNs2 (2 * g + 1) (C.f (2 * g + 1)) :=
    (cells.core_arithmetic_eq_lem_24118.val_fld_5560 F g C hC).2.1 _ (by omega)
  have hmem : C.f (2 * g + 1) ∈ A := h_eq_hyp_6194 ▸ Algebra.subset_adjoin ⟨_, rfl⟩
  obtain ⟨hfin, -⟩ := (h_step_hyp_56470.2 C hC h_eq_hyp_6194).2.2 (2 * g + 1) ⟨_, hmem⟩ h_step_hyp_18768 (by omega)
  exact matrix_linear_finite_of_ideal_lem_4 (⟨_, hmem⟩ : A) I hI

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.SchemesCurvesNs8
