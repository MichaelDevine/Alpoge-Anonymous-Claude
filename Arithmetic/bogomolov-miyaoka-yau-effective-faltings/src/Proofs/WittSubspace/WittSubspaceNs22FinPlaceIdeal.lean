import Proofs.MatrixLinear.SchemesCurvesNs8MatrixLinearNs2546

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.SchemesCurvesNs8.WittSubspaceNs22

open Arithmetic2.MilnorWood Arithmetic2.MilnorWood.Genus Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50

private theorem fin_place_ideal_val_iff_lem_2 {F : Type} [Field F] [NumberField F] (w : NumberField.FinitePlace F)
    (a : F) : w a ≤ 1 ↔ (NumberField.FinitePlace.maximalIdeal w).valuation F a ≤ 1 := by
  rw [← NumberField.FinitePlace.norm_embedding_eq, NumberField.FinitePlace.norm_embedding', NNReal.coe_le_one,
    WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)]

theorem coeff_le_of_fin_place_lem (cells : ConvexMeasureNs20) {F : Type} [Field F] [NumberField F] {g : ℕ} (hg : 0 < g)
    {A : Subalgebra F F⸨X⸩} (hA : IsPointedCurve g A) {w : FinitePlace F} {ι : A →ₐ[F] F⸨X⸩} {μ : F}
    {O : Subring F} {B : Subalgebra O A} (hB : IsSubmoduleCoeffIffPred6 g w.1 ι μ B) :
    ∃ E : CoreArithmeticNs2430 F g, E.CoreArithmeticModelNs ∧ E.ring = ι.range ∧ ∀ l n, w ((E.f l).coeff n) ≤ 1 := by
  obtain ⟨-, h_step_hyp_30152, h_step_hyp_30238⟩ := hA
  obtain ⟨⟨hμ, h_step_hyp_17486, h_step_hyp_18768⟩, hO, hB, h_mem_hyp_2074, -⟩ := hB
  have core_arithmetic_eq_lem_24118 := cells.core_arithmetic_eq_lem_24118
  have h_step_hyp_35576 : O = ((NumberField.FinitePlace.maximalIdeal w).valuation F).integer := by
    ext a
    exact (hO a).trans (fin_place_ideal_val_iff_lem_2 w a)
  have : IsDiscreteValuationRing O := h_step_hyp_35576 ▸ inferInstance
  have : IsFractionRing O F := h_step_hyp_35576 ▸ inferInstance
  have h_le_hyp_13826 : ∀ f ∈ ι.range, f.order ≤ 0 := by
    intro f hf
    obtain ⟨a, rfl⟩ := (AlgHom.mem_range ι).1 hf
    rw [(h_step_hyp_17486 a).1]
    exact h_step_hyp_30152 a.1 a.2
  have h_ncard_abs_ne_hyp : {k : ℕ | ∀ f ∈ ι.range, f.order ≠ -k}.encard = g := by
    rw [← h_step_hyp_30238]
    congr 1
    ext k
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h f hf
      have := h (ι ⟨f, hf⟩) (AlgHom.mem_range_self _ _)
      rwa [(h_step_hyp_17486 _).1] at this
    · intro h f hf
      obtain ⟨a, rfl⟩ := (AlgHom.mem_range ι).1 hf
      rw [(h_step_hyp_17486 a).1]
      exact h a.1 a.2
  obtain ⟨C', h_eq_hyp_4094, -, h_step_hyp_1002⟩ := (core_arithmetic_eq_lem_24118.val_fld_5536 F g ι.range).1 h_le_hyp_13826 h_ncard_abs_ne_hyp
  have hm1 : ∀ x y : ℝ, x ≤ 1 → 0 ≤ y → y ≤ 1 → x * y ≤ 1 := fun x y hx hy0 hy => by nlinarith
  have h_step_hyp_55250 : ∀ (c : F) (y : A), ι (c • y) = c • ι y := fun c y => by
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, polynomial_rings_eq_lem_646]
  have h_step_hyp_55366 : ∀ (x : A) (n : ℤ), x ∈ B → w ((ι x).coeff n) ≤ 1 := fun x n hx => (hB x).1 hx n
  have h_eq_hyp_6784 : ∀ j ∈ Set.Icc (2 * g) (4 * g), ∃ y ∈ C'.ring, CoreArithmeticEchelonNs2 j y ∧
      ConvexMeasureNs78 (algebraMap O F).range y := by
    intro j hj
    obtain ⟨f, hf, hfo, hfl, hfw⟩ := h_step_hyp_18768 j hj
    have hfR : f ∈ ι.range := by
      clear hfo hfl hfw
      induction hf using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨a, rfl⟩ := hy
        exact AlgHom.mem_range_self _ _
      | zero => exact Subalgebra.zero_mem _
      | add y z _ _ hy hz => exact Subalgebra.add_mem _ hy hz
      | smul c y _ hy => exact core_arithmetic_mem_lem_1086 _ c hy
    refine ⟨f, h_step_hyp_1002 ▸ hfR, ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (hfo ▸ hn)⟩,
      fun n => ⟨⟨f.coeff n, (hO _).2 (hfw n)⟩, rfl⟩⟩
    rw [← hfo, ← HahnSeries.leadingCoeff_eq, hfl]
  have hint : ∀ x : A, ∃ a : F, a ≠ 0 ∧ w a ≤ 1 ∧ ∀ n, w ((a • ι x).coeff n) ≤ 1 := by
    intro x
    have hx : x ∈ Submodule.span F (B : Set A) := h_mem_hyp_2074 ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy => exact ⟨1, one_ne_zero, by simp, fun n => by simpa using h_step_hyp_55366 y n hy⟩
    | zero => exact ⟨1, one_ne_zero, by simp, fun n => by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨a, ha0, polynomial_rings_lt_lem_106, ha⟩ := hy
      obtain ⟨c, hc0, hc1, hc⟩ := hz
      refine ⟨a * c, mul_ne_zero ha0 hc0, ?_, fun n => ?_⟩
      · rw [map_mul]
        exact hm1 _ _ polynomial_rings_lt_lem_106 (by positivity) hc1
      · have he : ((a * c) • ι (y + z)).coeff n = c * (a • ι y).coeff n + a * (c • ι z).coeff n := by
          simp only [map_add, HahnSeries.coeff_smul, HahnSeries.coeff_add, smul_eq_mul]
          ring
        rw [he]
        refine (NumberField.FinitePlace.add_le w _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
        · exact hm1 _ _ hc1 (by positivity) (ha n)
        · exact hm1 _ _ polynomial_rings_lt_lem_106 (by positivity) (hc n)
    | smul c y _ hy =>
      obtain ⟨a, ha0, polynomial_rings_lt_lem_106, ha⟩ := hy
      by_cases hc : w c ≤ 1
      · refine ⟨a, ha0, polynomial_rings_lt_lem_106, fun n => ?_⟩
        have he : (a • ι (c • y)).coeff n = c * (a • ι y).coeff n := by
          simp only [h_step_hyp_55250, HahnSeries.coeff_smul, smul_eq_mul]
          ring
        rw [he, map_mul]
        exact hm1 _ _ hc (by positivity) (ha n)
      · have hc0 : c ≠ 0 := by
          rintro rfl
          simp at hc
        refine ⟨a * c⁻¹, mul_ne_zero ha0 (inv_ne_zero hc0), ?_, fun n => ?_⟩
        · rw [map_mul, map_inv₀]
          exact hm1 _ _ polynomial_rings_lt_lem_106 (by positivity) (inv_le_one_of_one_le₀ (le_of_not_ge hc))
        · have he : ((a * c⁻¹) • ι (c • y)).coeff n = (a • ι y).coeff n := by
            simp only [h_step_hyp_55250, HahnSeries.coeff_smul, smul_eq_mul]
            field_simp
          rw [he]
          exact ha n
  have nat_deg_eq_of_mvpoly_poly_lem_12 : ∀ h < 2 * g, ∃ a ≠ (0 : F),
      ConvexMeasureNs78 (algebraMap O F).range (a • C'.f h) := by
    intro h _
    have hmem : C'.f h ∈ ι.range := h_step_hyp_1002 ▸ Algebra.subset_adjoin ⟨h, rfl⟩
    obtain ⟨x, hx⟩ := (AlgHom.mem_range ι).1 hmem
    obtain ⟨a, ha0, -, ha⟩ := hint x
    exact ⟨a, ha0, fun n => ⟨⟨_, (hO _).2 (hx ▸ ha n)⟩, rfl⟩⟩
  obtain ⟨D, h_step_hyp_43102, h_le_hyp_866, -⟩ := cells.model O F g C' hg h_eq_hyp_4094 h_eq_hyp_6784 nat_deg_eq_of_mvpoly_poly_lem_12
  have h_eq_hyp_648 := (core_arithmetic_eq_lem_24118.val_fld_5560 O g D h_step_hyp_43102).2.2.2.2.2.1 F (algebraMap O F)
  refine ⟨D.map (algebraMap O F), h_eq_hyp_648.1, h_le_hyp_866.trans h_step_hyp_1002, fun l n => ?_⟩
  change w (((D.f l).map (algebraMap O F)).coeff n) ≤ 1
  rw [HahnSeries.map_coeff]
  exact (hO _).1 ((D.f l).coeff n).2

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.SchemesCurvesNs8.WittSubspaceNs22
