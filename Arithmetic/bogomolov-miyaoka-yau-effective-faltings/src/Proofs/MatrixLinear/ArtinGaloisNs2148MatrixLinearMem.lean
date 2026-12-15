import Proofs.CombinatoricsGraph.CombinatoricsGraphNs354Coeff
import Proofs.CoreArithmetic.CombinatoricsGraphNs354CoreArithmetic204
import Proofs.ArtinGalois.CombinatoricsGraphNs354CoeffsPolynomialRings398
import Proofs.ArtinGalois.CombinatoricsGraphNs354ComplexAnalyticEq

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148

namespace CombinatoricsGraphNs354

open PowerSeries

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem matrix_linear_mem_lem_1764 (φ : F →+* PowerSeries F) (g : PowerSeries Ω) :
    PowerSeries.map (algebraMap Ω F) g ∈ complex_analytic_eq_lem_98 Ω φ :=
  Subring.subset_closure (Or.inl ⟨g, rfl⟩)

theorem matrix_linear_mem_lem_982 (φ : F →+* PowerSeries F) (f : F) : φ f ∈ complex_analytic_eq_lem_98 Ω φ :=
  Subring.subset_closure (Or.inr ⟨f, rfl⟩)

end CombinatoricsGraphNs354

open PowerSeries CombinatoricsGraphNs354

theorem matrix_linear_eq_lem_738 : CombinatoricsGraphNs226 := by
  intro hL h_computable_hyp_72 Ω F _ _ _ _ h_mem_hyp_2010 hg d matrixLinearDef_1242 ⟨a, ha, matrix_linear_exists_of_mvpoly_poly_lem_80⟩ μ hμ
  have : CharZero Ω := h_mem_hyp_2010.val_fld_5046
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap Ω F).injective
  obtain ⟨x, hxt, -⟩ := h_mem_hyp_2010.prime_spectrum_abs_mem_lem
  have hnc : ∀ c : Ω, x ≠ algebraMap Ω F c := fun c h => hxt (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := hL.val_fld_2444 Ω F x hnc
  let X : Frame Ω F := ⟨x, D, hD⟩
  obtain ⟨WittSubspaceNs1102, h_tot_deg_le_hyp_34⟩ := h_computable_hyp_72 Ω d
  obtain ⟨IsAbsIffPred42, h_mem_hyp_2988⟩ := h_computable_hyp_72 F a
  let PolynomialRingsNs498 : F →+ F := AddMonoidHom.mk' (fun f => a f) (map_add a)
  let T : F →+ F := AddMonoidHom.mk' (fun q => a q + 3 * q * X.D (a X.x)) fun f g => by
    simp only [map_add]; ring
  have hT : ∀ f g, T (f * g) = PolynomialRingsNs498 f * g + f * T g := fun f g => by
    simp only [T, PolynomialRingsNs498, AddMonoidHom.mk'_apply, Derivation.leibniz, smul_eq_mul]; ring
  have h_step_hyp_59070 : ∀ f, IsAbsIffPred42 f = coeffDef PolynomialRingsNs498 f := fun f => by
    ext n; rw [h_mem_hyp_2988, coeff_eq_lem_204]; rfl
  have h_step_hyp_28920 : ∀ (n : ℕ) (c : Ω), a^[n] (algebraMap Ω F c) = algebraMap Ω F (d^[n] c) := by
    intro n
    induction n with
    | zero => intro c; rfl
    | succ n ih => intro c; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ha, ih]
  have hd : ∀ c, IsAbsIffPred42 (algebraMap Ω F c) = PowerSeries.map (algebraMap Ω F) (WittSubspaceNs1102 c) := fun c => by
    ext n; rw [h_mem_hyp_2988, coeff_map, h_tot_deg_le_hyp_34, h_step_hyp_28920, map_rat_smul]
  have hC : ∀ z : ℂ, WittSubspaceNs1102 (algebraMap ℂ Ω z) = PowerSeries.C (algebraMap ℂ Ω z) := fun z => by
    ext n; rw [h_tot_deg_le_hyp_34, coeff_C]
    rcases n with _ | n
    · simp
    · rw [Function.iterate_succ_apply, matrixLinearDef_1242, Function.iterate_fixed (map_zero d)]; simp
  let V := X.R 3 0
  have : FiniteDimensional Ω V := hL.val_fld_3990 Ω F _
  let IsConvexMeasureIffPred6 : F → PowerSeries F := coeffDef T
  have h_step_hyp_27640 : ∀ (n : ℕ), ∀ q ∈ V, T^[n] q ∈ V := by
    intro n
    induction n with
    | zero => intro q hq; exact hq
    | succ n ih =>
      intro q hq
      rw [Function.iterate_succ_apply]
      exact ih _ (core_arithmetic_mem_lem_14 hL X ha matrix_linear_exists_of_mvpoly_poly_lem_80 hq)
  have h_coeff_mem_hyp_12 : ∀ q ∈ V, ∀ n, coeff n (IsConvexMeasureIffPred6 q) ∈ V := fun q hq n => by
    rw [coeff_eq_lem_204, Rat.smul_def, ← map_ratCast (algebraMap Ω F), ← Algebra.smul_def]
    exact V.smul_mem _ (h_step_hyp_27640 n q hq)
  have h_ne_zero_hyp_1754 : ∀ q, q ≠ 0 → IsConvexMeasureIffPred6 q ≠ 0 := fun q hq h => by
    have := coeff_sum_mem_lem_106 T q
    rw [show coeffDef T q = 0 from h, map_zero] at this
    exact hq this.symm
  have h_eq_hyp_4880 : ∀ f q, IsConvexMeasureIffPred6 (f * q) = IsAbsIffPred42 f * IsConvexMeasureIffPred6 q := fun f q => by
    rw [h_step_hyp_59070]; exact combinatorics_graph_eq_lem_1350 PolynomialRingsNs498 T hT f q
  let b := Module.finBasis Ω V
  have h_mem_hyp_74 : ∀ q ∈ V, IsConvexMeasureIffPred6 q ∈ complex_analytic_eq_lem_98 Ω (PowerSeries.C (R := F)) := fun q hq => by
    rw [← sum_eq_of_coeff_lem b (IsConvexMeasureIffPred6 q) (h_coeff_mem_hyp_12 q hq)]
    exact Subring.sum_mem _ fun l _ => Subring.mul_mem _ (matrix_linear_mem_lem_1764 _ _) (matrix_linear_mem_lem_982 _ _)
  have hgen := hL.val_fld_4056 Ω F X 3 (Or.inr ⟨rfl, hg⟩)
  have h1 : ∀ f, ∃ u ∈ complex_analytic_eq_lem_98 Ω (PowerSeries.C (R := F)), ∃ v ∈ complex_analytic_eq_lem_98 Ω (PowerSeries.C (R := F)),
      v ≠ 0 ∧ IsAbsIffPred42 f * v = u := by
    let S := polynomialRingsDef_398 Ω IsAbsIffPred42 (complex_analytic_eq_lem_98 Ω (PowerSeries.C (R := F))) fun c => hd c ▸ matrix_linear_mem_lem_1764 _ _
    have hS : S = ⊤ := by
      rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
      rintro f ⟨q, hq, q', hq', polynomial_rings_eq_lem_1442, rfl⟩
      refine ⟨IsConvexMeasureIffPred6 q, h_mem_hyp_74 q hq, IsConvexMeasureIffPred6 q', h_mem_hyp_74 q' hq', h_ne_zero_hyp_1754 q' polynomial_rings_eq_lem_1442, ?_⟩
      rw [← h_eq_hyp_4880, div_mul_cancel₀ q polynomial_rings_eq_lem_1442]
    intro f
    exact (show f ∈ S from hS ▸ IntermediateField.mem_top)
  let M : Matrix _ _ (PowerSeries Ω) := fun k l => coeffDef_2 b (IsConvexMeasureIffPred6 (b k)) l
  have hM : ∀ k, IsConvexMeasureIffPred6 (b k) = ∑ l, PowerSeries.map (algebraMap Ω F) (M k l) * C (b l : F) :=
    fun k => (sum_eq_of_coeff_lem b _ (h_coeff_mem_hyp_12 _ (b k).2)).symm
  have prop_fld_1538 : M.map constantCoeff = 1 := by
    ext k l
    rw [Matrix.map_apply, artin_galois_eq_lem_8802 b _ (b k) (coeff_sum_mem_lem_106 T _),
      Module.Basis.repr_self, Matrix.one_apply, Finsupp.single_apply]
  have diff_det_eq_of_matrix_lem_6 : IsUnit M.det := by
    rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, RingHom.mapMatrix_apply, prop_fld_1538,
      Matrix.det_one]
    exact isUnit_one
  have hNM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M diff_det_eq_of_matrix_lem_6
  have h_step_hyp_9860 : ∀ l, C (b l : F) =
      ∑ k, PowerSeries.map (algebraMap Ω F) (M⁻¹ l k) * IsConvexMeasureIffPred6 (b k) := fun l => by
    simp_rw [hM, Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← map_sum, ← Matrix.mul_apply, hNM, Matrix.one_apply]
    simp
  have hβ : ∀ q ∈ V, ∃ β : _ → PowerSeries Ω,
      C q = ∑ k, PowerSeries.map (algebraMap Ω F) (β k) * IsConvexMeasureIffPred6 (b k) := fun q hq => by
    refine ⟨fun k => ∑ l, PowerSeries.C (b.repr ⟨q, hq⟩ l) * M⁻¹ l k, ?_⟩
    have hq' := congrArg Subtype.val (b.sum_repr ⟨q, hq⟩)
    rw [Submodule.coe_sum] at hq'
    change _ = q at hq'
    conv_lhs => rw [← hq']
    simp_rw [map_sum, Submodule.coe_smul, Algebra.smul_def, map_mul, ← map_C, h_step_hyp_9860,
      Finset.mul_sum, ← mul_assoc, ← map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
  have h2 : ∀ f, ∃ u ∈ complex_analytic_eq_lem_98 Ω IsAbsIffPred42, ∃ v ∈ complex_analytic_eq_lem_98 Ω IsAbsIffPred42, v ≠ 0 ∧ PowerSeries.C f * v = u := by
    let S := polynomialRingsDef_398 Ω (PowerSeries.C (R := F)) (complex_analytic_eq_lem_98 Ω IsAbsIffPred42) fun c => by
      rw [← map_C]; exact matrix_linear_mem_lem_1764 _ _
    have hS : S = ⊤ := by
      rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
      rintro f ⟨q, hq, q', hq', polynomial_rings_eq_lem_1442, rfl⟩
      obtain ⟨β, h_step_hyp_6870⟩ := hβ q hq
      obtain ⟨β', h_step_hyp_1072⟩ := hβ q' hq'
      have hb : ∀ k, IsConvexMeasureIffPred6 (b k) = IsAbsIffPred42 ((b k : F) / q') * IsConvexMeasureIffPred6 q' := fun k => by
        rw [← h_eq_hyp_4880, div_mul_cancel₀ _ polynomial_rings_eq_lem_1442]
      set u := ∑ k, PowerSeries.map (algebraMap Ω F) (β k) * IsAbsIffPred42 ((b k : F) / q')
      set v := ∑ k, PowerSeries.map (algebraMap Ω F) (β' k) * IsAbsIffPred42 ((b k : F) / q')
      have hu : C q = u * IsConvexMeasureIffPred6 q' := by
        rw [h_step_hyp_6870, Finset.sum_mul]; simp_rw [hb, mul_assoc]
      have core_arithmetic_eq_lem_15176 : C q' = v * IsConvexMeasureIffPred6 q' := by
        rw [h_step_hyp_1072, Finset.sum_mul]; simp_rw [hb, mul_assoc]
      have hmem : ∀ β : _ → PowerSeries Ω,
          ∑ k, PowerSeries.map (algebraMap Ω F) (β k) * IsAbsIffPred42 ((b k : F) / q') ∈ complex_analytic_eq_lem_98 Ω IsAbsIffPred42 :=
        fun β => Subring.sum_mem _ fun k _ =>
          Subring.mul_mem _ (matrix_linear_mem_lem_1764 _ _) (matrix_linear_mem_lem_982 _ _)
      refine ⟨u, hmem β, v, hmem β', ?_, ?_⟩
      · intro h0
        have h := congrArg constantCoeff core_arithmetic_eq_lem_15176
        rw [h0, zero_mul, constantCoeff_C, map_zero] at h
        exact polynomial_rings_eq_lem_1442 h
      · refine mul_right_cancel₀ (h_ne_zero_hyp_1754 q' polynomial_rings_eq_lem_1442) ?_
        rw [← hu, mul_assoc, ← core_arithmetic_eq_lem_15176, ← map_mul, div_mul_cancel₀ q polynomial_rings_eq_lem_1442]
    intro f
    exact (show f ∈ S from hS ▸ IntermediateField.mem_top)
  have key := artin_galois_prop_lem_2350 WittSubspaceNs1102 IsAbsIffPred42 hd hC x hxt h1 h2 μ hμ
  have h := congrArg (coeff 1) key
  rw [h_tot_deg_le_hyp_34, coeff_C] at h
  simpa using h

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148
