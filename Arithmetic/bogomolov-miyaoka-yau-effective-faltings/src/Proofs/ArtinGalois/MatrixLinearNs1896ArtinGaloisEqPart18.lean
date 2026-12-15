import Proofs.ArtinGalois.MatrixLinearNs1896DegreeConvexMeasureEq
import Proofs.ArtinGalois.MatrixLinearNs1896ArtinGaloisPred58

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace ArtinGaloisNs1146

section
variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [MatrixLinearNs232 Ω F] (hC : LinearRecurrenceNs64)
include hC

theorem artin_galois_eq_lem_2096 {E : SchemesCurvesNs8 Ω F} {a : F} (ha0 : a ≠ 0) (P : Place Ω F) :
    P.nat_deg_exists_lem (a * P.polynomial_rings_exists_lem_18 ^ E P) = P.nat_deg_exists_lem a + E P := by
  rw [hC.val_eq_lem_308 Ω F P _ _ ha0 (zpow_ne_zero _ (P.matrix_linear_ne_zero_lem_230 hC.val_fld_3306)),
    P.artin_galois_eq_zero_lem_668 hC.val_eq_lem_308 (P.matrix_linear_ne_zero_lem_230 hC.val_fld_3306), P.matrix_linear_exists_lem_1188 hC.val_fld_3306, mul_one]

theorem tensor_liouville_le_lem_6 {E : SchemesCurvesNs8 Ω F} {a : F} (ha : a ∈ matrixDef_200 Ω E) (ha0 : a ≠ 0) (P : Place Ω F) :
    0 ≤ P.nat_deg_exists_lem a + E P := by
  have h := artin_galois_eq_lem_2166 hC ha P
  rwa [P.matrix_linear_iff_lem_570 (mul_ne_zero ha0 (zpow_ne_zero _ (P.matrix_linear_ne_zero_lem_230 hC.val_fld_3306))),
    artin_galois_eq_lem_2096 hC ha0] at h

theorem matrix_linear_iff_lem_24 {E : SchemesCurvesNs8 Ω F} {a : F} (ha : a ∈ matrixDef_200 Ω E) (ha0 : a ≠ 0) (P : Place Ω F) :
    P.val (a * P.polynomial_rings_exists_lem_18 ^ E P) = 0 ↔ P.nat_deg_exists_lem a + E P ≠ 0 := by
  have hy : a * P.polynomial_rings_exists_lem_18 ^ E P ≠ 0 :=
    mul_ne_zero ha0 (zpow_ne_zero _ (P.matrix_linear_ne_zero_lem_230 hC.val_fld_3306))
  have h0 := tensor_liouville_le_lem_6 hC ha ha0 P
  constructor
  · intro h
    have h1 := P.matrix_linear_prop_lem_254 hC.val_fld_4816 (artin_galois_eq_lem_2166 hC ha P)
    rw [h, map_zero, sub_zero, P.matrix_linear_iff_lem_570 hy, artin_galois_eq_lem_2096 hC ha0] at h1
    omega
  · intro h
    apply P.matrix_linear_eq_lem_226 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816
    rw [map_zero, sub_zero, P.matrix_linear_iff_lem_570 hy, artin_galois_eq_lem_2096 hC ha0]
    omega

theorem artin_galois_eq_zero_lem_6 (P : Place Ω F) : P.val (0 : F) = 0 := by
  simpa using P.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (0 : Ω)

theorem sum_mem_lem_4 {ι : Type} (s : Finset ι) (c : ι → Ω) (f : ι → F) (P : Place Ω F)
    (hf : ∀ i ∈ s, P.suppSumProdDef 0 (f i)) :
    P.suppSumProdDef 0 (∑ i ∈ s, algebraMap Ω F (c i) * f i) ∧
      P.val (∑ i ∈ s, algebraMap Ω F (c i) * f i) = ∑ i ∈ s, c i * P.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using P.matrix_linear_le_lem_2294 0, by simpa using artin_galois_eq_zero_lem_6 hC P⟩
  | insert j s hj ih =>
    obtain ⟨hg, core_arithmetic_eq_lem_15176⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h_step_hyp_20038 := hf j (Finset.mem_insert_self j s)
    have hm : P.suppSumProdDef 0 (algebraMap Ω F (c j) * f j) := by
      simpa using P.matrix_linear_le_lem_176 hC.val_eq_lem_308 (P.artin_galois_eq_lem_1500 hC.val_fld_270 (c j)) h_step_hyp_20038
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    refine ⟨hC.artinGaloisDef_482 Ω F P 0 _ _ hm hg, ?_⟩
    rw [P.artin_galois_mem_lem_22 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 hm hg, core_arithmetic_eq_lem_15176,
      P.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (P.artin_galois_eq_lem_1500 hC.val_fld_270 (c j)) h_step_hyp_20038,
      P.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816]

theorem supp_iff_lem {E : SchemesCurvesNs8 Ω F} {a : F} (ha : a ∈ matrixDef_200 Ω E) (ha0 : a ≠ 0) (P : Place Ω F) :
    P ∈ (core_arithmetic_eq_lem_300 Ω a + E).support ↔ P.val (a * P.polynomial_rings_exists_lem_18 ^ E P) = 0 := by
  rw [Finsupp.mem_support_iff, Finsupp.add_apply, supp_eq_lem hC.val_fld_6160 ha0,
    matrix_linear_iff_lem_24 hC ha ha0]

end

section
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F]

variable (Ω) in
def polynomial_rings_mem_lem_2 (S : Finset F) (l : S → L) : F := ∑ i : S, IsAbelianHeightsLePred24 Ω (l i) * (i : F)

def suppCoeffDef (S : Finset F) (P : Place Ω F) (i : S) : Ω := P.val ((i : F) * P.polynomial_rings_exists_lem_18 ^ val_iff_lem_160 Ω S P)

omit [MatrixLinearNs232 Ω F] in
theorem core_arithmetic_mem_lem_46 {S : Finset F} (hS : ∀ s ∈ S, s ∈ matrixDef_200 Ω (val_iff_lem_160 Ω S)) (l : S → L) :
    polynomial_rings_mem_lem_2 Ω S l ∈ matrixDef_200 Ω (val_iff_lem_160 Ω S) := by
  refine Submodule.sum_mem _ fun i _ => ?_
  show algebraMap Ω F (algebraMap L Ω (l i)) * (i : F) ∈ matrixDef_200 Ω (val_iff_lem_160 Ω S)
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (hS i i.2)

theorem sum_mem_lem_398 (hC : LinearRecurrenceNs64) {S : Finset F} (hS : ∀ s ∈ S, s ∈ matrixDef_200 Ω (val_iff_lem_160 Ω S)) (l : S → L)
    (P : Place Ω F) :
    P.val (polynomial_rings_mem_lem_2 Ω S l * P.polynomial_rings_exists_lem_18 ^ val_iff_lem_160 Ω S P) = ∑ i, algebraMap L Ω (l i) * suppCoeffDef S P i := by
  simp only [polynomial_rings_mem_lem_2, Finset.sum_mul, mul_assoc]
  exact (sum_mem_lem_4 hC Finset.univ (fun i => algebraMap L Ω (l i))
    (fun i : S => (i : F) * P.polynomial_rings_exists_lem_18 ^ val_iff_lem_160 Ω S P) P fun i _ => artin_galois_eq_lem_2166 hC (hS i i.2) P).2

omit [MatrixLinearNs232 Ω F] in
theorem artin_galois_eq_lem_1960 {S : Finset F} (P : Place Ω F) (h : val_iff_lem_160 Ω S P = -low (fun s : S => (s : F)) P)
    (b : Valuation Ω ℝ≥0) :
    core_arithmetic_eq_lem_236 (fun s : S => (s : F)) P b = Finset.univ.sup fun i => b (suppCoeffDef S P i) := by
  simp only [core_arithmetic_eq_lem_236, suppCoeffDef, h, zpow_neg, div_eq_mul_inv]

end

end ArtinGaloisNs1146

theorem ArtinGaloisNs1146 : IsArtinGaloisEqPred1994 := by
  intro hB hAv h_step_hyp_41426 L Ω K _ _ _ _ _ t x hL hx F _ _ _ _ _ S hS IsPolyCoeffNatDegLePred6 Q hQ
  have hC := hB.1
  obtain ⟨h_finrank_le_hyp_28, -, h_step_hyp_10218⟩ := h_step_hyp_41426 Ω F
  obtain ⟨hmem, -, h_step_hyp_42908⟩ := h_finrank_le_hyp_28 S hS
  obtain ⟨hA1, hA2, val_fld_2980⟩ := hAv L Ω t hL S
  have := hL.val_fld_5836
  have abelianHeightsDef_556 : ∀ P : Place Ω F, ArtinGaloisNs1146.suppCoeffDef S P ≠ 0 := by
    intro P h
    obtain ⟨-, s, hs, hs0, h_step_hyp_30152⟩ := h_step_hyp_42908 P
    exact (ArtinGaloisNs1146.matrix_linear_iff_lem_24 hC (hmem s hs) hs0 P).mp (congrFun h ⟨s, hs⟩) (by omega)
  obtain ⟨z0, h_step_hyp_21172, h_log_hyp_186⟩ := hA2 F (fun i : S => (i : F)) hS.matrix_linear_ne_zero_of_matrix_lem_2
  obtain ⟨convexMeasureDef_642, h_ne_zero_hyp_608⟩ := hA1 (insert z0 Q) (by
    rw [Finset.mem_insert, not_or]; exact ⟨fun h => h_step_hyp_21172 h.symm, hQ⟩)
  have hs0 : ArtinGaloisNs1146.polynomial_rings_mem_lem_2 Ω S convexMeasureDef_642 ≠ 0 := by
    have := h_log_hyp_186 convexMeasureDef_642 (h_ne_zero_hyp_608 z0 (Finset.mem_insert_self _ _))
    simp only [Algebra.smul_def] at this
    exact this
  have h_eq_hyp_5524 := ArtinGaloisNs1146.core_arithmetic_mem_lem_46 hmem convexMeasureDef_642
  have h_diff_hyp := ArtinGaloisNs1146.supp_iff_lem hC h_eq_hyp_5524 hs0
  obtain ⟨BinaryPolynomial, hP2⟩ : (core_arithmetic_eq_lem_300 Ω (ArtinGaloisNs1146.polynomial_rings_mem_lem_2 Ω S convexMeasureDef_642) + val_iff_lem_160 Ω S).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty]
    intro h
    have h1 := congrArg SchemesCurvesNs8.deg_ne_lem h
    have h0 : SchemesCurvesNs8.deg_ne_lem (0 : SchemesCurvesNs8 Ω F) = 0 := by simp [SchemesCurvesNs8.deg_ne_lem]
    rw [SchemesCurvesNs8.witt_subspace_le_lem_1044, hC.val_fld_6542 Ω F _ hs0, h0] at h1
    omega
  have := hC.val_fld_5518 Ω F
  obtain ⟨PolynomialRingsNs244, hP1⟩ := Infinite.exists_notMem_finset (core_arithmetic_eq_lem_300 Ω (ArtinGaloisNs1146.polynomial_rings_mem_lem_2 Ω S convexMeasureDef_642) + val_iff_lem_160 Ω S).support
  have h_sum_hyp_172 : ∑ i, algebraMap L Ω (convexMeasureDef_642 i) * ArtinGaloisNs1146.suppCoeffDef S PolynomialRingsNs244 i ≠ 0 := by
    rw [← ArtinGaloisNs1146.sum_mem_lem_398 hC hmem convexMeasureDef_642 PolynomialRingsNs244]
    exact fun h => hP1 ((h_diff_hyp PolynomialRingsNs244).mpr h)
  obtain ⟨-, CoreArithmeticNs1878, h_le_hyp_9270, h_step_hyp_9322⟩ := val_fld_2980 (ArtinGaloisNs1146.suppCoeffDef S PolynomialRingsNs244) convexMeasureDef_642 h_sum_hyp_172
  have hz : ∀ P : Place Ω F, ∃ z : S → L, z ≠ 0 ∧ ∀ l : S → L, l ⬝ᵥ z ≠ 0 →
      ∑ i, algebraMap L Ω (l i) • ArtinGaloisNs1146.suppCoeffDef S P i ≠ 0 := fun P => hA2 Ω (ArtinGaloisNs1146.suppCoeffDef S P) (abelianHeightsDef_556 P)
  choose schemesCurvesDef_654 h_step_hyp_48552 hzf using hz
  obtain ⟨l1, val_fld_1682⟩ := hA1 (CoreArithmeticNs1878 ∪ (core_arithmetic_eq_lem_300 Ω (ArtinGaloisNs1146.polynomial_rings_mem_lem_2 Ω S convexMeasureDef_642) + val_iff_lem_160 Ω S).support.image schemesCurvesDef_654) (by
    rw [Finset.mem_union, not_or, Finset.mem_image]
    exact ⟨h_le_hyp_9270, fun ⟨P, _, h⟩ => h_step_hyp_48552 P h⟩)
  have hV1 : ∀ P ∈ (core_arithmetic_eq_lem_300 Ω (ArtinGaloisNs1146.polynomial_rings_mem_lem_2 Ω S convexMeasureDef_642) + val_iff_lem_160 Ω S).support,
      ∑ i, algebraMap L Ω (l1 i) * ArtinGaloisNs1146.suppCoeffDef S P i ≠ 0 := fun P hP => by
    have := hzf P l1 (val_fld_1682 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem schemesCurvesDef_654 hP)))
    simpa only [smul_eq_mul] using this
  have h_eq_hyp_5110 := hV1 BinaryPolynomial hP2
  have hp2 := (val_fld_2980 (ArtinGaloisNs1146.suppCoeffDef S BinaryPolynomial) l1 h_eq_hyp_5110).1
  have val_fld_5610 := h_step_hyp_9322 l1 (fun z hz => val_fld_1682 z (Finset.mem_union_left _ hz)) _ hp2
  have h_eq_hyp_150 := ArtinGaloisNs1146.core_arithmetic_mem_lem_46 hmem l1
  have hs1 : ArtinGaloisNs1146.polynomial_rings_mem_lem_2 Ω S l1 ≠ 0 := fun h => h_eq_hyp_5110 (by
    rw [← ArtinGaloisNs1146.sum_mem_lem_398 hC hmem l1 BinaryPolynomial, h, zero_mul, ArtinGaloisNs1146.artin_galois_eq_zero_lem_6 hC])
  have h_exists_hyp_124 : PolynomialRingsNs910 Ω [-ArtinGaloisNs1146.polynomial_rings_mem_lem_2 Ω S convexMeasureDef_642 / ArtinGaloisNs1146.polynomial_rings_mem_lem_2 Ω S l1] := by
    intro v core_arithmetic_eq_lem_15176 e he
    rw [List.mem_singleton] at core_arithmetic_eq_lem_15176
    subst core_arithmetic_eq_lem_15176
    have h1 : ArtinGaloisNs1146.polynomial_rings_mem_lem_2 Ω S convexMeasureDef_642 = algebraMap Ω F (-e) * ArtinGaloisNs1146.polynomial_rings_mem_lem_2 Ω S l1 := by
      rw [map_neg, ← he, neg_div, neg_neg, div_mul_cancel₀ _ hs1]
    have h2 := (h_diff_hyp BinaryPolynomial).mp hP2
    rw [h1, mul_assoc, BinaryPolynomial.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816
      (BinaryPolynomial.artin_galois_eq_lem_1500 hC.val_fld_270 _) (artin_galois_eq_lem_2166 hC h_eq_hyp_150 BinaryPolynomial),
      BinaryPolynomial.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816, ArtinGaloisNs1146.sum_mem_lem_398 hC hmem l1 BinaryPolynomial] at h2
    rcases mul_eq_zero.mp h2 with h3 | h3
    · rw [neg_eq_zero.mp h3, map_zero, div_eq_zero_iff] at he
      rcases he with h4 | h4
      · exact hs0 (neg_eq_zero.mp h4)
      · exact hs1 h4
    · exact h_eq_hyp_5110 h3
  have h_step_hyp_41694 := Set.Finite.preimage (f := algebraMap L Ω)
    (fun _ _ _ _ h => (algebraMap L Ω).injective h) (h_step_hyp_10218 _ h_exists_hyp_124).1
  have hfin := ((val_fld_5610.union h_step_hyp_41694).union
    (Q.image fun z => -(convexMeasureDef_642 ⬝ᵥ z) / (l1 ⬝ᵥ z)).finite_toSet).union (Set.finite_singleton 0)
  obtain ⟨c, hc⟩ := hfin.exists_notMem
  simp only [Set.mem_union, not_or, Set.mem_singleton_iff] at hc
  obtain ⟨⟨⟨h_step_hyp_48104, h_step_hyp_38158⟩, h_eq_hyp_6320⟩, hc0⟩ := hc
  have hsplit : ∀ P : Place Ω F,
      P.val (ArtinGaloisNs1146.polynomial_rings_mem_lem_2 Ω S (fun i => convexMeasureDef_642 i + c * l1 i) * P.polynomial_rings_exists_lem_18 ^ val_iff_lem_160 Ω S P) =
        P.val (ArtinGaloisNs1146.polynomial_rings_mem_lem_2 Ω S convexMeasureDef_642 * P.polynomial_rings_exists_lem_18 ^ val_iff_lem_160 Ω S P) +
          algebraMap L Ω c * P.val (ArtinGaloisNs1146.polynomial_rings_mem_lem_2 Ω S l1 * P.polynomial_rings_exists_lem_18 ^ val_iff_lem_160 Ω S P) := by
    intro P
    simp only [ArtinGaloisNs1146.sum_mem_lem_398 hC hmem, map_add, map_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc]
  have hsum : ArtinGaloisNs1146.polynomial_rings_mem_lem_2 Ω S (fun i => convexMeasureDef_642 i + c * l1 i) =
      ArtinGaloisNs1146.polynomial_rings_mem_lem_2 Ω S convexMeasureDef_642 + algebraMap Ω F (algebraMap L Ω c) * ArtinGaloisNs1146.polynomial_rings_mem_lem_2 Ω S l1 := by
    simp only [ArtinGaloisNs1146.polynomial_rings_mem_lem_2, IsAbelianHeightsLePred24, map_add, map_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc]
  have ha0 : ArtinGaloisNs1146.polynomial_rings_mem_lem_2 Ω S (fun i => convexMeasureDef_642 i + c * l1 i) ≠ 0 := by
    intro h
    have h1 := hsplit BinaryPolynomial
    rw [h, zero_mul, ArtinGaloisNs1146.artin_galois_eq_zero_lem_6 hC, (h_diff_hyp BinaryPolynomial).mp hP2, zero_add,
      ArtinGaloisNs1146.sum_mem_lem_398 hC hmem l1 BinaryPolynomial] at h1
    exact mul_ne_zero ((map_ne_zero _).mpr hc0) h_eq_hyp_5110 h1.symm
  have ham := ArtinGaloisNs1146.core_arithmetic_mem_lem_46 hmem (fun i => convexMeasureDef_642 i + c * l1 i)
  refine ⟨fun i => convexMeasureDef_642 i + c * l1 i, ArtinGaloisNs1146.polynomial_rings_mem_lem_2 Ω S (fun i => convexMeasureDef_642 i + c * l1 i),
    (core_arithmetic_eq_lem_300 Ω (ArtinGaloisNs1146.polynomial_rings_mem_lem_2 Ω S (fun i => convexMeasureDef_642 i + c * l1 i)) + val_iff_lem_160 Ω S).support, ?_, rfl, ?_, ?_⟩
  ·
    intro z hz h
    have h_eq_hyp_2950 : (fun i => convexMeasureDef_642 i + c * l1 i) ⬝ᵥ z = convexMeasureDef_642 ⬝ᵥ z + c * (l1 ⬝ᵥ z) := by
      simp only [dotProduct, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    rw [h_eq_hyp_2950] at h
    have h0 := h_ne_zero_hyp_608 z (Finset.mem_insert_of_mem hz)
    by_cases h1 : l1 ⬝ᵥ z = 0
    · rw [h1, mul_zero, add_zero] at h
      exact h0 h
    · apply h_eq_hyp_6320
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨z, hz, ?_⟩
      rw [div_eq_iff h1]
      linear_combination -h
  ·
    refine ⟨ha0, ⟨_, rfl⟩, ?_⟩
    ext P
    have matrix_linear_eq_lem_10524 : (core_arithmetic_eq_lem_300 Ω (ArtinGaloisNs1146.polynomial_rings_mem_lem_2 Ω S (fun i => convexMeasureDef_642 i + c * l1 i)) + val_iff_lem_160 Ω S) P =
        P.nat_deg_exists_lem (ArtinGaloisNs1146.polynomial_rings_mem_lem_2 Ω S (fun i => convexMeasureDef_642 i + c * l1 i)) + val_iff_lem_160 Ω S P := by
      rw [Finsupp.add_apply, supp_eq_lem hC.val_fld_6160 ha0]
    have hn := ArtinGaloisNs1146.tensor_liouville_le_lem_6 hC ham ha0 P
    have hle : P.nat_deg_exists_lem (ArtinGaloisNs1146.polynomial_rings_mem_lem_2 Ω S (fun i => convexMeasureDef_642 i + c * l1 i)) + val_iff_lem_160 Ω S P ≤ 1 := by
      by_contra hgt
      by_cases h1 : P.val (ArtinGaloisNs1146.polynomial_rings_mem_lem_2 Ω S l1 * P.polynomial_rings_exists_lem_18 ^ val_iff_lem_160 Ω S P) = 0
      · have hP : P ∉ (core_arithmetic_eq_lem_300 Ω (ArtinGaloisNs1146.polynomial_rings_mem_lem_2 Ω S convexMeasureDef_642) + val_iff_lem_160 Ω S).support := fun hP =>
          hV1 P hP (by rw [← ArtinGaloisNs1146.sum_mem_lem_398 hC hmem l1 P]; exact h1)
        have h0 : P.val (ArtinGaloisNs1146.polynomial_rings_mem_lem_2 Ω S convexMeasureDef_642 * P.polynomial_rings_exists_lem_18 ^ val_iff_lem_160 Ω S P) ≠ 0 := fun h =>
          hP ((h_diff_hyp P).mpr h)
        have h2 := hsplit P
        rw [h1, mul_zero, add_zero] at h2
        have h3 := (ArtinGaloisNs1146.matrix_linear_iff_lem_24 hC ham ha0 P).mpr (by omega)
        rw [h2] at h3
        exact h0 h3
      · have h_step_hyp_53458 : P.nat_deg_exists_lem (ArtinGaloisNs1146.polynomial_rings_mem_lem_2 Ω S l1) + val_iff_lem_160 Ω S P = 0 := by
          by_contra h
          exact h1 ((ArtinGaloisNs1146.matrix_linear_iff_lem_24 hC h_eq_hyp_150 hs1 P).mpr h)
        have hdc : ArtinGaloisNs1146.polynomial_rings_mem_lem_2 Ω S l1 * (ArtinGaloisNs1146.polynomial_rings_mem_lem_2 Ω S convexMeasureDef_642 / ArtinGaloisNs1146.polynomial_rings_mem_lem_2 Ω S l1) =
            ArtinGaloisNs1146.polynomial_rings_mem_lem_2 Ω S convexMeasureDef_642 := mul_div_cancel₀ _ hs1
        have hu : ArtinGaloisNs1146.polynomial_rings_mem_lem_2 Ω S (fun i => convexMeasureDef_642 i + c * l1 i) = -ArtinGaloisNs1146.polynomial_rings_mem_lem_2 Ω S l1 *
            (-ArtinGaloisNs1146.polynomial_rings_mem_lem_2 Ω S convexMeasureDef_642 / ArtinGaloisNs1146.polynomial_rings_mem_lem_2 Ω S l1 - algebraMap Ω F (algebraMap L Ω c)) := by
          rw [hsum]
          linear_combination -hdc
        have coeff_ne_zero_of_val_lem : -ArtinGaloisNs1146.polynomial_rings_mem_lem_2 Ω S convexMeasureDef_642 / ArtinGaloisNs1146.polynomial_rings_mem_lem_2 Ω S l1 -
            algebraMap Ω F (algebraMap L Ω c) ≠ 0 := by
          intro h
          rw [h, mul_zero] at hu
          exact ha0 hu
        have h4 := hC.val_eq_lem_308 Ω F P _ _ (neg_ne_zero.mpr hs1) coeff_ne_zero_of_val_lem
        rw [← hu, P.artin_galois_eq_lem_102 hC.val_eq_lem_308] at h4
        apply h_step_hyp_38158
        show ∃ P : Place Ω F, 2 ≤ P.nat_deg_exists_lem (-ArtinGaloisNs1146.polynomial_rings_mem_lem_2 Ω S convexMeasureDef_642 / ArtinGaloisNs1146.polynomial_rings_mem_lem_2 Ω S l1 -
          algebraMap Ω F (algebraMap L Ω c))
        exact ⟨P, by omega⟩
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq', Finsupp.mem_support_iff]
    rw [matrix_linear_eq_lem_10524]
    split_ifs <;> omega
  ·
    intro b
    by_cases hb : b.1 (∑ i, algebraMap L Ω (l1 i) * ArtinGaloisNs1146.suppCoeffDef S BinaryPolynomial i) =
        Finset.univ.sup fun i => b.1 (ArtinGaloisNs1146.suppCoeffDef S BinaryPolynomial i)
    · refine ⟨BinaryPolynomial, ?_⟩
      rw [hsplit, (h_diff_hyp BinaryPolynomial).mp hP2, zero_add, ArtinGaloisNs1146.sum_mem_lem_398 hC hmem l1 BinaryPolynomial, map_mul, b.2.1 c hc0,
        one_mul, hb, ArtinGaloisNs1146.artin_galois_eq_lem_1960 BinaryPolynomial (h_step_hyp_42908 BinaryPolynomial).1]
    · refine ⟨PolynomialRingsNs244, ?_⟩
      rw [ArtinGaloisNs1146.sum_mem_lem_398 hC hmem _ PolynomialRingsNs244, ArtinGaloisNs1146.artin_galois_eq_lem_1960 PolynomialRingsNs244 (h_step_hyp_42908 PolynomialRingsNs244).1]
      by_contra h
      exact h_step_hyp_48104 ⟨b, hb, h⟩

end Arithmetic2.Parshin.MatrixLinearNs1896
