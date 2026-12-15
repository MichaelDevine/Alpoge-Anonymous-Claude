import Proofs.CoreArithmetic.PolynomialRingsNs1682MatrixLinearEq

noncomputable section

namespace Arithmetic2.PolynomialRingsNs1682

open Arithmetic2.ArtinGaloisNs2112

namespace CoreArithmeticNs670

variable {K : Type} [Field K] [Algebra ℂ K] {S : Subalgebra ℂ K} {ev : S →ₐ[ℂ] ℂ}
  {V : K → ℂ → Prop}

theorem core_arithmetic_eq_lem_8536 (matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ r v, V r v ↔ ∃ h : r ∈ S, ev ⟨r, h⟩ = v) {r : K} {v u : ℂ}
    (core_arithmetic_eq_lem_15176 : V r v) (hu : V r u) : v = u := by
  obtain ⟨_, rfl⟩ := (matrix_linear_eq_of_mvpoly_poly_lem_12 r v).1 core_arithmetic_eq_lem_15176
  obtain ⟨_, rfl⟩ := (matrix_linear_eq_of_mvpoly_poly_lem_12 r u).1 hu
  rfl

theorem artin_galois_mem_lem_24 (matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ r v, V r v ↔ ∃ h : r ∈ S, ev ⟨r, h⟩ = v) {r s : K} {v u : ℂ}
    (hrv : V r v) (artin_galois_eq_lem_9628 : V s u) : V (r * s) (v * u) := by
  obtain ⟨hr, rfl⟩ := (matrix_linear_eq_of_mvpoly_poly_lem_12 r v).1 hrv
  obtain ⟨hs, rfl⟩ := (matrix_linear_eq_of_mvpoly_poly_lem_12 s u).1 artin_galois_eq_lem_9628
  refine (matrix_linear_eq_of_mvpoly_poly_lem_12 _ _).2 ⟨S.mul_mem hr hs, ?_⟩
  rw [show (⟨r * s, S.mul_mem hr hs⟩ : S) = ⟨r, hr⟩ * ⟨s, hs⟩ from rfl, map_mul]

theorem sum_mem_lem_4 (matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ r v, V r v ↔ ∃ h : r ∈ S, ev ⟨r, h⟩ = v) {ι : Type} (s : Finset ι)
    (f : ι → K) (g : ι → ℂ) (h : ∀ i, V (f i) (g i)) : V (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  have hm : ∀ i, f i ∈ S := fun i => ((matrix_linear_eq_of_mvpoly_poly_lem_12 _ _).1 (h i)).1
  have he : ∀ i, ev ⟨f i, hm i⟩ = g i := fun i => ((matrix_linear_eq_of_mvpoly_poly_lem_12 _ _).1 (h i)).2
  refine (matrix_linear_eq_of_mvpoly_poly_lem_12 _ _).2 ⟨S.sum_mem fun i _ => hm i, ?_⟩
  rw [show (⟨∑ i ∈ s, f i, S.sum_mem fun i _ => hm i⟩ : S) = ∑ i ∈ s, ⟨f i, hm i⟩ from
    Subtype.ext (by simp), map_sum]
  exact Finset.sum_congr rfl fun i _ => he i

theorem prod_mem_lem_162 (matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ r v, V r v ↔ ∃ h : r ∈ S, ev ⟨r, h⟩ = v) {ι : Type} (s : Finset ι)
    (f : ι → K) (g : ι → ℂ) (h : ∀ i, V (f i) (g i)) : V (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  have hm : ∀ i, f i ∈ S := fun i => ((matrix_linear_eq_of_mvpoly_poly_lem_12 _ _).1 (h i)).1
  have he : ∀ i, ev ⟨f i, hm i⟩ = g i := fun i => ((matrix_linear_eq_of_mvpoly_poly_lem_12 _ _).1 (h i)).2
  refine (matrix_linear_eq_of_mvpoly_poly_lem_12 _ _).2 ⟨S.prod_mem fun i _ => hm i, ?_⟩
  rw [show (⟨∏ i ∈ s, f i, S.prod_mem fun i _ => hm i⟩ : S) = ∏ i ∈ s, ⟨f i, hm i⟩ from
    Subtype.ext (by simp), map_prod]
  exact Finset.prod_congr rfl fun i _ => he i

theorem prod_eq_lem_348 {n : ℕ} (w : Fin n → ℂ) (hw : ∀ j, w j ≠ 0) (a : ℂ) (i : Fin n) :
    a / IsAbsNePred i w = a * w i / ∏ j, w j := by
  have hO : IsAbsNePred i w ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hw j
  have hW : ∏ j, w j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hw j
  rw [div_eq_div_iff hO hW, ← Finset.mul_prod_erase Finset.univ w (Finset.mem_univ i)]
  simp only [IsAbsNePred]
  ring

end CoreArithmeticNs670

theorem CoreArithmeticNs670 : IsCoreArithmeticEqPred1636 := by
  unfold IsCoreArithmeticEqPred1636 ProdStruct
  intro prop_fld_480 h_subset_hyp_122 K _ _ X p t P D D' z z' c y w w' g g' h h' δ A hP hD hD' core_arithmetic_eq_lem_15176 hs hs' hδ
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hP.1
  obtain ⟨q, ev, -, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := h_subset_hyp_122 ℂ K X P b hP hb
  have e1 : combinatorics_graph_lt_lem_2 D c y = mvpolyPolyMvpolyDef D z' * combinatorics_graph_lt_lem_2 D' c y := ((prop_fld_480 ℂ K p t D c y 0).2 D' z' hD').2.2
  refine ⟨CoreArithmeticNs670.core_arithmetic_eq_lem_8536 matrix_linear_eq_of_mvpoly_poly_lem_12 hs (by rw [e1]; exact CoreArithmeticNs670.artin_galois_mem_lem_24 matrix_linear_eq_of_mvpoly_poly_lem_12 hδ hs'),
    fun hw l => ?_⟩
  have e2 : sumDef_586 D c y (z' l) = ∑ i, D i (z' l) * sumDef_586 D c y (z i) :=
    ((prop_fld_480 ℂ K p t D c y (z' l)).2 D z hD).1
  have matrix_linear_eq_lem_9940 : sumDef_586 D c y (z' l) = mvpolyPolyMvpolyDef D z' * sumDef_586 D' c y (z' l) :=
    ((prop_fld_480 ℂ K p t D c y (z' l)).2 D' z' hD').2.1
  have h1 : ∀ i, (sumDef_586 D c y (z i) * ∏ j ∈ Finset.univ.erase i, z j) * z i =
      sumDef_586 D c y (z i) * ∏ j, z j := fun i => by
    rw [mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have h_eq_hyp_8490 : (sumDef_586 D' c y (z' l) * ∏ j ∈ Finset.univ.erase l, z' j) * z' l =
      sumDef_586 D' c y (z' l) * ∏ j, z' j := by
    rw [mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ l)]
  have key : (∏ j, z' j) * ∑ i, (sumDef_586 D c y (z i) * ∏ j ∈ Finset.univ.erase i, z j) * z i *
      D i (z' l) = mvpolyPolyMvpolyDef D z' * (∏ j, z j) *
        ((sumDef_586 D' c y (z' l) * ∏ j ∈ Finset.univ.erase l, z' j) * z' l) := by
    simp_rw [h1, h_eq_hyp_8490]
    rw [show (∑ i, sumDef_586 D c y (z i) * (∏ j, z j) * D i (z' l)) =
        (∏ j, z j) * sumDef_586 D c y (z' l) by
      rw [e2, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring, matrix_linear_eq_lem_9940]
    ring
  have hL := CoreArithmeticNs670.artin_galois_mem_lem_24 matrix_linear_eq_of_mvpoly_poly_lem_12 (CoreArithmeticNs670.prod_mem_lem_162 matrix_linear_eq_of_mvpoly_poly_lem_12 Finset.univ z' w' fun j =>
      (core_arithmetic_eq_lem_15176 j).2.1) (CoreArithmeticNs670.sum_mem_lem_4 matrix_linear_eq_of_mvpoly_poly_lem_12 Finset.univ _ (fun i => g i * w i * A i l) fun i =>
      CoreArithmeticNs670.artin_galois_mem_lem_24 matrix_linear_eq_of_mvpoly_poly_lem_12 (CoreArithmeticNs670.artin_galois_mem_lem_24 matrix_linear_eq_of_mvpoly_poly_lem_12 (core_arithmetic_eq_lem_15176 i).2.2.1 (core_arithmetic_eq_lem_15176 i).1)
        ((core_arithmetic_eq_lem_15176 l).2.2.2.2 i))
  have hR := CoreArithmeticNs670.artin_galois_mem_lem_24 matrix_linear_eq_of_mvpoly_poly_lem_12 (CoreArithmeticNs670.artin_galois_mem_lem_24 matrix_linear_eq_of_mvpoly_poly_lem_12 hδ
      (CoreArithmeticNs670.prod_mem_lem_162 matrix_linear_eq_of_mvpoly_poly_lem_12 Finset.univ z w fun j => (core_arithmetic_eq_lem_15176 j).1))
      (CoreArithmeticNs670.artin_galois_mem_lem_24 matrix_linear_eq_of_mvpoly_poly_lem_12 (core_arithmetic_eq_lem_15176 l).2.2.2.1 (core_arithmetic_eq_lem_15176 l).2.1)
  rw [key] at hL
  have E := CoreArithmeticNs670.core_arithmetic_eq_lem_8536 matrix_linear_eq_of_mvpoly_poly_lem_12 hL hR
  have hW : ∏ j, w j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => (hw j).1
  have hW' : ∏ j, w' j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => (hw j).2
  calc ∑ i, g i / IsAbsNePred i w * A i l = (∑ i, g i * w i * A i l) / ∏ j, w j := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by
          rw [CoreArithmeticNs670.prod_eq_lem_348 w (fun j => (hw j).1)]; ring
    _ = δ * (g' l * w' l / ∏ j, w' j) := by
        field_simp
        linear_combination E
    _ = δ * (g' l / IsAbsNePred l w') := by
        rw [CoreArithmeticNs670.prod_eq_lem_348 w' (fun j => (hw j).2)]

end Arithmetic2.PolynomialRingsNs1682
