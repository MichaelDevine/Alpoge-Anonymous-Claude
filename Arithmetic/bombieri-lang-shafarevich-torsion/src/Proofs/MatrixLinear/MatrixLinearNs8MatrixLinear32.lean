module
public import Proofs.PolynomialRings.MatrixLinearNs8PolynomialRingsStruct128
import Mathlib.Algebra.MonoidAlgebra.Grading

public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs8

open MatrixLinearNs2248 DirectSum

variable {ι B : Type*} [Fintype ι] [CommRing B]

private def matrixLinearDef_32 (ι : Type*) [Fintype ι] : (ι → ℤ) →+ ℤ where
  toFun a := ∑ i, a i
  map_zero' := by simp
  map_add' _ _ := by simp [Finset.sum_add_distrib]

private lemma matrix_linear_iff_lem_56 {m : ℤ} {f : matrixLinearDef_856 ι B} :
    f ∈ AddMonoidAlgebra.gradeBy B (matrixLinearDef_32 ι) m ↔ IsSuppCoeffSumMemPred m f :=
  Iff.rfl

private lemma coeff_eq_lem_336 (f : matrixLinearDef_856 ι B) (d : ℤ) (a : ι → ℤ) :
    (decompose (AddMonoidAlgebra.gradeBy B (matrixLinearDef_32 ι)) f d : matrixLinearDef_856 ι B).coeff a =
      if matrixLinearDef_32 ι a = d then f.coeff a else 0 := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [decompose_add, add_apply, Submodule.coe_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, hf, hg]
    split_ifs <;> simp
  | single b r =>
    rw [AddMonoidAlgebra.GradesBy.decompose_single, of_apply]
    by_cases hb : matrixLinearDef_32 ι b = d
    · subst hb
      by_cases hab : b = a
      · subst hab
        simp
      · simp [hab]
    · simp only [hb, dite_false, ZeroMemClass.coe_zero, AddMonoidAlgebra.coeff_zero,
        Finsupp.coe_zero, Pi.zero_apply]
      split_ifs with ha
      · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        split_ifs with h
        · exact absurd (h ▸ ha) hb
        · rfl
      · rfl

private lemma matrix_linear_prop_lem_1952 {J : Finset ι} {f : matrixLinearDef_856 ι B} (hf : ConvexMeasureConeNs26 J f) (d : ℤ) :
    ConvexMeasureConeNs26 J
      (decompose (AddMonoidAlgebra.gradeBy B (matrixLinearDef_32 ι)) f d : matrixLinearDef_856 ι B) := by
  intro a ha
  rw [Finsupp.mem_support_iff, coeff_eq_lem_336] at ha
  split_ifs at ha
  · exact hf a (Finsupp.mem_support_iff.2 ha)
  · exact absurd rfl ha

private lemma combinatorics_graph_prop_of_mvpoly_poly_lem_66 {p : MvPolynomial ι B} {n : ℕ} (hp : p.IsHomogeneous n) :
    IsSuppCoeffSumMemPred n (mvpolyPolyDef_992 ι B p) := by
  intro a ha
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ha)
  have hn : (e.degree : ℤ) = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact_mod_cast hp (Finsupp.mem_support_iff.1 he)
  rw [Finsupp.degree_eq_sum] at hn
  simpa [matrixLinearDef_472] using hn

theorem matrix_linear_eq_lem_7516 : PolynomialRingsStruct112 := by
  intro ι B _ _ C j J m u hu hw
  set 𝒢 := AddMonoidAlgebra.gradeBy B (matrixLinearDef_32 ι)
  set D := (C.diff j).map (mvpolyPolyDef_992 ι B)
  have hD : ∀ k l, D k l ∈ 𝒢 (C.twist (j + 1) l - C.twist j k) := by
    intro k l
    by_cases h0 : C.diff j k l = 0
    · simp [D, h0]
    obtain ⟨n, hn, hh⟩ := C.homogeneous j k l h0
    rw [← hn]
    exact combinatorics_graph_prop_of_mvpoly_poly_lem_66 hh
  refine ⟨fun l => decompose 𝒢 (u l) (C.mvpolyPolySubmoduleDef (j + 1) m l),
    fun l => matrix_linear_prop_lem_1952 (hu l) _, fun l => (decompose 𝒢 (u l) _).2, ?_⟩
  ext k : 1
  have key : ∀ l, (decompose 𝒢 (D k l * u l) (C.mvpolyPolySubmoduleDef j m k) : matrixLinearDef_856 ι B) =
      D k l * decompose 𝒢 (u l) (C.mvpolyPolySubmoduleDef (j + 1) m l) := by
    intro l
    have IsPolyCoeffNatDegLePred6 : C.mvpolyPolySubmoduleDef j m k = (C.twist (j + 1) l - C.twist j k) + C.mvpolyPolySubmoduleDef (j + 1) m l := by
      simp only [mvpolyPolySubmoduleDef]
      ring
    rw [IsPolyCoeffNatDegLePred6, coe_decompose_mul_add_of_left_mem 𝒢 (hD k l)]
  rw [← decompose_of_mem_same 𝒢 (matrix_linear_iff_lem_56.2 (hw k))]
  simp only [Matrix.mulVec, dotProduct, decompose_sum, DirectSum.sum_apply,
    Submodule.coe_sum, key]

end Arithmetic2.AbelianHeights.MatrixLinearNs8
