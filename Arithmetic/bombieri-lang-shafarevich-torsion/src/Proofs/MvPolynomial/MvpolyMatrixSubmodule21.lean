module
public import Proofs.MvPolynomial.MvpolyMatrixLinearMap
import Mathlib.Algebra.MonoidAlgebra.Grading

public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs41

open AuxNs5437 DirectSum

variable {ι B : Type*} [Fintype ι] [CommRing B]

private def finsetSumDef_3 (ι : Type*) [Fintype ι] : (ι → ℤ) →+ ℤ where
  toFun a := ∑ i, a i
  map_zero' := by simp
  map_add' _ _ := by simp [Finset.sum_add_distrib]

private lemma aux_iff_lem_126 {m : ℤ} {f : auxDef_7772 ι B} :
    f ∈ AddMonoidAlgebra.gradeBy B (finsetSumDef_3 ι) m ↔ coeffSumDef_3 m f :=
  Iff.rfl

private lemma coeff_eq_lem_66 (f : auxDef_7772 ι B) (d : ℤ) (a : ι → ℤ) :
    (decompose (AddMonoidAlgebra.gradeBy B (finsetSumDef_3 ι)) f d : auxDef_7772 ι B).coeff a =
      if finsetSumDef_3 ι a = d then f.coeff a else 0 := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [decompose_add, add_apply, Submodule.coe_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, hf, hg]
    split_ifs <;> simp
  | single b r =>
    rw [AddMonoidAlgebra.GradesBy.decompose_single, of_apply]
    by_cases hb : finsetSumDef_3 ι b = d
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

private lemma of_finset_lem_308 {J : Finset ι} {f : auxDef_7772 ι B} (hf : AuxNs6681 J f) (d : ℤ) :
    AuxNs6681 J
      (decompose (AddMonoidAlgebra.gradeBy B (finsetSumDef_3 ι)) f d : auxDef_7772 ι B) := by
  intro a ha
  rw [Finsupp.mem_support_iff, coeff_eq_lem_66] at ha
  split_ifs at ha
  · exact hf a (Finsupp.mem_support_iff.2 ha)
  · exact absurd rfl ha

private lemma of_mvpoly_lem_164 {p : MvPolynomial ι B} {n : ℕ} (hp : p.IsHomogeneous n) :
    coeffSumDef_3 n (mvpolyRingHomDef_11 ι B p) := by
  intro a ha
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ha)
  have hn : (e.degree : ℤ) = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact_mod_cast hp (Finsupp.mem_support_iff.1 he)
  rw [Finsupp.degree_eq_sum] at hn
  simpa [auxDef_4238] using hn

theorem aux_lem_17570 : matrixFinsetDef_4 := by
  intro ι B _ _ C j J m u hu hw
  set 𝒢 := AddMonoidAlgebra.gradeBy B (finsetSumDef_3 ι)
  set D := (C.diff j).map (mvpolyRingHomDef_11 ι B)
  have hD : ∀ k l, D k l ∈ 𝒢 (C.twist (j + 1) l - C.twist j k) := by
    intro k l
    by_cases h0 : C.diff j k l = 0
    · simp [D, h0]
    obtain ⟨n, hn, hh⟩ := C.homogeneous j k l h0
    rw [← hn]
    exact of_mvpoly_lem_164 hh
  refine ⟨fun l => decompose 𝒢 (u l) (C.aux_decl_169 (j + 1) m l),
    fun l => of_finset_lem_308 (hu l) _, fun l => (decompose 𝒢 (u l) _).2, ?_⟩
  ext k : 1
  have key : ∀ l, (decompose 𝒢 (D k l * u l) (C.aux_decl_169 j m k) : auxDef_7772 ι B) =
      D k l * decompose 𝒢 (u l) (C.aux_decl_169 (j + 1) m l) := by
    intro l
    have aux_sym_8921 : C.aux_decl_169 j m k = (C.twist (j + 1) l - C.twist j k) + C.aux_decl_169 (j + 1) m l := by
      simp only [aux_decl_169]
      ring
    rw [aux_sym_8921, coe_decompose_mul_add_of_left_mem 𝒢 (hD k l)]
  rw [← decompose_of_mem_same 𝒢 (aux_iff_lem_126.2 (hw k))]
  simp only [Matrix.mulVec, dotProduct, decompose_sum, DirectSum.sum_apply,
    Submodule.coe_sum, key]

end aux_sym_5167.aux_sym_6953.AuxNs41
