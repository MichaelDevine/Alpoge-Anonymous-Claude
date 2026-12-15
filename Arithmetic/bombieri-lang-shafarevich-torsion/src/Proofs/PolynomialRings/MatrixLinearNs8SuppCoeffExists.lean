module
public import Proofs.PolynomialRings.MatrixLinearNs8PolynomialRingsStruct128

public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs8

open MvPolynomial MatrixLinearNs2248

variable {ι B : Type*} [CommRing B]

private lemma supp_coeff_exists_lem_6 {κ : Type*} {s : Finset κ}
    {g : κ → matrixLinearDef_856 ι B} {a : ι → ℤ} (ha : a ∈ (∑ l ∈ s, g l).coeff.support) :
    ∃ l ∈ s, a ∈ (g l).coeff.support := by
  classical
  rw [AddMonoidAlgebra.coeff_sum] at ha
  simpa using Finsupp.support_finsetSum ha

private lemma supp_exists_of_mvpoly_poly_lem_14 {p : MvPolynomial ι B}
    {a : ι → ℤ} (ha : a ∈ (mvpolyPolyDef_992 ι B p).coeff.support) :
    ∃ e ∈ p.support, matrixLinearDef_472 ι e = a := by
  classical
  simpa [mvpolyPolyDef_992] using Finsupp.mapDomain_support ha

private lemma supp_coeff_exists_of_mvpoly_poly_lem_8 {p : MvPolynomial ι B} {f : matrixLinearDef_856 ι B}
    {a : ι → ℤ} (ha : a ∈ (mvpolyPolyDef_992 ι B p * f).coeff.support) :
    ∃ e ∈ p.support, ∃ b ∈ f.coeff.support, matrixLinearDef_472 ι e + b = a := by
  classical
  obtain ⟨c, hc, b, hb, rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset _ _ ha)
  obtain ⟨e, he, rfl⟩ := supp_exists_of_mvpoly_poly_lem_14 hc
  exact ⟨e, he, b, hb, rfl⟩

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_670 {J : Finset ι} (p : MvPolynomial ι B) {f : matrixLinearDef_856 ι B}
    (hf : ConvexMeasureConeNs26 J f) : ConvexMeasureConeNs26 J (mvpolyPolyDef_992 ι B p * f) := by
  intro a ha i hi
  obtain ⟨e, -, b, hb, rfl⟩ := supp_coeff_exists_of_mvpoly_poly_lem_8 ha
  exact add_nonneg (Int.natCast_nonneg (e i)) (hf b hb i hi)

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_298 [Fintype ι] {p : MvPolynomial ι B} {n : ℕ}
    (hp : p.IsHomogeneous n) {f : matrixLinearDef_856 ι B} {d : ℤ} (hf : IsSuppCoeffSumMemPred d f) :
    IsSuppCoeffSumMemPred (n + d) (mvpolyPolyDef_992 ι B p * f) := by
  intro a ha
  obtain ⟨e, he, b, hb, rfl⟩ := supp_coeff_exists_of_mvpoly_poly_lem_8 ha
  have hn : ∑ i, e i = n := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hp (mem_support_iff.1 he)
  simp only [Pi.add_apply, Finset.sum_add_distrib, hf b hb, ← hn]
  simp [matrixLinearDef_472]

namespace MatrixLinearNs2248

variable (C : MatrixLinearNs2248 ι B)

private lemma sum_eq_lem_970 (j : ℕ) (c : Finset ι → Fin (C.rank (j + 1)) → matrixLinearDef_856 ι B)
    (J : Finset ι) (k : Fin (C.rank j)) :
    C.matrixLinearDef_1014 j c J k = ∑ l, mvpolyPolyDef_992 ι B (C.diff j k l) * c J l := by
  simp [matrixLinearDef_1014, Matrix.mulVec, dotProduct]

end MatrixLinearNs2248

theorem card_eq_lem_252 : PolynomialRingsStruct132 := by
  intro ι B _ _ _ C j n m c
  refine ⟨fun hc => ⟨fun J matrix_eq_zero_lem_168 => hc.card_eq J fun h0 => matrix_eq_zero_lem_168 ?_, fun J k => ?_⟩, fun hc J k => ?_⟩
  · simp [matrixLinearDef_1014, h0]
  · intro a ha i hi
    rw [C.sum_eq_lem_970] at ha
    obtain ⟨l, -, hl⟩ := supp_coeff_exists_lem_6 ha
    exact polynomial_rings_prop_of_mvpoly_poly_lem_670 _ (hc.convex_measure_prop_lem_1182 J l) a hl i hi
  · intro a ha
    rw [C.sum_eq_lem_970] at ha
    obtain ⟨l, -, hl⟩ := supp_coeff_exists_lem_6 ha
    by_cases h0 : C.diff j k l = 0
    · simp [h0] at hl
    obtain ⟨d, hd, hh⟩ := C.homogeneous j k l h0
    have := polynomial_rings_prop_of_mvpoly_poly_lem_298 hh (hc J l) a hl
    simp only [MatrixLinearNs2248.mvpolyPolySubmoduleDef] at this ⊢
    omega

end Arithmetic2.AbelianHeights.MatrixLinearNs8
