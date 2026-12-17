module
public import Proofs.MvPolynomial.MvpolyMatrixLinearMap

public section

namespace aux_sym_5167.aux_sym_6953.AuxNs41

open MvPolynomial AuxNs5437

variable {ι B : Type*} [CommRing B]

private lemma coeff_mem_of_finset_sum_lem {κ : Type*} {s : Finset κ}
    {g : κ → auxDef_7772 ι B} {a : ι → ℤ} (ha : a ∈ (∑ l ∈ s, g l).coeff.support) :
    ∃ l ∈ s, a ∈ (g l).coeff.support := by
  classical
  rw [AddMonoidAlgebra.coeff_sum] at ha
  simpa using Finsupp.support_finsetSum ha

private lemma eq_of_mvpoly_coeff_lem_3 {p : MvPolynomial ι B}
    {a : ι → ℤ} (ha : a ∈ (mvpolyRingHomDef_11 ι B p).coeff.support) :
    ∃ e ∈ p.support, auxDef_4238 ι e = a := by
  classical
  simpa [mvpolyRingHomDef_11] using Finsupp.mapDomain_support ha

private lemma coeff_eq_of_mvpoly_lem_70 {p : MvPolynomial ι B} {f : auxDef_7772 ι B}
    {a : ι → ℤ} (ha : a ∈ (mvpolyRingHomDef_11 ι B p * f).coeff.support) :
    ∃ e ∈ p.support, ∃ b ∈ f.coeff.support, auxDef_4238 ι e + b = a := by
  classical
  obtain ⟨c, hc, b, hb, rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset _ _ ha)
  obtain ⟨e, he, rfl⟩ := eq_of_mvpoly_coeff_lem_3 hc
  exact ⟨e, he, b, hb, rfl⟩

private lemma of_mvpoly_finset_lem_13 {J : Finset ι} (p : MvPolynomial ι B) {f : auxDef_7772 ι B}
    (hf : AuxNs6681 J f) : AuxNs6681 J (mvpolyRingHomDef_11 ι B p * f) := by
  intro a ha i hi
  obtain ⟨e, -, b, hb, rfl⟩ := coeff_eq_of_mvpoly_lem_70 ha
  exact add_nonneg (Int.natCast_nonneg (e i)) (hf b hb i hi)

private lemma of_mvpoly_lem_102 [Fintype ι] {p : MvPolynomial ι B} {n : ℕ}
    (hp : p.IsHomogeneous n) {f : auxDef_7772 ι B} {d : ℤ} (hf : coeffSumDef_3 d f) :
    coeffSumDef_3 (n + d) (mvpolyRingHomDef_11 ι B p * f) := by
  intro a ha
  obtain ⟨e, he, b, hb, rfl⟩ := coeff_eq_of_mvpoly_lem_70 ha
  have hn : ∑ i, e i = n := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hp (mem_support_iff.1 he)
  simp only [Pi.add_apply, Finset.sum_add_distrib, hf b hb, ← hn]
  simp [auxDef_4238]

namespace AuxNs5437

variable (C : AuxNs5437 ι B)

private lemma sum_eq_of_finset_lem_58 (j : ℕ) (c : Finset ι → Fin (C.rank (j + 1)) → auxDef_7772 ι B)
    (J : Finset ι) (k : Fin (C.rank j)) :
    C.matrixFinsetDef_11 j c J k = ∑ l, mvpolyRingHomDef_11 ι B (C.diff j k l) * c J l := by
  simp [matrixFinsetDef_11, Matrix.mulVec, dotProduct]

end AuxNs5437

theorem aux_lem_12208 : finsetDef_136 := by
  intro ι B _ _ _ C j n m c
  refine ⟨fun hc => ⟨fun J aux_sym_5952 => hc.card_eq J fun h0 => aux_sym_5952 ?_, fun J k => ?_⟩, fun hc J k => ?_⟩
  · simp [matrixFinsetDef_11, h0]
  · intro a ha i hi
    rw [C.sum_eq_of_finset_lem_58] at ha
    obtain ⟨l, -, hl⟩ := coeff_mem_of_finset_sum_lem ha
    exact of_mvpoly_finset_lem_13 _ (hc.aux_sym_7447 J l) a hl i hi
  · intro a ha
    rw [C.sum_eq_of_finset_lem_58] at ha
    obtain ⟨l, -, hl⟩ := coeff_mem_of_finset_sum_lem ha
    by_cases h0 : C.diff j k l = 0
    · simp [h0] at hl
    obtain ⟨d, hd, hh⟩ := C.homogeneous j k l h0
    have := of_mvpoly_lem_102 hh (hc J l) a hl
    simp only [AuxNs5437.aux_decl_169] at this ⊢
    omega

end aux_sym_5167.aux_sym_6953.AuxNs41
