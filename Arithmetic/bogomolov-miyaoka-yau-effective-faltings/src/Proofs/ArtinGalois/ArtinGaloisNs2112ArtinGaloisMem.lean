import Proofs.PolynomialRings.ArtinGaloisNs2112MvpolyPolyStruct2
import Proofs.CoreArithmetic.WittSubspaceNs904CoreArithmetic2590

noncomputable section

open MvPolynomial Arithmetic2.V Arithmetic2.V.SchemeSetting
open Arithmetic2.WittSubspaceNs904.WittSubspaceNs894

namespace Arithmetic2.ArtinGaloisNs2112

variable {L K : Type} [Field L] [Field K] [Algebra L K] {X : ArtinGaloisNs80 L K} {F : Type} [Field F] [Algebra F L]

theorem artin_galois_mem_lem_674 (X : ArtinGaloisNs80 L K) (F : Type) [Field F] [Algebra F L] (i : Fin (X.M + 1)) :
    X.x i ∈ artinGaloisDef_1174 X F :=
  Subfield.subset_closure (Or.inr ⟨i, rfl⟩)

theorem artin_galois_mem_lem_422 (X : ArtinGaloisNs80 L K) (F : Type) [Field F] [Algebra F L] (c : F) :
    algebraMap L K (algebraMap F L c) ∈ artinGaloisDef_1174 X F :=
  Subfield.subset_closure (Or.inl ⟨c, rfl⟩)

theorem ArtinGaloisNs2552.matrix_linear_eq_lem_226 {s : CoreArithmeticNs62 K F} {y : Fin (X.M + 1) → F} (hc : ArtinGaloisNs2552 X s.A s.φ y)
    {G H : MvPolynomial (Fin (X.M + 1)) L} {e : ℕ} (hG : G.IsHomogeneous e) (hH : H.IsHomogeneous e)
    (h_matrix_mem_hyp_2 : aeval (algebraMap F L ∘ y) H ≠ 0) (hm : aeval X.x G / aeval X.x H ∈ artinGaloisDef_1174 X F) {c : F}
    (h_exp_le_hyp_16 : algebraMap F L c = aeval (algebraMap F L ∘ y) G / aeval (algebraMap F L ∘ y) H) :
    aeval X.x G / aeval X.x H ∈ s.A ∧ s.val (aeval X.x G / aeval X.x H) = c := by
  obtain ⟨h, core_arithmetic_eq_lem_15176⟩ := hc.2 G H e hG hH h_matrix_mem_hyp_2 hm
  exact ⟨h, by rw [polynomial_rings_eq_lem_4206 s h]; exact (algebraMap F L).injective (core_arithmetic_eq_lem_15176.trans h_exp_le_hyp_16.symm)⟩

theorem ArtinGaloisNs2552.artin_galois_mem_lem_1264 {s : CoreArithmeticNs62 K F} {y : Fin (X.M + 1) → F} (hc : ArtinGaloisNs2552 X s.A s.φ y)
    (i b : Fin (X.M + 1)) (hb : y b ≠ 0) : X.x i / X.x b ∈ s.A ∧ s.val (X.x i / X.x b) = y i / y b := by
  obtain ⟨h1, h2⟩ := hc.matrix_linear_eq_lem_226 (G := MvPolynomial.X i) (H := MvPolynomial.X b) (isHomogeneous_X (R := L) i)
    (isHomogeneous_X (R := L) b) (by rw [aeval_X]; exact (map_ne_zero _).2 hb)
    (by rw [aeval_X, aeval_X]; exact div_mem (artin_galois_mem_lem_674 X F i) (artin_galois_mem_lem_674 X F b))
    (c := y i / y b) (by rw [aeval_X, aeval_X, map_div₀]; rfl)
  rw [aeval_X, aeval_X] at h1 h2
  exact ⟨h1, h2⟩

theorem ArtinGaloisNs2552.polynomial_rings_eq_zero_of_mvpoly_poly_lem_106 {s : CoreArithmeticNs62 K F} {y : Fin (X.M + 1) → F} (hc : ArtinGaloisNs2552 X s.A s.φ y)
    {G : MvPolynomial (Fin (X.M + 1)) L} {d : ℕ} (hG : G.IsHomogeneous d) (b : Fin (X.M + 1)) (hb : y b ≠ 0)
    (hm : aeval X.x G ∈ artinGaloisDef_1174 X F) {a : F} (ha : algebraMap F L a = aeval (algebraMap F L ∘ y) G) :
    aeval X.x G / X.x b ^ d ∈ s.A ∧ s.val (aeval X.x G / X.x b ^ d) = a / y b ^ d := by
  obtain ⟨h1, h2⟩ := hc.matrix_linear_eq_lem_226 (H := MvPolynomial.X b ^ d) hG (isHomogeneous_X_pow (R := L) b d)
    (by rw [map_pow, aeval_X]; exact pow_ne_zero _ ((map_ne_zero _).2 hb))
    (by rw [map_pow, aeval_X]; exact div_mem hm (pow_mem (artin_galois_mem_lem_674 X F b) d))
    (c := a / y b ^ d) (by rw [map_div₀, map_pow, ha, map_pow, aeval_X]; rfl)
  rw [map_pow, aeval_X] at h1 h2
  exact ⟨h1, h2⟩

theorem ArtinGaloisNs2552.matrix_linear_ne_zero_lem_18 {s : CoreArithmeticNs62 K F} {y : Fin (X.M + 1) → F} (hc : ArtinGaloisNs2552 X s.A s.φ y)
    (hy : algebraMap F L ∘ y ≠ 0) (b : Fin (X.M + 1)) (hx : ∀ i, X.x i / X.x b ∈ s.A) : y b ≠ 0 := by
  obtain ⟨c, hc0⟩ := Function.ne_iff.1 hy
  have hyc : y c ≠ 0 := fun h => hc0 (by simp [h])
  obtain ⟨h1, h2⟩ := hc.artin_galois_mem_lem_1264 b c hyc
  have mvpoly_poly_tot_deg_le_lem_206 : X.x b / X.x c * (X.x c / X.x b) = 1 := by
    have := X.x_ne b
    have := X.x_ne c
    field_simp
  have core_arithmetic_eq_lem_15176 : s.val (X.x b / X.x c) * s.val (X.x c / X.x b) = 1 := by
    rw [← artin_galois_mem_lem_24 s h1 (hx c), mvpoly_poly_tot_deg_le_lem_206, tensor_liouville_eq_zero_lem_2 s]
  intro hb
  rw [h2, hb, zero_div, zero_mul] at core_arithmetic_eq_lem_15176
  exact zero_ne_one core_arithmetic_eq_lem_15176

theorem artin_galois_mem_lem_800 [Algebra F K] [IsScalarTower F L K] {a : K}
    (h : a ∈ IntermediateField.adjoin F (Set.range X.x)) : a ∈ artinGaloisDef_1174 X F := by
  change a ∈ (IntermediateField.adjoin F (Set.range X.x)).toSubfield at h
  rw [IntermediateField.adjoin_toSubfield, IsScalarTower.algebraMap_eq F L K, RingHom.coe_comp] at h
  exact h

theorem ArtinGaloisNs2552.val_iff_lem_102 {s : CoreArithmeticNs62 K F} {y : Fin (X.M + 1) → F} (hc : ArtinGaloisNs2552 X s.A s.φ y) (c : F) :
    algebraMap L K (algebraMap F L c) ∈ s.A ∧ s.val (algebraMap L K (algebraMap F L c)) = c := by
  obtain ⟨h1, h2⟩ := hc.matrix_linear_eq_lem_226 (G := MvPolynomial.C (algebraMap F L c)) (H := 1) (e := 0)
    (by apply isHomogeneous_C) (by apply isHomogeneous_one) (by rw [map_one]; exact one_ne_zero)
    (by rw [aeval_C, map_one, div_one]; exact artin_galois_mem_lem_422 X F c)
    (c := c) (by rw [aeval_C, map_one, div_one]; rfl)
  rw [aeval_C, map_one, div_one] at h1 h2
  exact ⟨h1, h2⟩

def artinGaloisDef_1066 (F : Type) [Field F] : CoreArithmeticNs62 F F := ⟨⊤, (⊤ : Subring F).subtype⟩

theorem artin_galois_eq_lem_8948 {F : Type} [Field F] (a : F) : (artinGaloisDef_1066 F).val a = a := by
  rw [polynomial_rings_eq_lem_4206 (artinGaloisDef_1066 F) (Subring.mem_top a)]
  rfl

theorem artin_galois_eq_lem_3840 (F : Type) [Field F] : WittSubspaceNs904.CoreArithmeticNs1794 (artinGaloisDef_1066 F) := fun a => Or.inl (Subring.mem_top a)

end Arithmetic2.ArtinGaloisNs2112
