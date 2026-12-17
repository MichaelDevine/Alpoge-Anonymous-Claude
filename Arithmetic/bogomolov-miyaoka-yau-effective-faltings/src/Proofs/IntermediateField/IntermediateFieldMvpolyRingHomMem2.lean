import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace57
import Proofs.General.AuxLemmas319

noncomputable section

open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_956
open aux_sym_5167.AuxNs5216.AuxNs5170

namespace aux_sym_5167.AuxNs4562

variable {L K : Type} [Field L] [Field K] [Algebra L K] {X : AuxNs400 L K} {F : Type} [Field F] [Algebra F L]

theorem aux_mem_lem_1341 (X : AuxNs400 L K) (F : Type) [Field F] [Algebra F L] (i : Fin (X.M + 1)) :
    X.x i ∈ aux_decl_842 X F :=
  Subfield.subset_closure (Or.inr ⟨i, rfl⟩)

theorem alg_hom_mem_lem_17 (X : AuxNs400 L K) (F : Type) [Field F] [Algebra F L] (c : F) :
    algebraMap L K (algebraMap F L c) ∈ aux_decl_842 X F :=
  Subfield.subset_closure (Or.inl ⟨c, rfl⟩)

theorem AuxNs5605.aux_lem_611 {s : AuxStruct13 K F} {y : Fin (X.M + 1) → F} (hc : AuxNs5605 X s.A s.φ y)
    {G H : MvPolynomial (Fin (X.M + 1)) L} {e : ℕ} (hG : G.IsHomogeneous e) (hH : H.IsHomogeneous e)
    (h_step_26561 : aeval (algebraMap F L ∘ y) H ≠ 0) (hm : aeval X.x G / aeval X.x H ∈ aux_decl_842 X F) {c : F}
    (h_step_8070 : algebraMap F L c = aeval (algebraMap F L ∘ y) G / aeval (algebraMap F L ∘ y) H) :
    aeval X.x G / aeval X.x H ∈ s.A ∧ s.val (aeval X.x G / aeval X.x H) = c := by
  obtain ⟨h, aux_sym_6589⟩ := hc.2 G H e hG hH h_step_26561 hm
  exact ⟨h, by rw [aux_sym_6400 s h]; exact (algebraMap F L).injective (aux_sym_6589.trans h_step_8070.symm)⟩

theorem AuxNs5605.aux_eq_lem_14933 {s : AuxStruct13 K F} {y : Fin (X.M + 1) → F} (hc : AuxNs5605 X s.A s.φ y)
    (i b : Fin (X.M + 1)) (hb : y b ≠ 0) : X.x i / X.x b ∈ s.A ∧ s.val (X.x i / X.x b) = y i / y b := by
  obtain ⟨h1, h2⟩ := hc.aux_lem_611 (G := MvPolynomial.X i) (H := MvPolynomial.X b) (isHomogeneous_X (R := L) i)
    (isHomogeneous_X (R := L) b) (by rw [aeval_X]; exact (map_ne_zero _).2 hb)
    (by rw [aeval_X, aeval_X]; exact div_mem (aux_mem_lem_1341 X F i) (aux_mem_lem_1341 X F b))
    (c := y i / y b) (by rw [aeval_X, aeval_X, map_div₀]; rfl)
  rw [aeval_X, aeval_X] at h1 h2
  exact ⟨h1, h2⟩

theorem AuxNs5605.of_mvpoly_lem_173 {s : AuxStruct13 K F} {y : Fin (X.M + 1) → F} (hc : AuxNs5605 X s.A s.φ y)
    {G : MvPolynomial (Fin (X.M + 1)) L} {d : ℕ} (hG : G.IsHomogeneous d) (b : Fin (X.M + 1)) (hb : y b ≠ 0)
    (hm : aeval X.x G ∈ aux_decl_842 X F) {a : F} (ha : algebraMap F L a = aeval (algebraMap F L ∘ y) G) :
    aeval X.x G / X.x b ^ d ∈ s.A ∧ s.val (aeval X.x G / X.x b ^ d) = a / y b ^ d := by
  obtain ⟨h1, h2⟩ := hc.aux_lem_611 (H := MvPolynomial.X b ^ d) hG (isHomogeneous_X_pow (R := L) b d)
    (by rw [map_pow, aeval_X]; exact pow_ne_zero _ ((map_ne_zero _).2 hb))
    (by rw [map_pow, aeval_X]; exact div_mem hm (pow_mem (aux_mem_lem_1341 X F b) d))
    (c := a / y b ^ d) (by rw [map_div₀, map_pow, ha, map_pow, aeval_X]; rfl)
  rw [map_pow, aeval_X] at h1 h2
  exact ⟨h1, h2⟩

theorem AuxNs5605.aux_sym_356 {s : AuxStruct13 K F} {y : Fin (X.M + 1) → F} (hc : AuxNs5605 X s.A s.φ y)
    (hy : algebraMap F L ∘ y ≠ 0) (b : Fin (X.M + 1)) (hx : ∀ i, X.x i / X.x b ∈ s.A) : y b ≠ 0 := by
  obtain ⟨c, hc0⟩ := Function.ne_iff.1 hy
  have hyc : y c ≠ 0 := fun h => hc0 (by simp [h])
  obtain ⟨h1, h2⟩ := hc.aux_eq_lem_14933 b c hyc
  have aux_sym_8200 : X.x b / X.x c * (X.x c / X.x b) = 1 := by
    have := X.x_ne b
    have := X.x_ne c
    field_simp
  have aux_sym_6589 : s.val (X.x b / X.x c) * s.val (X.x c / X.x b) = 1 := by
    rw [← aux_lem_585 s h1 (hx c), aux_sym_8200, aux_lem_319 s]
  intro hb
  rw [h2, hb, zero_div, zero_mul] at aux_sym_6589
  exact zero_ne_one aux_sym_6589

theorem mem_of_intermediate_field_lem_13 [Algebra F K] [IsScalarTower F L K] {a : K}
    (h : a ∈ IntermediateField.adjoin F (Set.range X.x)) : a ∈ aux_decl_842 X F := by
  change a ∈ (IntermediateField.adjoin F (Set.range X.x)).toSubfield at h
  rw [IntermediateField.adjoin_toSubfield, IsScalarTower.algebraMap_eq F L K, RingHom.coe_comp] at h
  exact h

theorem AuxNs5605.alg_hom_eq_lem_71 {s : AuxStruct13 K F} {y : Fin (X.M + 1) → F} (hc : AuxNs5605 X s.A s.φ y) (c : F) :
    algebraMap L K (algebraMap F L c) ∈ s.A ∧ s.val (algebraMap L K (algebraMap F L c)) = c := by
  obtain ⟨h1, h2⟩ := hc.aux_lem_611 (G := MvPolynomial.C (algebraMap F L c)) (H := 1) (e := 0)
    (by apply isHomogeneous_C) (by apply isHomogeneous_one) (by rw [map_one]; exact one_ne_zero)
    (by rw [aeval_C, map_one, div_one]; exact alg_hom_mem_lem_17 X F c)
    (c := c) (by rw [aeval_C, map_one, div_one]; rfl)
  rw [aeval_C, map_one, div_one] at h1 h2
  exact ⟨h1, h2⟩

def subringDef_26 (F : Type) [Field F] : AuxStruct13 F F := ⟨⊤, (⊤ : Subring F).subtype⟩

theorem aux_eq_lem_14060 {F : Type} [Field F] (a : F) : (subringDef_26 F).val a = a := by
  rw [aux_sym_6400 (subringDef_26 F) (Subring.mem_top a)]
  rfl

theorem aux_lem_12430 (F : Type) [Field F] : AuxNs5216.AuxNs3083 (subringDef_26 F) := fun a => Or.inl (Subring.mem_top a)

end aux_sym_5167.AuxNs4562
