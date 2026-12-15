module

public import Proofs.AbelianHeights.CorollariesAbelianHeights48

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine

variable {W : WeierstrassCurve ℂ} {L : PeriodPair}

open scoped Classical in
private noncomputable def matrixMatrixDef_236
    (hW : ∀ z ∉ L.lattice, W.toAffine.Nonsingular (abelianHeightsDef_220 W L z) (derivDef_62 W L z)) (z : ℂ) :
    W.toAffine.Point :=
  if hz : z ∈ L.lattice then 0 else .some _ _ (hW z hz)

private def absDef_504 (L : PeriodPair) (z : ℂ) : Set ℂ :=
  {t | t ∈ L.lattice ∨ z + t ∈ L.lattice ∨ z - t ∈ L.lattice}

private lemma complex_analytic_eq_lem_28 (L : PeriodPair) : (L.lattice : Set ℂ).Countable :=
  Set.countable_coe_iff.mp (Countable.of_equiv _ L.latticeEquivProd.toEquiv.symm)

private lemma abelian_heights_prop_lem_92 (L : PeriodPair) (z : ℂ) :
    (absDef_504 L z).Countable :=
  (complex_analytic_eq_lem_28 L).union (((complex_analytic_eq_lem_28 L).preimage (add_right_injective z)).union
    ((complex_analytic_eq_lem_28 L).preimage sub_right_injective))

variable (hW : ∀ z ∉ L.lattice, W.toAffine.Nonsingular (abelianHeightsDef_220 W L z) (derivDef_62 W L z))

private lemma abelian_heights_eq_zero_lem_52 {z : ℂ} (hz : z ∈ L.lattice) : matrixMatrixDef_236 hW z = 0 := by
  simp [matrixMatrixDef_236, hz]

private lemma abelian_heights_eq_lem_2924 (z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    matrixMatrixDef_236 hW (z + l) = matrixMatrixDef_236 hW z := by
  have hX : abelianHeightsDef_220 W L (z + l) = abelianHeightsDef_220 W L z :=
    congrArg (· - W.b₂ / 12) (L.weierstrassP_add_coe z ⟨l, hl⟩)
  have hY : derivDef_62 W L (z + l) = derivDef_62 W L z := by
    unfold derivDef_62
    rw [hX]
    exact congrArg (fun u ↦ (u - W.a₁ * abelianHeightsDef_220 W L z - W.a₃) / 2)
      (L.derivWeierstrassP_add_coe z ⟨l, hl⟩)
  by_cases hz : z ∈ L.lattice
  · rw [abelian_heights_eq_zero_lem_52 hW hz, abelian_heights_eq_zero_lem_52 hW (add_mem hz hl)]
  · have h_log_height_finrank_le_hyp : z + l ∉ L.lattice := fun h ↦ hz (by simpa using sub_mem h hl)
    simp only [matrixMatrixDef_236, hz, h_log_height_finrank_le_hyp, dite_false, Point.some.injEq]
    exact ⟨hX, hY⟩

private lemma core_arithmetic_eq_of_matrix_lem_88 (hF : IsAbelianHeightsExistsPred152) (h_card_hyp_78 : IsAbelianHeightsNePred2) (z : ℂ) {t : ℂ}
    (ht : t ∉ absDef_504 L z) :
    matrixMatrixDef_236 hW (z + t) = matrixMatrixDef_236 hW z + matrixMatrixDef_236 hW t := by
  simp only [absDef_504, Set.mem_ofPred_eq, not_or] at ht
  obtain ⟨ht, hs, hd⟩ := ht
  by_cases hz : z ∈ L.lattice
  · rw [add_comm z t, abelian_heights_eq_lem_2924 hW t hz, abelian_heights_eq_zero_lem_52 hW hz, zero_add]
  have hP : L.weierstrassP z ≠ L.weierstrassP t := fun h ↦
    ((hF L).2 z hz t ht h).elim hd hs
  have hX : abelianHeightsDef_220 W L z ≠ abelianHeightsDef_220 W L t := fun h ↦ hP (by simpa [abelianHeightsDef_220] using h)
  obtain ⟨hx, hy⟩ := h_card_hyp_78 W L z t hz ht hP
  simp only [matrixMatrixDef_236, hz, ht, hs, dite_false, Point.add_of_X_ne hX, Point.some.injEq]
  exact ⟨hx, hy⟩

private lemma abelian_heights_eq_lem_1022 (hF : IsAbelianHeightsExistsPred152) (h_card_hyp_78 : IsAbelianHeightsNePred2) (z w : ℂ) :
    matrixMatrixDef_236 hW (z + w) = matrixMatrixDef_236 hW z + matrixMatrixDef_236 hW w := by
  obtain ⟨t, ht⟩ : ∃ t, t ∈ (absDef_504 L (z + w) ∪ absDef_504 L w ∪
      (w + ·) ⁻¹' absDef_504 L z)ᶜ :=
    ((((abelian_heights_prop_lem_92 L _).union (abelian_heights_prop_lem_92 L w)).union
      ((abelian_heights_prop_lem_92 L z).preimage (add_right_injective w))).dense_compl ℝ).nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_preimage, not_or] at ht
  have h := core_arithmetic_eq_of_matrix_lem_88 hW hF h_card_hyp_78 z ht.2
  rw [← add_assoc, core_arithmetic_eq_of_matrix_lem_88 hW hF h_card_hyp_78 _ ht.1.1, core_arithmetic_eq_of_matrix_lem_88 hW hF h_card_hyp_78 w ht.1.2,
    ← add_assoc] at h
  exact add_right_cancel h

theorem abelian_heights_eq_lem_1026 : IsAbelianHeightsEqPred446 := by
  intro hF hC h_card_hyp_78 W L hL
  obtain ⟨hW, hsurj⟩ := hC W L hL
  refine ⟨AddMonoidHom.mk' (matrixMatrixDef_236 hW) (abelian_heights_eq_lem_1022 hW hF h_card_hyp_78), ?_, ?_, ?_⟩
  · rintro (_ | ⟨x, y, h⟩)
    · exact ⟨0, abelian_heights_eq_zero_lem_52 hW L.lattice.zero_mem⟩
    · obtain ⟨z, hz, hx, hy⟩ := hsurj x y h.1
      refine ⟨z, ?_⟩
      simp only [AddMonoidHom.mk'_apply, matrixMatrixDef_236, hz, dite_false, Point.some.injEq]
      exact ⟨hx, hy⟩
  · intro z
    by_cases hz : z ∈ L.lattice
    · simp [abelian_heights_eq_zero_lem_52 hW hz, hz]
    · simp [matrixMatrixDef_236, hz, Point.some_ne_zero]
  · intro z hz
    simp [matrixMatrixDef_236, hz, Point.xRep_some, abelianHeightsDef_220]

end Corollaries
