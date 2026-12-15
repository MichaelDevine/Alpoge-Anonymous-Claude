module
public import Proofs.AbelianHeights.CorollariesMatrixMatrix236
public import Proofs.AbelianHeights.CorollariesConvexMeasureEq
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart43
public import Proofs.AbelianHeights.CorollariesAbelianHeightsNePart4
public import Proofs.AbelianHeights.CorollariesDeriv2
public import Proofs.AbelianHeights.CorollariesAbelianHeights520
public import Proofs.AbelianHeights.CorollariesComplexAnalyticEq
public import Proofs.AbelianHeights.CorollariesAbelianHeightsMemPart3

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine

variable {W : WeierstrassCurve ℂ} {L : PeriodPair}

private lemma complex_analytic_eq_lem_28 (L : PeriodPair) : (L.lattice : Set ℂ).Countable :=
  Set.countable_coe_iff.mp (Countable.of_equiv _ L.latticeEquivProd.toEquiv.symm)

private def absDef_504 (L : PeriodPair) (z : ℂ) : Set ℂ :=
  {t | t ∈ L.lattice ∨ z + t ∈ L.lattice ∨ z - t ∈ L.lattice}

private lemma abelian_heights_prop_lem_92 (L : PeriodPair) (z : ℂ) :
    (absDef_504 L z).Countable :=
  (complex_analytic_eq_lem_28 L).union (((complex_analytic_eq_lem_28 L).preimage (add_right_injective z)).union
    ((complex_analytic_eq_lem_28 L).preimage sub_right_injective))

private lemma abelian_heights_eq_zero_lem_140 (hF : IsAbelianHeightsExistsPred152) : IsAbelianHeightsNePred2 :=
  abelian_heights_ne_lem (abelian_heights_eq_lem_2788 hF deriv_eq_lem_562 abelian_heights_mem_lem_138)
    (deriv_eq_lem_58 deriv_eq_lem_562
      (abelian_heights_eq_lem_2788 hF deriv_eq_lem_562 abelian_heights_mem_lem_138))

private lemma abelian_heights_eq_zero_lem_52 {z : ℂ} (hz : z ∈ L.lattice) : matrixMatrixDef_236 W L z = 0 := by
  simp [matrixMatrixDef_236, hz]

section Nonsingular

variable (hW : ∀ z ∉ L.lattice, W.toAffine.Nonsingular (abelianHeightsDef_220 W L z) (derivDef_62 W L z))
include hW

private lemma abelian_heights_eq_lem_2608 {z : ℂ} (hz : z ∉ L.lattice) :
    matrixMatrixDef_236 W L z = .some _ _ (hW z hz) := by
  simp [matrixMatrixDef_236, hz, hW z hz]

private lemma abelian_heights_eq_lem_2924 (z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    matrixMatrixDef_236 W L (z + l) = matrixMatrixDef_236 W L z := by
  have hX : abelianHeightsDef_220 W L (z + l) = abelianHeightsDef_220 W L z :=
    congrArg (· - W.b₂ / 12) (L.weierstrassP_add_coe z ⟨l, hl⟩)
  have hY : derivDef_62 W L (z + l) = derivDef_62 W L z := by
    unfold derivDef_62
    rw [hX]
    exact congrArg (fun u ↦ (u - W.a₁ * abelianHeightsDef_220 W L z - W.a₃) / 2)
      (L.derivWeierstrassP_add_coe z ⟨l, hl⟩)
  by_cases hz : z ∈ L.lattice
  · rw [abelian_heights_eq_zero_lem_52 hz, abelian_heights_eq_zero_lem_52 (add_mem hz hl)]
  · have h_log_height_finrank_le_hyp : z + l ∉ L.lattice := fun h ↦ hz (by simpa using sub_mem h hl)
    rw [abelian_heights_eq_lem_2608 hW hz, abelian_heights_eq_lem_2608 hW h_log_height_finrank_le_hyp]
    simp only [Point.some.injEq]
    exact ⟨hX, hY⟩

private lemma abelian_heights_eq_lem_502 (hF : IsAbelianHeightsExistsPred152) (z : ℂ) {t : ℂ}
    (ht : t ∉ absDef_504 L z) :
    matrixMatrixDef_236 W L (z + t) = matrixMatrixDef_236 W L z + matrixMatrixDef_236 W L t := by
  simp only [absDef_504, Set.mem_ofPred_eq, not_or] at ht
  obtain ⟨ht, hs, hd⟩ := ht
  by_cases hz : z ∈ L.lattice
  · rw [add_comm z t, abelian_heights_eq_lem_2924 hW t hz, abelian_heights_eq_zero_lem_52 hz, zero_add]
  have hP : L.weierstrassP z ≠ L.weierstrassP t := fun h ↦
    ((hF L).2 z hz t ht h).elim hd hs
  have hX : abelianHeightsDef_220 W L z ≠ abelianHeightsDef_220 W L t := fun h ↦ hP (by simpa [abelianHeightsDef_220] using h)
  obtain ⟨hx, hy⟩ := abelian_heights_eq_zero_lem_140 hF W L z t hz ht hP
  rw [abelian_heights_eq_lem_2608 hW hs, abelian_heights_eq_lem_2608 hW hz, abelian_heights_eq_lem_2608 hW ht,
    Point.add_of_X_ne hX]
  simp only [Point.some.injEq]
  exact ⟨hx, hy⟩

private lemma abelian_heights_eq_lem_898 (hF : IsAbelianHeightsExistsPred152) (z w : ℂ) :
    matrixMatrixDef_236 W L (z + w) = matrixMatrixDef_236 W L z + matrixMatrixDef_236 W L w := by
  obtain ⟨t, ht⟩ : ∃ t, t ∈ (absDef_504 L (z + w) ∪ absDef_504 L w ∪
      (w + ·) ⁻¹' absDef_504 L z)ᶜ :=
    ((((abelian_heights_prop_lem_92 L _).union (abelian_heights_prop_lem_92 L w)).union
      ((abelian_heights_prop_lem_92 L z).preimage (add_right_injective w))).dense_compl ℝ).nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_preimage, not_or] at ht
  have h := abelian_heights_eq_lem_502 hW hF z ht.2
  rw [← add_assoc, abelian_heights_eq_lem_502 hW hF _ ht.1.1,
    abelian_heights_eq_lem_502 hW hF w ht.1.2, ← add_assoc] at h
  exact add_right_cancel h

end Nonsingular

private lemma abelian_heights_prop_lem_704 (hF : IsAbelianHeightsExistsPred152) (hL : IsAbelianHeightsEqPred336 W L) :
    ∀ z ∉ L.lattice, W.toAffine.Nonsingular (abelianHeightsDef_220 W L z) (derivDef_62 W L z) :=
  (abelian_heights_ne_zero_lem_292 hF (abelian_heights_eq_lem_2432 hF) W L hL).1

theorem abelian_heights_iff_lem_158 (hF : IsAbelianHeightsExistsPred152) (hL : IsAbelianHeightsEqPred336 W L) (z : ℂ) :
    matrixMatrixDef_236 W L z = 0 ↔ z ∈ L.lattice := by
  refine ⟨fun h ↦ ?_, abelian_heights_eq_zero_lem_52⟩
  by_contra hz
  rw [abelian_heights_eq_lem_2608 (abelian_heights_prop_lem_704 hF hL) hz] at h
  exact Point.some_ne_zero _ h

theorem abelian_heights_eq_lem_882 (hF : IsAbelianHeightsExistsPred152) (hL : IsAbelianHeightsEqPred336 W L) {z : ℂ}
    (hz : z ∉ L.lattice) : ∃ h : W.toAffine.Nonsingular (abelianHeightsDef_220 W L z) (derivDef_62 W L z),
      matrixMatrixDef_236 W L z = .some _ _ h :=
  ⟨_, abelian_heights_eq_lem_2608 (abelian_heights_prop_lem_704 hF hL) hz⟩

theorem core_arithmetic_eq_of_matrix_lem_88 (hF : IsAbelianHeightsExistsPred152) (hL : IsAbelianHeightsEqPred336 W L) (z w : ℂ) :
    matrixMatrixDef_236 W L (z + w) = matrixMatrixDef_236 W L z + matrixMatrixDef_236 W L w :=
  abelian_heights_eq_lem_898 (abelian_heights_prop_lem_704 hF hL) hF z w

theorem surj_prop_lem_78 (hF : IsAbelianHeightsExistsPred152) (hL : IsAbelianHeightsEqPred336 W L) :
    Function.Surjective (matrixMatrixDef_236 W L) := by
  obtain ⟨hW, hsurj⟩ := abelian_heights_ne_zero_lem_292 hF (abelian_heights_eq_lem_2432 hF) W L hL
  rintro (_ | ⟨x, y, h⟩)
  · exact ⟨0, abelian_heights_eq_zero_lem_52 L.lattice.zero_mem⟩
  · obtain ⟨z, hz, hx, hy⟩ := hsurj x y h.1
    refine ⟨z, ?_⟩
    rw [abelian_heights_eq_lem_2608 hW hz]
    subst hx hy
    rfl

noncomputable def abelianHeightsDef_606 (hF : IsAbelianHeightsExistsPred152) (hL : IsAbelianHeightsEqPred336 W L) :
    ℂ →+ W.toAffine.Point :=
  AddMonoidHom.mk' (matrixMatrixDef_236 W L) (core_arithmetic_eq_of_matrix_lem_88 hF hL)

end Corollaries
