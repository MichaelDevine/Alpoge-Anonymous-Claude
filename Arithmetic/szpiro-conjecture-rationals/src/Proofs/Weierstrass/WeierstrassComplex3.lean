module

public import Proofs.Weierstrass.WeierstrassPrimeComplex

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve WeierstrassCurve.Affine

variable {W : WeierstrassCurve ℂ} {L : PeriodPair}

open scoped Classical in
private noncomputable def aux_sym_8733
    (hW : ∀ z ∉ L.lattice, W.toAffine.Nonsingular (aux_sym_2585 W L z) (weierstrassComplexDef_13 W L z)) (z : ℂ) :
    W.toAffine.Point :=
  if hz : z ∈ L.lattice then 0 else .some _ _ (hW z hz)

private def complexDef_565 (L : PeriodPair) (z : ℂ) : Set ℂ :=
  {t | t ∈ L.lattice ∨ z + t ∈ L.lattice ∨ z - t ∈ L.lattice}

private lemma complex_lem_12 (L : PeriodPair) : (L.lattice : Set ℂ).Countable :=
  Set.countable_coe_iff.mp (Countable.of_equiv _ L.latticeEquivProd.toEquiv.symm)

private lemma of_complex_lem_94 (L : PeriodPair) (z : ℂ) :
    (complexDef_565 L z).Countable :=
  (complex_lem_12 L).union (((complex_lem_12 L).preimage (add_right_injective z)).union
    ((complex_lem_12 L).preimage sub_right_injective))

variable (hW : ∀ z ∉ L.lattice, W.toAffine.Nonsingular (aux_sym_2585 W L z) (weierstrassComplexDef_13 W L z))

private lemma aux_sym_2302 {z : ℂ} (hz : z ∈ L.lattice) : aux_sym_8733 hW z = 0 := by
  simp [aux_sym_8733, hz]

private lemma eq_of_complex_lem_1017 (z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    aux_sym_8733 hW (z + l) = aux_sym_8733 hW z := by
  have hX : aux_sym_2585 W L (z + l) = aux_sym_2585 W L z :=
    congrArg (· - W.b₂ / 12) (L.weierstrassP_add_coe z ⟨l, hl⟩)
  have hY : weierstrassComplexDef_13 W L (z + l) = weierstrassComplexDef_13 W L z := by
    unfold weierstrassComplexDef_13
    rw [hX]
    exact congrArg (fun u ↦ (u - W.a₁ * aux_sym_2585 W L z - W.a₃) / 2)
      (L.derivWeierstrassP_add_coe z ⟨l, hl⟩)
  by_cases hz : z ∈ L.lattice
  · rw [aux_sym_2302 hW hz, aux_sym_2302 hW (add_mem hz hl)]
  · have h_step_8231 : z + l ∉ L.lattice := fun h ↦ hz (by simpa using sub_mem h hl)
    simp only [aux_sym_8733, hz, h_step_8231, dite_false, Point.some.injEq]
    exact ⟨hX, hY⟩

private lemma eq_of_complex_lem_104 (hF : weierstrassComplexDef_18) (h_step_24630 : weierstrassComplexDef_12) (z : ℂ) {t : ℂ}
    (ht : t ∉ complexDef_565 L z) :
    aux_sym_8733 hW (z + t) = aux_sym_8733 hW z + aux_sym_8733 hW t := by
  simp only [complexDef_565, Set.mem_ofPred_eq, not_or] at ht
  obtain ⟨ht, hs, hd⟩ := ht
  by_cases hz : z ∈ L.lattice
  · rw [add_comm z t, eq_of_complex_lem_1017 hW t hz, aux_sym_2302 hW hz, zero_add]
  have hP : L.weierstrassP z ≠ L.weierstrassP t := fun h ↦
    ((hF L).2 z hz t ht h).elim hd hs
  have hX : aux_sym_2585 W L z ≠ aux_sym_2585 W L t := fun h ↦ hP (by simpa [aux_sym_2585] using h)
  obtain ⟨hx, hy⟩ := h_step_24630 W L z t hz ht hP
  simp only [aux_sym_8733, hz, ht, hs, dite_false, Point.add_of_X_ne hX, Point.some.injEq]
  exact ⟨hx, hy⟩

private lemma eq_of_complex_lem_333 (hF : weierstrassComplexDef_18) (h_step_24630 : weierstrassComplexDef_12) (z w : ℂ) :
    aux_sym_8733 hW (z + w) = aux_sym_8733 hW z + aux_sym_8733 hW w := by
  obtain ⟨t, ht⟩ : ∃ t, t ∈ (complexDef_565 L (z + w) ∪ complexDef_565 L w ∪
      (w + ·) ⁻¹' complexDef_565 L z)ᶜ :=
    ((((of_complex_lem_94 L _).union (of_complex_lem_94 L w)).union
      ((of_complex_lem_94 L z).preimage (add_right_injective w))).dense_compl ℝ).nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_preimage, not_or] at ht
  have h := eq_of_complex_lem_104 hW hF h_step_24630 z ht.2
  rw [← add_assoc, eq_of_complex_lem_104 hW hF h_step_24630 _ ht.1.1, eq_of_complex_lem_104 hW hF h_step_24630 w ht.1.2,
    ← add_assoc] at h
  exact add_right_cancel h

theorem aux_lem_10439 : auxDef_5305 := by
  intro hF hC h_step_24630 W L hL
  obtain ⟨hW, hsurj⟩ := hC W L hL
  refine ⟨AddMonoidHom.mk' (aux_sym_8733 hW) (eq_of_complex_lem_333 hW hF h_step_24630), ?_, ?_, ?_⟩
  · rintro (_ | ⟨x, y, h⟩)
    · exact ⟨0, aux_sym_2302 hW L.lattice.zero_mem⟩
    · obtain ⟨z, hz, hx, hy⟩ := hsurj x y h.1
      refine ⟨z, ?_⟩
      simp only [AddMonoidHom.mk'_apply, aux_sym_8733, hz, dite_false, Point.some.injEq]
      exact ⟨hx, hy⟩
  · intro z
    by_cases hz : z ∈ L.lattice
    · simp [aux_sym_2302 hW hz, hz]
    · simp [aux_sym_8733, hz, Point.some_ne_zero]
  · intro z hz
    simp [aux_sym_8733, hz, Point.xRep_some, aux_sym_2585]

end AuxNs3019
