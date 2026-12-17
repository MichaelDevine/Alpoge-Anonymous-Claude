module
public import Proofs.Weierstrass.WeierstrassRingHomComplex
public import Proofs.Weierstrass.WeierstrassComplexEq3
public import Proofs.Weierstrass.WeierstrassComplexNeZero
public import Proofs.Weierstrass.WeierstrassMod8
public import Proofs.Calculus.ComplexDerivTendsto4
public import Proofs.Weierstrass.WeierstrassComplexDeriv4
public import Proofs.Weierstrass.WeierstrassComplexDeriv2
public import Proofs.Weierstrass.WeierstrassComplexFilter

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve WeierstrassCurve.Affine

variable {W : WeierstrassCurve ℂ} {L : PeriodPair}

private lemma complex_lem_12 (L : PeriodPair) : (L.lattice : Set ℂ).Countable :=
  Set.countable_coe_iff.mp (Countable.of_equiv _ L.latticeEquivProd.toEquiv.symm)

private def complexDef_565 (L : PeriodPair) (z : ℂ) : Set ℂ :=
  {t | t ∈ L.lattice ∨ z + t ∈ L.lattice ∨ z - t ∈ L.lattice}

private lemma of_complex_lem_94 (L : PeriodPair) (z : ℂ) :
    (complexDef_565 L z).Countable :=
  (complex_lem_12 L).union (((complex_lem_12 L).preimage (add_right_injective z)).union
    ((complex_lem_12 L).preimage sub_right_injective))

private lemma aux_lem_18056 (hF : weierstrassComplexDef_18) : weierstrassComplexDef_12 :=
  aux_lem_638 (aux_lem_28773 hF aux_lem_20397 aux_lem_29806)
    (aux_lem_2364 aux_lem_20397
      (aux_lem_28773 hF aux_lem_20397 aux_lem_29806))

private lemma aux_sym_2302 {z : ℂ} (hz : z ∈ L.lattice) : aux_sym_8733 W L z = 0 := by
  simp [aux_sym_8733, hz]

section Nonsingular

variable (hW : ∀ z ∉ L.lattice, W.toAffine.Nonsingular (aux_sym_2585 W L z) (weierstrassComplexDef_13 W L z))
include hW

private lemma eq_of_complex_lem_923 {z : ℂ} (hz : z ∉ L.lattice) :
    aux_sym_8733 W L z = .some _ _ (hW z hz) := by
  simp [aux_sym_8733, hz, hW z hz]

private lemma eq_of_complex_lem_1017 (z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    aux_sym_8733 W L (z + l) = aux_sym_8733 W L z := by
  have hX : aux_sym_2585 W L (z + l) = aux_sym_2585 W L z :=
    congrArg (· - W.b₂ / 12) (L.weierstrassP_add_coe z ⟨l, hl⟩)
  have hY : weierstrassComplexDef_13 W L (z + l) = weierstrassComplexDef_13 W L z := by
    unfold weierstrassComplexDef_13
    rw [hX]
    exact congrArg (fun u ↦ (u - W.a₁ * aux_sym_2585 W L z - W.a₃) / 2)
      (L.derivWeierstrassP_add_coe z ⟨l, hl⟩)
  by_cases hz : z ∈ L.lattice
  · rw [aux_sym_2302 hz, aux_sym_2302 (add_mem hz hl)]
  · have h_step_8231 : z + l ∉ L.lattice := fun h ↦ hz (by simpa using sub_mem h hl)
    rw [eq_of_complex_lem_923 hW hz, eq_of_complex_lem_923 hW h_step_8231]
    simp only [Point.some.injEq]
    exact ⟨hX, hY⟩

private lemma eq_of_complex_lem_177 (hF : weierstrassComplexDef_18) (z : ℂ) {t : ℂ}
    (ht : t ∉ complexDef_565 L z) :
    aux_sym_8733 W L (z + t) = aux_sym_8733 W L z + aux_sym_8733 W L t := by
  simp only [complexDef_565, Set.mem_ofPred_eq, not_or] at ht
  obtain ⟨ht, hs, hd⟩ := ht
  by_cases hz : z ∈ L.lattice
  · rw [add_comm z t, eq_of_complex_lem_1017 hW t hz, aux_sym_2302 hz, zero_add]
  have hP : L.weierstrassP z ≠ L.weierstrassP t := fun h ↦
    ((hF L).2 z hz t ht h).elim hd hs
  have hX : aux_sym_2585 W L z ≠ aux_sym_2585 W L t := fun h ↦ hP (by simpa [aux_sym_2585] using h)
  obtain ⟨hx, hy⟩ := aux_lem_18056 hF W L z t hz ht hP
  rw [eq_of_complex_lem_923 hW hs, eq_of_complex_lem_923 hW hz, eq_of_complex_lem_923 hW ht,
    Point.add_of_X_ne hX]
  simp only [Point.some.injEq]
  exact ⟨hx, hy⟩

private lemma eq_of_complex_lem_290 (hF : weierstrassComplexDef_18) (z w : ℂ) :
    aux_sym_8733 W L (z + w) = aux_sym_8733 W L z + aux_sym_8733 W L w := by
  obtain ⟨t, ht⟩ : ∃ t, t ∈ (complexDef_565 L (z + w) ∪ complexDef_565 L w ∪
      (w + ·) ⁻¹' complexDef_565 L z)ᶜ :=
    ((((of_complex_lem_94 L _).union (of_complex_lem_94 L w)).union
      ((of_complex_lem_94 L z).preimage (add_right_injective w))).dense_compl ℝ).nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_preimage, not_or] at ht
  have h := eq_of_complex_lem_177 hW hF z ht.2
  rw [← add_assoc, eq_of_complex_lem_177 hW hF _ ht.1.1,
    eq_of_complex_lem_177 hW hF w ht.1.2, ← add_assoc] at h
  exact add_right_cancel h

end Nonsingular

private lemma aux_lem_31837 (hF : weierstrassComplexDef_18) (hL : weierstrassComplexDef_10 W L) :
    ∀ z ∉ L.lattice, W.toAffine.Nonsingular (aux_sym_2585 W L z) (weierstrassComplexDef_13 W L z) :=
  (aux_lem_25227 hF (aux_lem_25180 hF) W L hL).1

theorem iff_of_complex_lem_109 (hF : weierstrassComplexDef_18) (hL : weierstrassComplexDef_10 W L) (z : ℂ) :
    aux_sym_8733 W L z = 0 ↔ z ∈ L.lattice := by
  refine ⟨fun h ↦ ?_, aux_sym_2302⟩
  by_contra hz
  rw [eq_of_complex_lem_923 (aux_lem_31837 hF hL) hz] at h
  exact Point.some_ne_zero _ h

theorem eq_of_complex_lem_283 (hF : weierstrassComplexDef_18) (hL : weierstrassComplexDef_10 W L) {z : ℂ}
    (hz : z ∉ L.lattice) : ∃ h : W.toAffine.Nonsingular (aux_sym_2585 W L z) (weierstrassComplexDef_13 W L z),
      aux_sym_8733 W L z = .some _ _ h :=
  ⟨_, eq_of_complex_lem_923 (aux_lem_31837 hF hL) hz⟩

theorem eq_of_complex_lem_104 (hF : weierstrassComplexDef_18) (hL : weierstrassComplexDef_10 W L) (z w : ℂ) :
    aux_sym_8733 W L (z + w) = aux_sym_8733 W L z + aux_sym_8733 W L w :=
  eq_of_complex_lem_290 (aux_lem_31837 hF hL) hF z w

theorem aux_surjective_lem_66 (hF : weierstrassComplexDef_18) (hL : weierstrassComplexDef_10 W L) :
    Function.Surjective (aux_sym_8733 W L) := by
  obtain ⟨hW, hsurj⟩ := aux_lem_25227 hF (aux_lem_25180 hF) W L hL
  rintro (_ | ⟨x, y, h⟩)
  · exact ⟨0, aux_sym_2302 L.lattice.zero_mem⟩
  · obtain ⟨z, hz, hx, hy⟩ := hsurj x y h.1
    refine ⟨z, ?_⟩
    rw [eq_of_complex_lem_923 hW hz]
    subst hx hy
    rfl

noncomputable def complexDef_458 (hF : weierstrassComplexDef_18) (hL : weierstrassComplexDef_10 W L) :
    ℂ →+ W.toAffine.Point :=
  AddMonoidHom.mk' (aux_sym_8733 W L) (eq_of_complex_lem_104 hF hL)

end AuxNs3019
