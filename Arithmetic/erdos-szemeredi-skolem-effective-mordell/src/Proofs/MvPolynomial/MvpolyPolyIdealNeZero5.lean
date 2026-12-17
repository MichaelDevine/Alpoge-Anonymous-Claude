module
public import Proofs.Measure.MeasureMvpolyPoly7
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe12
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Ideal.GoingUp

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

section Separable

variable {R : Type*} [CommRing R] [IsDomain R]

private theorem aux_sym_7186 [IsIntegrallyClosed R] [CharZero (FractionRing R)]
    {F : Polynomial R} (h_step_16576 : F.Monic) (hirr : Irreducible F) :
    ∃ D : R, D ≠ 0 ∧ ∃ U V : Polynomial R,
      U * F + V * Polynomial.derivative F = Polynomial.C D := by
  have hsep : (F.map (algebraMap R (FractionRing R))).Separable :=
    ((h_step_16576.irreducible_iff_irreducible_map_fraction_map).1 hirr).separable
  obtain ⟨u, v, huv⟩ := hsep
  obtain ⟨b, hb, hbu⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) u
  obtain ⟨b', hb', hbv⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) v
  refine ⟨b * b', mul_ne_zero (nonZeroDivisors.ne_zero hb) (nonZeroDivisors.ne_zero hb'),
    Polynomial.C b' * IsLocalization.integerNormalization (nonZeroDivisors R) u,
    Polynomial.C b * IsLocalization.integerNormalization (nonZeroDivisors R) v, ?_⟩
  apply Polynomial.map_injective (algebraMap R (FractionRing R))
    (IsFractionRing.injective R (FractionRing R))
  rw [← algebraMap_smul (FractionRing R) b u, Polynomial.smul_eq_C_mul] at hbu
  rw [← algebraMap_smul (FractionRing R) b' v, Polynomial.smul_eq_C_mul] at hbv
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hbu, hbv, map_mul]
  rw [Polynomial.derivative_map] at huv
  linear_combination (Polynomial.C (algebraMap R (FractionRing R) b) *
    Polynomial.C (algebraMap R (FractionRing R) b')) * huv

private theorem mvpoly_eval_of_poly_lem_4 {d : ℕ} {F U V : Polynomial (MvPolynomial (Fin d) ℂ)}
    {D : MvPolynomial (Fin d) ℂ} (h : U * F + V * Polynomial.derivative F = Polynomial.C D)
    {s : Fin d → ℂ} (hs : eval s D ≠ 0) : (F.map (MvPolynomial.eval s)).Separable := by
  have e := congrArg (Polynomial.map (MvPolynomial.eval s)) h
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    ← Polynomial.derivative_map] at e
  refine ⟨Polynomial.C (eval s D)⁻¹ * U.map (MvPolynomial.eval s),
    Polynomial.C (eval s D)⁻¹ * V.map (MvPolynomial.eval s), ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, e, ← Polynomial.C_mul, inv_mul_cancel₀ hs,
    Polynomial.C_1]

end Separable

section Points

variable {ι : Type} {P : Ideal (MvPolynomial ι ℂ)} {d : ℕ}

private def mvpolyIdealRingHomDef_5 {x : ι → ℂ} (hx : x ∈ zeroLocus ℂ P) : MvPolynomial ι ℂ ⧸ P →+* ℂ :=
  Ideal.Quotient.lift P (eval x) fun p hp => by
    exact hx p hp

private theorem ideal_eval_eq_of_mvpoly_lem {x : ι → ℂ} (hx : x ∈ zeroLocus ℂ P) (p : MvPolynomial ι ℂ) :
    mvpolyIdealRingHomDef_5 hx (Ideal.Quotient.mk P p) = eval x p :=
  Ideal.Quotient.lift_mk _ _ _

variable [Algebra (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P)]
  {coord : Fin d → MvPolynomial ι ℂ}

private theorem mvpoly_alg_hom_of_ideal_lem
    (hC : ∀ a : ℂ, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (C a) =
      Ideal.Quotient.mk P (C a))
    (hX : ∀ j, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (X j) =
      Ideal.Quotient.mk P (coord j))
    {x : ι → ℂ} (hx : x ∈ zeroLocus ℂ P) :
    (mvpolyIdealRingHomDef_5 hx).comp (algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P)) =
      eval fun j => eval x (coord j) :=
  MvPolynomial.ringHom_ext (fun a => by simp [hC, ideal_eval_eq_of_mvpoly_lem])
    (fun j => by simp [hX, ideal_eval_eq_of_mvpoly_lem])

private theorem poly_aeval_of_mvpoly_lem_6
    (hC : ∀ a : ℂ, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (C a) =
      Ideal.Quotient.mk P (C a))
    (hX : ∀ j, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (X j) =
      Ideal.Quotient.mk P (coord j))
    {x : ι → ℂ} (hx : x ∈ zeroLocus ℂ P) (E : Polynomial (MvPolynomial (Fin d) ℂ))
    (a : MvPolynomial ι ℂ ⧸ P) :
    mvpolyIdealRingHomDef_5 hx (Polynomial.aeval a E) =
      auxDef_8561 E (fun j => eval x (coord j)) (mvpolyIdealRingHomDef_5 hx a) := by
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, mvpoly_alg_hom_of_ideal_lem hC hX hx, auxDef_8561,
    Polynomial.eval_map]

private theorem complex_eval_eq_of_mvpoly_lem_4 [Finite ι] [P.IsPrime]
    (hC : ∀ a : ℂ, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (C a) =
      Ideal.Quotient.mk P (C a))
    (hX : ∀ j, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (X j) =
      Ideal.Quotient.mk P (coord j))
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P)))
    [Algebra.IsIntegral (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P)]
    (q : MvPolynomial ι ℂ) {s : Fin d → ℂ} {z : ℂ}
    (hz : auxDef_8561 (minpoly (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P q)) s z = 0) :
    ∃ x ∈ zeroLocus ℂ P, (fun j => eval x (coord j)) = s ∧ eval x q = z := by
  classical
  have hint : IsIntegral (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P q) :=
    Algebra.IsIntegral.isIntegral _
  let : SMul (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) := Algebra.toSMul
  have : FaithfulSMul (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  let e := minpoly.equivAdjoin hint
  have hz' : Polynomial.eval₂ (eval s) z
      (minpoly (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P q)) = 0 := by
    rw [← Polynomial.eval_map]; exact hz
  let φ := (AdjoinRoot.lift (eval s) z hz').comp e.symm.toRingEquiv.toRingHom
  have h_step_4402 : ∀ r, φ (algebraMap _ _ r) = eval s r := by
    intro r
    simp [φ, AdjoinRoot.algebraMap_eq]
  have hφa : φ ⟨Ideal.Quotient.mk P q, Algebra.self_mem_adjoin_singleton _ _⟩ = z := by
    have : e.symm ⟨Ideal.Quotient.mk P q, Algebra.self_mem_adjoin_singleton _ _⟩ =
        AdjoinRoot.root _ := by
      rw [AlgEquiv.symm_apply_eq]
      simp [e, AdjoinRoot.Minpoly.toAdjoin]
    simp [φ, this]
  have hsurj : Function.Surjective φ := fun c => ⟨algebraMap _ _ (C c), by rw [h_step_4402, eval_C]⟩
  have hmax : (RingHom.ker φ).IsMaximal := RingHom.ker_isMaximal_of_surjective φ hsurj
  have : Algebra.IsIntegral (Algebra.adjoin (MvPolynomial (Fin d) ℂ) {Ideal.Quotient.mk P q})
      (MvPolynomial ι ℂ ⧸ P) := Algebra.IsIntegral.tower_top (MvPolynomial (Fin d) ℂ)
  obtain ⟨Q, hQ, h_step_22712⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := MvPolynomial ι ℂ ⧸ P) (RingHom.ker φ) (by
      intro u hu
      rw [RingHom.mem_ker] at hu ⊢
      have : u = 0 := Subtype.ext hu
      simp [this])
  have hQ' : (Q.comap (Ideal.Quotient.mk P)).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨x, hx⟩ := (MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton).mp hQ'
  have key : ∀ f : MvPolynomial ι ℂ, Ideal.Quotient.mk P f ∈ Q ↔ eval x f = 0 := by
    intro f
    change f ∈ Q.comap (Ideal.Quotient.mk P) ↔ _
    rw [hx, MvPolynomial.mem_vanishingIdeal_singleton_iff]
    rfl
  have h_step_5151 : ∀ u, φ u = 0 → (u : MvPolynomial ι ℂ ⧸ P) ∈ Q := by
    intro u hu
    have : u ∈ Q.under _ := by rw [h_step_22712]; exact hu
    exact this
  refine ⟨x, fun f hf => ?_, funext fun j => ?_, ?_⟩
  · exact (key f).mp (by rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf]; exact Q.zero_mem)
  · have h := h_step_5151 (algebraMap _ _ (X j - C (s j))) (by rw [h_step_4402]; simp)
    have e2 : ((algebraMap (MvPolynomial (Fin d) ℂ)
        (Algebra.adjoin (MvPolynomial (Fin d) ℂ) {Ideal.Quotient.mk P q}) (X j - C (s j)) :
          Algebra.adjoin (MvPolynomial (Fin d) ℂ) {Ideal.Quotient.mk P q}) :
            MvPolynomial ι ℂ ⧸ P) = Ideal.Quotient.mk P (coord j - C (s j)) := by
      rw [Subalgebra.coe_algebraMap, map_sub, map_sub, hX, hC]
    rw [e2, key, map_sub, eval_C, sub_eq_zero] at h
    exact h
  · have h := h_step_5151 (⟨Ideal.Quotient.mk P q, Algebra.self_mem_adjoin_singleton _ _⟩ -
      algebraMap _ _ (C z)) (by rw [map_sub, hφa, h_step_4402, eval_C, sub_self])
    have e2 : ((⟨Ideal.Quotient.mk P q, Algebra.self_mem_adjoin_singleton _ _⟩ -
        algebraMap (MvPolynomial (Fin d) ℂ)
          (Algebra.adjoin (MvPolynomial (Fin d) ℂ) {Ideal.Quotient.mk P q}) (C z) :
          Algebra.adjoin (MvPolynomial (Fin d) ℂ) {Ideal.Quotient.mk P q}) :
            MvPolynomial ι ℂ ⧸ P) = Ideal.Quotient.mk P (q - C z) := by
      rw [Subalgebra.coe_sub, Subalgebra.coe_algebraMap, hC, map_sub]
    rw [e2, key, map_sub, eval_C, sub_eq_zero] at h
    exact h


private theorem mvpoly_ideal_eq_of_alg_hom_lem
    (hC : ∀ a : ℂ, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (C a) =
      Ideal.Quotient.mk P (C a)) :
    Algebra.adjoin (MvPolynomial (Fin d) ℂ)
      (Set.range fun i => Ideal.Quotient.mk P (X i : MvPolynomial ι ℂ)) = ⊤ := by
  rw [eq_top_iff]
  rintro a -
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction q using MvPolynomial.induction_on with
  | C c => rw [← hC]; exact Subalgebra.algebraMap_mem _ _
  | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
  | mul_X p i hp =>
    rw [map_mul]
    exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ⟨i, rfl⟩)

private theorem mvpoly_complex_of_ideal_lem_2 [Finite ι] [P.IsPrime]
    (hC : ∀ a : ℂ, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (C a) =
      Ideal.Quotient.mk P (C a))
    (hX : ∀ j, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (X j) =
      Ideal.Quotient.mk P (coord j))
    (hfin : mvpolyPolyIdealDef_22 P coord) :
    Algebra.IsIntegral (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) := by
  have hφ : algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) =
      (Ideal.Quotient.mk P).comp (aeval coord).toRingHom :=
    MvPolynomial.ringHom_ext (fun a => by simp [hC]) (fun j => by simp [hX])
  have h_step_3470 : P.radical = P := (Ideal.IsPrime.isRadical ‹_›).radical
  have hgen : ∀ i, IsIntegral (MvPolynomial (Fin d) ℂ)
      (Ideal.Quotient.mk P (X i : MvPolynomial ι ℂ)) := by
    intro i
    obtain ⟨E, hE, h_step_4522⟩ := hfin.2 i
    refine ⟨E, hE, ?_⟩
    rw [hφ, ← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem,
      ← h_step_3470,
      ← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro x hx
    have hx' := h_step_4522 x hx
    rw [auxDef_8561, Polynomial.eval_map] at hx'
    change eval x _ = 0
    rw [Polynomial.hom_eval₂, eval_X]
    convert hx' using 2
    exact MvPolynomial.ringHom_ext (fun a => by simp) (fun j => by simp)
  rw [← integralClosure_eq_top_iff, eq_top_iff, ← mvpoly_ideal_eq_of_alg_hom_lem hC]
  exact Algebra.adjoin_le (Set.range_subset_iff.mpr hgen)

private theorem mvpoly_complex_of_ideal_lem [Finite ι]
    (hC : ∀ a : ℂ, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (C a) =
      Ideal.Quotient.mk P (C a)) :
    Algebra.FiniteType (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) :=
  ⟨⟨(Set.finite_range fun i => Ideal.Quotient.mk P (X i : MvPolynomial ι ℂ)).toFinset, by
    rw [Set.Finite.coe_toFinset]; exact mvpoly_ideal_eq_of_alg_hom_lem hC⟩⟩



private theorem mvpoly_ideal_eq_zero_of_alg_hom_lem
    (hC : ∀ a : ℂ, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (C a) =
      Ideal.Quotient.mk P (C a))
    (hX : ∀ j, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (X j) =
      Ideal.Quotient.mk P (coord j))
    (q : MvPolynomial ι ℂ) {s : Fin d → ℂ} {x : ι → ℂ} (hx : x ∈ mvpolyIdealComplexDef_35 P coord s) :
    auxDef_8561 (minpoly (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P q)) s (eval x q) = 0 := by
  have e := poly_aeval_of_mvpoly_lem_6 hC hX hx.1 (minpoly (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P q))
    (Ideal.Quotient.mk P q)
  rw [minpoly.aeval, map_zero, ideal_eval_eq_of_mvpoly_lem] at e
  have hs : (fun j => eval x (coord j)) = s := funext hx.2
  rw [hs] at e
  exact e.symm

private theorem mvpoly_poly_le_of_alg_hom_lem_5
    (hC : ∀ a : ℂ, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (C a) =
      Ideal.Quotient.mk P (C a))
    (hX : ∀ j, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (X j) =
      Ideal.Quotient.mk P (coord j))
    [Algebra.IsIntegral (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P)]
    (q : MvPolynomial ι ℂ) (s : Fin d → ℂ)
    (hinj : Set.InjOn (fun x => eval x q) (mvpolyIdealComplexDef_35 P coord s)) :
    (mvpolyIdealComplexDef_35 P coord s).ncard ≤
      (minpoly (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P q)).natDegree := by
  classical
  have hint := Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin d) ℂ)
    (Ideal.Quotient.mk P q)
  set F := minpoly (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P q)
  have h_step_16576 : (F.map (eval s)).Monic := (minpoly.monic hint).map _
  have hsub : (fun x => eval x q) '' mvpolyIdealComplexDef_35 P coord s ⊆
      ((F.map (eval s)).roots.toFinset : Set ℂ) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots h_step_16576.ne_zero,
      Polynomial.IsRoot.def]
    exact mvpoly_ideal_eq_zero_of_alg_hom_lem hC hX q hx
  calc (mvpolyIdealComplexDef_35 P coord s).ncard = ((fun x => eval x q) '' mvpolyIdealComplexDef_35 P coord s).ncard :=
        hinj.ncard_image.symm
    _ ≤ ((F.map (eval s)).roots.toFinset : Set ℂ).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (F.map (eval s)).roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ Multiset.card (F.map (eval s)).roots := Multiset.toFinset_card_le _
    _ ≤ (F.map (eval s)).natDegree := Polynomial.card_roots' _
    _ = F.natDegree := (minpoly.monic hint).natDegree_map _

private theorem mvpoly_ideal_of_poly_lem_2
    (hC : ∀ a : ℂ, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (C a) =
      Ideal.Quotient.mk P (C a))
    (hX : ∀ j, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (X j) =
      Ideal.Quotient.mk P (coord j))
    [Algebra.IsIntegral (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P)]
    (q : MvPolynomial ι ℂ) (s : Fin d → ℂ)
    (hinj : Set.InjOn (fun x => eval x q) (mvpolyIdealComplexDef_35 P coord s))
    (hle : (minpoly (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P q)).natDegree ≤
      (mvpolyIdealComplexDef_35 P coord s).ncard) :
    ((minpoly (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P q)).map (eval s)).Separable := by
  classical
  have hint := Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin d) ℂ)
    (Ideal.Quotient.mk P q)
  set F := minpoly (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P q)
  have h_step_16576 : (F.map (eval s)).Monic := (minpoly.monic hint).map _
  have hsplit : (F.map (eval s)).Splits := IsAlgClosed.splits _
  have hsub : (fun x => eval x q) '' mvpolyIdealComplexDef_35 P coord s ⊆
      ((F.map (eval s)).roots.toFinset : Set ℂ) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots h_step_16576.ne_zero,
      Polynomial.IsRoot.def]
    exact mvpoly_ideal_eq_zero_of_alg_hom_lem hC hX q hx
  rw [← Polynomial.nodup_roots_iff_of_splits h_step_16576.ne_zero hsplit,
    ← Multiset.toFinset_card_eq_card_iff_nodup]
  refine le_antisymm (Multiset.toFinset_card_le _) ?_
  rw [← hsplit.natDegree_eq_card_roots, (minpoly.monic hint).natDegree_map]
  calc F.natDegree ≤ (mvpolyIdealComplexDef_35 P coord s).ncard := hle
    _ = ((fun x => eval x q) '' mvpolyIdealComplexDef_35 P coord s).ncard := hinj.ncard_image.symm
    _ ≤ ((F.map (eval s)).roots.toFinset : Set ℂ).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (F.map (eval s)).roots.toFinset.card := Set.ncard_coe_finset _

private theorem mvpoly_poly_le_of_alg_hom_lem_6 [Finite ι] [P.IsPrime]
    (hC : ∀ a : ℂ, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (C a) =
      Ideal.Quotient.mk P (C a))
    (hX : ∀ j, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (X j) =
      Ideal.Quotient.mk P (coord j))
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P)))
    [Algebra.IsIntegral (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P)]
    (h_step_23817 : ∀ s, (mvpolyIdealComplexDef_35 P coord s).Finite) (q : MvPolynomial ι ℂ) {s : Fin d → ℂ}
    (hs : ((minpoly (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P q)).map (eval s)).Separable) :
    (minpoly (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P q)).natDegree ≤
      (mvpolyIdealComplexDef_35 P coord s).ncard := by
  classical
  have hint := Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin d) ℂ)
    (Ideal.Quotient.mk P q)
  set F := minpoly (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P q)
  have h_step_16576 : (F.map (eval s)).Monic := (minpoly.monic hint).map _
  have hsplit : (F.map (eval s)).Splits := IsAlgClosed.splits _
  have hsub : ((F.map (eval s)).roots.toFinset : Set ℂ) ⊆
      (fun x => eval x q) '' mvpolyIdealComplexDef_35 P coord s := by
    intro z hz
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots h_step_16576.ne_zero,
      Polynomial.IsRoot.def] at hz
    obtain ⟨x, hx, hxs, hxz⟩ := complex_eval_eq_of_mvpoly_lem_4 hC hX hinj q (s := s) (z := z) hz
    exact ⟨x, ⟨hx, fun j => congrFun hxs j⟩, hxz⟩
  calc F.natDegree = (F.map (eval s)).natDegree := ((minpoly.monic hint).natDegree_map _).symm
    _ = Multiset.card (F.map (eval s)).roots := hsplit.natDegree_eq_card_roots
    _ = (F.map (eval s)).roots.toFinset.card :=
        (Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hs)).symm
    _ = ((F.map (eval s)).roots.toFinset : Set ℂ).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ ((fun x => eval x q) '' mvpolyIdealComplexDef_35 P coord s).ncard :=
        Set.ncard_le_ncard hsub ((h_step_23817 s).image _)
    _ ≤ (mvpolyIdealComplexDef_35 P coord s).ncard := Set.ncard_image_le (h_step_23817 s)





end Points


private theorem of_mvpoly_ideal_lem_48 {ι : Type} [Finite ι] {P : Ideal (MvPolynomial ι ℂ)} {d : ℕ}
    {coord : Fin d → MvPolynomial ι ℂ} (hfin : mvpolyPolyIdealDef_22 P coord) (s : Fin d → ℂ) :
    (mvpolyIdealComplexDef_35 P coord s).Finite := by
  choose E hE h_step_4522 using hfin.2
  refine (Set.Finite.pi (t := fun i => {y : ℂ | ((E i).map (eval s)).IsRoot y}) fun i =>
    Polynomial.finite_setOfPred_isRoot ((hE i).map (eval s)).ne_zero).subset ?_
  rintro x ⟨hx, hxs⟩
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_ofPred_eq, forall_true_left]
  intro i
  have h := h_step_4522 i x hx
  rwa [show (fun j => eval x (coord j)) = s from funext hxs] at h

private theorem frequently_nhds_ne_zero_of_mvpoly_lem_2 {d : ℕ} {D : MvPolynomial (Fin d) ℂ} (hD : D ≠ 0)
    (s₀ : Fin d → ℂ) : ∃ᶠ s in nhds s₀, eval s D ≠ 0 := by
  by_contra h
  rw [Filter.not_frequently] at h
  simp only [ne_eq, not_not] at h
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp h
  refine hD (MvPolynomial.funext_set (fun i => Metric.ball (s₀ i) ε)
    (fun i => infinite_of_mem_nhds (s₀ i) (Metric.ball_mem_nhds _ hε)) fun x hx => ?_)
  rw [map_zero]
  exact hball x (by rw [ball_pi _ hε]; exact hx)

private theorem poly_eval_ne_zero_of_mvpoly_lem {d : ℕ} {F : Polynomial (MvPolynomial (Fin d) ℂ)}
    (hF : F.Monic) {s : Fin d → ℂ}
    (hs : (F.map (eval s)).Separable) :
    eval s (F.resultant (Polynomial.derivative F) F.natDegree (F.natDegree - 1)) ≠ 0 := by
  have aux_sym_8921 : (F.map (eval s)).natDegree = F.natDegree := hF.natDegree_map _
  rw [← Polynomial.resultant_map_map, ← Polynomial.derivative_map, ← aux_sym_8921,
    ← Polynomial.natDegree_derivative, Ne, Polynomial.resultant_eq_zero_iff]
  rintro ⟨-, h⟩
  exact h hs



section h_step_45472

variable {d : ℕ} {s : Fin d → ℂ} {y : ℂ}

private theorem eq_of_mvpoly_poly_lem_62 (E G : Polynomial (MvPolynomial (Fin d) ℂ)) :
    auxDef_8561 (E * G) s y = auxDef_8561 E s y * auxDef_8561 G s y := by
  simp [auxDef_8561]

private theorem poly_eval_eq_of_mvpoly_lem_2 (r : MvPolynomial (Fin d) ℂ) :
    auxDef_8561 (Polynomial.C r) s y = eval s r := by
  simp [auxDef_8561]

end h_step_45472

public theorem aux_lem_15296 : mvpolyIdealComplexDef_58 := by
  intro ι _ P hP h d coord sep p hfin hp hh hsep hmax
  classical
  have : P.IsPrime := hP
  let g : MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial ι ℂ ⧸ P :=
    (Ideal.Quotient.mkₐ ℂ P).comp (aeval coord)
  let : Algebra (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) := g.toRingHom.toAlgebra
  let : SMul (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) := Algebra.toSMul
  let : Module (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) := Algebra.toModule
  have hC : ∀ a : ℂ, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (C a) =
      Ideal.Quotient.mk P (C a) := fun a => by
    change g (C a) = _
    rw [← MvPolynomial.algebraMap_eq, g.commutes, ← Ideal.Quotient.mk_algebraMap,
      MvPolynomial.algebraMap_eq]
  have hX : ∀ j, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (X j) =
      Ideal.Quotient.mk P (coord j) := fun j => by simp [g, RingHom.algebraMap_toAlgebra]
  have hinj : Function.Injective
      (algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P)) := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    by_contra hr0
    exact hfin.1 r hr0 (Ideal.Quotient.eq_zero_iff_mem.mp
      (by simpa [g, RingHom.algebraMap_toAlgebra] using hr))
  have : FaithfulSMul (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : Algebra.IsIntegral (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) :=
    mvpoly_complex_of_ideal_lem_2 hC hX hfin
  have : Algebra.FiniteType (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) :=
    mvpoly_complex_of_ideal_lem hC
  have : CharZero (FractionRing (MvPolynomial (Fin d) ℂ)) :=
    charZero_of_injective_algebraMap (algebraMap ℂ _).injective
  have aux_sym_398 : ∀ {x : ι → ℂ} (hx : x ∈ zeroLocus ℂ P) (r : MvPolynomial (Fin d) ℂ),
      mvpolyIdealRingHomDef_5 hx (algebraMap _ _ r) = eval (fun j => eval x (coord j)) r := fun hx r =>
    RingHom.congr_fun (mvpoly_alg_hom_of_ideal_lem hC hX hx) r
  have h_step_23817 : ∀ s, (mvpolyIdealComplexDef_35 P coord s).Finite := of_mvpoly_ideal_lem_48 hfin
  obtain ⟨θ, hθ⟩ := mvpoly_poly_le_lem_59 (d := d) (A := MvPolynomial ι ℂ ⧸ P)
  obtain ⟨h_step_44334, rfl⟩ := Ideal.Quotient.mk_surjective θ
  have h_step_16781 := Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin d) ℂ)
    (Ideal.Quotient.mk P h_step_44334)
  obtain ⟨aux_sym_1531, hD0, U, V, hUV⟩ :=
    aux_sym_7186 (minpoly.monic h_step_16781) (minpoly.irreducible h_step_16781)
  obtain ⟨s, hs1, aux_sym_4074⟩ :=
    ((frequently_nhds_ne_zero_of_mvpoly_lem_2 hD0 (fun j => eval p (coord j))).and_eventually hmax).exists
  have h1 := mvpoly_poly_le_of_alg_hom_lem_6 hC hX hinj h_step_23817 h_step_44334 (mvpoly_eval_of_poly_lem_4 hUV hs1)
  have h_step_10881 := mvpoly_poly_le_of_alg_hom_lem_5 hC hX sep (fun j => eval p (coord j)) hsep
  have h_step_41613 : ∀ a : MvPolynomial ι ℂ ⧸ P, (minpoly (MvPolynomial (Fin d) ℂ) a).natDegree ≤
      (minpoly (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P sep)).natDegree :=
    fun a => ((hθ a).trans h1).trans (aux_sym_4074.trans h_step_10881)
  have h_step_39653 := mvpoly_ideal_of_poly_lem_2 hC hX sep (fun j => eval p (coord j)) hsep
    (((hθ _).trans h1).trans aux_sym_4074)
  have hint := Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin d) ℂ)
    (Ideal.Quotient.mk P sep)
  have h_step_16576 := minpoly.monic hint
  have hpos := minpoly.natDegree_pos hint
  choose G hG using mvpoly_poly_exists_lem (Ideal.Quotient.mk P sep) h_step_41613
  obtain ⟨pp, qq, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
    (minpoly (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P sep))
    (Polynomial.derivative (minpoly (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P sep)))
    (m := (minpoly (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P sep)).natDegree)
    (n := (minpoly (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P sep)).natDegree - 1) le_rfl
    (Polynomial.natDegree_derivative_le _) (Or.inl hpos.ne')
  set F := minpoly (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P sep) with hF
  set Res := F.resultant (Polynomial.derivative F) F.natDegree (F.natDegree - 1) with h_step_11635
  have h_step_48157 : algebraMap _ (MvPolynomial ι ℂ ⧸ P) Res =
      Polynomial.aeval (Ideal.Quotient.mk P sep) qq *
        Polynomial.aeval (Ideal.Quotient.mk P sep) (Polynomial.derivative F) := by
    have e := congrArg (Polynomial.aeval (Ideal.Quotient.mk P sep)) hpq
    rw [map_add, map_mul, map_mul, hF, minpoly.aeval, zero_mul, zero_add,
      Polynomial.aeval_C] at e
    rw [← e, mul_comm]
  have hnum : ∀ i, algebraMap _ (MvPolynomial ι ℂ ⧸ P) Res * Ideal.Quotient.mk P (X i) =
      Polynomial.aeval (Ideal.Quotient.mk P sep) (qq * G (Ideal.Quotient.mk P (X i))) := by
    intro i
    rw [h_step_48157, mul_assoc, hG, map_mul]
  set h_step_34927 := minpoly (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P h) with h_step_1316
  have hch : algebraMap _ (MvPolynomial ι ℂ ⧸ P) (-h_step_34927.coeff 0) =
      Ideal.Quotient.mk P h * Polynomial.aeval (Ideal.Quotient.mk P h) h_step_34927.divX := by
    have e := congrArg (Polynomial.aeval (Ideal.Quotient.mk P h)) (Polynomial.X_mul_divX_add h_step_34927)
    rw [h_step_1316, minpoly.aeval, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at e
    rw [map_neg]
    linear_combination -e
  have hc0 : eval (fun j => eval p (coord j)) (-h_step_34927.coeff 0) ≠ 0 := by
    intro h0
    have aux_sym_5102 : auxDef_8561 h_step_34927 (fun j => eval p (coord j)) 0 = 0 := by
      rw [map_neg, neg_eq_zero] at h0
      rw [auxDef_8561, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, h0]
    obtain ⟨x, hx, hxt, hx0⟩ := complex_eval_eq_of_mvpoly_lem_4 hC hX hinj h aux_sym_5102
    exact hh x ⟨hx, fun j => congrFun hxt j⟩ hx0
  have h_step_12408 : eval (fun j => eval p (coord j)) Res ≠ 0 := poly_eval_ne_zero_of_mvpoly_lem h_step_16576 h_step_39653
  refine ⟨⟨coord, sep, F, Res * -h_step_34927.coeff 0,
    fun i => qq * G (Ideal.Quotient.mk P (X i)) * Polynomial.C (-h_step_34927.coeff 0)⟩, rfl, rfl,
    ⟨h_step_16576, minpoly.irreducible hint, ?_, hfin.1, hfin.2, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro h0
    change Res * -h_step_34927.coeff 0 = 0 at h0
    have e := congrArg (eval (fun j => eval p (coord j))) h0
    rw [map_mul, RingHom.map_zero] at e
    exact mul_ne_zero h_step_12408 hc0 e
  · intro x hx
    have e := poly_aeval_of_mvpoly_lem_6 hC hX hx F (Ideal.Quotient.mk P sep)
    rw [hF, minpoly.aeval, map_zero, ideal_eval_eq_of_mvpoly_lem] at e
    exact e.symm
  · intro x hx hs
    change eval (fun j => eval x (coord j)) (Res * -h_step_34927.coeff 0) ≠ 0 at hs
    refine ⟨fun h0 => hs ?_, fun i => ?_⟩
    · have e := congrArg (mvpolyIdealRingHomDef_5 hx) hch
      rw [aux_sym_398 hx, map_mul, ideal_eval_eq_of_mvpoly_lem, h0, zero_mul] at e
      rw [map_mul, e, mul_zero]
    · change eval (fun j => eval x (coord j)) (Res * -h_step_34927.coeff 0) * x i =
        auxDef_8561 (qq * G (Ideal.Quotient.mk P (X i)) * Polynomial.C (-h_step_34927.coeff 0))
          (fun j => eval x (coord j)) (eval x sep)
      have e := congrArg (mvpolyIdealRingHomDef_5 hx) (hnum i)
      rw [map_mul, aux_sym_398 hx, ideal_eval_eq_of_mvpoly_lem, eval_X, poly_aeval_of_mvpoly_lem_6 hC hX hx, ideal_eval_eq_of_mvpoly_lem] at e
      rw [eq_of_mvpoly_poly_lem_62, poly_eval_eq_of_mvpoly_lem_2, map_mul, ← e]
      ring
  · intro s y _ hy
    exact complex_eval_eq_of_mvpoly_lem_4 hC hX hinj sep hy
  · intro s hs
    change eval s (Res * -h_step_34927.coeff 0) ≠ 0 at hs
    rw [map_mul] at hs
    exact mvpoly_eval_of_poly_lem_4 (U := pp) (V := qq) (by linear_combination hpq)
      (left_ne_zero_of_mul hs)
  · change eval (fun j => eval p (coord j)) (Res * -h_step_34927.coeff 0) ≠ 0
    rw [map_mul]
    exact mul_ne_zero h_step_12408 hc0

end aux_sym_5167.aux_sym_6953
