import Proofs.CoreArithmetic.PolynomialRingsNs50WittSubspaceNs56

noncomputable section

open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50

private theorem core_arithmetic_eq_lem_25308 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ} (C : CoreArithmeticNs2430 R g)
    (ρ : R →+* R') (σ : R' →+* R'') : (C.map ρ).map σ = C.map (σ.comp ρ) := by
  show CoreArithmeticNs2430.mk _ _ = CoreArithmeticNs2430.mk _ _
  congr 1

private theorem polynomial_rings_prop_lem_1598 {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (ρ : R →+* R')
    (h : IsUnit (small g : R)) : IsUnit (small g : R') := by
  simpa using h.map ρ

private theorem card_mem_lem_54 {R : Type} [CommRing R] {g : ℕ} {D : CoreArithmeticNs2430 R g} (hD : D.CoreArithmeticModelNs) :
    D.card_le_of_prime_lem_16 ∈ (Finset.range (2 * g)).powerset.filter (fun S => S.card = g) := by
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun i hi => Finset.mem_range.2 (hD.range i hi).2, hD.card⟩

theorem polynomial_rings_eq_lem_6896 : IsCoreArithmeticEqPred780 := by
  classical
  intro h_step_hyp_52186 val_fld_5846 h_step_hyp_11990 h_step_hyp_57458 h_step_hyp_42678 R K _ _ _ _ _ g C hg h_step_hyp_47216 hC
  have zmodDef_48 : ∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), (C.map ρ).CoreArithmeticModelNs := fun R' _ ρ =>
    ((h_step_hyp_52186.val_fld_5560 R g C hC).2.2.2.2.2.1 R' ρ).1
  choose P m h_step_hyp_1450 using fun S : Finset ℕ => h_step_hyp_11990 R g C S hg h_step_hyp_47216 hC
  have h_step_hyp_48748 : ∀ S : Finset ℕ, ∀ b b' : Fin (2 * g) → DualNumber K, (∀ i, (b i).fst = (b' i).fst) →
      IsUnit (MvPolynomial.aeval b (m S)) →
      (∀ i, MvPolynomial.aeval b (P S i) = 0 ∧ MvPolynomial.aeval b' (P S i) = 0) → b = b' := by
    intro S b b' hfst hu hP
    have h_step_hyp_33784 : ∀ p : MvPolynomial (Fin (2 * g)) R,
        (MvPolynomial.aeval b p).fst = (MvPolynomial.aeval b' p).fst := by
      intro p
      have e := fun c : Fin (2 * g) → DualNumber K =>
        MvPolynomial.comp_aeval_apply c (TrivSqZeroExt.fstHom R K K) p
      simp only [TrivSqZeroExt.fstHom_apply] at e
      rw [e b, e b']
      simp only [hfst]
    have hu' : IsUnit (MvPolynomial.aeval b' (m S)) := by
      rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, ← h_step_hyp_33784]
      exact TrivSqZeroExt.isUnit_iff_isUnit_fst.1 hu
    obtain ⟨C₁, h₁⟩ := (h_step_hyp_1450 S (DualNumber K) (algebraMap R (DualNumber K)) b).2 ⟨hu, fun i => (hP i).1⟩
    obtain ⟨C₂, h₂⟩ := (h_step_hyp_1450 S (DualNumber K) (algebraMap R (DualNumber K)) b').2 ⟨hu', fun i => (hP i).2⟩
    refine h_step_hyp_57458 (DualNumber K) g (C.map (algebraMap R (DualNumber K))) C₁ C₂ S (Ideal.span {DualNumber.eps}) b b'
      hg (polynomial_rings_prop_lem_1598 (algebraMap R (DualNumber K)) h_step_hyp_47216) (zmodDef_48 _ (algebraMap R (DualNumber K))) ?_ ?_ h₁ h₂
    · rw [Ideal.span_singleton_pow, pow_two, DualNumber.eps_mul_eps]
      simp
    · intro h
      rw [Ideal.mem_span_singleton']
      refine ⟨TrivSqZeroExt.inl (b h - b' h).snd, ?_⟩
      ext <;> simp [hfst h]
  choose Z T IsConvexMeasureExistsPred82 hT using fun S => h_step_hyp_42678 R K (Fin (2 * g)) (Fin (4 * g)) (P S) (m S) (h_step_hyp_48748 S)
  set cells := (Finset.range (2 * g)).powerset.filter (fun S => S.card = g) with h_step_hyp_33396
  refine ⟨cells.biUnion (fun S => T S ∪ (Z S).biUnion
    (fun z => Finset.univ.image z ∪ {(MvPolynomial.aeval z (m S))⁻¹})), fun R' hR' => ?_⟩
  have hTS : ∀ S ∈ cells, (T S : Set K) ⊆ R' := fun S hS x hx =>
    hR' (Finset.mem_biUnion.2 ⟨S, hS, Finset.mem_union_left _ hx⟩)
  have hmem : ∀ S ∈ cells, ∀ z ∈ Z S, (∀ i, z i ∈ R') ∧ (MvPolynomial.aeval z (m S))⁻¹ ∈ R' := by
    intro S hS z hz
    refine ⟨fun i => hR' (Finset.mem_biUnion.2 ⟨S, hS, Finset.mem_union_right _ (Finset.mem_biUnion.2
      ⟨z, hz, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩)⟩), hR'
      (Finset.mem_biUnion.2 ⟨S, hS, Finset.mem_union_right _ (Finset.mem_biUnion.2
      ⟨z, hz, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩)⟩)⟩
  set CoreArithmeticNs3844 := C.map (algebraMap R R') with zmodDef_324
  have h_exists_hyp_20 : ∀ S ∈ cells, ∀ z : Fin (2 * g) → R', (fun i => (z i : K)) ∈ Z S → ∃ C', CoreArithmeticNs3844.CoreArithmeticNs3540 S z C' := by
    intro S hS z hz
    obtain ⟨coeff_ne_zero_of_val_lem, hP0⟩ := (IsConvexMeasureExistsPred82 S _).1 hz
    have key : ∀ p : MvPolynomial (Fin (2 * g)) R,
        ((p.eval₂ (algebraMap R R') z : R') : K) = MvPolynomial.aeval (fun i => (z i : K)) p := fun p =>
      MvPolynomial.comp_aeval_apply z R'.val p
    refine (h_step_hyp_1450 S R' (algebraMap R R') z).2 ⟨?_, fun i => Subtype.val_injective ?_⟩
    · refine IsUnit.of_mul_eq_one ⟨_, (hmem S hS _ hz).2⟩ (Subtype.val_injective ?_)
      rw [Subalgebra.coe_mul, key, Subalgebra.coe_one]
      exact mul_inv_cancel₀ coeff_ne_zero_of_val_lem
    · rw [key, hP0 i]
      simp
  let ι := Σ S : cells, {z : Fin (2 * g) → R' // (fun i => (z i : K)) ∈ Z S.1}
  have : ∀ S : cells, Finite {z : Fin (2 * g) → R' // (fun i => (z i : K)) ∈ Z S.1} := fun S =>
    Finite.of_injective (fun z => (⟨_, z.2⟩ : Z S.1)) (by
      intro z z' h
      apply Subtype.ext
      funext i
      exact Subtype.ext (congrFun (congrArg Subtype.val h) i))
  have : Finite ι := inferInstance
  choose D hD using fun a : ι => h_exists_hyp_20 a.1.1 a.1.2 a.2.1 a.2.2
  let e := Finite.equivFin ι
  refine ⟨Nat.card ι, fun k => D (e.symm k), fun k => ⟨(e.symm k).2.1, ?_⟩, ?_⟩
  · rw [(hD (e.symm k)).1.2.2.1]
    exact hD (e.symm k)
  · intro L _ ρ S b D' hD'
    rw [core_arithmetic_eq_lem_25308] at hD'
    have hS : S ∈ cells := by
      have h := card_mem_lem_54 hD'.1.2.1
      rwa [hD'.1.2.2.1] at h
    obtain ⟨hu, hP⟩ := (h_step_hyp_1450 S L (ρ.comp (algebraMap R R')) b).1 ⟨D', hD'⟩
    obtain ⟨z, hz, rfl⟩ := hT S R' (hTS S hS) L ρ b hu.ne_zero hP
    let a : ι := ⟨⟨S, hS⟩, ⟨z, hz⟩⟩
    refine ⟨e a, ?_⟩
    simp only [Equiv.symm_apply_apply]
    have h1 := ((val_fld_5846 R' g CoreArithmeticNs3844 hg (polynomial_rings_prop_lem_1598 (algebraMap R R') h_step_hyp_47216) (zmodDef_48 R' _)).1 S z (D a) (hD a).1).2.2 L ρ
    rw [zmodDef_324, core_arithmetic_eq_lem_25308] at h1
    exact ((val_fld_5846 L g (C.map (ρ.comp (algebraMap R R'))) hg (polynomial_rings_prop_lem_1598 (ρ.comp (algebraMap R R')) h_step_hyp_47216) (zmodDef_48 L _)).1 S (ρ ∘ z) _
      h1).2.1 D' hD'.1

end Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50
