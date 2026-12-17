import Proofs.General.AuxDefs43

noncomputable section

open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204

private theorem eq_of_ring_hom_lem_452 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ} (C : AuxStruct209 R g)
    (ρ : R →+* R') (σ : R' →+* R'') : (C.map ρ).map σ = C.map (σ.comp ρ) := by
  show AuxStruct209.mk _ _ = AuxStruct209.mk _ _
  congr 1

private theorem of_ring_hom_lem_172 {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (ρ : R →+* R')
    (h : IsUnit (small g : R)) : IsUnit (small g : R') := by
  simpa using h.map ρ

private theorem finset_card_eq_lem_39 {R : Type} [CommRing R] {g : ℕ} {D : AuxStruct209 R g} (hD : D.AuxNs91) :
    D.aux_sym_7455 ∈ (Finset.range (2 * g)).powerset.filter (fun S => S.card = g) := by
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun i hi => Finset.mem_range.2 (hD.range i hi).2, hD.card⟩

theorem aux_lem_30972 : auxDef_3768 := by
  classical
  intro h_step_46198 aux_sym_9614 h_step_10557 h_step_50854 h_step_37681 R K _ _ _ _ _ g C hg h_step_41736 hC
  have aux_sym_1515 : ∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), (C.map ρ).AuxNs91 := fun R' _ ρ =>
    ((h_step_46198.aux_sym_9134 R g C hC).2.2.2.2.2.1 R' ρ).1
  choose P m h_step_1237 using fun S : Finset ℕ => h_step_10557 R g C S hg h_step_41736 hC
  have h_step_43146 : ∀ S : Finset ℕ, ∀ b b' : Fin (2 * g) → DualNumber K, (∀ i, (b i).fst = (b' i).fst) →
      IsUnit (MvPolynomial.aeval b (m S)) →
      (∀ i, MvPolynomial.aeval b (P S i) = 0 ∧ MvPolynomial.aeval b' (P S i) = 0) → b = b' := by
    intro S b b' hfst hu hP
    have h_step_29757 : ∀ p : MvPolynomial (Fin (2 * g)) R,
        (MvPolynomial.aeval b p).fst = (MvPolynomial.aeval b' p).fst := by
      intro p
      have e := fun c : Fin (2 * g) → DualNumber K =>
        MvPolynomial.comp_aeval_apply c (TrivSqZeroExt.fstHom R K K) p
      simp only [TrivSqZeroExt.fstHom_apply] at e
      rw [e b, e b']
      simp only [hfst]
    have hu' : IsUnit (MvPolynomial.aeval b' (m S)) := by
      rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, ← h_step_29757]
      exact TrivSqZeroExt.isUnit_iff_isUnit_fst.1 hu
    obtain ⟨C₁, h₁⟩ := (h_step_1237 S (DualNumber K) (algebraMap R (DualNumber K)) b).2 ⟨hu, fun i => (hP i).1⟩
    obtain ⟨C₂, h₂⟩ := (h_step_1237 S (DualNumber K) (algebraMap R (DualNumber K)) b').2 ⟨hu', fun i => (hP i).2⟩
    refine h_step_50854 (DualNumber K) g (C.map (algebraMap R (DualNumber K))) C₁ C₂ S (Ideal.span {DualNumber.eps}) b b'
      hg (of_ring_hom_lem_172 (algebraMap R (DualNumber K)) h_step_41736) (aux_sym_1515 _ (algebraMap R (DualNumber K))) ?_ ?_ h₁ h₂
    · rw [Ideal.span_singleton_pow, pow_two, DualNumber.eps_mul_eps]
      simp
    · intro h
      rw [Ideal.mem_span_singleton']
      refine ⟨TrivSqZeroExt.inl (b h - b' h).snd, ?_⟩
      ext <;> simp [hfst h]
  choose Z T aux_sym_5944 hT using fun S => h_step_37681 R K (Fin (2 * g)) (Fin (4 * g)) (P S) (m S) (h_step_43146 S)
  set cells := (Finset.range (2 * g)).powerset.filter (fun S => S.card = g) with h_step_29410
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
  set aux_sym_10572 := C.map (algebraMap R R') with aux_sym_8794
  have h_step_2799 : ∀ S ∈ cells, ∀ z : Fin (2 * g) → R', (fun i => (z i : K)) ∈ Z S → ∃ C', aux_sym_10572.AuxNs6072 S z C' := by
    intro S hS z hz
    obtain ⟨aux_sym_8036, hP0⟩ := (aux_sym_5944 S _).1 hz
    have key : ∀ p : MvPolynomial (Fin (2 * g)) R,
        ((p.eval₂ (algebraMap R R') z : R') : K) = MvPolynomial.aeval (fun i => (z i : K)) p := fun p =>
      MvPolynomial.comp_aeval_apply z R'.val p
    refine (h_step_1237 S R' (algebraMap R R') z).2 ⟨?_, fun i => Subtype.val_injective ?_⟩
    · refine IsUnit.of_mul_eq_one ⟨_, (hmem S hS _ hz).2⟩ (Subtype.val_injective ?_)
      rw [Subalgebra.coe_mul, key, Subalgebra.coe_one]
      exact mul_inv_cancel₀ aux_sym_8036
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
  choose D hD using fun a : ι => h_step_2799 a.1.1 a.1.2 a.2.1 a.2.2
  let e := Finite.equivFin ι
  refine ⟨Nat.card ι, fun k => D (e.symm k), fun k => ⟨(e.symm k).2.1, ?_⟩, ?_⟩
  · rw [(hD (e.symm k)).1.2.2.1]
    exact hD (e.symm k)
  · intro L _ ρ S b D' hD'
    rw [eq_of_ring_hom_lem_452] at hD'
    have hS : S ∈ cells := by
      have h := finset_card_eq_lem_39 hD'.1.2.1
      rwa [hD'.1.2.2.1] at h
    obtain ⟨hu, hP⟩ := (h_step_1237 S L (ρ.comp (algebraMap R R')) b).1 ⟨D', hD'⟩
    obtain ⟨z, hz, rfl⟩ := hT S R' (hTS S hS) L ρ b hu.ne_zero hP
    let a : ι := ⟨⟨S, hS⟩, ⟨z, hz⟩⟩
    refine ⟨e a, ?_⟩
    simp only [Equiv.symm_apply_apply]
    have h1 := ((aux_sym_9614 R' g aux_sym_10572 hg (of_ring_hom_lem_172 (algebraMap R R') h_step_41736) (aux_sym_1515 R' _)).1 S z (D a) (hD a).1).2.2 L ρ
    rw [aux_sym_8794, eq_of_ring_hom_lem_452] at h1
    exact ((aux_sym_9614 L g (C.map (ρ.comp (algebraMap R R'))) hg (of_ring_hom_lem_172 (ρ.comp (algebraMap R R')) h_step_41736) (aux_sym_1515 L _)).1 S (ρ ∘ z) _
      h1).2.1 D' hD'.1

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204
