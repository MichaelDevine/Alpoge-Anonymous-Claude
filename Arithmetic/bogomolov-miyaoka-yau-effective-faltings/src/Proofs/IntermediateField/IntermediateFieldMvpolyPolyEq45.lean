import Proofs.Galois.GaloisIntermediateFieldNumberField23

noncomputable section

namespace aux_sym_5167.aux_sym_7962.Cone.IntermediateFieldMvpolyNs59
open MvPolynomial Module aux_sym_5167.V.aux_sym_7037 AuxNs2938

private theorem aeval_of_mvpoly_lem_11 {σ A B : Type*} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B]
    (f : A →+* B) (y : σ → A) (H : MvPolynomial σ ℤ) : f (aeval y H) = aeval (f ∘ y) H := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

private def mvpolyPolyOptionDef {n : ℕ} {R : Type*} [CommRing R] (H : MvPolynomial (Option (Fin n)) ℤ) (u : Fin n → R) :
    Polynomial R :=
  aeval (fun o : Option (Fin n) => o.elim Polynomial.X fun l => Polynomial.C (u l)) H

private theorem option_aeval_eq_of_mvpoly_lem_13 {n : ℕ} {R : Type*} [CommRing R] (H : MvPolynomial (Option (Fin n)) ℤ)
    (u : Fin n → R) (y : R) : (mvpolyPolyOptionDef H u).eval y = aeval (fun o : Option (Fin n) => o.elim y u) H := by
  rw [mvpolyPolyOptionDef, ← Polynomial.coe_evalRingHom, aeval_of_mvpoly_lem_11]
  congr 2
  funext o
  cases o <;> simp

private theorem eq_of_mvpoly_ring_hom_lem_8 {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (H : MvPolynomial (Option (Fin n)) ℤ)
    (u : Fin n → R) (f : R →+* S) : (mvpolyPolyOptionDef H u).map f = mvpolyPolyOptionDef H (f ∘ u) := by
  rw [mvpolyPolyOptionDef, ← Polynomial.coe_mapRingHom, aeval_of_mvpoly_lem_11]
  congr 2
  funext o
  cases o <;> simp

private theorem aeval_eq_of_mvpoly_option_lem_5 {n : ℕ} {R : Type*} [CommRing R] (H : MvPolynomial (Option (Fin n)) ℤ)
    (u : Fin n → R) : mvpolyPolyOptionDef H u = (optionEquivLeft ℤ (Fin n) H).map (aeval u).toRingHom := by
  rw [optionEquivLeft_apply, ← Polynomial.coe_mapRingHom, aeval_of_mvpoly_lem_11]
  unfold mvpolyPolyOptionDef
  congr 2
  funext o
  cases o <;> simp

private theorem ne_zero_of_mvpoly_option_lem_8 {n : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (H : MvPolynomial (Option (Fin n)) ℤ) (u : Fin n → R) (hu : AlgebraicIndependent ℚ u) (hH : H ≠ 0) :
    mvpolyPolyOptionDef H u ≠ 0 := by
  intro h0
  apply hH
  apply (optionEquivLeft ℤ (Fin n)).injective
  rw [map_zero]
  ext k : 1
  have hk := congrArg (fun p : Polynomial R => p.coeff k) ((aeval_eq_of_mvpoly_option_lem_5 H u).symm.trans h0)
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hk
  rw [Polynomial.coeff_zero]
  have h1 : aeval u (MvPolynomial.map (algebraMap ℤ ℚ) ((optionEquivLeft ℤ (Fin n) H).coeff k)) =
      aeval u (0 : MvPolynomial (Fin n) ℚ) := by
    rw [aeval_map_algebraMap, hk, map_zero]
  exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [hu h1, map_zero])

private theorem iff_of_ring_hom_lem_31 {ι A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Injective f) (y : ι → A) (x : A) (g : ℕ) : aux_sym_9536 g (f ∘ y) (f x) ↔ aux_sym_9536 g y x := by
  have he : (fun o : Option ι => o.elim (f x) (f ∘ y)) = f ∘ fun o : Option ι => o.elim x y := by
    funext o; cases o <;> rfl
  unfold aux_sym_9536 aux_sym_6190
  simp only [he, ← aeval_of_mvpoly_lem_11, map_eq_zero_iff f hf]

private theorem aux_lem_13324 {ι K : Type} [CommRing K] [Nontrivial K] (y : ι → K) (l : ι) {g : ℕ}
    (hg : 1 ≤ g) : aux_sym_9536 g y (y l) := by
  classical
  refine ⟨X none - X (some l), ?_, ⟨?_, ?_⟩, by simp⟩
  · intro h
    have := congrArg (fun p : MvPolynomial (Option ι) ℤ => p.coeff (Finsupp.single none 1)) h
    simp [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff] at this
  · exact (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le) |>.trans hg
  · have hsub : (X none - X (some l) : MvPolynomial (Option ι) ℤ).support ⊆
        {Finsupp.single none 1, Finsupp.single (some l) 1} := by
      intro m hm
      have := support_sub (Option ι) (X none : MvPolynomial (Option ι) ℤ) (X (some l)) hm
      simp only [support_X, Finset.mem_union, Finset.mem_singleton] at this
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    calc ∑ a ∈ (X none - X (some l) : MvPolynomial (Option ι) ℤ).support, ((X none - X (some l) :
          MvPolynomial (Option ι) ℤ).coeff a).natAbs
        ≤ ∑ a ∈ ({Finsupp.single none 1, Finsupp.single (some l) 1} : Finset (Option ι →₀ ℕ)),
          ((X none - X (some l) : MvPolynomial (Option ι) ℤ).coeff a).natAbs :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      _ = 2 := by
          rw [Finset.sum_pair (by simp [Finsupp.single_eq_single_iff])]
          simp [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff]
      _ ≤ 2 ^ g := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg

private theorem aux_eq_lem_2756 {F E : Type*} [Field F] [Field E] [Algebra F E] (S : Set E) :
    IntermediateField.adjoin F (Subtype.val ⁻¹' S : Set (IntermediateField.adjoin F S)) = ⊤ := by
  apply IntermediateField.map_injective (IntermediateField.adjoin F S).val
  rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro hx; exact ⟨⟨x, IntermediateField.subset_adjoin F S hx⟩, hx, rfl⟩

theorem intermediate_field_ring_hom_le_lem (G : ℕ → ℕ) (hC : auxDef_3752 G) (s n : ℕ) (hns : n ≤ s) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (τ : Fin n → K), IsTranscendenceBasis ℚ τ ∧
      (⊤ : IntermediateField ℚ K).FG ∧ ∃ (r : ℕ) (w : Fin r → K), r ≤ G s ∧ (∀ i, aux_sym_9536 s τ (w i)) ∧
        (∀ a, aux_sym_9536 s τ a → ∃ i, w i = a) ∧ gen w = ⊤ ∧
        ∀ (L : Type) [Field L] (ρ : K →+* L) (x : L), aux_sym_9536 s (ρ ∘ τ) x → ∃ a, aux_sym_9536 s τ a ∧ ρ a = x := by
  classical
  let Ω := AlgebraicClosure (FractionRing (MvPolynomial (Fin n) ℚ))
  let h_step_39212 : Fin n → Ω := algebraMap (FractionRing (MvPolynomial (Fin n) ℚ)) Ω ∘
    (algebraMap (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)) ∘ X)
  have t1 := IsScalarTower.of_algebraMap_eq' (R := ℚ) (S := MvPolynomial (Fin n) ℚ)
    (A := FractionRing (MvPolynomial (Fin n) ℚ)) (RingHom.ext_rat _ _)
  have t2 := IsScalarTower.of_algebraMap_eq' (R := ℚ) (S := FractionRing (MvPolynomial (Fin n) ℚ)) (A := Ω)
    (RingHom.ext_rat _ _)
  have : Algebra.IsAlgebraic (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors (MvPolynomial (Fin n) ℚ))
  have h_step_1572 : IsTranscendenceBasis ℚ h_step_39212 :=
    ((IsTranscendenceBasis.mvPolynomial (Fin n) ℚ).algebraMap_comp
      (A := FractionRing (MvPolynomial (Fin n) ℚ))).algebraMap_comp
  let h_step_5147 : AuxNs1828 := { K := Ω, τ := Fin n, y := h_step_39212, indep := h_step_1572.1 }
  have h_step_42508 : {f : Ω | aux_sym_9536 s h_step_39212 f}.Finite := (hC h_step_5147 s (by simpa [h_step_5147] using hns)).1
  set W : Set Ω := {f : Ω | aux_sym_9536 s h_step_39212 f} with hW
  let aux_sym_9700 : IntermediateField ℚ Ω := IntermediateField.adjoin ℚ W
  have aux_sym_8195 : ∀ l, h_step_39212 l ∈ W := fun l => aux_lem_13324 h_step_39212 l (le_trans (Nat.one_le_iff_ne_zero.2
    (Nat.pos_iff_ne_zero.1 (lt_of_le_of_lt (Nat.zero_le _) l.isLt))) hns)
  let τ : Fin n → aux_sym_9700 := fun l => ⟨h_step_39212 l, IntermediateField.subset_adjoin ℚ W (aux_sym_8195 l)⟩
  have hinj : Function.Injective (aux_sym_9700.val : aux_sym_9700 →+* Ω) := aux_sym_9700.val.injective
  have hbasis : IsTranscendenceBasis ℚ τ := IsTranscendenceBasis.of_comp aux_sym_9700.val aux_sym_9700.val.injective h_step_1572
  have hsize : ∀ a : aux_sym_9700, aux_sym_9536 s τ a ↔ (a : Ω) ∈ W := fun a =>
    (iff_of_ring_hom_lem_31 (aux_sym_9700.val : aux_sym_9700 →+* Ω) hinj τ a s).symm
  have hfg : (⊤ : IntermediateField ℚ aux_sym_9700).FG := IntermediateField.fg_def.2
    ⟨Subtype.val ⁻¹' W, h_step_42508.preimage Subtype.val_injective.injOn, aux_eq_lem_2756 W⟩
  let aux_sym_10372 : AuxNs1828 := { K := aux_sym_9700, τ := Fin n, y := τ, indep := hbasis.1 }
  obtain ⟨h_step_49586, h_step_38970⟩ := hC aux_sym_10372 s (by simpa [aux_sym_10372] using hns)
  set aux_sym_1217 : Set aux_sym_9700 := {f : aux_sym_9700 | aux_sym_9536 s τ f} with h_step_6311
  have h_step_7555 : aux_sym_1217 = Subtype.val ⁻¹' W := by ext a; exact hsize a
  let T := h_step_49586.toFinset
  refine ⟨aux_sym_9700, inferInstance, inferInstance, τ, hbasis, hfg, T.card, fun i => (T.equivFin.symm i : aux_sym_9700), ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ h_step_49586]; exact h_step_38970
  · intro i
    exact (h_step_49586.mem_toFinset).1 (T.equivFin.symm i).2
  · intro a ha
    exact ⟨T.equivFin ⟨a, h_step_49586.mem_toFinset.2 ha⟩, by simp⟩
  · have hrange : Set.range (fun i => (T.equivFin.symm i : aux_sym_9700)) = Subtype.val ⁻¹' W := by
      rw [← h_step_7555]
      ext a
      constructor
      · rintro ⟨i, rfl⟩; exact (h_step_49586.mem_toFinset).1 (T.equivFin.symm i).2
      · intro ha; exact ⟨T.equivFin ⟨a, h_step_49586.mem_toFinset.2 ha⟩, by simp⟩
    show IntermediateField.adjoin ℚ _ = ⊤
    rw [hrange]
    exact aux_eq_lem_2756 W
  · intro L _ ρ x hx
    obtain ⟨H, h_step_8519, h_step_53716, h_step_39941⟩ := hx
    have hp0 : mvpolyPolyOptionDef H τ ≠ 0 := ne_zero_of_mvpoly_option_lem_8 H τ hbasis.1 h_step_8519
    have h_step_1560 : ∀ y ∈ ((mvpolyPolyOptionDef H τ).map (aux_sym_9700.val : aux_sym_9700 →+* Ω)).roots, y ∈ (aux_sym_9700.val : aux_sym_9700 →+* Ω).range := by
      intro y hy
      rw [Polynomial.mem_roots (Polynomial.map_ne_zero hp0), Polynomial.IsRoot, eq_of_mvpoly_ring_hom_lem_8, option_aeval_eq_of_mvpoly_lem_13] at hy
      exact ⟨⟨y, IntermediateField.subset_adjoin ℚ W ⟨H, h_step_8519, h_step_53716, hy⟩⟩, rfl⟩
    have hcard : Multiset.card (mvpolyPolyOptionDef H τ).roots = (mvpolyPolyOptionDef H τ).natDegree := by
      have h1 := Polynomial.filter_roots_map_range_eq_map_roots (f := (aux_sym_9700.val : aux_sym_9700 →+* Ω)) hinj (mvpolyPolyOptionDef H τ)
      rw [Multiset.filter_eq_self.2 h_step_1560] at h1
      rw [← Multiset.card_map (aux_sym_9700.val : aux_sym_9700 →+* Ω), ← h1,
        IsAlgClosed.card_roots_map_eq_natDegree_of_injective _ hinj]
    have h_step_22640 : (mvpolyPolyOptionDef H τ).map ρ ≠ 0 := Polynomial.map_ne_zero hp0
    have heq : (mvpolyPolyOptionDef H τ).roots.map ρ = ((mvpolyPolyOptionDef H τ).map ρ).roots :=
      Multiset.eq_of_le_of_card_le (Polynomial.map_roots_le h_step_22640) (by
        rw [Multiset.card_map, hcard]
        exact (Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)
    have hxr : x ∈ ((mvpolyPolyOptionDef H τ).map ρ).roots := by
      rw [Polynomial.mem_roots h_step_22640, Polynomial.IsRoot, eq_of_mvpoly_ring_hom_lem_8, option_aeval_eq_of_mvpoly_lem_13]
      exact h_step_39941
    rw [← heq, Multiset.mem_map] at hxr
    obtain ⟨a, ha, rfl⟩ := hxr
    refine ⟨a, ⟨H, h_step_8519, h_step_53716, ?_⟩, rfl⟩
    rw [Polynomial.mem_roots hp0, Polynomial.IsRoot, option_aeval_eq_of_mvpoly_lem_13] at ha
    exact ha

end aux_sym_5167.aux_sym_7962.Cone.IntermediateFieldMvpolyNs59
