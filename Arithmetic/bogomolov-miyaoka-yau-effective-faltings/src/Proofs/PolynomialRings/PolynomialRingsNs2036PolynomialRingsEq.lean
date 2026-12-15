import Proofs.ArtinGalois.ConePlace

noncomputable section

namespace Arithmetic2.MilnorWood.Cone.PolynomialRingsNs2036
open MvPolynomial Module Arithmetic2.V.EffectiveForm PolynomialRingsNs966

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_142 {σ A B : Type*} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B]
    (f : A →+* B) (y : σ → A) (H : MvPolynomial σ ℤ) : f (aeval y H) = aeval (f ∘ y) H := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

private def polyMvpolyPolyDef {n : ℕ} {R : Type*} [CommRing R] (H : MvPolynomial (Option (Fin n)) ℤ) (u : Fin n → R) :
    Polynomial R :=
  aeval (fun o : Option (Fin n) => o.elim Polynomial.X fun l => Polynomial.C (u l)) H

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1168 {n : ℕ} {R : Type*} [CommRing R] (H : MvPolynomial (Option (Fin n)) ℤ)
    (u : Fin n → R) (y : R) : (polyMvpolyPolyDef H u).eval y = aeval (fun o : Option (Fin n) => o.elim y u) H := by
  rw [polyMvpolyPolyDef, ← Polynomial.coe_evalRingHom, polynomial_rings_eq_of_mvpoly_poly_lem_142]
  congr 2
  funext o
  cases o <;> simp

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_122 {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (H : MvPolynomial (Option (Fin n)) ℤ)
    (u : Fin n → R) (f : R →+* S) : (polyMvpolyPolyDef H u).map f = polyMvpolyPolyDef H (f ∘ u) := by
  rw [polyMvpolyPolyDef, ← Polynomial.coe_mapRingHom, polynomial_rings_eq_of_mvpoly_poly_lem_142]
  congr 2
  funext o
  cases o <;> simp

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_588 {n : ℕ} {R : Type*} [CommRing R] (H : MvPolynomial (Option (Fin n)) ℤ)
    (u : Fin n → R) : polyMvpolyPolyDef H u = (optionEquivLeft ℤ (Fin n) H).map (aeval u).toRingHom := by
  rw [optionEquivLeft_apply, ← Polynomial.coe_mapRingHom, polynomial_rings_eq_of_mvpoly_poly_lem_142]
  unfold polyMvpolyPolyDef
  congr 2
  funext o
  cases o <;> simp

private theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_92 {n : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (H : MvPolynomial (Option (Fin n)) ℤ) (u : Fin n → R) (hu : AlgebraicIndependent ℚ u) (hH : H ≠ 0) :
    polyMvpolyPolyDef H u ≠ 0 := by
  intro h0
  apply hH
  apply (optionEquivLeft ℤ (Fin n)).injective
  rw [map_zero]
  ext k : 1
  have hk := congrArg (fun p : Polynomial R => p.coeff k) ((polynomial_rings_eq_of_mvpoly_poly_lem_588 H u).symm.trans h0)
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hk
  rw [Polynomial.coeff_zero]
  have h1 : aeval u (MvPolynomial.map (algebraMap ℤ ℚ) ((optionEquivLeft ℤ (Fin n) H).coeff k)) =
      aeval u (0 : MvPolynomial (Fin n) ℚ) := by
    rw [aeval_map_algebraMap, hk, map_zero]
  exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [hu h1, map_zero])

private theorem matrix_linear_iff_of_inj_lem_10 {ι A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Injective f) (y : ι → A) (x : A) (g : ℕ) : AlgOfSize g (f ∘ y) (f x) ↔ AlgOfSize g y x := by
  have he : (fun o : Option ι => o.elim (f x) (f ∘ y)) = f ∘ fun o : Option ι => o.elim x y := by
    funext o; cases o <;> rfl
  unfold AlgOfSize Exceptional
  simp only [he, ← polynomial_rings_eq_of_mvpoly_poly_lem_142, map_eq_zero_iff f hf]

private theorem mvpoly_poly_ne_lem_8 {ι K : Type} [CommRing K] [Nontrivial K] (y : ι → K) (l : ι) {g : ℕ}
    (hg : 1 ≤ g) : AlgOfSize g y (y l) := by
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

private theorem artin_galois_eq_lem_1584 {F E : Type*} [Field F] [Field E] [Algebra F E] (S : Set E) :
    IntermediateField.adjoin F (Subtype.val ⁻¹' S : Set (IntermediateField.adjoin F S)) = ⊤ := by
  apply IntermediateField.map_injective (IntermediateField.adjoin F S).val
  rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro hx; exact ⟨⟨x, IntermediateField.subset_adjoin F S hx⟩, hx, rfl⟩

theorem PolynomialRingsStruct102 (G : ℕ → ℕ) (hC : NcardAbsStruct10 G) (s n : ℕ) (hns : n ≤ s) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (τ : Fin n → K), IsTranscendenceBasis ℚ τ ∧
      (⊤ : IntermediateField ℚ K).FG ∧ ∃ (r : ℕ) (w : Fin r → K), r ≤ G s ∧ (∀ i, AlgOfSize s τ (w i)) ∧
        (∀ a, AlgOfSize s τ a → ∃ i, w i = a) ∧ gen w = ⊤ ∧
        ∀ (L : Type) [Field L] (ρ : K →+* L) (x : L), AlgOfSize s (ρ ∘ τ) x → ∃ a, AlgOfSize s τ a ∧ ρ a = x := by
  classical
  let Ω := AlgebraicClosure (FractionRing (MvPolynomial (Fin n) ℚ))
  let h_step_hyp_44388 : Fin n → Ω := algebraMap (FractionRing (MvPolynomial (Fin n) ℚ)) Ω ∘
    (algebraMap (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)) ∘ X)
  have t1 := IsScalarTower.of_algebraMap_eq' (R := ℚ) (S := MvPolynomial (Fin n) ℚ)
    (A := FractionRing (MvPolynomial (Fin n) ℚ)) (RingHom.ext_rat _ _)
  have t2 := IsScalarTower.of_algebraMap_eq' (R := ℚ) (S := FractionRing (MvPolynomial (Fin n) ℚ)) (A := Ω)
    (RingHom.ext_rat _ _)
  have : Algebra.IsAlgebraic (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors (MvPolynomial (Fin n) ℚ))
  have h_step_hyp_1810 : IsTranscendenceBasis ℚ h_step_hyp_44388 :=
    ((IsTranscendenceBasis.mvPolynomial (Fin n) ℚ).algebraMap_comp
      (A := FractionRing (MvPolynomial (Fin n) ℚ))).algebraMap_comp
  let h_step_hyp_5868 : ArtinGaloisNs758 := { K := Ω, τ := Fin n, y := h_step_hyp_44388, indep := h_step_hyp_1810.1 }
  have h_finrank_hyp_50 : {f : Ω | AlgOfSize s h_step_hyp_44388 f}.Finite := (hC h_step_hyp_5868 s (by simpa [h_step_hyp_5868] using hns)).1
  set W : Set Ω := {f : Ω | AlgOfSize s h_step_hyp_44388 f} with hW
  let MvpolyPolyStruct378 : IntermediateField ℚ Ω := IntermediateField.adjoin ℚ W
  have prop_fld_1744 : ∀ l, h_step_hyp_44388 l ∈ W := fun l => mvpoly_poly_ne_lem_8 h_step_hyp_44388 l (le_trans (Nat.one_le_iff_ne_zero.2
    (Nat.pos_iff_ne_zero.1 (lt_of_le_of_lt (Nat.zero_le _) l.isLt))) hns)
  let τ : Fin n → MvpolyPolyStruct378 := fun l => ⟨h_step_hyp_44388 l, IntermediateField.subset_adjoin ℚ W (prop_fld_1744 l)⟩
  have hinj : Function.Injective (MvpolyPolyStruct378.val : MvpolyPolyStruct378 →+* Ω) := MvpolyPolyStruct378.val.injective
  have hbasis : IsTranscendenceBasis ℚ τ := IsTranscendenceBasis.of_comp MvpolyPolyStruct378.val MvpolyPolyStruct378.val.injective h_step_hyp_1810
  have hsize : ∀ a : MvpolyPolyStruct378, AlgOfSize s τ a ↔ (a : Ω) ∈ W := fun a =>
    (matrix_linear_iff_of_inj_lem_10 (MvpolyPolyStruct378.val : MvpolyPolyStruct378 →+* Ω) hinj τ a s).symm
  have hfg : (⊤ : IntermediateField ℚ MvpolyPolyStruct378).FG := IntermediateField.fg_def.2
    ⟨Subtype.val ⁻¹' W, h_finrank_hyp_50.preimage Subtype.val_injective.injOn, artin_galois_eq_lem_1584 W⟩
  let matrixDef_876 : ArtinGaloisNs758 := { K := MvpolyPolyStruct378, τ := Fin n, y := τ, indep := hbasis.1 }
  obtain ⟨h_eq_hyp_8676, h_step_hyp_44116⟩ := hC matrixDef_876 s (by simpa [matrixDef_876] using hns)
  set MatrixLinearNs360 : Set MvpolyPolyStruct378 := {f : MvpolyPolyStruct378 | AlgOfSize s τ f} with h_step_hyp_7196
  have h_step_hyp_8578 : MatrixLinearNs360 = Subtype.val ⁻¹' W := by ext a; exact hsize a
  let T := h_eq_hyp_8676.toFinset
  refine ⟨MvpolyPolyStruct378, inferInstance, inferInstance, τ, hbasis, hfg, T.card, fun i => (T.equivFin.symm i : MvpolyPolyStruct378), ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ h_eq_hyp_8676]; exact h_step_hyp_44116
  · intro i
    exact (h_eq_hyp_8676.mem_toFinset).1 (T.equivFin.symm i).2
  · intro a ha
    exact ⟨T.equivFin ⟨a, h_eq_hyp_8676.mem_toFinset.2 ha⟩, by simp⟩
  · have hrange : Set.range (fun i => (T.equivFin.symm i : MvpolyPolyStruct378)) = Subtype.val ⁻¹' W := by
      rw [← h_step_hyp_8578]
      ext a
      constructor
      · rintro ⟨i, rfl⟩; exact (h_eq_hyp_8676.mem_toFinset).1 (T.equivFin.symm i).2
      · intro ha; exact ⟨T.equivFin ⟨a, h_eq_hyp_8676.mem_toFinset.2 ha⟩, by simp⟩
    show IntermediateField.adjoin ℚ _ = ⊤
    rw [hrange]
    exact artin_galois_eq_lem_1584 W
  · intro L _ ρ x hx
    obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_45232⟩ := hx
    have hp0 : polyMvpolyPolyDef H τ ≠ 0 := polynomial_rings_ne_zero_of_mvpoly_poly_lem_92 H τ hbasis.1 h_ne_zero_hyp_280
    have h_mem_hyp_146 : ∀ y ∈ ((polyMvpolyPolyDef H τ).map (MvpolyPolyStruct378.val : MvpolyPolyStruct378 →+* Ω)).roots, y ∈ (MvpolyPolyStruct378.val : MvpolyPolyStruct378 →+* Ω).range := by
      intro y hy
      rw [Polynomial.mem_roots (Polynomial.map_ne_zero hp0), Polynomial.IsRoot, polynomial_rings_eq_of_mvpoly_poly_lem_122, polynomial_rings_eq_of_mvpoly_poly_lem_1168] at hy
      exact ⟨⟨y, IntermediateField.subset_adjoin ℚ W ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, hy⟩⟩, rfl⟩
    have hcard : Multiset.card (polyMvpolyPolyDef H τ).roots = (polyMvpolyPolyDef H τ).natDegree := by
      have h1 := Polynomial.filter_roots_map_range_eq_map_roots (f := (MvpolyPolyStruct378.val : MvpolyPolyStruct378 →+* Ω)) hinj (polyMvpolyPolyDef H τ)
      rw [Multiset.filter_eq_self.2 h_mem_hyp_146] at h1
      rw [← Multiset.card_map (MvpolyPolyStruct378.val : MvpolyPolyStruct378 →+* Ω), ← h1,
        IsAlgClosed.card_roots_map_eq_natDegree_of_injective _ hinj]
    have h_lt_hyp_894 : (polyMvpolyPolyDef H τ).map ρ ≠ 0 := Polynomial.map_ne_zero hp0
    have heq : (polyMvpolyPolyDef H τ).roots.map ρ = ((polyMvpolyPolyDef H τ).map ρ).roots :=
      Multiset.eq_of_le_of_card_le (Polynomial.map_roots_le h_lt_hyp_894) (by
        rw [Multiset.card_map, hcard]
        exact (Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)
    have hxr : x ∈ ((polyMvpolyPolyDef H τ).map ρ).roots := by
      rw [Polynomial.mem_roots h_lt_hyp_894, Polynomial.IsRoot, polynomial_rings_eq_of_mvpoly_poly_lem_122, polynomial_rings_eq_of_mvpoly_poly_lem_1168]
      exact h_step_hyp_45232
    rw [← heq, Multiset.mem_map] at hxr
    obtain ⟨a, ha, rfl⟩ := hxr
    refine ⟨a, ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, ?_⟩, rfl⟩
    rw [Polynomial.mem_roots hp0, Polynomial.IsRoot, polynomial_rings_eq_of_mvpoly_poly_lem_1168] at ha
    exact ha

end Arithmetic2.MilnorWood.Cone.PolynomialRingsNs2036
