import Proofs.PolynomialRings.KMvpolyPolyAbs
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs2890.K
open MvPolynomial Module Set
open PolynomialRingsNs (ArtinGaloisStruct462)
open ArtinGaloisNs3042 (polyIdealPrimeDef Over valDef_34)
open IntermediateField (adjoin)
noncomputable section
variable {k Ω Ω' ι σ τ : Type} [Field k] [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra k Ω']

variable [Fintype ι] {S : Set (MvPolynomial ι k)} {T : ℕ}

omit [Fintype ι] in
theorem prime_iff_lem_40 {y : ι → Ω} {P : MvPolynomial ι k} : P ∈ polyIdealPrimeDef k y ↔ aeval y P = 0 := RingHom.mem_ker
theorem mvpoly_poly_irred_exists_lem_2 {I : Ideal (MvPolynomial ι k)} (hI : I.IsPrime) {P} (h : P ∈ I) (h0 : P ≠ 0) : ∃ R ∈ I, Irreducible R :=
  (hI.exists_mem_prime_of_ne_bot fun e => h0 (e.le h)).imp fun _ h => ⟨h.1, h.2.irreducible⟩
omit [Fintype ι] in
theorem deg_le_of_mvpoly_poly_lem_24 {R P : MvPolynomial σ k} (h : R ∣ P) (h0 : P ≠ 0) (l : σ) : R.degreeOf l ≤ P.degreeOf l := by
  obtain ⟨Q, rfl⟩ := h
  rw [degreeOf_mul_eq (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)]
  exact Nat.le_add_right _ _
omit [Fintype ι] in
theorem deg_eq_zero_of_mvpoly_poly_lem (f : τ → σ) (P : MvPolynomial τ k) {l : σ} (h : ∀ a, f a ≠ l) : (rename f P).degreeOf l = 0 := by
  classical
  refine not_not.1 (mt mem_vars_iff_degreeOf_ne_zero.2 fun m => ?_)
  obtain ⟨a, -, e⟩ := Finset.mem_image.1 (vars_rename _ _ m)
  exact h a e
omit [Fintype ι] in
theorem artin_galois_mem_of_mvpoly_poly_lem_28 (F : Type) [Field F] [Algebra k F] [Algebra F Ω] [IsScalarTower k F Ω] (z : ι → Ω)
    (P : MvPolynomial ι k) : aeval z P ∈ adjoin F (range z) := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C, IsScalarTower.algebraMap_apply k F]; exact IntermediateField.algebraMap_mem _ _
  | add p q a b => rw [map_add]; exact add_mem a b
  | mul_X p i a => rw [map_mul, aeval_X]; exact mul_mem a (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
omit [Fintype ι] in
theorem WittSubspaceNs1056.matrix_linear_prop_of_mvpoly_poly_lem {t : σ → Ω} {a : Ω} (φ : Ω →ₐ[k] Ω') (h : WittSubspaceNs1056 k (φ ∘ t) (φ a)) : WittSubspaceNs1056 k t a := by
  rw [WittSubspaceNs1056, range_comp, ← AlgHom.map_adjoin] at h
  exact IsAlgebraic.of_ringHom_of_comp_eq (φ.subalgebraMap _).toRingHom φ.toRingHom h (φ.subalgebraMap_surjective _)
    φ.injective rfl
theorem mvpoly_poly_irred_iff_lem_2 [CharZero k] [Fintype σ] (hT : 1 ≤ T) (hS : PolynomialRingsLemmasNs S T) (y : Option σ → MvPolynomial ι k)
    (hy : ∀ a, (y a).totalDegree ≤ T) {z : ι → Ω} (hz : Top S z) (hi : AlgebraicIndependent k fun a => aeval z (y (some a)))
    (ha : ∀ i, WittSubspaceNs1056 k (fun a => aeval z (y (some a))) (z i)) : ∃ R : MvPolynomial (Option σ) k, Irreducible R ∧
      R.totalDegree ≤ (Fintype.card ι + 1) * T ^ Fintype.card ι ∧ ∀ P, aeval (fun a => aeval z (y a)) P = 0 ↔ R ∣ P := by
  classical
  obtain ⟨P₀, p1, p0⟩ : ∃ P : MvPolynomial (Option σ) k, aeval (fun a => aeval z (y a)) P = 0 ∧ P ≠ 0 := by
    by_contra! h
    have := (ideal_iff_of_mvpoly_poly_lem_4.1 (algebraicIndependent_iff.2 h)).trans ((finrank_le_lem_280 fun a => (artin_galois_eq_of_mvpoly_poly_lem_10 z _).trans ha).trans (matrix_card_le_lem_14 _))
    rw [Fintype.card_option] at this
    exact Nat.not_succ_le_self _ (Nat.cast_le.1 this)
  obtain ⟨R, abelianHeightsDef_526, hR⟩ := mvpoly_poly_irred_exists_lem_2 (I := polyIdealPrimeDef k fun a => aeval z (y a)) (RingHom.ker_isPrime _) (prime_iff_lem_40.2 p1) p0
  rw [prime_iff_lem_40] at abelianHeightsDef_526
  have cd : ∀ l : Option σ, Fintype.card {b // b ≠ l} = Fintype.card σ := fun l => by simp
  have val_iff_lem_160 := (matrix_linear_dvd_of_ideal_prime_lem (y := fun a => aeval z (y a)) none (ideal_iff_of_mvpoly_poly_lem_4.2 ((Nat.cast_le.2 (cd none).le).trans ((ideal_iff_of_mvpoly_poly_lem_4.1 hi).trans
    (finrank_le_lem_280 (t := fun b : {b : Option σ // b ≠ none} => aeval z (y b.1)) fun a =>
      artin_galois_le_lem_670 (fun b : {b : Option σ // b ≠ none} => aeval z (y b.1)) ⟨some a, Option.some_ne_none a⟩)))) hR abelianHeightsDef_526).1
  refine ⟨R, hR, Finset.sup_le fun m hm => ?_, fun P => ⟨val_iff_lem_160 P, fun ⟨Q, e⟩ => by rw [e, map_mul, abelianHeightsDef_526, zero_mul]⟩⟩
  rw [Finsupp.sum_fintype _ _ fun _ => rfl]
  refine (Finset.sum_le_card_nsmul _ _ (T ^ Fintype.card ι) fun l _ => (monomial_le_degreeOf l hm).trans ?_).trans
    (Nat.mul_le_mul_right _ (by
      rw [Finset.card_univ, Fintype.card_option]
      exact Nat.succ_le_succ (Nat.cast_le.1 ((ideal_iff_of_mvpoly_poly_lem_4.1 hi).trans ((finrank_le_lem_280 fun a => artin_galois_eq_of_mvpoly_poly_lem_10 z _).trans (matrix_card_le_lem_14 z))))))
  by_cases d : R.degreeOf l = 0
  · exact d.trans_le (Nat.zero_le _)
  have absDef_184 : AlgebraicIndependent k fun b : {b // b ≠ l} => aeval z (y b) := algebraicIndependent_iff.2 fun P hP =>
    by_contra fun n => d (Nat.le_zero.1 ((deg_le_of_mvpoly_poly_lem_24 (val_iff_lem_160 (rename Subtype.val P) (by rwa [aeval_rename]))
      (fun e => n (rename_injective _ Subtype.val_injective (e.trans (map_zero _).symm))) l).trans_eq
        (deg_eq_zero_of_mvpoly_poly_lem _ _ fun a => a.2)))
  have al : ∀ i, WittSubspaceNs1056 k (fun b : {b // b ≠ l} => aeval z (y b)) (z i) := fun i => by_contra fun n => by
    have := (ideal_iff_of_mvpoly_poly_lem_4.1 (AlgebraicIndependent.option_iff.2 ⟨absDef_184, n⟩)).trans ((finrank_le_lem_280 (t := fun a => aeval z (y (some a))) (by
      rintro (_ | b); exacts [ha i, (artin_galois_eq_of_mvpoly_poly_lem_10 z _).trans ha])).trans (matrix_card_le_lem_14 _))
    rw [Fintype.card_option, cd] at this
    exact Nat.not_succ_le_self _ (Nat.cast_le.1 this)
  let φ := IsScalarTower.toAlgHom k Ω (AlgebraicClosure Ω)
  obtain ⟨F, _, _, _, _, f1, f2⟩ := (matrix_linear_dvd_of_ideal_prime_lem (y := φ ∘ fun a => aeval z (y a)) l (absDef_184.map' φ.injective) hR
    (by rw [ArtinGaloisNs3042.PolynomialRingsNs1896.schemes_curves_eq_of_mvpoly_poly_lem, abelianHeightsDef_526, map_zero])).2
  obtain ⟨_, linear_recurrence_eq_lem_228⟩ := finrank_card_le_of_mvpoly_poly_lem hT hS (fun b : {b // b ≠ l} => y b) (fun b => hy b) (hz.map φ)
    (fun i => by simp only [ArtinGaloisNs3042.PolynomialRingsNs1896.schemes_curves_eq_of_mvpoly_poly_lem]; exact (al i).map φ) F fun b => by rw [ArtinGaloisNs3042.PolynomialRingsNs1896.schemes_curves_eq_of_mvpoly_poly_lem]; exact f1 b b.2
  have mem := artin_galois_mem_of_mvpoly_poly_lem_28 F (φ ∘ z) (y l)
  rw [ArtinGaloisNs3042.PolynomialRingsNs1896.schemes_curves_eq_of_mvpoly_poly_lem] at mem
  have := (minpoly.natDegree_le (⟨_, mem⟩ : adjoin F (range (φ ∘ z)))).trans linear_recurrence_eq_lem_228
  rw [IntermediateField.minpoly_eq] at this
  exact f2.ge.trans this
theorem artin_galois_le_of_nat_deg_lem {T : ℕ} (hT : 2 ≤ T) (n : ℕ) : (n + 1) * T ^ n ≤ T ^ (2 * n) := by
  rw [two_mul, pow_add]; exact Nat.mul_le_mul_right _ (Nat.lt_pow_self hT)

theorem artin_galois_eq_lem_416 : MatrixLinearNs68 := fun ι κ _ _ => ⟨2 * Fintype.card ι, fun T S Ω _ _ z q hT hS hz hq hn => by
  classical
  obtain ⟨J, -, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := sum_exists_lem (k := ArtinGaloisStruct462) (fun i => aeval z (q i)) (J := ∅) algebraicIndependent_empty_type
  obtain ⟨l, hl⟩ : ∃ l, l ∉ J := by
    by_contra! h
    exact hn (mvpolyPolyDef_950.comp (fun a => ⟨a, h a⟩) fun _ _ e => congrArg Subtype.val e)
  obtain ⟨I, i0, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := sum_exists_lem (k := ArtinGaloisStruct462) (fun a : J ⊕ ι => aeval z (Sum.elim (fun j : J => q j) X a))
    (J := Finset.univ.map .inl) (ideal_iff_of_mvpoly_poly_lem_4.2 (le_trans (by rw [Fintype.card_coe, Finset.card_map, Finset.card_univ]) ((ideal_iff_of_mvpoly_poly_lem_4.1 mvpolyPolyDef_950).trans (finrank_le_lem_280 fun a => artin_galois_le_lem_670
      (fun b : Finset.univ.map (Function.Embedding.inl : J ↪ J ⊕ ι) => aeval z (Sum.elim (fun j : J => q j) X b.1))
        ⟨.inl a, by simp⟩))))
  obtain ⟨R, r1, r2, matrix_linear_le_lem_238⟩ := mvpoly_poly_irred_iff_lem_2 (by omega) hS (fun o : Option I => o.elim (q l) fun b => Sum.elim (fun j : J => q j) X b.1)
    (by
      rintro (_ | ⟨b | b, _⟩)
      exacts [hq _, hq _, (totalDegree_X b).trans_le (by omega)]) hz core_arithmetic_le_lem_4728 fun i => by simpa using core_arithmetic_le_lem_2850 (.inr i)
  let f : Option J → Option I := Option.map fun j => ⟨.inl j, i0 (by simp)⟩
  have artin_galois_mem_lem_526 : Function.Injective f := Option.map_injective fun _ _ e => Sum.inl_injective (congrArg Subtype.val e)
  obtain ⟨P, p1, p0⟩ : ∃ P : MvPolynomial (Option J) ArtinGaloisStruct462,
      aeval (fun o : Option J => o.elim (aeval z (q l)) fun j => aeval z (q j)) P = 0 ∧ P ≠ 0 := by
    by_contra! h
    exact (AlgebraicIndependent.option_iff.1 (algebraicIndependent_iff.2 h)).2 (core_arithmetic_eq_lem_9840 l)
  obtain ⟨R', rfl⟩ := exists_rename_eq_of_vars_subset_range R f artin_galois_mem_lem_526 fun a ha => by_contra fun n =>
    mem_vars_iff_degreeOf_ne_zero.1 ha (Nat.le_zero.1 ((deg_le_of_mvpoly_poly_lem_24 ((matrix_linear_le_lem_238 (rename f P)).1 (by
      rw [aeval_rename, ← p1]; congr 2; funext o; cases o <;> rfl)) (fun e => p0 (rename_injective _ artin_galois_mem_lem_526
        (e.trans (map_zero _).symm))) a).trans_eq (deg_eq_zero_of_mvpoly_poly_lem _ _ fun b e => n ⟨b, e⟩)))
  refine ⟨rename (fun o : Option I => o.elim l fun b => Sum.elim (↑) (fun _ => l) b.1) (rename f R'), fun e => r1.ne_zero ?_,
    (totalDegree_rename_le _ _).trans (r2.trans (artin_galois_le_of_nat_deg_lem hT _)), ?_⟩
  · rw [rename_rename] at e
    rw [rename_injective _ ?_ (e.trans (map_zero _).symm), map_zero]
    rintro (_ | a) (_ | b) h
    exacts [rfl, (hl ((show l = b from h) ▸ b.2)).elim, (hl ((show a = l from h) ▸ a.2)).elim, congrArg some (Subtype.ext h)]
  · rw [← (matrix_linear_le_lem_238 _).2 dvd_rfl, aeval_rename, aeval_rename, aeval_rename]
    congr 2; funext o; cases o <;> rfl⟩

theorem polynomial_rings_exists_lem_218 (F : Type) [Field F] [Algebra F Ω] [Algebra F Ω'] [IsAlgClosed Ω] : Nonempty (algebraicClosure F Ω' →ₐ[F] Ω) :=
  ⟨IsAlgClosed.lift⟩
omit [Fintype ι] in
theorem mvpolyPolyDerivDef_2 [IsAlgClosed Ω] {z : ι → Ω'} (e : σ → ι) (hi : AlgebraicIndependent k (z ∘ e)) (ha : ∀ i, WittSubspaceNs1056 k (z ∘ e) (z i))
    {t : σ → Ω} (ht : AlgebraicIndependent k t) : ∃ z' : ι → Ω, polyIdealPrimeDef k z' = polyIdealPrimeDef k z ∧ z' ∘ e = t ∧ ∀ i, WittSubspaceNs1056 k t (z' i) := by
  let g : adjoin k (range (z ∘ e)) →ₐ[k] Ω := (IntermediateField.val _).comp (hi.aevalEquivField.symm.trans ht.aevalEquivField).toAlgHom
  letI := g.toRingHom.toAlgebra
  haveI : IsScalarTower k (adjoin k (range (z ∘ e))) Ω := .of_algebraMap_eq fun c => (g.commutes c).symm
  obtain ⟨j⟩ := polynomial_rings_exists_lem_218 (Ω := Ω) (Ω' := Ω') (adjoin k (range (z ∘ e)))
  let v := (algebraicClosure (adjoin k (range (z ∘ e))) Ω').val.restrictScalars k
  let y : ι → algebraicClosure (adjoin k (range (z ∘ e))) Ω' := fun i =>
    ⟨z i, mem_algebraicClosure_iff.2 (IntermediateField.isAlgebraic_adjoin_iff.2 (ha i))⟩
  have e1 : j.restrictScalars k ∘ y ∘ e = t := funext fun a => by
    have := j.commutes (hi.aevalEquivField (algebraMap (MvPolynomial σ k) _ (X a)))
    refine (congrArg j (Subtype.ext ?_)).trans (this.trans ?_)
    · exact ((hi.aevalEquivField_algebraMap_apply_coe _).trans (aeval_X _ _)).symm
    · exact (congrArg (fun x => (ht.aevalEquivField x : Ω)) (hi.aevalEquivField.symm_apply_apply _)).trans
        ((ht.aevalEquivField_algebraMap_apply_coe _).trans (aeval_X _ _))
  refine ⟨j.restrictScalars k ∘ y, (ArtinGaloisNs3042.PolynomialRingsNs1896.ideal_mem_lem_218 _ y).trans (ArtinGaloisNs3042.PolynomialRingsNs1896.ideal_mem_lem_218 v y).symm, e1, fun i => ?_⟩
  rw [← e1]
  exact (WittSubspaceNs1056.matrix_linear_prop_of_mvpoly_poly_lem (t := y ∘ e) (a := y i) v (ha i)).map (j.restrictScalars k)
theorem card_le_of_mvpoly_poly_lem_4 [CharZero k] (hT : 2 ≤ T) (hS : PolynomialRingsLemmasNs S T) (s : Finset (Ideal (MvPolynomial ι k)))
    (hs : ↑s ⊆ (Ideal.span S).minimalPrimes) : s.card ≤ T ^ (2 * Fintype.card ι) := by
  classical
  obtain ⟨K, _, _, _, x, hx⟩ := ArtinGaloisNs3042.D.core_arithmetic_nonempty_lem (k := k) (ι := ι) Ideal.isPrime_bot
  have h := fun I : Finset ι => prime_spectrum_ideal_norm_ideal_le_lem_2 (one_le_two.trans hT) hS (fun i : I => X i.1)
    (fun i => (totalDegree_X _).trans_le (by omega)) fun i : I => x i
  refine (Finset.card_le_card (t := Finset.univ.biUnion fun I => (finite_of_encard_le_coe (h I)).toFinset.image (polyIdealPrimeDef k))
    fun Q hQ => ?_).trans ((Finset.card_biUnion_le_card_mul _ _ (T ^ Fintype.card ι) fun I _ => Finset.card_image_le.trans
      (Nat.cast_le.1 ((Finite.encard_eq_coe_toFinset_card _).ge.trans (h I)))).trans ?_)
  · obtain ⟨L, _, _, _, z, rfl⟩ := ArtinGaloisNs3042.D.core_arithmetic_nonempty_lem (hs hQ).1.1
    obtain ⟨I, -, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := sum_exists_lem (k := k) z (J := ∅) algebraicIndependent_empty_type
    obtain ⟨z', a, b, c⟩ := mvpolyPolyDerivDef_2 (z := z) ((↑) : I → ι) core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 ((algebraicIndependent_iff.2 fun P h => hx.le (prime_iff_lem_40.2 h)).comp
      ((↑) : I → ι) Subtype.val_injective)
    exact Finset.mem_biUnion.2 ⟨I, Finset.mem_univ _, Finset.mem_image.2 ⟨z', (Finite.mem_toFinset _).2
      ⟨matrix_linear_iff_lem.2 (by rw [a]; exact hs hQ), by simp only [aeval_X]; exact b, c⟩, a⟩⟩
  · rw [Finset.card_univ, Fintype.card_finset, two_mul, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hT _)
theorem abelian_heights_eq_lem_2758 : ArtinGaloisNs2546 := fun ι _ => ⟨2 * Fintype.card ι, fun T S hT hS =>
  ⟨((Ideal.span S).finite_minimalPrimes_of_isNoetherianRing _).toFinset, card_le_of_mvpoly_poly_lem_4 hT hS _ (by simp),
    fun Ω _ _ z hz => (Finite.mem_toFinset _).2 (matrix_linear_iff_lem.1 hz), fun a ha => by
      haveI : (polyIdealPrimeDef ArtinGaloisStruct462 a).IsPrime := RingHom.ker_isPrime _
      obtain ⟨Q, hQ, le⟩ := Ideal.exists_minimalPrimes_le (J := polyIdealPrimeDef ArtinGaloisStruct462 a) (Ideal.span_le.2 ha)
      obtain ⟨L, _, _, _, z, rfl⟩ := ArtinGaloisNs3042.D.core_arithmetic_nonempty_lem hQ.1.1
      exact ⟨L, _, _, ‹_›, z, matrix_linear_iff_lem.2 hQ, le⟩⟩⟩

end
end ArtinGaloisNs2890.K
