import Mathlib
set_option autoImplicit false
noncomputable section
open Set AlgebraicIndependent Polynomial
namespace ProjectiveVarieties.B.PolynomialRingsNs136
variable {L L' : Type} [Field L] [Field L'] {S S' : Set L} {y : L}

abbrev PolynomialRingsNs410 (S : Set L) (y : L) : Prop := IsAlgebraic (Subring.closure S) y

theorem polynomial_rings_eq_lem_4174 (h : y ∈ S) : PolynomialRingsNs410 S y := isAlgebraic_algebraMap (⟨y, Subring.subset_closure h⟩ : Subring.closure S)
theorem coeff_ne_zero_lem_18 (f : L →+* L') (h : PolynomialRingsNs410 S y) : PolynomialRingsNs410 (f '' S) (f y) :=
  h.ringHom_of_comp_eq (f.restrict (Subring.closure S) (Subring.closure (f '' S)) fun x m => (RingHom.map_closure f S).le ⟨x, m, rfl⟩) f
    (fun _ _ e => Subtype.ext (f.injective (congrArg Subtype.val e))) rfl
theorem polynomial_rings_eq_of_coeff_lem_18 {p : L[X]} (n : p ≠ 0) (e : p.eval y = 0) (h : ∀ i, p.coeff i ∈ S) : PolynomialRingsNs410 S y := by
  obtain ⟨q, rfl⟩ := (mem_lifts p).1 ((lifts_iff_coeff_lifts (f := algebraMap (Subring.closure S) L) p).2 fun i => ⟨⟨_, Subring.subset_closure (h i)⟩, rfl⟩)
  exact ⟨q, fun z => n (by simp [z]), by rwa [eval_map_algebraMap] at e⟩
theorem polynomial_rings_iff_lem_286 (A : Subring L) (h : IsAlgebraic A y) : PolynomialRingsNs410 A y := by rwa [PolynomialRingsNs410, Subring.closure_eq]

variable [CharZero L]
theorem polynomial_rings_iff_lem_248 : PolynomialRingsNs410 S y ↔ y ∈ (matroid ℤ L).closure S := by
  rw [matroid_closure_eq, Algebra.adjoin_int]
  rfl
theorem PolynomialRingsNs410.trans (h : PolynomialRingsNs410 S y) (h' : ∀ s ∈ S, PolynomialRingsNs410 S' s) : PolynomialRingsNs410 S' y :=
  polynomial_rings_iff_lem_248.2 (Matroid.closure_subset_closure_of_subset_closure (fun s m => polynomial_rings_iff_lem_248.1 (h' s m)) (polynomial_rings_iff_lem_248.1 h))

def polynomialRingsDef_528 (S : Set L) : Subfield L where
  toSubring := (Subalgebra.algebraicClosure (Subring.closure S) L).toSubring
  inv_mem' _ h := IsAlgebraic.inv h
theorem polynomial_rings_eq_lem_5044 (h : IsAlgebraic (polynomialRingsDef_528 S) y) : PolynomialRingsNs410 S y := (polynomial_rings_iff_lem_286 (polynomialRingsDef_528 S).toSubring h).trans fun _ m => m
theorem polynomial_rings_eq_lem_2446 [IsAlgClosed L] : IsAlgClosed (polynomialRingsDef_528 S) := .of_exists_root _ fun p m i => by
  obtain ⟨x, e⟩ := IsAlgClosed.exists_aeval_eq_zero L p (degree_pos_of_irreducible i).ne'
  exact ⟨⟨x, polynomial_rings_eq_lem_5044 ⟨p, m.ne_zero, e⟩⟩, (algebraMap (polynomialRingsDef_528 S) L).injective ((aeval_algebraMap_apply_eq_algebraMap_eval _ p).symm.trans (e.trans (map_zero _).symm))⟩

theorem polynomial_rings_exists_lem_6 {Ω : Type} [Field Ω] [Algebra Ω L] {n m : ℕ} (h : Algebra.trdeg Ω L = n) (w : Fin m → L) :
    ∃ (q : ℕ) (τ : Fin q → Ω) (η : Fin n → L), ∀ i, PolynomialRingsNs410 (range (algebraMap Ω L ∘ τ) ∪ range η) (w i) := by
  obtain ⟨ι, t, b⟩ := exists_isTranscendenceBasis' Ω L
  obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.1 (b.cardinalMk_eq_trdeg.trans h)
  have a : ∀ y, PolynomialRingsNs410 (range (algebraMap Ω L) ∪ range t) y := fun y => by
    rw [PolynomialRingsNs410, ← Algebra.adjoin_eq_ring_closure]
    exact b.isAlgebraic.isAlgebraic y
  choose I s f _ c using fun i => Matroid.exists_mem_finite_closure_of_mem_closure (polynomial_rings_iff_lem_248.1 (a (w i)))
  obtain ⟨q, τ, r⟩ := ((finite_iUnion f).preimage (algebraMap Ω L).injective.injOn).fin_embedding
  refine ⟨q, τ, t ∘ e.symm, fun i => (polynomial_rings_iff_lem_248.2 (c i)).trans fun y m => polynomial_rings_eq_lem_4174 ((s i m).imp ?_ fun ⟨l, p⟩ => ⟨e l, by simpa using p⟩)⟩
  rintro ⟨u, rfl⟩
  obtain ⟨l, rfl⟩ := r.ge (mem_iUnion.2 ⟨i, m⟩)
  exact ⟨l, rfl⟩

theorem galois_mem_lem_4 {K : Type} [Field K] [CharZero K] [Algebra K L] [Normal K L] {p : ℕ} (t : Fin p → L)
    (h : ∀ (s : L ≃ₐ[K] L) a, PolynomialRingsNs410 (range t) (s (t a))) : ∃ q ≤ p, ∃ τ : Fin q → K, AlgebraicIndependent ℚ τ ∧
      ∀ a, PolynomialRingsNs410 (range (algebraMap K L ∘ τ)) (t a) := by
  obtain ⟨I, b⟩ := (matroid ℤ L).exists_isBasis (range (algebraMap K L) ∩ polynomialRingsDef_528 (range t)) (subset_univ _)
  have c : I.encard ≤ p := by
    rw [b.encard_eq_eRk]
    refine ((matroid ℤ L).eRk_mono fun y m => polynomial_rings_iff_lem_248.1 m.2).trans (((matroid ℤ L).eRk_closure_eq _).le.trans (((matroid ℤ L).eRk_le_encard _).trans ?_))
    simpa using encard_image_le t univ
  obtain ⟨q, u, rfl⟩ := (finite_of_encard_le_coe c).fin_embedding
  choose τ e using fun i => (b.subset ⟨i, rfl⟩).1
  have e' : algebraMap K L ∘ τ = u := funext e
  refine ⟨q, by simpa [← image_univ, u.injective.encard_image] using c, τ, .of_comp (IsScalarTower.toAlgHom ℚ K L) ?_, fun a => ?_⟩
  · change AlgebraicIndependent ℚ (algebraMap K L ∘ τ)
    have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
    rw [e']
    exact ((algebraicIndependent_subtype_range u.injective).1 (matroid_indep_iff.1 b.indep)).extendScalars ℚ
  have i := (Normal.isIntegral inferInstance (t a) : IsIntegral K (t a))
  have mvpolyPolyDef_182 := (minpoly.monic i).map (algebraMap K L)
  refine (polynomial_rings_eq_of_coeff_lem_18 (S := range (algebraMap K L) ∩ polynomialRingsDef_528 (range t)) mvpolyPolyDef_182.ne_zero (by rw [eval_map_algebraMap, minpoly.aeval]) fun l =>
    ⟨⟨_, (coeff_map _ l).symm⟩, ?_⟩).trans fun y m => e' ▸ polynomial_rings_iff_lem_248.2 (b.subset_closure m)
  have : (minpoly K (t a)).map (algebraMap K L) ∈ liftsRing (polynomialRingsDef_528 (range t)).subtype := by
    rw [(Normal.splits inferInstance (t a)).eq_prod_roots_of_monic mvpolyPolyDef_182]
    refine Subring.multiset_prod_mem _ _ fun f m => ?_
    obtain ⟨x, r, rfl⟩ := Multiset.mem_map.1 m
    obtain ⟨s, rfl⟩ := minpoly.exists_algEquiv_of_root' i.isAlgebraic (by simpa using ((mem_roots mvpolyPolyDef_182.ne_zero).1 r))
    exact ⟨X - C ⟨_, h s a⟩, by simp⟩
  obtain ⟨f, r⟩ := this
  rw [← r]
  simp

end ProjectiveVarieties.B.PolynomialRingsNs136
