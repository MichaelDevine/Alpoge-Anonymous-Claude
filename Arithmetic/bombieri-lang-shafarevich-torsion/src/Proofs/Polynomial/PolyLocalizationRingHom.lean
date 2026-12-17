import Mathlib
set_option autoImplicit false
noncomputable section
open Set AlgebraicIndependent Polynomial
namespace aux_sym_7646.B.aux_sym_448
variable {L L' : Type} [Field L] [Field L'] {S S' : Set L} {y : L}

abbrev aux_sym_1701 (S : Set L) (y : L) : Prop := IsAlgebraic (Subring.closure S) y

theorem aux_lem_18936 (h : y ∈ S) : aux_sym_1701 S y := isAlgebraic_algebraMap (⟨y, Subring.subset_closure h⟩ : Subring.closure S)
theorem aux_sym_2284 (f : L →+* L') (h : aux_sym_1701 S y) : aux_sym_1701 (f '' S) (f y) :=
  h.ringHom_of_comp_eq (f.restrict (Subring.closure S) (Subring.closure (f '' S)) fun x m => (RingHom.map_closure f S).le ⟨x, m, rfl⟩) f
    (fun _ _ e => Subtype.ext (f.injective (congrArg Subtype.val e))) rfl
theorem aux_sym_7484 {p : L[X]} (n : p ≠ 0) (e : p.eval y = 0) (h : ∀ i, p.coeff i ∈ S) : aux_sym_1701 S y := by
  obtain ⟨q, rfl⟩ := (mem_lifts p).1 ((lifts_iff_coeff_lifts (f := algebraMap (Subring.closure S) L) p).2 fun i => ⟨⟨_, Subring.subset_closure (h i)⟩, rfl⟩)
  exact ⟨q, fun z => n (by simp [z]), by rwa [eval_map_algebraMap] at e⟩
theorem aux_lem_17313 (A : Subring L) (h : IsAlgebraic A y) : aux_sym_1701 A y := by rwa [aux_sym_1701, Subring.closure_eq]

variable [CharZero L]
theorem aux_sym_5142 : aux_sym_1701 S y ↔ y ∈ (matroid ℤ L).closure S := by
  rw [matroid_closure_eq, Algebra.adjoin_int]
  rfl
theorem aux_sym_1701.trans (h : aux_sym_1701 S y) (h' : ∀ s ∈ S, aux_sym_1701 S' s) : aux_sym_1701 S' y :=
  aux_sym_5142.2 (Matroid.closure_subset_closure_of_subset_closure (fun s m => aux_sym_5142.1 (h' s m)) (aux_sym_5142.1 h))

def aux_sym_4696 (S : Set L) : Subfield L where
  toSubring := (Subalgebra.algebraicClosure (Subring.closure S) L).toSubring
  inv_mem' _ h := IsAlgebraic.inv h
theorem aux_lem_22669 (h : IsAlgebraic (aux_sym_4696 S) y) : aux_sym_1701 S y := (aux_lem_17313 (aux_sym_4696 S).toSubring h).trans fun _ m => m
theorem aux_lem_11163 [IsAlgClosed L] : IsAlgClosed (aux_sym_4696 S) := .of_exists_root _ fun p m i => by
  obtain ⟨x, e⟩ := IsAlgClosed.exists_aeval_eq_zero L p (degree_pos_of_irreducible i).ne'
  exact ⟨⟨x, aux_lem_22669 ⟨p, m.ne_zero, e⟩⟩, (algebraMap (aux_sym_4696 S) L).injective ((aeval_algebraMap_apply_eq_algebraMap_eval _ p).symm.trans (e.trans (map_zero _).symm))⟩

theorem aux_decl_134 {Ω : Type} [Field Ω] [Algebra Ω L] {n m : ℕ} (h : Algebra.trdeg Ω L = n) (w : Fin m → L) :
    ∃ (q : ℕ) (τ : Fin q → Ω) (η : Fin n → L), ∀ i, aux_sym_1701 (range (algebraMap Ω L ∘ τ) ∪ range η) (w i) := by
  obtain ⟨ι, t, b⟩ := exists_isTranscendenceBasis' Ω L
  obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.1 (b.cardinalMk_eq_trdeg.trans h)
  have a : ∀ y, aux_sym_1701 (range (algebraMap Ω L) ∪ range t) y := fun y => by
    rw [aux_sym_1701, ← Algebra.adjoin_eq_ring_closure]
    exact b.isAlgebraic.isAlgebraic y
  choose I s f _ c using fun i => Matroid.exists_mem_finite_closure_of_mem_closure (aux_sym_5142.1 (a (w i)))
  obtain ⟨q, τ, r⟩ := ((finite_iUnion f).preimage (algebraMap Ω L).injective.injOn).fin_embedding
  refine ⟨q, τ, t ∘ e.symm, fun i => (aux_sym_5142.2 (c i)).trans fun y m => aux_lem_18936 ((s i m).imp ?_ fun ⟨l, p⟩ => ⟨e l, by simpa using p⟩)⟩
  rintro ⟨u, rfl⟩
  obtain ⟨l, rfl⟩ := r.ge (mem_iUnion.2 ⟨i, m⟩)
  exact ⟨l, rfl⟩

theorem aux_sym_7594 {K : Type} [Field K] [CharZero K] [Algebra K L] [Normal K L] {p : ℕ} (t : Fin p → L)
    (h : ∀ (s : L ≃ₐ[K] L) a, aux_sym_1701 (range t) (s (t a))) : ∃ q ≤ p, ∃ τ : Fin q → K, AlgebraicIndependent ℚ τ ∧
      ∀ a, aux_sym_1701 (range (algebraMap K L ∘ τ)) (t a) := by
  obtain ⟨I, b⟩ := (matroid ℤ L).exists_isBasis (range (algebraMap K L) ∩ aux_sym_4696 (range t)) (subset_univ _)
  have c : I.encard ≤ p := by
    rw [b.encard_eq_eRk]
    refine ((matroid ℤ L).eRk_mono fun y m => aux_sym_5142.1 m.2).trans (((matroid ℤ L).eRk_closure_eq _).le.trans (((matroid ℤ L).eRk_le_encard _).trans ?_))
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
  have aux_sym_1403 := (minpoly.monic i).map (algebraMap K L)
  refine (aux_sym_7484 (S := range (algebraMap K L) ∩ aux_sym_4696 (range t)) aux_sym_1403.ne_zero (by rw [eval_map_algebraMap, minpoly.aeval]) fun l =>
    ⟨⟨_, (coeff_map _ l).symm⟩, ?_⟩).trans fun y m => e' ▸ aux_sym_5142.2 (b.subset_closure m)
  have : (minpoly K (t a)).map (algebraMap K L) ∈ liftsRing (aux_sym_4696 (range t)).subtype := by
    rw [(Normal.splits inferInstance (t a)).eq_prod_roots_of_monic aux_sym_1403]
    refine Subring.multiset_prod_mem _ _ fun f m => ?_
    obtain ⟨x, r, rfl⟩ := Multiset.mem_map.1 m
    obtain ⟨s, rfl⟩ := minpoly.exists_algEquiv_of_root' i.isAlgebraic (by simpa using ((mem_roots aux_sym_1403.ne_zero).1 r))
    exact ⟨X - C ⟨_, h s a⟩, by simp⟩
  obtain ⟨f, r⟩ := this
  rw [← r]
  simp

end aux_sym_7646.B.aux_sym_448
