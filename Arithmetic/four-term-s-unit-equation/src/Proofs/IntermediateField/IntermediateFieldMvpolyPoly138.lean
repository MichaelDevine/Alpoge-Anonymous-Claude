import Proofs.Valuation.ValuationDerivationPoly10

noncomputable section

namespace aux_sym_5167.aux_sym_6426

open aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 Polynomial Equiv
open Classical

namespace AuxNs2588

def AuxNs327 (k : Type) [Field k] (u : Fin 4 → k[X]) (m : k[X]) (d r : ℕ) : Prop :=
  ∑ i, u i = 0 ∧ (∀ i, u i ≠ 0) ∧ (∀ i j, i ≠ j → u i + u j ≠ 0) ∧
  (∀ π : k[X], Irreducible π → ∃ i, ¬ π ∣ u i) ∧ 0 < d ∧ (∃ i, (u i).natDegree = d) ∧
  (∀ i, (u i).natDegree = d ∨ ((u i).natDegree < d ∧ (u i).natDegree + 7 ≤ d + r)) ∧ m ≠ 0 ∧
  (∀ i (π : k[X]), Irreducible π → π ∣ u i → π ^ 7 ∣ u i * m)

theorem poly_iff_lem (k : Type) [Field k] :
    polySumDef_13 k ↔ ∀ u m d r, AuxNs327 k u m d r → 14 ≤ m.natDegree + r := by
  constructor
  · rintro h u m d r ⟨h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241, h_step_256⟩
    exact h u m d r h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256
  · intro h u m d r h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256
    exact h u m d r ⟨h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241, h_step_256⟩

theorem aux_lem_20335 {A B : Type} [Field A] [Field B] (φ : A →+* B) (u : Fin 4 → A[X])
    (hu : ∃ i, u i ≠ 0) (h : ∀ π : A[X], Irreducible π → ∃ i, ¬ π ∣ u i) :
    ∀ π : B[X], Irreducible π → ∃ i, ¬ π ∣ (u i).map φ := by
  have hI : Ideal.span (Set.range u) = ⊤ := by
    by_contra aux_sym_8036
    obtain ⟨g, hg⟩ : ∃ g, Ideal.span (Set.range u) = Ideal.span {g} :=
      ⟨Submodule.IsPrincipal.generator _,
        (Submodule.IsPrincipal.span_singleton_generator (Ideal.span (Set.range u))).symm⟩
    have hgu : ¬ IsUnit g := fun hu' => aux_sym_8036 (by rw [hg, Ideal.span_singleton_eq_top]; exact hu')
    have hdvd : ∀ i, g ∣ u i := fun i => by
      have hmem : u i ∈ Ideal.span (Set.range u) := Ideal.subset_span ⟨i, rfl⟩
      rw [hg] at hmem
      exact Ideal.mem_span_singleton.mp hmem
    obtain ⟨i0, aux_sym_8999⟩ := hu
    have hg0 : g ≠ 0 := by
      rintro rfl
      exact aux_sym_8999 (zero_dvd_iff.mp (hdvd i0))
    obtain ⟨π, hπ, h_step_28543⟩ := WfDvdMonoid.exists_irreducible_factor hgu hg0
    obtain ⟨i, hi⟩ := h π hπ
    exact hi (h_step_28543.trans (hdvd i))
  have h_step_14645 : (1 : A[X]) ∈ Ideal.span (Set.range u) := by
    rw [hI]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h_step_14645
  intro π hπ
  by_contra aux_sym_3246
  push Not at aux_sym_3246
  have h1 : π ∣ (1 : B[X]) := by
    have aux_sym_5060 := congrArg (Polynomial.map φ) hc
    rw [Polynomial.map_one, Polynomial.map_sum] at aux_sym_5060
    rw [← aux_sym_5060]
    exact Finset.dvd_sum fun i _ => by
      rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_right (aux_sym_3246 i) _
  exact hπ.not_isUnit (isUnit_of_dvd_one h1)

theorem poly_exists_of_ring_hom_lem {A B : Type} [Field A] [Field B] (φ : A →+* B) (u : Fin 4 → A[X])
    (h : ∀ π : B[X], Irreducible π → ∃ i, ¬ π ∣ (u i).map φ) :
    ∀ π : A[X], Irreducible π → ∃ i, ¬ π ∣ u i := by
  intro π hπ
  by_contra aux_sym_3246
  push Not at aux_sym_3246
  have aux_sym_8921 : 0 < (π.map φ).natDegree := by
    rw [Polynomial.natDegree_map]
    exact hπ.natDegree_pos
  have h_step_13830 : ¬ IsUnit (π.map φ) := fun hu => by
    rw [Polynomial.natDegree_eq_zero_of_isUnit hu] at aux_sym_8921
    exact lt_irrefl 0 aux_sym_8921
  have aux_sym_8036 : π.map φ ≠ 0 := fun h0 => by
    rw [h0, Polynomial.natDegree_zero] at aux_sym_8921
    exact lt_irrefl 0 aux_sym_8921
  obtain ⟨ρ, hρ, h_step_25798⟩ := WfDvdMonoid.exists_irreducible_factor h_step_13830 aux_sym_8036
  obtain ⟨i, hi⟩ := h ρ hρ
  exact hi (h_step_25798.trans (Polynomial.map_dvd φ (aux_sym_3246 i)))

theorem poly_of_ring_hom_lem_2 {A B : Type} [Field A] [Field B] [IsAlgClosed B] (φ : A →+* B)
    (u : Fin 4 → A[X]) (m : A[X]) (hu : ∀ i, u i ≠ 0)
    (h : ∀ i (π : A[X]), Irreducible π → π ∣ u i → π ^ 7 ∣ u i * m) :
    ∀ i (π : B[X]), Irreducible π → π ∣ (u i).map φ → π ^ 7 ∣ (u i).map φ * m.map φ := by
  intro i π hπ h_step_30697
  let : Algebra A B := φ.toAlgebra
  obtain ⟨b, hb⟩ :=
    Polynomial.exists_root_of_degree_eq_one (IsAlgClosed.degree_eq_one_of_irreducible B hπ)
  have aux_sym_1520 : Polynomial.aeval b (u i) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero h_step_30697 hb
  have hint : IsIntegral A b := (show IsAlgebraic A b from ⟨u i, hu i, aux_sym_1520⟩).isIntegral
  have hμ := h i (minpoly A b) (minpoly.irreducible hint) (minpoly.dvd A b aux_sym_1520)
  have h1 : π ∣ (minpoly A b).map φ := by
    have hX : Polynomial.X - Polynomial.C b ∣ (minpoly A b).map φ := by
      rw [Polynomial.dvd_iff_isRoot]
      have aux_sym_5102 := minpoly.aeval A b
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at aux_sym_5102
      exact aux_sym_5102
    have h_step_29364 : Polynomial.X - Polynomial.C b ∣ π := Polynomial.dvd_iff_isRoot.mpr hb
    exact ((Polynomial.irreducible_X_sub_C b).dvd_symm hπ h_step_29364).trans hX
  have aux_sym_5060 := Polynomial.map_dvd φ hμ
  rw [Polynomial.map_pow, Polynomial.map_mul] at aux_sym_5060
  exact (pow_dvd_pow_of_dvd h1 7).trans aux_sym_5060

theorem poly_of_ring_hom_lem_4 {A B : Type} [Field A] [Field B] [IsAlgClosed A] (φ : A →+* B)
    (u : Fin 4 → A[X]) (m : A[X])
    (h : ∀ i (π : B[X]), Irreducible π → π ∣ (u i).map φ → π ^ 7 ∣ (u i).map φ * m.map φ) :
    ∀ i (π : A[X]), Irreducible π → π ∣ u i → π ^ 7 ∣ u i * m := by
  intro i π hπ h_step_30697
  have aux_sym_8921 : (π.map φ).degree = 1 := by
    rw [Polynomial.degree_map]
    exact IsAlgClosed.degree_eq_one_of_irreducible A hπ
  have aux_sym_5060 := h i _ (Polynomial.irreducible_of_degree_eq_one aux_sym_8921) (Polynomial.map_dvd φ h_step_30697)
  rw [← Polynomial.map_pow, ← Polynomial.map_mul, Polynomial.map_dvd_map'] at aux_sym_5060
  exact aux_sym_5060

theorem of_poly_ring_hom_lem_8 {A B : Type} [Field A] [Field B] (φ : A →+* B) {u : Fin 4 → A[X]} {m : A[X]}
    {d r : ℕ}
    (h_step_5937 : (∀ i, u i ≠ 0) → (∀ i (π : A[X]), Irreducible π → π ∣ u i → π ^ 7 ∣ u i * m) →
      ∀ i (π : B[X]), Irreducible π → π ∣ (u i).map φ → π ^ 7 ∣ (u i).map φ * m.map φ)
    (h : AuxNs327 A u m d r) : AuxNs327 B (fun i => (u i).map φ) (m.map φ) d r := by
  obtain ⟨h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241, h_step_256⟩ := h
  have hinj := φ.injective
  refine ⟨?_, fun i => (Polynomial.map_ne_zero_iff hinj).mpr (h2 i), fun i j hij => ?_,
    aux_lem_20335 φ u ⟨0, h2 0⟩ h4, h5, ?_, ?_, (Polynomial.map_ne_zero_iff hinj).mpr h_step_21241, h_step_5937 h2 h_step_256⟩
  · rw [← Polynomial.map_sum, h1, Polynomial.map_zero]
  · rw [← Polynomial.map_add]
    exact (Polynomial.map_ne_zero_iff hinj).mpr (h3 i j hij)
  · obtain ⟨i, hi⟩ := aux_sym_10106
    exact ⟨i, by rw [Polynomial.natDegree_map]; exact hi⟩
  · intro i
    rw [Polynomial.natDegree_map]
    exact h7 i

theorem of_poly_ring_hom_lem_33 {A B : Type} [Field A] [Field B] (φ : A →+* B) {u : Fin 4 → A[X]}
    {m : A[X]} {d r : ℕ}
    (h_step_5937 : (∀ i (π : B[X]), Irreducible π → π ∣ (u i).map φ → π ^ 7 ∣ (u i).map φ * m.map φ) →
      ∀ i (π : A[X]), Irreducible π → π ∣ u i → π ^ 7 ∣ u i * m)
    (h : AuxNs327 B (fun i => (u i).map φ) (m.map φ) d r) : AuxNs327 A u m d r := by
  obtain ⟨h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241, h_step_256⟩ := h
  have hinj := φ.injective
  refine ⟨?_, fun i h0 => h2 i ?_, fun i j hij h0 => h3 i j hij ?_, poly_exists_of_ring_hom_lem φ u h4, h5, ?_,
    ?_, fun h0 => h_step_21241 ?_, h_step_5937 h_step_256⟩
  · apply Polynomial.map_injective φ hinj
    rw [Polynomial.map_sum, Polynomial.map_zero]
    exact h1
  · simp only [h0, Polynomial.map_zero]
  · simp only
    rw [← Polynomial.map_add, h0, Polynomial.map_zero]
  · obtain ⟨i, hi⟩ := aux_sym_10106
    exact ⟨i, by rw [← Polynomial.natDegree_map φ]; exact hi⟩
  · intro i
    rw [← Polynomial.natDegree_map φ]
    exact h7 i
  · rw [h0, Polynomial.map_zero]

theorem aux_sym_268 (F : Type) [Field F] [CharZero F] (hF : Cardinal.mk F ≤ Cardinal.aleph0) :
    Nonempty (F →+* PadicAlgCl 2) := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' ℚ F
  obtain ⟨ι', y, hy⟩ := exists_isTranscendenceBasis' ℚ (PadicAlgCl 2)
  have hι : Cardinal.mk ι ≤ Cardinal.aleph0 :=
    (Cardinal.mk_le_of_injective hx.1.injective).trans hF
  have hK : Cardinal.continuum ≤ Cardinal.mk (PadicAlgCl 2) :=
    (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[2]).trans
      (Cardinal.mk_le_of_injective (algebraMap ℚ_[2] (PadicAlgCl 2)).injective)
  have hι' : Cardinal.aleph0 < Cardinal.mk ι' := by
    by_contra hle
    push Not at hle
    have h1 := IsAlgClosed.cardinal_le_max_transcendence_basis y hy
    simp only [Cardinal.lift_id] at h1
    have h2 : Cardinal.mk (PadicAlgCl 2) ≤ Cardinal.aleph0 :=
      h1.trans (max_le (max_le Cardinal.mk_le_aleph0 hle) le_rfl)
    exact absurd (hK.trans h2) (not_le.mpr Cardinal.aleph0_lt_continuum)
  obtain ⟨e⟩ := (Cardinal.le_def ι ι').mp (hι.trans hι'.le)
  have hy' : AlgebraicIndependent ℚ (y ∘ e) := hy.1.comp e e.injective
  let ψ : Algebra.adjoin ℚ (Set.range x) →+* PadicAlgCl 2 :=
    (MvPolynomial.aeval (y ∘ e)).toRingHom.comp
      (hx.1.aevalEquiv.symm : Algebra.adjoin ℚ (Set.range x) →+* MvPolynomial ι ℚ)
  have hψ : Function.Injective ψ :=
    (algebraicIndependent_iff_injective_aeval.mp hy').comp hx.1.aevalEquiv.symm.injective
  let : Algebra (Algebra.adjoin ℚ (Set.range x)) (PadicAlgCl 2) := ψ.toAlgebra
  have : Module.IsTorsionFree (Algebra.adjoin ℚ (Set.range x)) (PadicAlgCl 2) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hψ
  have : Module.IsTorsionFree (Algebra.adjoin ℚ (Set.range x)) F :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr Subtype.val_injective
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range x)) F := hx.isAlgebraic
  exact ⟨(IsAlgClosed.lift : F →ₐ[Algebra.adjoin ℚ (Set.range x)] PadicAlgCl 2).toRingHom⟩

end AuxNs2588

theorem AuxNs2588 : auxDef_1753 := by
  intro hK k _ _
  rw [AuxNs2588.poly_iff_lem] at hK ⊢
  intro u m d r h
  let Ω := AlgebraicClosure k
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have h_step_54887 : AuxNs2588.AuxNs327 Ω (fun i => (u i).map (algebraMap k Ω))
      (m.map (algebraMap k Ω)) d r :=
    AuxNs2588.of_poly_ring_hom_lem_8 (algebraMap k Ω) (fun h2 h_step_256 => AuxNs2588.poly_of_ring_hom_lem_2 _ u m h2 h_step_256) h
  let S : Set Ω := Set.range fun p : Option (Fin 4) × ℕ =>
    algebraMap k Ω ((p.1.elim m u).coeff p.2)
  let E := IntermediateField.adjoin ℚ S
  let F := algebraicClosure E Ω
  have : IsAlgClosed F := (algebraicClosure.isAlgClosure E Ω).isAlgClosed
  have : CharZero F := ⟨fun a b hab => by
    have h' := congrArg (algebraMap F Ω) hab
    rw [map_natCast, map_natCast] at h'
    exact Nat.cast_injective h'⟩
  have hS : ∀ x ∈ S, x ∈ Set.range (algebraMap F Ω) := by
    intro x hx
    have hxE : x ∈ E := IntermediateField.subset_adjoin ℚ S hx
    have hxF : x ∈ F := F.algebraMap_mem ⟨x, hxE⟩
    exact ⟨⟨x, hxF⟩, rfl⟩
  have hlift : ∀ p : k[X], (∀ n, algebraMap k Ω (p.coeff n) ∈ S) →
      ∃ q : F[X], q.map (algebraMap F Ω) = p.map (algebraMap k Ω) := by
    intro p hp
    refine (Polynomial.mem_lifts _).mp ((Polynomial.lifts_iff_coeff_lifts _).mpr fun n => ?_)
    rw [Polynomial.coeff_map]
    exact hS _ (hp n)
  have hw : ∀ i, ∃ q : F[X], q.map (algebraMap F Ω) = (u i).map (algebraMap k Ω) :=
    fun i => hlift _ fun n => ⟨(some i, n), rfl⟩
  choose w hw using hw
  obtain ⟨m0, hm0⟩ := hlift m fun n => ⟨(none, n), rfl⟩
  have hF : AuxNs2588.AuxNs327 F w m0 d r := by
    refine AuxNs2588.of_poly_ring_hom_lem_33 (algebraMap F Ω)
      (AuxNs2588.poly_of_ring_hom_lem_4 (algebraMap F Ω) w m0) ?_
    have h_step_55675 : (fun i => (w i).map (algebraMap F Ω)) = fun i => (u i).map (algebraMap k Ω) :=
      funext hw
    rw [h_step_55675, hm0]
    exact h_step_54887
  have hcard : Cardinal.mk F ≤ Cardinal.aleph0 := by
    have hSc : Cardinal.mk S ≤ Cardinal.aleph0 :=
      Cardinal.mk_le_aleph0_iff.mpr (Set.countable_range _).to_subtype
    have hE : Cardinal.mk E ≤ Cardinal.aleph0 :=
      (IntermediateField.cardinalMk_adjoin_le ℚ S).trans
        (max_le (max_le Cardinal.mk_le_aleph0 hSc) le_rfl)
    have : Algebra.IsAlgebraic E F := algebraicClosure.isAlgebraic E Ω
    have : Module.IsTorsionFree E F :=
      Module.isTorsionFree_iff_algebraMap_injective.mpr (algebraMap E F).injective
    exact (Algebra.IsAlgebraic.cardinalMk_le_max E F).trans (max_le hE le_rfl)
  obtain ⟨ψ⟩ := AuxNs2588.aux_sym_268 F hcard
  have h_step_31753 := AuxNs2588.of_poly_ring_hom_lem_8 ψ (fun h2 h_step_256 => AuxNs2588.poly_of_ring_hom_lem_2 ψ w m0 h2 h_step_256) hF
  have hfin := hK _ _ _ _ h_step_31753
  have e1 : m.natDegree = m0.natDegree := by
    rw [← Polynomial.natDegree_map (algebraMap k Ω) (p := m), ← hm0, Polynomial.natDegree_map]
  rw [Polynomial.natDegree_map] at hfin
  rw [e1]
  exact hfin

end aux_sym_5167.aux_sym_6426
