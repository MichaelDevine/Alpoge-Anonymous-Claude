import Proofs.WittSubspace.LevelSevenIrredNatDeg

noncomputable section

namespace Arithmetic2.LevelSeven

open Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Polynomial Equiv
open Classical

namespace PolynomialRingsNs834

def MatrixLinearNs104 (k : Type) [Field k] (u : Fin 4 → k[X]) (m : k[X]) (d r : ℕ) : Prop :=
  ∑ i, u i = 0 ∧ (∀ i, u i ≠ 0) ∧ (∀ i j, i ≠ j → u i + u j ≠ 0) ∧
  (∀ π : k[X], Irreducible π → ∃ i, ¬ π ∣ u i) ∧ 0 < d ∧ (∃ i, (u i).natDegree = d) ∧
  (∀ i, (u i).natDegree = d ∨ ((u i).natDegree < d ∧ (u i).natDegree + 7 ≤ d + r)) ∧ m ≠ 0 ∧
  (∀ i (π : k[X]), Irreducible π → π ∣ u i → π ^ 7 ∣ u i * m)

theorem nat_deg_iff_lem_6 (k : Type) [Field k] :
    IsIrredNatDegSumExistsPred k ↔ ∀ u m d r, MatrixLinearNs104 k u m d r → 14 ≤ m.natDegree + r := by
  constructor
  · rintro h u m d r ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98, h_eq_hyp_32⟩
    exact h u m d r h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 h_eq_hyp_32
  · intro h u m d r h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 h_eq_hyp_32
    exact h u m d r ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98, h_eq_hyp_32⟩

theorem sum_mem_of_supp_lem_4 {A B : Type} [Field A] [Field B] (φ : A →+* B) (u : Fin 4 → A[X])
    (hu : ∃ i, u i ≠ 0) (h : ∀ π : A[X], Irreducible π → ∃ i, ¬ π ∣ u i) :
    ∀ π : B[X], Irreducible π → ∃ i, ¬ π ∣ (u i).map φ := by
  have hI : Ideal.span (Set.range u) = ⊤ := by
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨g, hg⟩ : ∃ g, Ideal.span (Set.range u) = Ideal.span {g} :=
      ⟨Submodule.IsPrincipal.generator _,
        (Submodule.IsPrincipal.span_singleton_generator (Ideal.span (Set.range u))).symm⟩
    have hgu : ¬ IsUnit g := fun hu' => coeff_ne_zero_of_val_lem (by rw [hg, Ideal.span_singleton_eq_top]; exact hu')
    have hdvd : ∀ i, g ∣ u i := fun i => by
      have hmem : u i ∈ Ideal.span (Set.range u) := Ideal.subset_span ⟨i, rfl⟩
      rw [hg] at hmem
      exact Ideal.mem_span_singleton.mp hmem
    obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ := hu
    have hg0 : g ≠ 0 := by
      rintro rfl
      exact matrix_linear_eq_zero_lem_1390 (zero_dvd_iff.mp (hdvd i0))
    obtain ⟨π, hπ, h_step_hyp_32382⟩ := WfDvdMonoid.exists_irreducible_factor hgu hg0
    obtain ⟨i, hi⟩ := h π hπ
    exact hi (h_step_hyp_32382.trans (hdvd i))
  have h_submodule_mem_hyp_24 : (1 : A[X]) ∈ Ideal.span (Set.range u) := by
    rw [hI]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h_submodule_mem_hyp_24
  intro π hπ
  by_contra core_arithmetic_eq_lem_7230
  push Not at core_arithmetic_eq_lem_7230
  have h1 : π ∣ (1 : B[X]) := by
    have mvpoly_poly_coeff_eq_lem_106 := congrArg (Polynomial.map φ) hc
    rw [Polynomial.map_one, Polynomial.map_sum] at mvpoly_poly_coeff_eq_lem_106
    rw [← mvpoly_poly_coeff_eq_lem_106]
    exact Finset.dvd_sum fun i _ => by
      rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_right (core_arithmetic_eq_lem_7230 i) _
  exact hπ.not_isUnit (isUnit_of_dvd_one h1)

theorem irred_exists_lem_4 {A B : Type} [Field A] [Field B] (φ : A →+* B) (u : Fin 4 → A[X])
    (h : ∀ π : B[X], Irreducible π → ∃ i, ¬ π ∣ (u i).map φ) :
    ∀ π : A[X], Irreducible π → ∃ i, ¬ π ∣ u i := by
  intro π hπ
  by_contra core_arithmetic_eq_lem_7230
  push Not at core_arithmetic_eq_lem_7230
  have IsPolyCoeffNatDegLePred6 : 0 < (π.map φ).natDegree := by
    rw [Polynomial.natDegree_map]
    exact hπ.natDegree_pos
  have h_eq_hyp_2426 : ¬ IsUnit (π.map φ) := fun hu => by
    rw [Polynomial.natDegree_eq_zero_of_isUnit hu] at IsPolyCoeffNatDegLePred6
    exact lt_irrefl 0 IsPolyCoeffNatDegLePred6
  have coeff_ne_zero_of_val_lem : π.map φ ≠ 0 := fun h0 => by
    rw [h0, Polynomial.natDegree_zero] at IsPolyCoeffNatDegLePred6
    exact lt_irrefl 0 IsPolyCoeffNatDegLePred6
  obtain ⟨ρ, hρ, h_step_hyp_29196⟩ := WfDvdMonoid.exists_irreducible_factor h_eq_hyp_2426 coeff_ne_zero_of_val_lem
  obtain ⟨i, hi⟩ := h ρ hρ
  exact hi (h_step_hyp_29196.trans (Polynomial.map_dvd φ (core_arithmetic_eq_lem_7230 i)))

theorem irred_dvd_lem_2 {A B : Type} [Field A] [Field B] [IsAlgClosed B] (φ : A →+* B)
    (u : Fin 4 → A[X]) (m : A[X]) (hu : ∀ i, u i ≠ 0)
    (h : ∀ i (π : A[X]), Irreducible π → π ∣ u i → π ^ 7 ∣ u i * m) :
    ∀ i (π : B[X]), Irreducible π → π ∣ (u i).map φ → π ^ 7 ∣ (u i).map φ * m.map φ := by
  intro i π hπ h_not_hyp_128
  let : Algebra A B := φ.toAlgebra
  obtain ⟨b, hb⟩ :=
    Polynomial.exists_root_of_degree_eq_one (IsAlgClosed.degree_eq_one_of_irreducible B hπ)
  have combinatoricsGraphDef_132 : Polynomial.aeval b (u i) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero h_not_hyp_128 hb
  have hint : IsIntegral A b := (show IsAlgebraic A b from ⟨u i, hu i, combinatoricsGraphDef_132⟩).isIntegral
  have hμ := h i (minpoly A b) (minpoly.irreducible hint) (minpoly.dvd A b combinatoricsGraphDef_132)
  have h1 : π ∣ (minpoly A b).map φ := by
    have hX : Polynomial.X - Polynomial.C b ∣ (minpoly A b).map φ := by
      rw [Polynomial.dvd_iff_isRoot]
      have witt_subspace_prop_of_mvpoly_poly_lem_138 := minpoly.aeval A b
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at witt_subspace_prop_of_mvpoly_poly_lem_138
      exact witt_subspace_prop_of_mvpoly_poly_lem_138
    have h_step_hyp_33332 : Polynomial.X - Polynomial.C b ∣ π := Polynomial.dvd_iff_isRoot.mpr hb
    exact ((Polynomial.irreducible_X_sub_C b).dvd_symm hπ h_step_hyp_33332).trans hX
  have mvpoly_poly_coeff_eq_lem_106 := Polynomial.map_dvd φ hμ
  rw [Polynomial.map_pow, Polynomial.map_mul] at mvpoly_poly_coeff_eq_lem_106
  exact (pow_dvd_pow_of_dvd h1 7).trans mvpoly_poly_coeff_eq_lem_106

theorem irred_dvd_lem_4 {A B : Type} [Field A] [Field B] [IsAlgClosed A] (φ : A →+* B)
    (u : Fin 4 → A[X]) (m : A[X])
    (h : ∀ i (π : B[X]), Irreducible π → π ∣ (u i).map φ → π ^ 7 ∣ (u i).map φ * m.map φ) :
    ∀ i (π : A[X]), Irreducible π → π ∣ u i → π ^ 7 ∣ u i * m := by
  intro i π hπ h_not_hyp_128
  have IsPolyCoeffNatDegLePred6 : (π.map φ).degree = 1 := by
    rw [Polynomial.degree_map]
    exact IsAlgClosed.degree_eq_one_of_irreducible A hπ
  have mvpoly_poly_coeff_eq_lem_106 := h i _ (Polynomial.irreducible_of_degree_eq_one IsPolyCoeffNatDegLePred6) (Polynomial.map_dvd φ h_not_hyp_128)
  rw [← Polynomial.map_pow, ← Polynomial.map_mul, Polynomial.map_dvd_map'] at mvpoly_poly_coeff_eq_lem_106
  exact mvpoly_poly_coeff_eq_lem_106

theorem polynomial_rings_eq_of_irred_lem {A B : Type} [Field A] [Field B] (φ : A →+* B) {u : Fin 4 → A[X]} {m : A[X]}
    {d r : ℕ}
    (h_step_hyp_6788 : (∀ i, u i ≠ 0) → (∀ i (π : A[X]), Irreducible π → π ∣ u i → π ^ 7 ∣ u i * m) →
      ∀ i (π : B[X]), Irreducible π → π ∣ (u i).map φ → π ^ 7 ∣ (u i).map φ * m.map φ)
    (h : MatrixLinearNs104 A u m d r) : MatrixLinearNs104 B (fun i => (u i).map φ) (m.map φ) d r := by
  obtain ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98, h_eq_hyp_32⟩ := h
  have hinj := φ.injective
  refine ⟨?_, fun i => (Polynomial.map_ne_zero_iff hinj).mpr (h2 i), fun i j hij => ?_,
    sum_mem_of_supp_lem_4 φ u ⟨0, h2 0⟩ h4, h5, ?_, ?_, (Polynomial.map_ne_zero_iff hinj).mpr h_dvd_hyp_98, h_step_hyp_6788 h2 h_eq_hyp_32⟩
  · rw [← Polynomial.map_sum, h1, Polynomial.map_zero]
  · rw [← Polynomial.map_add]
    exact (Polynomial.map_ne_zero_iff hinj).mpr (h3 i j hij)
  · obtain ⟨i, hi⟩ := core_arithmetic_eq_lem_23628
    exact ⟨i, by rw [Polynomial.natDegree_map]; exact hi⟩
  · intro i
    rw [Polynomial.natDegree_map]
    exact h7 i

theorem polynomial_rings_prop_of_irred_lem_4 {A B : Type} [Field A] [Field B] (φ : A →+* B) {u : Fin 4 → A[X]}
    {m : A[X]} {d r : ℕ}
    (h_step_hyp_6788 : (∀ i (π : B[X]), Irreducible π → π ∣ (u i).map φ → π ^ 7 ∣ (u i).map φ * m.map φ) →
      ∀ i (π : A[X]), Irreducible π → π ∣ u i → π ^ 7 ∣ u i * m)
    (h : MatrixLinearNs104 B (fun i => (u i).map φ) (m.map φ) d r) : MatrixLinearNs104 A u m d r := by
  obtain ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98, h_eq_hyp_32⟩ := h
  have hinj := φ.injective
  refine ⟨?_, fun i h0 => h2 i ?_, fun i j hij h0 => h3 i j hij ?_, irred_exists_lem_4 φ u h4, h5, ?_,
    ?_, fun h0 => h_dvd_hyp_98 ?_, h_step_hyp_6788 h_eq_hyp_32⟩
  · apply Polynomial.map_injective φ hinj
    rw [Polynomial.map_sum, Polynomial.map_zero]
    exact h1
  · simp only [h0, Polynomial.map_zero]
  · simp only
    rw [← Polynomial.map_add, h0, Polynomial.map_zero]
  · obtain ⟨i, hi⟩ := core_arithmetic_eq_lem_23628
    exact ⟨i, by rw [← Polynomial.natDegree_map φ]; exact hi⟩
  · intro i
    rw [← Polynomial.natDegree_map φ]
    exact h7 i
  · rw [h0, Polynomial.map_zero]

theorem mvpolyPolyDerivDef_2 (F : Type) [Field F] [CharZero F] (hF : Cardinal.mk F ≤ Cardinal.aleph0) :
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

end PolynomialRingsNs834

theorem PolynomialRingsNs834 : IsArtinGaloisEqPred240 := by
  intro hK k _ _
  rw [PolynomialRingsNs834.nat_deg_iff_lem_6] at hK ⊢
  intro u m d r h
  let Ω := AlgebraicClosure k
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have h_step_hyp_61992 : PolynomialRingsNs834.MatrixLinearNs104 Ω (fun i => (u i).map (algebraMap k Ω))
      (m.map (algebraMap k Ω)) d r :=
    PolynomialRingsNs834.polynomial_rings_eq_of_irred_lem (algebraMap k Ω) (fun h2 h_eq_hyp_32 => PolynomialRingsNs834.irred_dvd_lem_2 _ u m h2 h_eq_hyp_32) h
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
  have hF : PolynomialRingsNs834.MatrixLinearNs104 F w m0 d r := by
    refine PolynomialRingsNs834.polynomial_rings_prop_of_irred_lem_4 (algebraMap F Ω)
      (PolynomialRingsNs834.irred_dvd_lem_4 (algebraMap F Ω) w m0) ?_
    have h_eq_hyp_9734 : (fun i => (w i).map (algebraMap F Ω)) = fun i => (u i).map (algebraMap k Ω) :=
      funext hw
    rw [h_eq_hyp_9734, hm0]
    exact h_step_hyp_61992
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
  obtain ⟨ψ⟩ := PolynomialRingsNs834.mvpolyPolyDerivDef_2 F hcard
  have h_step_hyp_35992 := PolynomialRingsNs834.polynomial_rings_eq_of_irred_lem ψ (fun h2 h_eq_hyp_32 => PolynomialRingsNs834.irred_dvd_lem_2 ψ w m0 h2 h_eq_hyp_32) hF
  have hfin := hK _ _ _ _ h_step_hyp_35992
  have e1 : m.natDegree = m0.natDegree := by
    rw [← Polynomial.natDegree_map (algebraMap k Ω) (p := m), ← hm0, Polynomial.natDegree_map]
  rw [Polynomial.natDegree_map] at hfin
  rw [e1]
  exact hfin

end Arithmetic2.LevelSeven
