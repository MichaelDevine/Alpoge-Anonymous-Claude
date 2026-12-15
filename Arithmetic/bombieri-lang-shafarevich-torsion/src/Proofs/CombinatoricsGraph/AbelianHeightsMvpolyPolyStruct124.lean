module
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyTot

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {ι : Type} [DecidableEq ι] {K : Type} [Field K]

private abbrev MvpolyPolyStruct124 (y : ι) (K : Type) [Field K] : Type :=
  AlgebraicClosure (FractionRing (MvPolynomial {v // v ≠ y} K))

private def mvpolyPolyDef_1152 (y : ι) :
    MvPolynomial {v // v ≠ y} K →+* MvpolyPolyStruct124 y K :=
  (algebraMap (FractionRing (MvPolynomial {v // v ≠ y} K)) (MvpolyPolyStruct124 y K)).comp
    (algebraMap (MvPolynomial {v // v ≠ y} K) (FractionRing (MvPolynomial {v // v ≠ y} K)))

omit [DecidableEq ι] in
private lemma inj_prop_lem_48 (y : ι) :
    Function.Injective (mvpolyPolyDef_1152 (K := K) y) := by
  unfold mvpolyPolyDef_1152
  rw [RingHom.coe_comp]
  exact (algebraMap (FractionRing (MvPolynomial {v // v ≠ y} K))
    (MvpolyPolyStruct124 y K)).injective.comp (IsFractionRing.injective (MvPolynomial {v // v ≠ y} K) _)

private def mvpolyPolyDef_286 (y : ι) : K →+* MvpolyPolyStruct124 y K :=
  (mvpolyPolyDef_1152 y).comp C

private def mvpolyPolyInjDef_6 (y : ι) : MvPolynomial ι K →+* Polynomial (MvpolyPolyStruct124 y K) :=
  (Polynomial.mapRingHom (mvpolyPolyDef_1152 y)).comp
    ((optionEquivLeft K {v // v ≠ y}).toRingEquiv.toRingHom.comp
      (rename (Equiv.optionSubtypeNe y).symm).toRingHom)

private lemma mvpoly_poly_inj_le_lem_4 (y : ι) : Function.Injective (mvpolyPolyInjDef_6 (K := K) y) :=
  (Polynomial.map_injective _ (inj_prop_lem_48 y)).comp
    ((optionEquivLeft K _).injective.comp (rename_injective _ (Equiv.injective _)))

private lemma deg_nat_deg_le_of_mvpoly_poly_lem_8 (y : ι) (p : MvPolynomial ι K) :
    (mvpolyPolyInjDef_6 y p).natDegree ≤ p.degreeOf y := by
  rw [degreeOf_eq_natDegree y p]
  exact Polynomial.natDegree_map_le

private lemma mvpoly_poly_eq_lem_1828 (y : ι) :
    mvpolyPolyInjDef_6 y (X y : MvPolynomial ι K) = Polynomial.X := by
  simp [mvpolyPolyInjDef_6, optionEquivLeft_X_none]

private lemma mvpoly_poly_eq_lem_844 {y v : ι} (h : v ≠ y) :
    mvpolyPolyInjDef_6 y (X v : MvPolynomial ι K) = Polynomial.C (mvpolyPolyDef_1152 y (X ⟨v, h⟩)) := by
  simp [mvpolyPolyInjDef_6, Equiv.optionSubtypeNe_symm_of_ne h, optionEquivLeft_X_some]

private lemma mvpoly_poly_eq_lem_1972 (y : ι) (a : K) :
    mvpolyPolyInjDef_6 y (C a : MvPolynomial ι K) = Polynomial.C (mvpolyPolyDef_286 y a) := by
  simp [mvpolyPolyInjDef_6, mvpolyPolyDef_286, optionEquivLeft_C]

private def mvpolyPolyDef_30 (y : ι) (ρ : MvpolyPolyStruct124 y K) (v : ι) : MvpolyPolyStruct124 y K :=
  if h : v = y then ρ else mvpolyPolyDef_1152 y (X ⟨v, h⟩)

private lemma combinatorics_graph_eq_of_mvpoly_poly_lem_6 (y : ι) (ρ : MvpolyPolyStruct124 y K) (p : MvPolynomial ι K) :
    (mvpolyPolyInjDef_6 y p).eval ρ = eval₂Hom (mvpolyPolyDef_286 y) (mvpolyPolyDef_30 y ρ) p := by
  have key : (Polynomial.evalRingHom ρ).comp (mvpolyPolyInjDef_6 y) =
      eval₂Hom (mvpolyPolyDef_286 y) (mvpolyPolyDef_30 y ρ) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [mvpoly_poly_eq_lem_1972]
    · intro v
      by_cases h : v = y
      · subst h
        simp [mvpoly_poly_eq_lem_1828, mvpolyPolyDef_30]
      · simp [mvpoly_poly_eq_lem_844 h, mvpolyPolyDef_30, h]
  exact RingHom.congr_fun key p

private lemma poly_deriv_eq_of_mvpoly_lem_24 (y : ι) (p : MvPolynomial ι K) :
    Polynomial.derivative (mvpolyPolyInjDef_6 y p) = mvpolyPolyInjDef_6 y (pderiv y p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [mvpoly_poly_eq_lem_1972]
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      map_add, map_mul, map_mul, pderiv_X]
    by_cases h : v = y
    · subst h
      simp [mvpoly_poly_eq_lem_1828]
      ring
    · simp [mvpoly_poly_eq_lem_844 h, Ne.symm h]
      ring

private lemma combinatorics_graph_ne_zero_of_mvpoly_poly_lem_10 (y : ι) {p : MvPolynomial ι K} (hy : y ∉ p.vars)
    (hp : p ≠ 0) (ρ : MvpolyPolyStruct124 y K) : (mvpolyPolyInjDef_6 y p).eval ρ ≠ 0 := by
  have h0 : (mvpolyPolyInjDef_6 y p).natDegree = 0 := by
    refine Nat.eq_zero_of_le_zero ((deg_nat_deg_le_of_mvpoly_poly_lem_8 y p).trans (le_of_eq ?_))
    rw [degreeOf_def, Multiset.count_eq_zero]
    intro hm
    exact hy (by rw [vars_def]; exact Multiset.mem_toFinset.2 hm)
  have hc := Polynomial.eq_C_of_natDegree_eq_zero h0
  intro he
  rw [hc, Polynomial.eval_C] at he
  rw [he, map_zero, ← map_zero (mvpolyPolyInjDef_6 (K := K) y)] at hc
  exact hp (mvpoly_poly_inj_le_lem_4 y hc)

omit [DecidableEq ι] in
private lemma combinatorics_graph_eq_of_mvpoly_poly_lem_86 {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) {g₁ g₂ : ι → S} {p : MvPolynomial ι R}
    (h : ∀ v ∈ p.vars, g₁ v = g₂ v) :
    eval₂Hom f g₁ p = eval₂Hom f g₂ p :=
  eval₂Hom_congr' rfl (fun i hi _ => h i hi) rfl

omit [DecidableEq ι] in
private lemma combinatorics_graph_eq_of_mvpoly_poly_lem_66 {S : Type*} [CommRing S] {_ : Algebra ℤ S} (x : ι → S)
    (q : MvPolynomial ι ℤ) : aeval x q = eval₂Hom (Int.castRingHom S) x q := by
  rw [aeval_def, coe_eval₂Hom, RingHom.ext_int (algebraMap ℤ S) (Int.castRingHom S)]

omit [DecidableEq ι] in
private lemma combinatorics_graph_eq_of_mvpoly_poly_lem_2 (y : ι) (x : ι → MvpolyPolyStruct124 y K) (q : MvPolynomial ι ℤ) :
    eval₂Hom (mvpolyPolyDef_286 y) x (map (Int.castRingHom K) q) =
      eval₂Hom (Int.castRingHom (MvpolyPolyStruct124 y K)) x q := by
  rw [coe_eval₂Hom, coe_eval₂Hom, eval₂_map]
  congr 1
  exact RingHom.ext_int _ _

omit [DecidableEq ι] in
private lemma deg_le_of_mvpoly_poly_lem {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (v : ι) (p : MvPolynomial ι R) : (map f p).degreeOf v ≤ p.degreeOf v := by
  classical
  rw [degreeOf_def, degreeOf_def]
  exact Multiset.count_le_of_le _ degrees_map_le

theorem mvpoly_poly_ne_zero_lem_66 : MvpolyPolyDegStruct := by
  intro ι _ V P K _ r hrv hrd hΔ h_mem_hyp_1406
  classical
  have mvpoly_poly_coeff_eq_lem_106 : ∀ q : MvPolynomial ι ℤ, q ∣ V.Δ → map (Int.castRingHom K) q ≠ 0 := by
    intro q hq h0
    apply hΔ
    have := map_dvd (map (Int.castRingHom K)) hq
    rw [h0] at this
    exact zero_dvd_iff.mp this
  have h_supp_mem_hyp_54 : ∀ q : MvPolynomial ι ℤ, (∀ v ∈ q.vars, v ∉ V.dependent) →
      P.tower ∉ (map (Int.castRingHom K) q).vars :=
    fun q hq hy => hq _ (vars_map (p := q) (f := Int.castRingHom K) hy) P.convex_measure_eventually_lem_12
  have hG := P.deg_eq_fld
  set G := V.eqn ⟨P.tower, P.convex_measure_eventually_lem_12⟩ with h_step_hyp_17858
  set g := mvpolyPolyInjDef_6 P.tower (map (Int.castRingHom K) G) with h_step_hyp_50890
  have hlead := combinatorics_graph_ne_zero_of_mvpoly_poly_lem_10 P.tower (h_supp_mem_hyp_54 _ P.prop_fld_84)
    (mvpoly_poly_coeff_eq_lem_106 _ P.val_fld_3820)
  have h_nat_deg_eq_zero_hyp : (mvpolyPolyInjDef_6 P.tower (map (Int.castRingHom K) P.leading)).natDegree = 0 := by
    refine Nat.eq_zero_of_le_zero ((deg_nat_deg_le_of_mvpoly_poly_lem_8 _ _).trans (le_of_eq ?_))
    rw [degreeOf_def, Multiset.count_eq_zero]
    intro hm
    exact h_supp_mem_hyp_54 _ P.prop_fld_84 (by rw [vars_def]; exact Multiset.mem_toFinset.2 hm)
  have hlc := Polynomial.eq_C_of_natDegree_eq_zero h_nat_deg_eq_zero_hyp
  have hc0 : (mvpolyPolyInjDef_6 P.tower (map (Int.castRingHom K) P.leading)).coeff 0 ≠ 0 := by
    have h := hlead 0
    rwa [hlc, Polynomial.eval_C] at h
  have h_nat_deg_le_hyp_24 : g.natDegree = P.degree := by
    rw [h_step_hyp_50890, hG, map_add, map_mul, map_pow, map_add, map_mul, map_pow, hlc, map_X,
      mvpoly_poly_eq_lem_1828, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_C_mul_X_pow _ _ hc0
    · rw [Polynomial.natDegree_C_mul_X_pow _ _ hc0]
      exact (deg_nat_deg_le_of_mvpoly_poly_lem_8 _ _).trans_lt
        ((deg_le_of_mvpoly_poly_lem _ _ _).trans_lt P.deg_lt_fld)
  have hg0 : g ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at h_nat_deg_le_hyp_24
    exact P.degree_pos.ne h_nat_deg_le_hyp_24
  have h_step_hyp_37360 : ∀ ρ, g.IsRoot ρ → ¬ (Polynomial.derivative g).IsRoot ρ := by
    intro ρ hρ hd
    have hb := congrArg (fun q => (mvpolyPolyInjDef_6 P.tower (map (Int.castRingHom K) q)).eval ρ)
      P.artin_galois_eq_lem_1140
    simp only [map_add, map_mul, Polynomial.eval_add, Polynomial.eval_mul] at hb
    rw [← pderiv_map, ← poly_deriv_eq_of_mvpoly_lem_24, ← h_step_hyp_50890] at hb
    rw [Polynomial.IsRoot.def] at hρ hd
    rw [hρ, hd, mul_zero, mul_zero, add_zero] at hb
    exact combinatorics_graph_ne_zero_of_mvpoly_poly_lem_10 P.tower (h_supp_mem_hyp_54 _ P.discr_mem_fld)
      (mvpoly_poly_coeff_eq_lem_106 _ P.discr_dvd_fld) ρ hb.symm
  have h_step_hyp_39696 : g.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro t
    rw [Polynomial.count_roots]
    by_contra h
    obtain ⟨h0, h1⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hg0).1 (not_le.1 h)
    exact h_step_hyp_37360 t h0 h1
  have hcard : g.roots.toFinset.card = P.degree := by
    rw [Multiset.toFinset_card_of_nodup h_step_hyp_39696, IsAlgClosed.card_roots_eq_natDegree, h_nat_deg_le_hyp_24]
  have h_mem_hyp_3676 : ∀ ρ ∈ g.roots.toFinset, (mvpolyPolyInjDef_6 P.tower r).eval ρ = 0 := by
    intro ρ hρ
    have witt_subspace_prop_of_mvpoly_poly_lem_138 : g.eval ρ = 0 := (Polynomial.mem_roots hg0).1 (Multiset.mem_toFinset.1 hρ)
    set pt := mvpolyPolyDef_30 P.tower ρ with matrix_linear_exists_lem_288
    set ev := eval₂Hom (Int.castRingHom (MvpolyPolyStruct124 P.tower K)) with matrix_linear_eq_of_mvpoly_poly_lem_12
    let x : ι → MvpolyPolyStruct124 P.tower K := fun v =>
      if v ∈ V.dependent ∧ v ≠ P.tower then ev pt (P.mvpolyPolyMvpolyDef_170 v) / ev pt P.denominator
      else pt v
    have h_step_hyp_48690 : ∀ v, (v ∉ V.dependent ∨ v = P.tower) → x v = pt v := by
      intro v core_arithmetic_eq_lem_15176
      simp only [x]
      rw [ite_eq_right (by tauto)]
    have hden : ev pt P.denominator ≠ 0 := by
      rw [matrix_linear_eq_of_mvpoly_poly_lem_12, ← combinatorics_graph_eq_of_mvpoly_poly_lem_2, ← combinatorics_graph_eq_of_mvpoly_poly_lem_6]
      exact combinatorics_graph_ne_zero_of_mvpoly_poly_lem_10 P.tower (h_supp_mem_hyp_54 _ P.prop_fld_316)
        (mvpoly_poly_coeff_eq_lem_106 _ P.val_fld_5818) ρ
    have heq : ∀ i, eval₂Hom (Int.castRingHom (MvpolyPolyStruct124 P.tower K)) x (V.eqn i) = 0 := by
      rintro ⟨i, hi⟩
      by_cases h_lt_hyp_560 : i = P.tower
      · have hsub : (⟨i, hi⟩ : V.dependent) = ⟨P.tower, P.convex_measure_eventually_lem_12⟩ := Subtype.ext h_lt_hyp_560
        rw [hsub, combinatorics_graph_eq_of_mvpoly_poly_lem_86 _ (g₂ := pt)
          (fun v core_arithmetic_eq_lem_15176 => h_step_hyp_48690 v (P.prop_fld_638 v core_arithmetic_eq_lem_15176)), ← h_step_hyp_17858, ← combinatorics_graph_eq_of_mvpoly_poly_lem_2,
          ← combinatorics_graph_eq_of_mvpoly_poly_lem_6, ← h_step_hyp_50890]
        exact witt_subspace_prop_of_mvpoly_poly_lem_138
      · rw [P.prop_fld_1286 ⟨i, hi⟩ h_lt_hyp_560, map_sub, map_mul, eval₂Hom_X',
          combinatorics_graph_eq_of_mvpoly_poly_lem_86 _ (g₂ := pt)
            (fun v core_arithmetic_eq_lem_15176 => h_step_hyp_48690 v (Or.inl (P.prop_fld_316 v core_arithmetic_eq_lem_15176))),
          combinatorics_graph_eq_of_mvpoly_poly_lem_86 _ (g₂ := pt) (p := P.mvpolyPolyMvpolyDef_170 i)
            (fun v core_arithmetic_eq_lem_15176 => h_step_hyp_48690 v (P.prop_fld_1594 i hi h_lt_hyp_560 v core_arithmetic_eq_lem_15176))]
        simp only [x, ite_eq_left (And.intro hi h_lt_hyp_560)]
        rw [← matrix_linear_eq_of_mvpoly_poly_lem_12, mul_div_cancel₀ _ hden, sub_self]
    have hr := @h_mem_hyp_1406 (MvpolyPolyStruct124 P.tower K) _ (mvpolyPolyDef_286 P.tower).toAlgebra x
      (fun i => by rw [combinatorics_graph_eq_of_mvpoly_poly_lem_66]; exact heq i)
    rw [combinatorics_graph_eq_of_mvpoly_poly_lem_6, ← combinatorics_graph_eq_of_mvpoly_poly_lem_86 _ (fun v core_arithmetic_eq_lem_15176 => h_step_hyp_48690 v (hrv v core_arithmetic_eq_lem_15176))]
    exact hr
  have witt_subspace_eq_zero_lem_174 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (mvpolyPolyInjDef_6 P.tower r)
    g.roots.toFinset h_mem_hyp_3676 (by rw [hcard]; exact (deg_nat_deg_le_of_mvpoly_poly_lem_8 _ r).trans_lt hrd)
  exact mvpoly_poly_inj_le_lem_4 P.tower (witt_subspace_eq_zero_lem_174.trans (map_zero _).symm)

end Arithmetic2.AbelianHeights
