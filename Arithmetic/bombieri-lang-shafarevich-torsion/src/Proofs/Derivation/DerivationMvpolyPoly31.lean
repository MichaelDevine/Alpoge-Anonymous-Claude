module
public import Proofs.MvPolynomial.MvpolyFinsetAeval

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

variable {ι : Type} [DecidableEq ι] {K : Type} [Field K]

private abbrev auxDef_4370 (y : ι) (K : Type) [Field K] : Type :=
  AlgebraicClosure (FractionRing (MvPolynomial {v // v ≠ y} K))

private def mvpolyLocalizationRingHomDef_7 (y : ι) :
    MvPolynomial {v // v ≠ y} K →+* auxDef_4370 y K :=
  (algebraMap (FractionRing (MvPolynomial {v // v ≠ y} K)) (auxDef_4370 y K)).comp
    (algebraMap (MvPolynomial {v // v ≠ y} K) (FractionRing (MvPolynomial {v // v ≠ y} K)))

omit [DecidableEq ι] in
private lemma aux_injective_lem_92 (y : ι) :
    Function.Injective (mvpolyLocalizationRingHomDef_7 (K := K) y) := by
  unfold mvpolyLocalizationRingHomDef_7
  rw [RingHom.coe_comp]
  exact (algebraMap (FractionRing (MvPolynomial {v // v ≠ y} K))
    (auxDef_4370 y K)).injective.comp (IsFractionRing.injective (MvPolynomial {v // v ≠ y} K) _)

private def ringHomDef_28 (y : ι) : K →+* auxDef_4370 y K :=
  (mvpolyLocalizationRingHomDef_7 y).comp C

private def mvpolyPolyRingHomDef_8 (y : ι) : MvPolynomial ι K →+* Polynomial (auxDef_4370 y K) :=
  (Polynomial.mapRingHom (mvpolyLocalizationRingHomDef_7 y)).comp
    ((optionEquivLeft K {v // v ≠ y}).toRingEquiv.toRingHom.comp
      (rename (Equiv.optionSubtypeNe y).symm).toRingHom)

private lemma aux_injective_lem_253 (y : ι) : Function.Injective (mvpolyPolyRingHomDef_8 (K := K) y) :=
  (Polynomial.map_injective _ (aux_injective_lem_92 y)).comp
    ((optionEquivLeft K _).injective.comp (rename_injective _ (Equiv.injective _)))

private lemma poly_le_of_mvpoly_lem_14 (y : ι) (p : MvPolynomial ι K) :
    (mvpolyPolyRingHomDef_8 y p).natDegree ≤ p.degreeOf y := by
  rw [degreeOf_eq_natDegree y p]
  exact Polynomial.natDegree_map_le

private lemma mvpoly_poly_eq_lem_68 (y : ι) :
    mvpolyPolyRingHomDef_8 y (X y : MvPolynomial ι K) = Polynomial.X := by
  simp [mvpolyPolyRingHomDef_8, optionEquivLeft_X_none]

private lemma mvpoly_poly_eq_lem_32 {y v : ι} (h : v ≠ y) :
    mvpolyPolyRingHomDef_8 y (X v : MvPolynomial ι K) = Polynomial.C (mvpolyLocalizationRingHomDef_7 y (X ⟨v, h⟩)) := by
  simp [mvpolyPolyRingHomDef_8, Equiv.optionSubtypeNe_symm_of_ne h, optionEquivLeft_X_some]

private lemma mvpoly_poly_eq_lem_75 (y : ι) (a : K) :
    mvpolyPolyRingHomDef_8 y (C a : MvPolynomial ι K) = Polynomial.C (ringHomDef_28 y a) := by
  simp [mvpolyPolyRingHomDef_8, ringHomDef_28, optionEquivLeft_C]

private def aux_sym_174 (y : ι) (ρ : auxDef_4370 y K) (v : ι) : auxDef_4370 y K :=
  if h : v = y then ρ else mvpolyLocalizationRingHomDef_7 y (X ⟨v, h⟩)

private lemma eval_eq_of_mvpoly_lem_6 (y : ι) (ρ : auxDef_4370 y K) (p : MvPolynomial ι K) :
    (mvpolyPolyRingHomDef_8 y p).eval ρ = eval₂Hom (ringHomDef_28 y) (aux_sym_174 y ρ) p := by
  have key : (Polynomial.evalRingHom ρ).comp (mvpolyPolyRingHomDef_8 y) =
      eval₂Hom (ringHomDef_28 y) (aux_sym_174 y ρ) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [mvpoly_poly_eq_lem_75]
    · intro v
      by_cases h : v = y
      · subst h
        simp [mvpoly_poly_eq_lem_68, aux_sym_174]
      · simp [mvpoly_poly_eq_lem_32 h, aux_sym_174, h]
  exact RingHom.congr_fun key p

private lemma mvpoly_poly_eq_lem_33 (y : ι) (p : MvPolynomial ι K) :
    Polynomial.derivative (mvpolyPolyRingHomDef_8 y p) = mvpolyPolyRingHomDef_8 y (pderiv y p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [mvpoly_poly_eq_lem_75]
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      map_add, map_mul, map_mul, pderiv_X]
    by_cases h : v = y
    · subst h
      simp [mvpoly_poly_eq_lem_68]
      ring
    · simp [mvpoly_poly_eq_lem_32 h, Ne.symm h]
      ring

private lemma eval_ne_zero_of_mvpoly_lem_8 (y : ι) {p : MvPolynomial ι K} (hy : y ∉ p.vars)
    (hp : p ≠ 0) (ρ : auxDef_4370 y K) : (mvpolyPolyRingHomDef_8 y p).eval ρ ≠ 0 := by
  have h0 : (mvpolyPolyRingHomDef_8 y p).natDegree = 0 := by
    refine Nat.eq_zero_of_le_zero ((poly_le_of_mvpoly_lem_14 y p).trans (le_of_eq ?_))
    rw [degreeOf_def, Multiset.count_eq_zero]
    intro hm
    exact hy (by rw [vars_def]; exact Multiset.mem_toFinset.2 hm)
  have hc := Polynomial.eq_C_of_natDegree_eq_zero h0
  intro he
  rw [hc, Polynomial.eval_C] at he
  rw [he, map_zero, ← map_zero (mvpolyPolyRingHomDef_8 (K := K) y)] at hc
  exact hp (aux_injective_lem_253 y hc)

omit [DecidableEq ι] in
private lemma eval_eq_of_mvpoly_ring_hom_lem_38 {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) {g₁ g₂ : ι → S} {p : MvPolynomial ι R}
    (h : ∀ v ∈ p.vars, g₁ v = g₂ v) :
    eval₂Hom f g₁ p = eval₂Hom f g₂ p :=
  eval₂Hom_congr' rfl (fun i hi _ => h i hi) rfl

omit [DecidableEq ι] in
private lemma aeval_eq_of_mvpoly_lem_186 {S : Type*} [CommRing S] {_ : Algebra ℤ S} (x : ι → S)
    (q : MvPolynomial ι ℤ) : aeval x q = eval₂Hom (Int.castRingHom S) x q := by
  rw [aeval_def, coe_eval₂Hom, RingHom.ext_int (algebraMap ℤ S) (Int.castRingHom S)]

omit [DecidableEq ι] in
private lemma eval_of_mvpoly_lem_2 (y : ι) (x : ι → auxDef_4370 y K) (q : MvPolynomial ι ℤ) :
    eval₂Hom (ringHomDef_28 y) x (map (Int.castRingHom K) q) =
      eval₂Hom (Int.castRingHom (auxDef_4370 y K)) x q := by
  rw [coe_eval₂Hom, coe_eval₂Hom, eval₂_map]
  congr 1
  exact RingHom.ext_int _ _

omit [DecidableEq ι] in
private lemma le_of_mvpoly_ring_hom_lem {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (v : ι) (p : MvPolynomial ι R) : (map f p).degreeOf v ≤ p.degreeOf v := by
  classical
  rw [degreeOf_def, degreeOf_def]
  exact Multiset.count_le_of_le _ degrees_map_le

theorem aux_lem_5901 : mvpolyAevalDef_10 := by
  intro ι _ V P K _ r hrv hrd hΔ h_step_17180
  classical
  have aux_sym_5060 : ∀ q : MvPolynomial ι ℤ, q ∣ V.Δ → map (Int.castRingHom K) q ≠ 0 := by
    intro q hq h0
    apply hΔ
    have := map_dvd (map (Int.castRingHom K)) hq
    rw [h0] at this
    exact zero_dvd_iff.mp this
  have h_step_31574 : ∀ q : MvPolynomial ι ℤ, (∀ v ∈ q.vars, v ∉ V.dependent) →
      P.aux_sym_8097 ∉ (map (Int.castRingHom K) q).vars :=
    fun q hq hy => hq _ (vars_map (p := q) (f := Int.castRingHom K) hy) P.aux_sym_714
  have hG := P.fld_342
  set G := V.eqn ⟨P.aux_sym_8097, P.aux_sym_714⟩ with h_step_15761
  set g := mvpolyPolyRingHomDef_8 P.aux_sym_8097 (map (Int.castRingHom K) G) with h_step_45057
  have hlead := eval_ne_zero_of_mvpoly_lem_8 P.aux_sym_8097 (h_step_31574 _ P.fld_100)
    (aux_sym_5060 _ P.fld_1688)
  have h_step_9513 : (mvpolyPolyRingHomDef_8 P.aux_sym_8097 (map (Int.castRingHom K) P.leading)).natDegree = 0 := by
    refine Nat.eq_zero_of_le_zero ((poly_le_of_mvpoly_lem_14 _ _).trans (le_of_eq ?_))
    rw [degreeOf_def, Multiset.count_eq_zero]
    intro hm
    exact h_step_31574 _ P.fld_100 (by rw [vars_def]; exact Multiset.mem_toFinset.2 hm)
  have hlc := Polynomial.eq_C_of_natDegree_eq_zero h_step_9513
  have hc0 : (mvpolyPolyRingHomDef_8 P.aux_sym_8097 (map (Int.castRingHom K) P.leading)).coeff 0 ≠ 0 := by
    have h := hlead 0
    rwa [hlc, Polynomial.eval_C] at h
  have h_step_10762 : g.natDegree = P.degree := by
    rw [h_step_45057, hG, map_add, map_mul, map_pow, map_add, map_mul, map_pow, hlc, map_X,
      mvpoly_poly_eq_lem_68, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_C_mul_X_pow _ _ hc0
    · rw [Polynomial.natDegree_C_mul_X_pow _ _ hc0]
      exact (poly_le_of_mvpoly_lem_14 _ _).trans_lt
        ((le_of_mvpoly_ring_hom_lem _ _ _).trans_lt P.fld_2325)
  have hg0 : g ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at h_step_10762
    exact P.degree_pos.ne h_step_10762
  have h_step_32982 : ∀ ρ, g.IsRoot ρ → ¬ (Polynomial.derivative g).IsRoot ρ := by
    intro ρ hρ hd
    have hb := congrArg (fun q => (mvpolyPolyRingHomDef_8 P.aux_sym_8097 (map (Int.castRingHom K) q)).eval ρ)
      P.aux_sym_1393
    simp only [map_add, map_mul, Polynomial.eval_add, Polynomial.eval_mul] at hb
    rw [← pderiv_map, ← mvpoly_poly_eq_lem_33, ← h_step_45057] at hb
    rw [Polynomial.IsRoot.def] at hρ hd
    rw [hρ, hd, mul_zero, mul_zero, add_zero] at hb
    exact eval_ne_zero_of_mvpoly_lem_8 P.aux_sym_8097 (h_step_31574 _ P.fld_214)
      (aux_sym_5060 _ P.fld_1295) ρ hb.symm
  have h_step_35044 : g.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro t
    rw [Polynomial.count_roots]
    by_contra h
    obtain ⟨h0, h1⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hg0).1 (not_le.1 h)
    exact h_step_32982 t h0 h1
  have hcard : g.roots.toFinset.card = P.degree := by
    rw [Multiset.toFinset_card_of_nodup h_step_35044, IsAlgClosed.card_roots_eq_natDegree, h_step_10762]
  have h_step_47190 : ∀ ρ ∈ g.roots.toFinset, (mvpolyPolyRingHomDef_8 P.aux_sym_8097 r).eval ρ = 0 := by
    intro ρ hρ
    have aux_sym_5102 : g.eval ρ = 0 := (Polynomial.mem_roots hg0).1 (Multiset.mem_toFinset.1 hρ)
    set pt := aux_sym_174 P.aux_sym_8097 ρ with aux_sym_2202
    set ev := eval₂Hom (Int.castRingHom (auxDef_4370 P.aux_sym_8097 K)) with aux_sym_398
    let x : ι → auxDef_4370 P.aux_sym_8097 K := fun v =>
      if v ∈ V.dependent ∧ v ≠ P.aux_sym_8097 then ev pt (P.aux_sym_4433 v) / ev pt P.denominator
      else pt v
    have h_step_43093 : ∀ v, (v ∉ V.dependent ∨ v = P.aux_sym_8097) → x v = pt v := by
      intro v aux_sym_6589
      simp only [x]
      rw [ite_eq_right (by tauto)]
    have hden : ev pt P.denominator ≠ 0 := by
      rw [aux_sym_398, ← eval_of_mvpoly_lem_2, ← eval_eq_of_mvpoly_lem_6]
      exact eval_ne_zero_of_mvpoly_lem_8 P.aux_sym_8097 (h_step_31574 _ P.fld_414)
        (aux_sym_5060 _ P.fld_2572) ρ
    have heq : ∀ i, eval₂Hom (Int.castRingHom (auxDef_4370 P.aux_sym_8097 K)) x (V.eqn i) = 0 := by
      rintro ⟨i, hi⟩
      by_cases h_step_14855 : i = P.aux_sym_8097
      · have hsub : (⟨i, hi⟩ : V.dependent) = ⟨P.aux_sym_8097, P.aux_sym_714⟩ := Subtype.ext h_step_14855
        rw [hsub, eval_eq_of_mvpoly_ring_hom_lem_38 _ (g₂ := pt)
          (fun v aux_sym_6589 => h_step_43093 v (P.aux_sym_3335 v aux_sym_6589)), ← h_step_15761, ← eval_of_mvpoly_lem_2,
          ← eval_eq_of_mvpoly_lem_6, ← h_step_45057]
        exact aux_sym_5102
      · rw [P.fld_1640 ⟨i, hi⟩ h_step_14855, map_sub, map_mul, eval₂Hom_X',
          eval_eq_of_mvpoly_ring_hom_lem_38 _ (g₂ := pt)
            (fun v aux_sym_6589 => h_step_43093 v (Or.inl (P.fld_414 v aux_sym_6589))),
          eval_eq_of_mvpoly_ring_hom_lem_38 _ (g₂ := pt) (p := P.aux_sym_4433 i)
            (fun v aux_sym_6589 => h_step_43093 v (P.aux_sym_7639 i hi h_step_14855 v aux_sym_6589))]
        simp only [x, ite_eq_left (And.intro hi h_step_14855)]
        rw [← aux_sym_398, mul_div_cancel₀ _ hden, sub_self]
    have hr := @h_step_17180 (auxDef_4370 P.aux_sym_8097 K) _ (ringHomDef_28 P.aux_sym_8097).toAlgebra x
      (fun i => by rw [aeval_eq_of_mvpoly_lem_186]; exact heq i)
    rw [eval_eq_of_mvpoly_lem_6, ← eval_eq_of_mvpoly_ring_hom_lem_38 _ (fun v aux_sym_6589 => h_step_43093 v (hrv v aux_sym_6589))]
    exact hr
  have aux_sym_6647 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (mvpolyPolyRingHomDef_8 P.aux_sym_8097 r)
    g.roots.toFinset h_step_47190 (by rw [hcard]; exact (poly_le_of_mvpoly_lem_14 _ r).trans_lt hrd)
  exact aux_injective_lem_253 P.aux_sym_8097 (aux_sym_6647.trans (map_zero _).symm)

end aux_sym_5167.aux_sym_6953
