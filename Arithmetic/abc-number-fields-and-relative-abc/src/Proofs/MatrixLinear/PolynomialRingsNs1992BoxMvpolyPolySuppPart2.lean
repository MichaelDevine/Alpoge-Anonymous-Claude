import Proofs.PolynomialRings.PolynomialRingsNs1992PolynomialRingsNs1378Part2

section

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.PolynomialRingsNs1992

section h_step_hyp_8024

variable {φ B : Type} [CommRing B] (u : φ → ℕ)

private def IsMvpolyPolySuppLePred24 (P : MvPolynomial φ B) (t : φ →₀ ℕ) : Prop :=
  ∀ γ ∈ (P - monomial t 1).support, weight u γ < weight u t

private lemma supp_lt_of_mvpoly_poly_lem {P Q : MvPolynomial φ B} {m n : ℕ}
    (hP : ∀ γ ∈ P.support, weight u γ ≤ m) (hQ : ∀ γ ∈ Q.support, weight u γ < n) :
    ∀ γ ∈ (P * Q).support, weight u γ < m + n := by
  classical
  intro γ hγ
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hγ)
  rw [map_add]
  exact Nat.add_lt_add_of_le_of_lt (hP x hx) (hQ y hy)

private lemma supp_le_of_mvpoly_poly_lem_6 {P : MvPolynomial φ B} {t : φ →₀ ℕ} (h : IsMvpolyPolySuppLePred24 u P t) :
    ∀ γ ∈ P.support, weight u γ ≤ weight u t := by
  classical
  intro γ hγ
  have hγ' : γ ∈ (monomial t (1 : B) + (P - monomial t 1)).support := by simpa using hγ
  rcases Finset.mem_union.mp (MvPolynomial.support_add hγ') with h1 | h1
  · rw [Finset.mem_singleton.mp (support_monomial_subset h1)]
  · exact (h γ h1).le

private lemma mvpoly_poly_eq_lem_354 (t : φ →₀ ℕ) : IsMvpolyPolySuppLePred24 u (monomial t (1 : B)) t := by
  intro γ hγ
  simp at hγ

private lemma matrix_linear_prop_of_mvpoly_poly_lem_198 {P Q : MvPolynomial φ B} {t s : φ →₀ ℕ} (hP : IsMvpolyPolySuppLePred24 u P t)
    (hQ : IsMvpolyPolySuppLePred24 u Q s) :
    IsMvpolyPolySuppLePred24 u (P * Q) (t + s) := by
  classical
  have hm : monomial (t + s) (1 : B) = monomial t 1 * monomial s 1 := by
    rw [monomial_mul_monomial, one_mul]
  have e : P * Q - monomial (t + s) 1 = monomial t 1 * (Q - monomial s 1) + Q *
      (P - monomial t 1) := by
    rw [hm]; ring
  intro γ hγ
  rw [e] at hγ
  rw [map_add]
  rcases Finset.mem_union.mp (MvPolynomial.support_add hγ) with h | h
  · exact supp_lt_of_mvpoly_poly_lem u
      (fun δ hδ => by rw [Finset.mem_singleton.mp (support_monomial_subset hδ)]) hQ γ h
  · rw [add_comm]
    exact supp_lt_of_mvpoly_poly_lem u (supp_le_of_mvpoly_poly_lem_6 u hQ) hP γ h

private lemma matrix_linear_prop_of_mvpoly_poly_lem_242 {P : MvPolynomial φ B} {t : φ →₀ ℕ} (h : IsMvpolyPolySuppLePred24 u P t) (k : ℕ) :
    IsMvpolyPolySuppLePred24 u (P ^ k) (k • t) := by
  induction k with
  | zero => intro γ hγ; simp at hγ
  | succ k ih => rw [pow_succ, succ_nsmul]; exact matrix_linear_prop_of_mvpoly_poly_lem_198 u ih h

private lemma sum_prod_mem_of_mvpoly_poly_lem_4 (G : φ → MvPolynomial φ B) (t : φ → φ →₀ ℕ) (e : φ → ℕ) (s : Finset φ)
    (h : ∀ v, IsMvpolyPolySuppLePred24 u (G v) (t v)) : IsMvpolyPolySuppLePred24 u (∏ v ∈ s, G v ^ e v) (∑ v ∈ s, e v • t v) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro γ hγ; simp at hγ
  | insert v s core_arithmetic_eq_lem_15176 ih =>
    rw [Finset.prod_insert core_arithmetic_eq_lem_15176, Finset.sum_insert core_arithmetic_eq_lem_15176]
    exact matrix_linear_prop_of_mvpoly_poly_lem_198 u (matrix_linear_prop_of_mvpoly_poly_lem_242 u (h v) (e v)) ih

private lemma matrix_linear_mem_of_mvpoly_poly_lem_78 {S : Submodule B (MvPolynomial φ B)} {F : MvPolynomial φ B}
    (h : ∀ γ ∈ F.support, monomial γ (1 : B) ∈ S) : F ∈ S := by
  rw [F.as_sum]
  refine Submodule.sum_mem _ fun γ hγ => ?_
  have hγ' : monomial γ (F.coeff γ) = F.coeff γ • monomial γ (1 : B) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hγ']
  exact Submodule.smul_mem _ _ (h γ hγ)

end h_step_hyp_8024

section Box

variable {φ B : Type} [Fintype φ] [CommRing B]

private def mvpolyPolyProdDef_34 (G : φ → MvPolynomial φ B) (e β : φ →₀ ℕ) : MvPolynomial φ B :=
  (∏ v, G v ^ e v) * monomial β 1

private def sumDef_282 (a : φ → ℕ) (e β : φ →₀ ℕ) : φ →₀ ℕ :=
  ∑ v, e v • Finsupp.single v (a v) + β

private abbrev matrixLinearDef_1516 (a : φ → ℕ) := {p : (φ →₀ ℕ) × (φ →₀ ℕ) // ∀ v, p.2 v < a v}

private lemma matrix_linear_eq_lem_9170 (a : φ → ℕ) (e β : φ →₀ ℕ) (w : φ) :
    sumDef_282 a e β w = e w * a w + β w := by
  classical
  simp [sumDef_282, Finsupp.single_apply]

private lemma matrix_linear_eq_lem_6596 {a : φ → ℕ} {e β e' β' : φ →₀ ℕ} (hβ : ∀ v, β v < a v)
    (hβ' : ∀ v, β' v < a v) (h : sumDef_282 a e β = sumDef_282 a e' β') : e = e' ∧ β = β' := by
  have key : ∀ w, e w = e' w ∧ β w = β' w := by
    intro w
    have hw := DFunLike.congr_fun h w
    simp only [matrix_linear_eq_lem_9170] at hw
    have h1 := hβ w
    have h2 := hβ' w
    have h_step_hyp_55148 : e w = e' w := by
      rcases lt_trichotomy (e w) (e' w) with hl | hl | hl
      · have := Nat.mul_le_mul_right (a w) (Nat.succ_le_of_lt hl)
        rw [Nat.succ_mul] at this
        omega
      · exact hl
      · have := Nat.mul_le_mul_right (a w) (Nat.succ_le_of_lt hl)
        rw [Nat.succ_mul] at this
        omega
    refine ⟨h_step_hyp_55148, ?_⟩
    rw [h_step_hyp_55148] at hw
    omega
  exact ⟨Finsupp.ext fun w => (key w).1, Finsupp.ext fun w => (key w).2⟩

variable (u : φ → ℕ) {a : φ → ℕ} {g : ℕ} {G : φ → MvPolynomial φ B}

private lemma matrix_linear_prop_lem_138 (hG : IsSuppMvpolyPolyLtPred u a g G) (e β : φ →₀ ℕ) :
    IsMvpolyPolySuppLePred24 u (mvpolyPolyProdDef_34 G e β) (sumDef_282 a e β) := by
  refine matrix_linear_prop_of_mvpoly_poly_lem_198 u (sum_prod_mem_of_mvpoly_poly_lem_4 u G (fun v => Finsupp.single v (a v)) e Finset.univ fun v => ?_)
    (mvpoly_poly_eq_lem_354 u β)
  intro γ hγ
  rw [← X_pow_eq_monomial] at hγ
  rw [weight_single, smul_eq_mul, (hG.2 v).1]
  exact (hG.2 v).2 γ hγ

private lemma matrix_linear_eq_lem_6774 (e β : φ →₀ ℕ) (v : φ) :
    mvpolyPolyProdDef_34 G (e + Finsupp.single v 1) β = mvpolyPolyProdDef_34 G e β * G v := by
  classical
  have core_arithmetic_eq_lem_15176 : ∏ w, G w ^ (Finsupp.single v 1 : φ →₀ ℕ) w = G v := by
    rw [Finset.prod_eq_single v (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
    simp
  simp only [mvpolyPolyProdDef_34, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib, core_arithmetic_eq_lem_15176]
  ring

private lemma ideal_mem_lem_14 {e : φ →₀ ℕ} (he : e ≠ 0) (β : φ →₀ ℕ) :
    mvpolyPolyProdDef_34 G e β ∈ Ideal.span (Set.range G) := by
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := DFunLike.ne_iff.mp he
  obtain ⟨c, hc⟩ : G v ∣ ∏ w, G w ^ e w :=
    (dvd_pow_self (G v) core_arithmetic_eq_lem_15176).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ v))
  rw [mvpolyPolyProdDef_34, hc, mul_assoc]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨v, rfl⟩)

private lemma submodule_mem_of_mvpoly_poly_lem_6 (hG : IsSuppMvpolyPolyLtPred u a g G) (F : MvPolynomial φ B) :
    F ∈ Submodule.span B (Set.range fun p : matrixLinearDef_1516 a => mvpolyPolyProdDef_34 G p.1.1 p.1.2) := by
  suffices hm : ∀ n, ∀ γ : φ →₀ ℕ, weight u γ = n →
      monomial γ (1 : B) ∈ Submodule.span B
          (Set.range fun p : matrixLinearDef_1516 a => mvpolyPolyProdDef_34 G p.1.1 p.1.2) from
    matrix_linear_mem_of_mvpoly_poly_lem_78 fun γ _ => hm _ γ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro γ h_sum_lt_hyp
  have ha : ∀ v, 0 < a v := fun v => Nat.pos_of_ne_zero fun h0 => by
    have := (hG.2 v).1
    rw [h0, zero_mul] at this
    exact hG.1.ne this
  let e : φ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v => γ v / a v
  let β : φ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v => γ v % a v
  have hβ : ∀ v, β v < a v := fun v => by simpa [β] using Nat.mod_lt (γ v) (ha v)
  have htop : sumDef_282 a e β = γ :=
    Finsupp.ext fun v => by simp [matrix_linear_eq_lem_9170, e, β, Nat.div_add_mod']
  have hmem : mvpolyPolyProdDef_34 G e β ∈ Submodule.span B
      (Set.range fun p : matrixLinearDef_1516 a => mvpolyPolyProdDef_34 G p.1.1 p.1.2) :=
    Submodule.subset_span ⟨⟨(e, β), hβ⟩, rfl⟩
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : mvpolyPolyProdDef_34 G e β - monomial γ 1 ∈
      Submodule.span B (Set.range fun p : matrixLinearDef_1516 a => mvpolyPolyProdDef_34 G p.1.1 p.1.2) := by
    refine matrix_linear_mem_of_mvpoly_poly_lem_78 fun δ hδ => ?_
    have prop_fld_1140 := matrix_linear_prop_lem_138 u hG e β δ (by rwa [htop])
    rw [htop, h_sum_lt_hyp] at prop_fld_1140
    exact ih _ prop_fld_1140 δ rfl
  simpa using Submodule.sub_mem _ hmem polynomial_rings_le_of_mvpoly_poly_lem_152

private lemma matrix_linear_eq_of_lin_indep_lem_32 (hG : IsSuppMvpolyPolyLtPred u a g G) :
    LinearIndependent B fun p : matrixLinearDef_1516 a => mvpolyPolyProdDef_34 G p.1.1 p.1.2 := by
  classical
  rw [linearIndependent_iff']
  intro s c hs
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  obtain ⟨i, his, hci⟩ := coeff_ne_zero_of_val_lem
  obtain ⟨j, hj, hmax⟩ := (s.filter fun i => c i ≠ 0).exists_max_image
    (fun i : matrixLinearDef_1516 a => weight u (sumDef_282 a i.1.1 i.1.2))
        ⟨i, Finset.mem_filter.mpr ⟨his, hci⟩⟩
  obtain ⟨hjs, hcj⟩ := Finset.mem_filter.mp hj
  have hcoeff : ∀ i : matrixLinearDef_1516 a,
      weight u (sumDef_282 a i.1.1 i.1.2) ≤ weight u (sumDef_282 a j.1.1 j.1.2) →
      (mvpolyPolyProdDef_34 G i.1.1 i.1.2).coeff (sumDef_282 a j.1.1 j.1.2) = if i = j then 1 else 0 := by
    intro i hi
    have polynomial_rings_le_of_mvpoly_poly_lem_152 : (mvpolyPolyProdDef_34 G i.1.1 i.1.2 - monomial (sumDef_282 a i.1.1 i.1.2) 1).coeff
        (sumDef_282 a j.1.1 j.1.2) = 0 := by
      by_contra h0
      exact absurd hi (not_le.mpr (matrix_linear_prop_lem_138 u hG _ _ _
          (MvPolynomial.mem_support_iff.mpr h0)))
    rw [MvPolynomial.coeff_sub, sub_eq_zero, MvPolynomial.coeff_monomial] at polynomial_rings_le_of_mvpoly_poly_lem_152
    rw [polynomial_rings_le_of_mvpoly_poly_lem_152]
    by_cases hij : i = j
    · subst hij
      simp
    · have coeff_ne_zero_of_val_lem : sumDef_282 a i.1.1 i.1.2 ≠ sumDef_282 a j.1.1 j.1.2 := fun heq => by
        have := matrix_linear_eq_lem_6596 i.2 j.2 heq
        exact hij (Subtype.ext (Prod.ext this.1 this.2))
      simp [hij, coeff_ne_zero_of_val_lem]
  have hc : (∑ i ∈ s, c i • mvpolyPolyProdDef_34 G i.1.1 i.1.2).coeff (sumDef_282 a j.1.1 j.1.2) =
      (0 : MvPolynomial φ B).coeff (sumDef_282 a j.1.1 j.1.2) := by rw [hs]
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single j] at hc
  · rw [MvPolynomial.coeff_smul, hcoeff j le_rfl] at hc
    simp at hc
    exact hcj hc
  · intro i hi hij
    by_cases hci : c i = 0
    · simp [hci]
    · rw [MvPolynomial.coeff_smul, hcoeff i (hmax i (Finset.mem_filter.mpr ⟨hi, hci⟩))]
      simp [hij]
  · intro h
    exact absurd hjs h

end Box

theorem mvpoly_poly_eq_lem_2340 : MvpolyPolyIdealStruct142 := by
  intro φ B _ _ u a g G hG F
  classical
  let b : matrixLinearDef_1516 a → MvPolynomial φ B := fun p => mvpolyPolyProdDef_34 G p.1.1 p.1.2
  let s₀ : Set (matrixLinearDef_1516 a) := {p | p.1.1 ≠ 0}
  let I : Ideal (MvPolynomial φ B) := Ideal.span (Set.range G)
  have hdis : Disjoint (Submodule.span B (b '' s₀)) (Submodule.span B (b '' s₀ᶜ)) :=
    (matrix_linear_eq_of_lin_indep_lem_32 u hG).disjoint_span_image disjoint_compl_right
  have hsup : ∀ F, F ∈ Submodule.span B (b '' s₀) ⊔ Submodule.span B (b '' s₀ᶜ) := by
    intro F
    have := submodule_mem_of_mvpoly_poly_lem_6 u hG F
    rwa [← Set.image_univ, ← Set.union_compl_self s₀, Set.image_union, Submodule.span_union] at this
  have prod_prop_lem : Submodule.span B (b '' s₀ᶜ) ≤ restrictSupport B {β | ∀ v, β v < a v} := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, hp, rfl⟩
    have h0 : p.1.1 = 0 := not_not.mp hp
    show mvpolyPolyProdDef_34 G p.1.1 p.1.2 ∈ _
    rw [h0]
    simp only [mvpolyPolyProdDef_34, Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one,
        one_mul]
    rw [SetLike.mem_coe, mem_restrictSupport_iff]
    intro x hx
    rw [Finset.mem_singleton.mp (support_monomial_subset (Finset.mem_coe.mp hx))]
    exact p.2
  have h_step_hyp_12168 : ∀ R : MvPolynomial φ B, (∀ β ∈ R.support, ∀ v, β v < a v) →
      R ∈ Submodule.span B (b '' s₀ᶜ) :=
    fun R hR => matrix_linear_mem_of_mvpoly_poly_lem_78 fun γ hγ =>
      Submodule.subset_span ⟨⟨(0, γ), hR γ hγ⟩, not_not.mpr rfl, by simp [b, mvpolyPolyProdDef_34]⟩
  have hle : ∀ x ∈ Submodule.span B (b '' s₀), x ∈ I := by
    intro x hx
    refine (Submodule.span_le (p := I.restrictScalars B)).mpr ?_ hx
    rintro _ ⟨p, hp, rfl⟩
    exact ideal_mem_lem_14 (G := G) hp p.1.2
  have IsSumExistsPred28 : ∀ x ∈ I, x ∈ Submodule.span B (b '' s₀) := by
    intro x hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hx
    refine Submodule.sum_mem _ fun v _ => ?_
    suffices key : ∀ y ∈ Submodule.span B (Set.range b), y * G v ∈ Submodule.span B (b '' s₀) from
      key _ (submodule_mem_of_mvpoly_poly_lem_6 u hG (c v))
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨p, rfl⟩ := hy
      refine Submodule.subset_span ⟨⟨(p.1.1 + Finsupp.single v 1, p.1.2), p.2⟩, ?_, ?_⟩
      · intro h
        have := DFunLike.congr_fun h v
        simp at this
      · exact matrix_linear_eq_lem_6774 _ _ v
    | zero => simp
    | add y z _ _ hy hz => rw [add_mul]; exact Submodule.add_mem _ hy hz
    | smul r y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hy
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (hsup F)
  refine ⟨z, ⟨fun β hβ => prod_prop_lem hz (Finset.mem_coe.mpr hβ), ?_⟩, ?_⟩
  · rw [← hyz, add_sub_cancel_right]
    exact hle y hy
  · rintro R ⟨hR, h_step_hyp_46990⟩
    have h_step_hyp_10432 : F - z ∈ I := by rw [← hyz, add_sub_cancel_right]; exact hle y hy
    have h₀ : R - z ∈ Submodule.span B (b '' s₀) := IsSumExistsPred28 _ (by
      have := I.sub_mem h_step_hyp_10432 h_step_hyp_46990
      rwa [sub_sub_sub_cancel_left] at this)
    have h₁ : R - z ∈ Submodule.span B (b '' s₀ᶜ) := Submodule.sub_mem _ (h_step_hyp_12168 R hR) hz
    exact sub_eq_zero.mp (Submodule.disjoint_def.mp hdis _ h₀ h₁)

end Arithmetic2.PolynomialRingsNs1992

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.PolynomialRingsNs1992

variable {σ φ K : Type} [Field K] {w : σ → ℕ} {u : φ → ℕ}

private lemma supp_coeff_exists_of_mvpoly_poly_lem_12 {c d : Polynomial (MvPolynomial σ K)} {i : ℕ}
    {m : σ →₀ ℕ}
    (hm : m ∈ ((c * d).coeff i).support) :
    ∃ j k, ∃ m₁ ∈ (c.coeff j).support, ∃ m₂ ∈ (d.coeff k).support, m = m₁ + m₂ := by
  classical
  rw [Polynomial.coeff_mul] at hm
  obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.mp (support_sum hm)
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hx)
  exact ⟨x.1, x.2, m₁, hm₁, m₂, hm₂, rfl⟩

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_332 {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}
    (hF : IsMvpolyPolyPropPred156 w u F y) (hF' : IsMvpolyPolyPropPred156 w u F' y) : IsMvpolyPolyPropPred156 w u (F + F') y := by
  classical
  intro β i m hm
  have matrix_linear_le_lem_250 : ((F + F').coeff β).coeff i = (F.coeff β).coeff i + (F'.coeff β).coeff i := by simp
  rw [matrix_linear_le_lem_250] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hm | hm
  exacts [hF β i m hm, hF' β i m hm]

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_444 {F : MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}
    (hF : IsMvpolyPolyPropPred156 w u F y) : IsMvpolyPolyPropPred156 w u (-F) y := by
  intro β i m hm
  rw [coeff_neg, Polynomial.coeff_neg, support_neg] at hm
  exact hF β i m hm

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_668 {β : φ →₀ ℕ} {c : Polynomial (MvPolynomial σ K)} {y : ℕ}
    (hc : ∀ i, ∀ m ∈ (c.coeff i).support, weight w m + weight u β ≤ y) :
    IsMvpolyPolyPropPred156 w u (monomial β c) y := by
  classical
  intro γ i m hm
  rw [coeff_monomial] at hm
  split_ifs at hm with h
  · exact h ▸ hc i m hm
  · simp at hm

private def PolynomialRingsNs1546 (w : σ → ℕ) (u a : φ → ℕ)
    (G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K)))
    (y : ℕ) (F : MvPolynomial φ (Polynomial (MvPolynomial σ K))) : Prop :=
  ∃ R, (∀ β ∈ R.support, ∀ v, β v < a v) ∧ F - R ∈ Ideal.span (Set.range G) ∧ IsMvpolyPolyPropPred156 w u R y

variable {a : φ → ℕ} {G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}

private lemma mvpoly_poly_eq_lem_1992 : PolynomialRingsNs1546 w u a G y 0 :=
  ⟨0, by simp, by simp, fun β i m hm => by simp at hm⟩

private lemma PolynomialRingsNs1546.add {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF : PolynomialRingsNs1546 w u a G y F) (hF' : PolynomialRingsNs1546 w u a G y F') :
        PolynomialRingsNs1546 w u a G y (F + F') := by
  classical
  obtain ⟨R, hR, h_step_hyp_46990, h_le_hyp_2508⟩ := hF
  obtain ⟨R', hR', h_mem_hyp_2924, h_step_hyp_29616⟩ := hF'
  refine ⟨R + R', fun β hβ => ?_, ?_, polynomial_rings_prop_of_mvpoly_poly_lem_332 h_le_hyp_2508 h_step_hyp_29616⟩
  · rcases Finset.mem_union.mp (MvPolynomial.support_add hβ) with hβ | hβ
    exacts [hR β hβ, hR' β hβ]
  · rw [add_sub_add_comm]
    exact add_mem h_step_hyp_46990 h_mem_hyp_2924

private lemma PolynomialRingsNs1546.mvpoly_poly_eq_lem_14 {F : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF : PolynomialRingsNs1546 w u a G y F) : PolynomialRingsNs1546 w u a G y (-F) := by
  obtain ⟨R, hR, h_step_hyp_46990, h_le_hyp_2508⟩ := hF
  refine ⟨-R, fun β hβ => hR β (by rwa [support_neg] at hβ), ?_, polynomial_rings_prop_of_mvpoly_poly_lem_444 h_le_hyp_2508⟩
  rw [neg_sub_neg, ← neg_sub]
  exact neg_mem h_step_hyp_46990

private lemma PolynomialRingsNs1546.polynomial_rings_prop_of_mvpoly_poly_lem_1022 {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF' : PolynomialRingsNs1546 w u a G y F') (h : F - F' ∈ Ideal.span (Set.range G)) :
        PolynomialRingsNs1546 w u a G y F := by
  obtain ⟨R, hR, h_step_hyp_46990, h_le_hyp_2508⟩ := hF'
  refine ⟨R, hR, ?_, h_le_hyp_2508⟩
  rw [← sub_add_sub_cancel F F' R]
  exact add_mem h h_step_hyp_46990

private lemma sum_mem_of_mvpoly_poly_lem_104 {ι : Type} (s : Finset ι)
    (F : ι → MvPolynomial φ (Polynomial (MvPolynomial σ K)))
    (hF : ∀ i ∈ s, PolynomialRingsNs1546 w u a G y (F i)) : PolynomialRingsNs1546 w u a G y (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => PolynomialRingsNs1546.add) mvpoly_poly_eq_lem_1992 hF

private lemma mvpoly_poly_supp_le_lem_12 {g : ℕ} (hG : IsSuppMvpolyPolyLtPred u a g G)
    (h_le_hyp_724 : ∀ v, IsMvpolyPolyPropPred156 w u (G v) g)
    (n : ℕ) : ∀ (β : φ →₀ ℕ) (c : Polynomial (MvPolynomial σ K)), weight u β = n →
      (∀ i, ∀ m ∈ (c.coeff i).support, weight w m + weight u β ≤ y) →
          PolynomialRingsNs1546 w u a G y (monomial β c) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro β c h_le_hyp_8284 hc
  by_cases prod_prop_lem : ∀ v, β v < a v
  · refine ⟨monomial β c, fun γ hγ => ?_, by simp, polynomial_rings_prop_of_mvpoly_poly_lem_668 hc⟩
    rw [Finset.mem_singleton.mp (support_monomial_subset hγ)]
    exact prod_prop_lem
  push Not at prod_prop_lem
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := prod_prop_lem
  obtain ⟨hav, polynomial_rings_le_of_mvpoly_poly_lem_152⟩ := hG.2 v
  set β' := β - Finsupp.single v (a v)
  have hβ : β = β' + Finsupp.single v (a v) :=
      (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr core_arithmetic_eq_lem_15176)).symm
  have h_step_hyp_55350 : weight u β = weight u β' + g := by
    rw [hβ, map_add, weight_single, smul_eq_mul, hav]
  set H := G v - X v ^ a v
  have hsplit : monomial β c = monomial β' c * G v - ∑ γ ∈ H.support,
      monomial (β' + γ) (c * H.coeff γ) := by
    simp_rw [← monomial_mul_monomial, ← Finset.mul_sum, ← as_sum, H, mul_sub, X_pow_eq_monomial,
        monomial_mul_monomial, mul_one,
      ← hβ, sub_sub_cancel]
  have hsum : PolynomialRingsNs1546 w u a G y (∑ γ ∈ H.support, monomial (β' + γ) (c * H.coeff γ)) := by
    refine sum_mem_of_mvpoly_poly_lem_104 _ _ fun γ hγ => ?_
    have h_step_hyp_10646 := polynomial_rings_le_of_mvpoly_poly_lem_152 γ hγ
    have coeff_ne_zero_of_val_lem : Finsupp.single v (a v) ≠ γ := by
      rintro rfl
      rw [weight_single, smul_eq_mul, hav] at h_step_hyp_10646
      exact lt_irrefl _ h_step_hyp_10646
    have h_coeff_hyp_36 : H.coeff γ = (G v).coeff γ := by
      simp [H, coeff_X_pow, coeff_ne_zero_of_val_lem]
    refine ih _ ?_ _ _ rfl fun i m hm => ?_
    · rw [← h_le_hyp_8284, map_add, h_step_hyp_55350]
      omega
    obtain ⟨j, k, m₁, hm₁, m₂, hm₂, rfl⟩ := supp_coeff_exists_of_mvpoly_poly_lem_12 hm
    have h₁ := hc j m₁ hm₁
    have h₂ := h_le_hyp_724 v γ k m₂ (h_coeff_hyp_36 ▸ hm₂)
    rw [map_add, map_add]
    omega
  rw [hsplit]
  refine hsum.mvpoly_poly_eq_lem_14.polynomial_rings_prop_of_mvpoly_poly_lem_1022 ?_
  rw [sub_neg_eq_add, sub_add_cancel]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩)

theorem polynomial_rings_eq_lem_6972 : IsMvpolyPolyIdealExistsPred146 := by
  intro σ φ K _ _ w u a g y G F hG h_le_hyp_724 hF
  classical
  rw [as_sum F]
  exact sum_mem_of_mvpoly_poly_lem_104 _ _ fun β _ => mvpoly_poly_supp_le_lem_12 hG h_le_hyp_724 _ β _ rfl fun i m hm =>
      hF β i m hm

end Arithmetic2.PolynomialRingsNs1992

end

end
