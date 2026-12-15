module
public import Proofs.PolynomialRings.PolynomialRingsNs1842LogLe14
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
public import Proofs.PolynomialRings.PolynomialRingsNs858PolynomialRings134

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs1842
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.PolynomialRingsNs858

private theorem core_arithmetic_prop_lem_1010 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hx⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right two_pos h)⟩, hx⟩

private theorem polynomial_rings_prop_lem_1866 {K : Type} [Field K] [CharZero K] {R : Subalgebra ℚ K} {x : K} (hx : x ∈ R) :
    IsIntegral R x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : R))

section Bounded
variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_240 (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P := (combinatorics_graph_eq_lem_6106 σ σ g g' P 0).1 h hP

private theorem mvpoly_poly_inj_le_lem_8 (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) := (combinatorics_graph_eq_lem_6106 σ σ 0 0 0 0).2.2.1 i

private theorem mvpoly_poly_tot_deg_eq_lem_20 (hP : Bounded2 g P) : Bounded2 g (-P) := (combinatorics_graph_eq_lem_6106 σ σ g g P 0).2.2.2.2.1 hP

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1126 (hP : Bounded2 g P) (hQ : Bounded2 g Q) : Bounded2 (g + 1) (P + Q) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g P Q).2.2.2.2.2.1 hP hQ

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 (hP : Bounded2 g P) (hQ : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 (f : σ → τ) (hP : Bounded2 g P) : Bounded2 g (rename f P) :=
  (combinatorics_graph_eq_lem_6106 σ τ g g P 0).2.2.2.2.2.2.2.2.2.1 hP f

private theorem combinatorics_graph_prop_of_mvpoly_poly_lem_118 {R : MvPolynomial (Option σ) ℤ} (hR : Bounded2 g R) :
    PolynomialRingsNs1488 g (optionEquivLeft ℤ σ R) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R hR

end Bounded

section Size
variable {σ K : Type} [Field K]

private theorem artin_galois_prop_of_mvpoly_poly_lem_342 (y : σ → K) {g : ℕ} {p : MvPolynomial σ ℤ} (hp : Bounded2 g p) :
    AlgOfSize (g + 2) y (aeval y p) := by
  refine ⟨X none - rename some p, fun h0 => ?_, ?_, ?_⟩
  · have e := congrArg (aeval fun o : Option σ => o.elim (aeval y p + 1) y) h0
    rw [map_sub, aeval_X, aeval_rename, map_zero] at e
    change aeval y p + 1 - aeval y p = 0 at e
    rw [add_sub_cancel_left] at e
    exact one_ne_zero e
  · rw [sub_eq_add_neg]
    exact polynomial_rings_prop_of_mvpoly_poly_lem_1126 (polynomial_rings_prop_of_mvpoly_poly_lem_240 (by omega) (mvpoly_poly_inj_le_lem_8 none))
      (mvpoly_poly_tot_deg_eq_lem_20 (polynomial_rings_prop_of_mvpoly_poly_lem_240 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_1020 some hp)))
  · rw [map_sub, aeval_X, aeval_rename]
    change aeval y p - aeval y p = 0
    exact sub_self _

private theorem polynomial_rings_prop_lem_852 {w : σ → K} {g : ℕ} {x : K} (hx : QuotOfSize g w x) :
    AlgOfSize (g + 2) w x := by
  obtain ⟨a, b, ha, hb, polynomial_rings_eq_lem_496, hab⟩ := hx
  refine ⟨X none * rename some b - rename some a, fun h0 => polynomial_rings_eq_lem_496 ?_, ?_, ?_⟩
  · have e := congrArg (aeval fun o : Option σ => o.elim (x + 1) w) h0
    rw [map_sub, map_mul, aeval_X, aeval_rename, aeval_rename, map_zero] at e
    change (x + 1) * aeval w b - aeval w a = 0 at e
    linear_combination e - hab
  · rw [sub_eq_add_neg]
    exact polynomial_rings_prop_of_mvpoly_poly_lem_240 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_1126 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_inj_le_lem_8 none) (polynomial_rings_prop_of_mvpoly_poly_lem_1020 some hb))
      (mvpoly_poly_tot_deg_eq_lem_20 (polynomial_rings_prop_of_mvpoly_poly_lem_240 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_1020 some ha))))
  · rw [map_sub, map_mul, aeval_X, aeval_rename, aeval_rename]
    change x * aeval w b - aeval w a = 0
    rw [← hab]
    ring

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_254 {γ : Type} (w : Option γ → K) (p : MvPolynomial (Option γ) ℤ) :
    aeval w p = ((optionEquivLeft ℤ γ p).map (aeval (w ∘ some)).toRingHom).eval (w none) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 [CharZero K] {w : σ → K} (hw : AlgebraicIndependent ℚ w) {p : MvPolynomial σ ℤ}
    (hp : p ≠ 0) : aeval w p ≠ 0 := by
  intro h
  have h' : aeval w (map (algebraMap ℤ ℚ) p) = 0 := by rw [aeval_map_algebraMap]; exact h
  have h0 := (injective_iff_map_eq_zero (aeval w : MvPolynomial σ ℚ →ₐ[ℚ] K)).1 hw _ h'
  exact hp (map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int (by rw [h0, map_zero]))

end Size

section Deriv
variable {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)

private theorem polynomial_rings_eq_lem_98 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x * y) / (x * y) = D x / x + D y / y := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

private theorem val_abs_ne_zero_lem {x y : K} (hy : y ≠ 0) : D (x / y) = x / y * (D x / x - D y / y) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

private theorem matrix_linear_eq_lem_170 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x / y) / (x / y) = D x / x - D y / y := by
  rw [val_abs_ne_zero_lem D hy, mul_div_cancel_left₀ _ (div_ne_zero hx hy)]

private theorem poly_deriv_sum_ne_zero_lem (s : Multiset K) (hs : ∀ x ∈ s, x ≠ 0) :
    s.prod ≠ 0 ∧ D s.prod / s.prod = (s.map fun x => D x / x).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hx := hs x (Multiset.mem_cons_self x s)
    obtain ⟨h0, h⟩ := ih fun z hz => hs z (Multiset.mem_cons_of_mem hz)
    refine ⟨by rw [Multiset.prod_cons]; exact mul_ne_zero hx h0, ?_⟩
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, polynomial_rings_eq_lem_98 D hx h0, h]

private theorem polynomial_rings_eq_lem_3252 {t a b : K} {q : ℚ} (hD : D (t - a) = q • (t - a)) (hb : t - b ≠ 0) :
    D (t - b) / (t - b) = q * ((t - a) / (t - b)) + D (a - b) / (a - b) * (1 - (t - a) / (t - b)) := by
  have hsum : D (t - b) = q * (t - a) + D (a - b) := by
    rw [← Rat.smul_def, ← hD, ← map_add]
    congr 1
    ring
  by_cases hab : a - b = 0
  · have e : a = b := sub_eq_zero.mp hab
    subst e
    rw [hsum, sub_self, map_zero, add_zero, zero_div, zero_mul, add_zero]
    field_simp
  · rw [hsum]
    field_simp
    ring

end Deriv

theorem polynomial_rings_eq_lem_5678 : PolynomialRingsNs1842.IsPolynomialRingsEqPred462 := by
  classical
  intro combinatorics_graph_eq_lem_5172 a G G' core_arithmetic_exists_lem_630 M γ ι _ _ _ _ O g c ξ R hc hR
  obtain ⟨hT, hG⟩ := core_arithmetic_exists_lem_630
  have h_step_hyp_31806 : ∀ i ≤ 99, G^[i] g ≤ G' g := fun i hi => (hT.combinatorics_graph_le_lem_1586 hi le_rfl).trans (hG g)
  have hg1 : g + 1 ≤ G' g := (hT.artin_galois_le_lem_3310 1 g).trans (h_step_hyp_31806 1 (by omega))
  have hg2 : g + 2 ≤ G' g := (hT.artin_galois_le_lem_3310 2 g).trans (h_step_hyp_31806 2 (by omega))
  have hg3 : G (G (g + 1)) ≤ G' g :=
    (hT.abelian_heights_le_lem_2 (hT.abelian_heights_le_lem_2 (hT.artin_galois_le_lem_3310 1 g))).trans (h_step_hyp_31806 3 (by omega))
  set τ := c none
  set y : γ → M := c ∘ some
  have hy : AlgebraicIndependent ℚ y := hc.comp some (Option.some_injective γ)
  have coeff_ne_zero_of_val_lem : ∀ {k : ℕ} {b : M}, AlgOfSize k y b → τ - b ≠ 0 := by
    intro k b hb h
    obtain ⟨H, h_ne_zero_hyp_280, -, h_step_hyp_60686⟩ := hb
    have e : (fun o : Option γ => o.elim b y) = c := by
      funext o
      cases o with
      | none => exact (sub_eq_zero.mp h).symm
      | some j => rfl
    rw [e] at h_step_hyp_60686
    exact polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 hc h_ne_zero_hyp_280 h_step_hyp_60686
  set B : Set M := {b | AlgOfSize (g + 1) y b}
  have h_supp_finite_hyp_4 : B.Finite := (combinatorics_graph_eq_lem_5172 M γ (g + 1) y hy).1
  have h_mem_hyp_1260 : (0 : M) ∈ B :=
    ⟨X none, X_ne_zero _, polynomial_rings_prop_of_mvpoly_poly_lem_240 (by omega) (mvpoly_poly_inj_le_lem_8 none), by simp⟩
  obtain ⟨α, h_step_hyp_61214, h_step_hyp_922⟩ := Set.exists_min_image B (fun b => O.valuation (τ - b)) h_supp_finite_hyp_4 ⟨0, h_mem_hyp_1260⟩
  have hα0 : τ - α ≠ 0 := coeff_ne_zero_of_val_lem h_step_hyp_61214
  have h_mem_hyp_922 : ∀ b ∈ B, (τ - α) / (τ - b) ∈ O := fun b hb => by
    rw [← O.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (h_step_hyp_922 b hb) zero_le'
  have hsub : ∀ b ∈ B, AlgOfSize (G' g) y (α - b) := by
    intro b hb
    have am := hT.core_arithmetic_eq_lem_13166 ⟨M, γ, y, hy⟩
    have hα' : AlgOfSize (G (g + 1)) y α := core_arithmetic_prop_lem_1010 (by have := hT.log_le_lem_14 (g + 1); omega) h_step_hyp_61214
    have hnb : AlgOfSize (G (g + 1)) y (-b) := (am (g + 1) b b hb hb).2.2.1
    rw [sub_eq_add_neg]
    exact core_arithmetic_prop_lem_1010 hg3 (am (G (g + 1)) α (-b) hα' hnb).1
  set Q : Set M := {s | QuotOfSize g c s ∧ s ∈ O}
  have h_finite_hyp_12 : Q.Finite :=
    (combinatorics_graph_eq_lem_5172 M (Option γ) (g + 2) c hc).1.subset fun s hs => polynomial_rings_prop_lem_852 hs.1
  set T : Set M := (fun b => (τ - α) / (τ - b)) '' B ∪ Q
  have hTfin : T.Finite := (h_supp_finite_hyp_4.image _).union h_finite_hyp_12
  have h_step_hyp_24344 : ∀ s ∈ T, s ∈ O := by
    rintro s (⟨b, hb, rfl⟩ | hs)
    · exact h_mem_hyp_922 b hb
    · exact hs.2
  obtain ⟨h_step_hyp_45850, h_step_hyp_18912, -, h_step_hyp_34740⟩ := hR
  set R' : Subalgebra ℚ M := R ⊔ Algebra.adjoin ℚ T
  have hle : R ≤ R' := le_sup_left
  have hTR : ∀ s ∈ T, s ∈ R' := fun s hs => (le_sup_right : Algebra.adjoin ℚ T ≤ R') (Algebra.subset_adjoin hs)
  refine ⟨α, R', core_arithmetic_prop_lem_1010 hg1 h_step_hyp_61214, h_step_hyp_45850.sup (by simpa using Subalgebra.fg_adjoin_finset (R := ℚ) hTfin.toFinset),
    ?_, fun s hs h_eq_hyp_2826 => hTR s (Or.inr ⟨hs, h_eq_hyp_2826⟩), fun D hD => ?_⟩
  · let A : Subalgebra ℚ M := { O.toSubring with algebraMap_mem' := fun q => h_step_hyp_18912 _ (R.algebraMap_mem q) }
    have hRA : R' ≤ A := sup_le (fun r hr => h_step_hyp_18912 r hr) (Algebra.adjoin_le h_step_hyp_24344)
    exact fun r hr => hRA hr
  obtain ⟨q, hq⟩ := hD none
  simp only [Option.elim] at hq
  obtain ⟨h_mem_hyp_3478, h_step_hyp_46352⟩ := h_step_hyp_34740 D fun j => hD (some j)
  have h_val_hyp_54 : ∀ r : ℚ, IsIntegral R' (r : M) := fun r =>
    polynomial_rings_prop_lem_1866 (R := R') (x := (r : M)) (by rw [← eq_ratCast (algebraMap ℚ M) r]; exact R'.algebraMap_mem r)
  have diff_on_diff_exists_lem_8 : ∀ b ∈ B, IsIntegral R' (D (τ - b) / (τ - b)) := by
    intro b hb
    rw [polynomial_rings_eq_lem_3252 D hq (coeff_ne_zero_of_val_lem hb)]
    have hu := polynomial_rings_prop_lem_1866 (hTR _ (Or.inl ⟨b, hb, rfl⟩))
    exact ((h_val_hyp_54 q).mul hu).add
      ((polynomial_rings_prop_lem_134 hle (h_step_hyp_46352 _ (hsub b hb))).mul (isIntegral_one.sub hu))
  have h_step_hyp_36800 : ∀ b ∈ B, IsIntegral R' (D ((τ - α) / (τ - b))) := by
    intro b hb
    rw [val_abs_ne_zero_lem D (coeff_ne_zero_of_val_lem hb), hq, Rat.smul_def, mul_div_cancel_right₀ _ hα0]
    exact (polynomial_rings_prop_lem_1866 (hTR _ (Or.inl ⟨b, hb, rfl⟩))).mul ((h_val_hyp_54 q).sub (diff_on_diff_exists_lem_8 b hb))
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ p : MvPolynomial (Option γ) ℤ, Bounded2 g p → aeval c p ≠ 0 →
      IsIntegral R' (D (aeval c p) / aeval c p) := by
    intro p hp hp0
    set P : Polynomial M := (optionEquivLeft ℤ γ p).map (aeval y).toRingHom with hP
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : aeval c p = P.eval τ := polynomial_rings_eq_of_mvpoly_poly_lem_254 c p
    have hP0 : P ≠ 0 := fun h => hp0 (by rw [matrix_linear_eq_of_mvpoly_poly_lem_12, h, Polynomial.eval_zero])
    have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ β ∈ P.roots, β ∈ B := fun β hβ =>
      core_arithmetic_prop_lem_1010 (Nat.le_succ g) ⟨p, fun h => hp0 (by rw [h, map_zero]), hp, by
        rw [polynomial_rings_eq_of_mvpoly_poly_lem_254]; exact (Polynomial.mem_roots hP0).1 hβ⟩
    have hfac : aeval c p = P.leadingCoeff * (P.roots.map fun β => τ - β).prod := by
      rw [matrix_linear_eq_of_mvpoly_poly_lem_12]
      conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
        (IsAlgClosed.card_roots_eq_natDegree (p := P))]
      simp [Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def]
    have h_ne_zero_hyp_1492 : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
    have hlead : AlgOfSize (G' g) y P.leadingCoeff := by
      have e : P.leadingCoeff = aeval y ((optionEquivLeft ℤ γ p).coeff P.natDegree) := by
        rw [Polynomial.leadingCoeff, hP, Polynomial.coeff_map]
        rfl
      rw [e]
      exact core_arithmetic_prop_lem_1010 hg2 (artin_galois_prop_of_mvpoly_poly_lem_342 y ((combinatorics_graph_prop_of_mvpoly_poly_lem_118 hp).2 _))
    obtain ⟨h_prod_ne_zero_hyp, mvpoly_poly_tot_deg_le_lem_206⟩ := poly_deriv_sum_ne_zero_lem D (P.roots.map fun β => τ - β) (by
      intro x hx
      obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hx
      exact coeff_ne_zero_of_val_lem (witt_subspace_prop_of_mvpoly_poly_lem_138 β hβ))
    rw [hfac, polynomial_rings_eq_lem_98 D h_ne_zero_hyp_1492 h_prod_ne_zero_hyp, mvpoly_poly_tot_deg_le_lem_206, Multiset.map_map]
    refine (polynomial_rings_prop_lem_134 hle (h_step_hyp_46352 _ hlead)).add
      (Multiset.sum_induction _ _ (fun _ _ => IsIntegral.add) isIntegral_zero ?_)
    intro x hx
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hx
    exact diff_on_diff_exists_lem_8 β (witt_subspace_prop_of_mvpoly_poly_lem_138 β hβ)
  have hquot : ∀ s, QuotOfSize g c s → IsIntegral R' (D s / s) := by
    rintro s ⟨p, p', hp, hp', h_deriv_ne_zero_hyp_8, hs⟩
    by_cases hs0 : s = 0
    · rw [hs0, div_zero]
      exact isIntegral_zero
    have hp0 : aeval c p ≠ 0 := by rw [← hs]; exact mul_ne_zero h_deriv_ne_zero_hyp_8 hs0
    have e : s = aeval c p / aeval c p' := by rw [← hs]; field_simp
    rw [e, matrix_linear_eq_lem_170 D hp0 h_deriv_ne_zero_hyp_8]
    exact (matrix_linear_eq_of_mvpoly_poly_lem_444 p hp hp0).sub (matrix_linear_eq_of_mvpoly_poly_lem_444 p' hp' h_deriv_ne_zero_hyp_8)
  refine ⟨fun r hr => ?_, fun s hs => hquot s hs⟩
  have hr' : r ∈ Algebra.adjoin ℚ ((R : Set M) ∪ T) := by
    rwa [Algebra.adjoin_union, Algebra.adjoin_eq]
  refine (polynomial_rings_mem_lem_240 R' D _ ?_ r hr').2
  rintro s (hs | hs)
  · exact ⟨polynomial_rings_prop_lem_1866 (hle hs), polynomial_rings_prop_lem_134 hle (h_mem_hyp_3478 s hs)⟩
  refine ⟨polynomial_rings_prop_lem_1866 (hTR s hs), ?_⟩
  rcases hs with ⟨b, hb, rfl⟩ | ⟨hsq, h_eq_hyp_2826⟩
  · exact h_step_hyp_36800 b hb
  · by_cases hs0 : s = 0
    · rw [hs0, map_zero]
      exact isIntegral_zero
    have e : D s = s * (D s / s) := by field_simp
    rw [e]
    exact (polynomial_rings_prop_lem_1866 (hTR s (Or.inr ⟨hsq, h_eq_hyp_2826⟩))).mul (hquot s hsq)

end Arithmetic2.PolynomialRingsNs1842
