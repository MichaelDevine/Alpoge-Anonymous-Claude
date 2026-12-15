import Proofs.ArtinGalois.BrodyClosedSchemeExists

noncomputable section

namespace Arithmetic2.Brody

open MvPolynomial NumberField Module Height V V.EffectiveForm HeightTransfer Hyperbolic MilnorWood.Cone MilnorWood.PolynomialRingsNs966

namespace AbelianHeightsNs506

def sum_le_lem_8 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem supp_coeff_le_of_mvpoly_poly_lem_48 {σ : Type} (p q : MvPolynomial σ ℤ) : sum_le_lem_8 (p + q) ≤ sum_le_lem_8 p + sum_le_lem_8 q := by
  classical
  unfold sum_le_lem_8
  calc ∑ d ∈ (p + q).support, ((p + q).coeff d).natAbs
      ≤ ∑ d ∈ p.support ∪ q.support, ((p + q).coeff d).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ ∑ d ∈ p.support ∪ q.support, ((p.coeff d).natAbs + (q.coeff d).natAbs) := by
        gcongr with d; simpa using Int.natAbs_add_le (p.coeff d) (q.coeff d)
    _ = _ := by
        rw [Finset.sum_add_distrib]
        congr 1
        · symm; refine Finset.sum_subset Finset.subset_union_left ?_
          intro d _ hd; simp [notMem_support_iff.mp hd]
        · symm; refine Finset.sum_subset Finset.subset_union_right ?_
          intro d _ hd; simp [notMem_support_iff.mp hd]

theorem mvpoly_poly_supp_le_lem_18 {σ : Type} (d : σ →₀ ℕ) (a : ℤ) : sum_le_lem_8 (monomial d a) ≤ a.natAbs := by
  classical
  unfold sum_le_lem_8
  rw [support_monomial]
  split_ifs with h <;> simp [h]

theorem sum_le_lem_106 {σ α : Type} (s : Finset α) (f : α → σ →₀ ℕ) (a : α → ℤ) :
    sum_le_lem_8 (∑ x ∈ s, monomial (f x) (a x)) ≤ ∑ x ∈ s, (a x).natAbs := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [sum_le_lem_8]
  · intro x s hx ih
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (supp_coeff_le_of_mvpoly_poly_lem_48 _ _).trans (Nat.add_le_add (mvpoly_poly_supp_le_lem_18 _ _) ih)

theorem card_supp_le_of_mvpoly_poly_lem_6 {σ τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) : sum_le_lem_8 (rename f P) ≤ sum_le_lem_8 P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  simp only [rename_monomial]
  exact sum_le_lem_106 _ _ _

def dim (M g : ℕ) : ℕ := (M + 1) * (g + 2) - 1

theorem abelian_heights_lt_lem_68 (M g : ℕ) : dim M g + 1 = (M + 1) * (g + 2) := by
  unfold dim
  have : 0 < (M + 1) * (g + 2) := by positivity
  omega

def IsArtinGaloisLtPred2 (M g : ℕ) (b : Fin (M + 1)) : Fin (M + 1) × Fin (g + 2) ≃ Fin (dim M g + 1) :=
  (Equiv.swap (b, 0) (0, 0)).trans (finProdFinEquiv.trans (finCongr (abelian_heights_lt_lem_68 M g).symm))

theorem abelian_heights_eq_zero_lem_20 (M g : ℕ) (b : Fin (M + 1)) : IsArtinGaloisLtPred2 M g b (b, 0) = 0 := by
  ext; simp [IsArtinGaloisLtPred2]

def mono (M g : ℕ) (b c : Fin (M + 1)) (m : Option (Fin (M + 1)) →₀ ℕ) : Fin (dim M g + 1) →₀ ℕ :=
  Finsupp.single (IsArtinGaloisLtPred2 M g b (c, ⟨min (m none) (g + 1), by omega⟩)) 1 +
    ∑ i, Finsupp.single (IsArtinGaloisLtPred2 M g b (i, 0)) (m (some i))

def mvpoly_poly_eq_lem_4 (M g : ℕ) (b c : Fin (M + 1)) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) :
    MvPolynomial (Fin (dim M g + 1)) ℤ :=
  ∑ m ∈ P.support, monomial (mono M g b c m) (P.coeff m)

theorem abelian_heights_le_of_mvpoly_poly_lem_6 (M g : ℕ) (b c : Fin (M + 1)) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) :
    sum_le_lem_8 (mvpoly_poly_eq_lem_4 M g b c P) ≤ sum_le_lem_8 P :=
  sum_le_lem_106 _ _ _

theorem tot_deg_sum_le_of_mvpoly_poly_lem_6 {M : ℕ} (P : MvPolynomial (Option (Fin (M + 1))) ℤ) {m} (hm : m ∈ P.support) :
    m none + ∑ i, m (some i) ≤ P.totalDegree := by
  refine le_trans (le_of_eq ?_) (le_totalDegree hm)
  rw [Finsupp.sum_option_index _ _ (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp [Finsupp.some_apply]

theorem deg_sum_eq_lem (M g : ℕ) (b c : Fin (M + 1)) (m : Option (Fin (M + 1)) →₀ ℕ) :
    (mono M g b c m).degree = 1 + ∑ i, m (some i) := by
  simp [mono, map_sum]

theorem tot_deg_le_of_mvpoly_poly_lem_324 (M g : ℕ) (b c : Fin (M + 1)) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) :
    (mvpoly_poly_eq_lem_4 M g b c P).totalDegree ≤ P.totalDegree + 1 := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  refine (totalDegree_monomial_le _ _).trans ?_
  have h1 := tot_deg_sum_le_of_mvpoly_poly_lem_6 P hm
  have h2 : ((mono M g b c m).sum fun _ => id) = (mono M g b c m).degree := rfl
  rw [h2, deg_sum_eq_lem]
  omega

theorem abelian_heights_prop_of_mvpoly_poly_lem_74 (M g : ℕ) (b c : Fin (M + 1)) (P : MvPolynomial (Option (Fin (M + 1))) ℤ)
    {e : ℕ} (hP : P.IsWeightedHomogeneous (fun o => o.elim 0 fun _ => 1) e) :
    (mvpoly_poly_eq_lem_4 M g b c P).IsHomogeneous (e + 1) := by
  refine IsHomogeneous.sum _ _ _ fun m hm => isHomogeneous_monomial _ ?_
  rw [deg_sum_eq_lem]
  have := hP (mem_support_iff.mp hm)
  rw [Finsupp.weight_apply, Finsupp.sum_option_index_smul,
    Finsupp.sum_fintype _ _ (fun _ => by simp)] at this
  simp [Finsupp.some_apply] at this
  omega

theorem abelian_heights_eq_of_mvpoly_poly_lem_22 {R : Type} [CommRing R] (M g : ℕ) (b c : Fin (M + 1))
    (P : MvPolynomial (Option (Fin (M + 1))) ℤ) (hP : P.totalDegree ≤ g + 1)
    (z : Fin (dim M g + 1) → R) (t : R) (w : Fin (M + 1) → R)
    (hz : ∀ i l, z (IsArtinGaloisLtPred2 M g b (i, l)) = t ^ (l : ℕ) * w i) :
    aeval z (mvpoly_poly_eq_lem_4 M g b c P) = w c * value_2 t w P := by
  classical
  rw [mvpoly_poly_eq_lem_4, map_sum, value_2]
  conv_rhs => rw [P.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hl : m none ≤ g + 1 := by have := tot_deg_sum_le_of_mvpoly_poly_lem_6 P hm; omega
  have hL : ((mono M g b c m).prod fun k n => z k ^ n) =
      t ^ m none * w c * ∏ i, w i ^ m (some i) := by
    rw [mono, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      ← Finsupp.prod_finsetSum_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    simp [Finsupp.prod_single_index, hz, min_eq_left hl]
    try ring
  have hR : (m.prod fun o n => (o.elim t w) ^ n) = t ^ m none * ∏ i, w i ^ m (some i) := by
    rw [Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [Finsupp.some_apply]
  rw [aeval_monomial, aeval_monomial, hL, hR]
  ring

theorem mvpoly_poly_supp_le_lem_38 {σ : Type} (p q : MvPolynomial σ ℤ) : sum_le_lem_8 (p - q) ≤ sum_le_lem_8 p + sum_le_lem_8 q := by
  rw [sub_eq_add_neg]
  refine (supp_coeff_le_of_mvpoly_poly_lem_48 _ _).trans (le_of_eq ?_)
  simp [sum_le_lem_8, support_neg]

theorem mvpoly_poly_le_lem_102 {σ : Type} (a c : σ) (k l : ℕ) :
    sum_le_lem_8 (X a ^ k * X c ^ l : MvPolynomial σ ℤ) ≤ 1 := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial]
  simpa using mvpoly_poly_supp_le_lem_18 (Finsupp.single a k + Finsupp.single c l) (1 * 1)

def lift {F : Type} [Field F] (M g : ℕ) (b : Fin (M + 1)) (θ : F) (y : Fin (M + 1) → F) :
    Fin (dim M g + 1) → F :=
  fun k => θ ^ ((IsArtinGaloisLtPred2 M g b).symm k).2.val * ((y b)⁻¹ • y) ((IsArtinGaloisLtPred2 M g b).symm k).1

theorem abelian_heights_eq_lem_3202 {F : Type} [Field F] (M g : ℕ) (b : Fin (M + 1)) (θ : F) (y : Fin (M + 1) → F)
    (i l) :
    lift M g b θ y (IsArtinGaloisLtPred2 M g b (i, l)) = θ ^ (l : ℕ) * ((y b)⁻¹ • y) i := by
  simp [lift]

theorem log_height_le_lem_152 {F : Type} [Field F] [NumberField F] (M g : ℕ) (b : Fin (M + 1)) (θ : F)
    (y : Fin (M + 1) → F) (hb : y b ≠ 0) : logHeight y ≤ logHeight (lift M g b θ y) := by
  have h1 : ((y b)⁻¹ • y) = lift M g b θ y ∘ fun i => IsArtinGaloisLtPred2 M g b (i, 0) := by
    funext i; simp [abelian_heights_eq_lem_3202]
  calc logHeight y = logHeight ((y b)⁻¹ • y) :=
        (logHeight_smul_eq_logHeight _ (inv_ne_zero hb)).symm
    _ = logHeight (lift M g b θ y ∘ fun i => IsArtinGaloisLtPred2 M g b (i, 0)) := by rw [h1]
    _ ≤ _ := logHeight_comp_le _ _

theorem combinatorics_graph_eq_of_coeff_lem_6 {R : Type} [CommRing R] {M : ℕ} (P : MvPolynomial (Option (Fin (M + 1))) ℤ)
    {e : ℕ} (hP : P.IsWeightedHomogeneous (fun o => o.elim 0 fun _ => 1) e) (t c : R)
    (w : Fin (M + 1) → R) :
    value_2 t (c • w) P = c ^ e * value_2 t w P := by
  classical
  simp only [value_2]
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw := hP (mem_support_iff.mp hm)
  rw [Finsupp.weight_apply, Finsupp.sum_option_index_smul,
    Finsupp.sum_fintype _ _ (fun _ => by simp)] at hw
  simp [Finsupp.some_apply] at hw
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [Option.elim, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finsupp.some_apply, ← hw]
  ring

def rel (M g : ℕ) (b i : Fin (M + 1)) (l : Fin (g + 2)) : MvPolynomial (Fin (dim M g + 1)) ℤ :=
  X (IsArtinGaloisLtPred2 M g b (i, l)) ^ 1 * X (IsArtinGaloisLtPred2 M g b (b, 0)) ^ (l : ℕ) -
    X (IsArtinGaloisLtPred2 M g b (b, 1)) ^ (l : ℕ) * X (IsArtinGaloisLtPred2 M g b (i, 0)) ^ 1

theorem polynomial_rings_prop_lem_1824 (M g : ℕ) (b i : Fin (M + 1)) (l : Fin (g + 2)) :
    Bounded2 (g + 2) (rel M g b i l) := by
  have hl := l.isLt
  constructor
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;>
      refine (totalDegree_mul _ _).trans ?_ <;> simp only [totalDegree_X_pow] <;> omega
  · refine (mvpoly_poly_supp_le_lem_38 _ _).trans ?_
    have h1 := mvpoly_poly_le_lem_102 (IsArtinGaloisLtPred2 M g b (i, l)) (IsArtinGaloisLtPred2 M g b (b, 0)) 1 l
    have h2 := mvpoly_poly_le_lem_102 (IsArtinGaloisLtPred2 M g b (b, 1)) (IsArtinGaloisLtPred2 M g b (i, 0)) l 1
    have h3 : 2 ≤ 2 ^ (g + 2) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (g + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact le_trans (by unfold sum_le_lem_8 at h1 h2 ⊢; omega) h3

theorem polynomial_rings_le_lem_68 (G G' : ℕ → ℕ) (h : Lift G G') (g d : ℕ) (hd : 1 ≤ d) :
    G ((g + 2) ^ (g + 3) + d) ≤ G' (g + d) := by
  obtain ⟨⟨hmono, h_step_hyp_58940⟩, core_arithmetic_le_of_exp_norm_lem⟩ := h
  have coreArithmeticDef_2274 : ∀ x, x ≤ G x := fun x =>
    le_trans (le_trans (by omega) (Nat.le_self_pow (by omega) (x + 2))) (h_step_hyp_58940 x)
  have h1 : (g + 2) ^ (g + 3) + d ≤ G (g + d) := by
    refine le_trans ?_ (h_step_hyp_58940 (g + d))
    have e1 : (g + 2) ^ (g + 3) + d ^ (g + 3) ≤ (g + 2 + d) ^ (g + 3) :=
      pow_add_pow_le (by positivity) (by positivity) (by omega)
    have e2 : d ≤ d ^ (g + 3) := Nat.le_self_pow (by omega) d
    have matrix_linear_eq_lem_9940 : (g + 2 + d) ^ (g + 3) ≤ (g + d + 2) ^ (g + d + 2) := by
      rw [show g + 2 + d = g + d + 2 by omega]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h_step_hyp_18768 := hmono.monotone_iterate_of_le_map (coreArithmeticDef_2274 (g + d))
  calc G ((g + 2) ^ (g + 3) + d) ≤ G (G (g + d)) := hmono h1
    _ = G^[2] (g + d) := rfl
    _ ≤ G^[99] (g + d) := h_step_hyp_18768 (by norm_num)
    _ ≤ G' (g + d) := core_arithmetic_le_of_exp_norm_lem _

theorem abelian_heights_eq_of_mvpoly_poly_lem_34 {F : Type} [Field F] (M g : ℕ) (b c : Fin (M + 1)) (θ : F)
    (y : Fin (M + 1) → F)
    (P : MvPolynomial (Option (Fin (M + 1))) ℤ) {e : ℕ} (hP : IsForm g e P) :
    aeval (lift M g b θ y) (mvpoly_poly_eq_lem_4 M g b c P) = (y b)⁻¹ * y c * ((y b)⁻¹ ^ e * value_2 θ y P) := by
  rw [abelian_heights_eq_of_mvpoly_poly_lem_22 M g b c P (by have := hP.2.1; omega) _ θ ((y b)⁻¹ • y)
    (fun i l => abelian_heights_eq_lem_3202 M g b θ y i l), combinatorics_graph_eq_of_coeff_lem_6 P hP.1]
  simp

theorem sum_le_of_abs_lem_6 {α : Type} (P Q : α → Prop) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a)
    (hQ : {a | Q a}.Finite) (h : ∀ a, P a → Q a) :
    ∑ᶠ (a) (_ : P a), f a ≤ ∑ᶠ (a) (_ : Q a), f a := by
  have hP : {a | P a}.Finite := hQ.subset (fun a ha => h a ha)
  have e1 := finsum_mem_eq_finite_toFinset_sum f hP
  have e2 := finsum_mem_eq_finite_toFinset_sum f hQ
  simp only [Set.mem_ofPred_eq] at e1 e2
  rw [e1, e2]
  exact Finset.sum_le_sum_of_subset_of_nonneg (by intro a; simpa using h a) (fun a _ _ => hf a)

theorem matrix_linear_prop_of_poly_inj_lem {F : Type} [Field F] [NumberField F] {M r : ℕ} (g : ℕ) (θ : 𝓞 F)
    (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ) (e : Fin r → ℕ)
    (hB : ∀ j, IsForm g (e j) (B j)) (y : Fin (M + 1) → F) (b : Fin (M + 1)) (hb : y b ≠ 0)
    (hj : ∃ j, value_2 (θ : F) y (B j) ≠ 0) :
    count_2 (fun j : Fin (r * (M + 1)) =>
        mvpoly_poly_eq_lem_4 M g b (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1))
      (fun j => e (finProdFinEquiv.symm j).1 + 1) (lift M g b (θ : F) y) ≤
        boundary_2 (θ : F) B e y := by
  classical
  obtain ⟨ideal_zmod_eventually_lem, hj0⟩ := hj
  unfold count_2 boundary_2
  refine sum_le_of_abs_lem_6 _ _ _ (fun v => Real.log_natCast_nonneg _) ?_ ?_
  · refine ((IsDedekindDomain.HeightOneSpectrum.Support.finite (𝓞 F)
      (value_2 (θ : F) y (B ideal_zmod_eventually_lem))⁻¹).union (Set.finite_iUnion fun b' =>
        IsDedekindDomain.HeightOneSpectrum.Support.finite (𝓞 F) (y b'))).subset ?_
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨b', hb'⟩ := core_arithmetic_eq_lem_15176 ideal_zmod_eventually_lem
    by_contra hc
    simp only [Set.mem_union, Set.mem_iUnion, IsDedekindDomain.HeightOneSpectrum.Support,
      Set.mem_ofPred_eq, not_or, not_exists, not_lt] at hc
    have h1 : 1 ≤ v.valuation F (value_2 (θ : F) y (B ideal_zmod_eventually_lem)) := by
      by_contra h; push Not at h
      have := ((v.valuation F).one_lt_val_iff (inv_ne_zero hj0)).mpr (by rwa [inv_inv])
      exact absurd hc.1 (not_le.mpr this)
    have h2 : v.valuation F (y b') ^ e ideal_zmod_eventually_lem ≤ 1 := pow_le_one' (hc.2 b') _
    exact absurd (lt_of_lt_of_le hb' h2) (not_lt.mpr h1)
  · intro v core_arithmetic_eq_lem_15176 j
    set ν := v.valuation F with hν
    obtain ⟨c, -, hc⟩ := Finset.exists_max_image Finset.univ (fun c => ν (y c)) Finset.univ_nonempty
    obtain ⟨k, hk⟩ := core_arithmetic_eq_lem_15176 (finProdFinEquiv (j, c))
    simp only [Equiv.symm_apply_apply] at hk
    rw [abelian_heights_eq_of_mvpoly_poly_lem_34 M g b c (θ : F) y (B j) (hB j)] at hk
    refine ⟨c, ?_⟩
    have h_le_hyp_10488 : ν (θ : F) ≤ 1 := v.valuation_le_one θ
    have hyk : ν (lift M g b (θ : F) y k) ≤ ν ((y b)⁻¹ * y c) := by
      obtain ⟨⟨i, l⟩, rfl⟩ := (IsArtinGaloisLtPred2 M g b).surjective k
      rw [abelian_heights_eq_lem_3202]
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_pow]
      calc ν (θ : F) ^ (l : ℕ) * (ν (y b)⁻¹ * ν (y i)) ≤ 1 * (ν (y b)⁻¹ * ν (y c)) :=
            mul_le_mul' (pow_le_one' h_le_hyp_10488 _) (mul_le_mul' le_rfl (hc i (Finset.mem_univ _)))
        _ = _ := one_mul _
    have hvb : ν (y b) ≠ 0 := (Valuation.ne_zero_iff _).mpr hb
    have h1 : ν ((y b)⁻¹ * y c) * ν ((y b)⁻¹ ^ e j * value_2 (θ : F) y (B j)) <
        ν ((y b)⁻¹ * y c) * ν ((y b)⁻¹ * y c) ^ e j := by
      rw [← map_mul, ← pow_succ']
      exact lt_of_lt_of_le hk (pow_le_pow_left' hyk _)
    have IsConvexMeasureExistsPred82 : ν ((y b)⁻¹ * y c) ≠ 0 := by
      intro h0; rw [h0] at h1; simp at h1
    have h2 := (mul_lt_mul_iff_right₀ (zero_lt_iff.mpr IsConvexMeasureExistsPred82)).mp h1
    have hV : ν (value_2 (θ : F) y (B j)) =
        ν (y b) ^ e j * ν ((y b)⁻¹ ^ e j * value_2 (θ : F) y (B j)) := by
      rw [← map_pow, ← map_mul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hb, one_pow, one_mul]
    have hyc : ν (y c) = ν (y b) * ν ((y b)⁻¹ * y c) := by
      rw [← map_mul, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]
    rw [hV, hyc, mul_pow]
    exact (mul_lt_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero _ hvb))).mpr h2

def IsCoreArithmeticEqPred10 (M g : ℕ) (b : Fin (M + 1)) (t : ℂ) : Space2 (M + 1) →L[ℂ] Space2 (dim M g + 1) :=
  ContinuousLinearMap.pi fun k =>
    (t ^ ((IsArtinGaloisLtPred2 M g b).symm k).2.val) • ContinuousLinearMap.proj ((IsArtinGaloisLtPred2 M g b).symm k).1

theorem matrix_coeff_eq_zero_of_sum_lem (M g : ℕ) (b : Fin (M + 1)) (t : ℂ) (w : Space2 (M + 1)) (k) :
    IsCoreArithmeticEqPred10 M g b t w k = t ^ ((IsArtinGaloisLtPred2 M g b).symm k).2.val * w ((IsArtinGaloisLtPred2 M g b).symm k).1 := by
  simp [IsCoreArithmeticEqPred10]

def computable_abs_exists_lem (g : ℕ) (t : ℂ) : ℝ := ∑ l : Fin (g + 2), (‖t‖ ^ (l : ℕ)) ^ 2

theorem abelian_heights_lt_lem_14 (g : ℕ) (t : ℂ) : 0 < computable_abs_exists_lem g t := by
  unfold computable_abs_exists_lem
  refine lt_of_lt_of_le one_pos (le_trans (le_of_eq ?_)
    (Finset.single_le_sum (f := fun l : Fin (g + 2) => (‖t‖ ^ (l : ℕ)) ^ 2) (fun l _ => sq_nonneg _)
      (Finset.mem_univ (0 : Fin (g + 2)))))
  simp

theorem abelian_heights_eq_lem_1842 (M g : ℕ) (b : Fin (M + 1)) (t : ℂ) (w : Space2 (M + 1)) :
    matrixNormSumDef (IsCoreArithmeticEqPred10 M g b t w) = computable_abs_exists_lem g t * matrixNormSumDef w := by
  unfold matrixNormSumDef computable_abs_exists_lem
  rw [← (IsArtinGaloisLtPred2 M g b).sum_comp, Finset.sum_mul_sum, Finset.sum_comm]
  simp only [matrix_coeff_eq_zero_of_sum_lem, Equiv.symm_apply_apply, Fintype.sum_prod_type, norm_mul, norm_pow, mul_pow]

theorem abelian_heights_eq_lem_2710 (M g : ℕ) (b : Fin (M + 1)) (t : ℂ) (u V : Space2 (M + 1)) :
    star (IsCoreArithmeticEqPred10 M g b t u) ⬝ᵥ IsCoreArithmeticEqPred10 M g b t V = (computable_abs_exists_lem g t : ℂ) * (star u ⬝ᵥ V) := by
  unfold computable_abs_exists_lem dotProduct
  rw [← (IsArtinGaloisLtPred2 M g b).sum_comp, Complex.ofReal_sum, Finset.sum_mul_sum, Finset.sum_comm]
  simp only [matrix_coeff_eq_zero_of_sum_lem, Equiv.symm_apply_apply, Fintype.sum_prod_type, Pi.star_apply, star_mul',
    star_pow]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  have h : (star t) ^ (l : ℕ) * t ^ (l : ℕ) = ((‖t‖ ^ (l : ℕ)) ^ 2 : ℝ) := by
    rw [← mul_pow, Complex.star_def, Complex.conj_mul']; push_cast; ring
  calc (star t) ^ (l : ℕ) * star (u i) * (t ^ (l : ℕ) * V i)
      = ((star t) ^ (l : ℕ) * t ^ (l : ℕ)) * (star (u i) * V i) := by ring
    _ = _ := by rw [h]

theorem abelian_heights_eq_lem_122 (M g : ℕ) (b : Fin (M + 1)) (t : ℂ) (u V : Space2 (M + 1)) :
    matrixNormDef (IsCoreArithmeticEqPred10 M g b t u) (IsCoreArithmeticEqPred10 M g b t V) = matrixNormDef u V := by
  unfold matrixNormDef
  rw [abelian_heights_eq_lem_1842, abelian_heights_eq_lem_1842, abelian_heights_eq_lem_2710, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (abelian_heights_lt_lem_14 g t)]
  have h := (abelian_heights_lt_lem_14 g t).ne'
  rw [show computable_abs_exists_lem g t * matrixNormSumDef u * (computable_abs_exists_lem g t * matrixNormSumDef V) - (computable_abs_exists_lem g t * ‖star u ⬝ᵥ V‖) ^ 2 =
      computable_abs_exists_lem g t ^ 2 * (matrixNormSumDef u * matrixNormSumDef V - ‖star u ⬝ᵥ V‖ ^ 2) by ring,
    show (computable_abs_exists_lem g t * matrixNormSumDef u) ^ 2 = computable_abs_exists_lem g t ^ 2 * matrixNormSumDef u ^ 2 by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 h)]

theorem deriv_eq_of_diff_on_diff_lem (M g : ℕ) (b : Fin (M + 1)) (t : ℂ) (f : ℂ → Space2 (dim M g + 1))
    (f₀ : ℂ → Space2 (M + 1)) (hf₀ : DifferentiableOn ℂ f₀ (Metric.ball 0 1))
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = IsCoreArithmeticEqPred10 M g b t (f₀ z)) :
    deriv f 0 = IsCoreArithmeticEqPred10 M g b t (deriv f₀ 0) := by
  have h0 : Metric.ball (0 : ℂ) 1 ∈ nhds (0 : ℂ) := Metric.ball_mem_nhds 0 one_pos
  have hd : HasDerivAt f₀ (deriv f₀ 0) 0 :=
    ((hf₀ 0 (Metric.mem_ball_self one_pos)).differentiableAt h0).hasDerivAt
  have h2 : HasDerivAt (fun z => IsCoreArithmeticEqPred10 M g b t (f₀ z)) (IsCoreArithmeticEqPred10 M g b t (deriv f₀ 0)) 0 :=
    (IsCoreArithmeticEqPred10 M g b t).hasFDerivAt.comp_hasDerivAt 0 hd
  exact (h2.congr_of_eventuallyEq (Filter.eventually_of_mem h0 h)).deriv

theorem abelian_heights_prop_of_mvpoly_poly_lem_26 {K : Type} [Field K] [CharZero K] (t : K) (H : MvPolynomial (Fin 1) ℤ)
    (hH : H ≠ 0) (h : aeval (fun _ => t) H = 0) : IsIntegral ℚ t := by
  by_contra hni
  have matrix_linear_mem_lem_1702 : Transcendental ℤ t := fun halg =>
    hni (halg.extendScalars (algebraMap ℤ ℚ).injective_int).isIntegral
  have hind : AlgebraicIndependent ℤ (fun _ : Fin 1 => t) :=
    algebraicIndependent_unique_type_iff.mpr matrix_linear_mem_lem_1702
  exact hH (hind (by rw [map_zero]; exact h))

theorem abelian_heights_mem_of_poly_lem {K F : Type} [Field K] [CharZero K] [Field F] [CharZero F] (t : K) (θ : F)
    (σ : F →+* ℂ) (hint : IsIntegral ℚ t)
    (h : ∀ P : Polynomial ℤ, Polynomial.aeval t P = 0 → Polynomial.aeval θ P = 0) :
    σ θ ∈ (minpoly ℚ t).aroots ℂ := by
  obtain ⟨c, hc, mvpoly_poly_coeff_eq_lem_106⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (minpoly ℚ t)
  have h1 := h _ (IsLocalization.integerNormalization_aeval_eq_zero (nonZeroDivisors ℤ)
    (minpoly ℚ t) (minpoly.aeval ℚ t))
  have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
  have h3 : Polynomial.aeval θ (minpoly ℚ t) = 0 := by
    have h2 : Polynomial.aeval θ (c • minpoly ℚ t) = 0 := by
      rw [← mvpoly_poly_coeff_eq_lem_106, Polynomial.aeval_map_algebraMap]; exact h1
    rw [map_zsmul, zsmul_eq_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left (Int.cast_ne_zero.mpr hc0)
  refine Polynomial.mem_aroots.mpr ⟨minpoly.ne_zero hint, ?_⟩
  have := Polynomial.aeval_algHom_apply σ.toRatAlgHom θ (minpoly ℚ t)
  rw [h3, map_zero] at this
  exact this

theorem abelian_heights_prop_of_mvpoly_poly_lem_86 {F : Type} [Field F] [NumberField F] {M r s : ℕ} (g g' : ℕ) (hg' : g + 2 ≤ g')
    (E : Fin s → MvPolynomial (Option (Fin (M + 1))) ℤ) (a : Fin s → ℕ)
    (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ) (e : Fin r → ℕ)
    (hE : ∀ i, IsForm g (a i) (E i)) (hB : ∀ j, IsForm g (e j) (B j))
    (σ : F →+* ℂ) (θ : F) (hθ : Exceptional g ![θ]) (h_step_hyp_30148 : ArtinGaloisNs60 (cone_2 (σ θ) E B) g)
    (y : Fin (M + 1) → F) (h_submodule_mem_hyp_62 : ∀ i, value_2 θ y (E i) = 0) (b : Fin (M + 1)) (hb : y b ≠ 0)
    (X : ConvexMeasureIncNs (dim M g)) (mvpoly_poly_submodule_exists_lem_6 : Specialises X.x (lift M g b θ y))
    (hrel : ∀ ρ, Bounded2 g' ρ → aeval (lift M g b θ y) ρ = 0 → aeval X.x ρ = 0) :
    IsMvpolyPolyAbsExistsPred28 X (fun j : Fin (r * (M + 1)) => mvpoly_poly_eq_lem_4 M g b (finProdFinEquiv.symm j).2
      (B (finProdFinEquiv.symm j).1)) g' := by
  classical
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ {h : ℕ} {ρ : MvPolynomial (Fin (dim M g + 1)) ℤ}, h ≤ g' → Bounded2 h ρ →
      Bounded2 g' ρ :=
    fun hh hρ => ⟨hρ.1.trans hh, hρ.2.trans (Nat.pow_le_pow_right (by norm_num) hh)⟩
  have hw : ∀ i l, lift M g b θ y (IsArtinGaloisLtPred2 M g b (i, l)) = θ ^ (l : ℕ) * ((y b)⁻¹ • y) i :=
    abelian_heights_eq_lem_3202 M g b θ y
  have hwb : ((y b)⁻¹ • y) b = 1 := by simp [hb]
  set t' := X.x (IsArtinGaloisLtPred2 M g b (b, 1)) with ht'
  have hx0 : X.x (IsArtinGaloisLtPred2 M g b (b, 0)) = 1 := by rw [abelian_heights_eq_zero_lem_20]; exact X.one
  have hx : ∀ i l, X.x (IsArtinGaloisLtPred2 M g b (i, l)) = t' ^ (l : ℕ) * X.x (IsArtinGaloisLtPred2 M g b (i, 0)) := by
    intro i l
    have h := hrel (rel M g b i l) (supp_coeff_le_of_mvpoly_poly_lem_80 hg' (polynomial_rings_prop_lem_1824 M g b i l)) (by
      simp only [rel, map_sub, map_mul, map_pow, aeval_X, hw, hwb]
      simp)
    simp only [rel, map_sub, map_mul, map_pow, aeval_X, hx0] at h
    simp only [pow_one, one_pow, mul_one] at h
    rw [sub_eq_zero] at h
    rw [h]
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_15656⟩ := hθ
  have hint : IsIntegral ℚ t' := by
    have h := hrel (rename (fun _ => IsArtinGaloisLtPred2 M g b (b, 1)) H)
      (supp_coeff_le_of_mvpoly_poly_lem_80 (by omega) ⟨(totalDegree_rename_le _ _).trans h_step_hyp_60686.1, (card_supp_le_of_mvpoly_poly_lem_6 _ _).trans h_step_hyp_60686.2⟩) (by
        have hc : (lift M g b θ y ∘ fun _ => IsArtinGaloisLtPred2 M g b (b, 1)) = ![θ] := by
          funext o
          fin_cases o
          simp [hw, hwb]
        rw [aeval_rename, hc]
        exact h_step_hyp_15656)
    rw [aeval_rename] at h
    exact abelian_heights_prop_of_mvpoly_poly_lem_26 t' H h_ne_zero_hyp_280 h
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : σ θ ∈ (minpoly ℚ t').aroots ℂ := by
    refine abelian_heights_mem_of_poly_lem t' θ σ hint fun P hP => ?_
    have e1 := Polynomial.aeval_algHom_apply (MvPolynomial.aeval X.x)
      (MvPolynomial.X (IsArtinGaloisLtPred2 M g b (b, 1)) : MvPolynomial (Fin (dim M g + 1)) ℤ) P
    have e2 := Polynomial.aeval_algHom_apply (MvPolynomial.aeval (lift M g b θ y))
      (MvPolynomial.X (IsArtinGaloisLtPred2 M g b (b, 1)) : MvPolynomial (Fin (dim M g + 1)) ℤ) P
    rw [aeval_X] at e1 e2
    have h := mvpoly_poly_submodule_exists_lem_6 _ (by rw [← e1]; exact hP)
    rw [← e2, hw, hwb] at h
    simpa using h
  let σ' : (IntermediateField.adjoin ℚ {t'}) →ₐ[ℚ] ℂ :=
    (IntermediateField.algHomAdjoinIntegralEquiv ℚ hint).symm ⟨σ θ, witt_subspace_prop_of_mvpoly_poly_lem_138⟩
  have hσ' : σ' (IntermediateField.AdjoinSimple.gen ℚ t') = σ θ :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hint _
  refine ⟨IntermediateField.adjoin ℚ {t'}, σ'.toRingHom,
    IntermediateField.isAlgebraic_adjoin_simple hint, ?_⟩
  intro f hf hS
  have hcomp :
      (σ'.toRingHom).comp (algebraMap ℤ (IntermediateField.adjoin ℚ {t'})) = algebraMap ℤ ℂ :=
    RingHom.ext_int _ _
  have matrix_linear_exists_lem_288 : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      f z = IsCoreArithmeticEqPred10 M g b (σ θ) (fun i => f z (IsArtinGaloisLtPred2 M g b (i, 0))) ∧
        (fun i => f z (IsArtinGaloisLtPred2 M g b (i, 0))) ∈ cone_2 (σ θ) E B := by
    intro z hz
    obtain ⟨h_step_hyp_21172, h_step_hyp_42404, ⟨j', hj'⟩⟩ := hS z hz
    have h_step_hyp_46074 : ∀ i l, f z (IsArtinGaloisLtPred2 M g b (i, l)) = (σ θ) ^ (l : ℕ) * f z (IsArtinGaloisLtPred2 M g b (i, 0)) := by
      intro i l
      have h := h_step_hyp_42404 (MvPolynomial.X (IsArtinGaloisLtPred2 M g b (i, l)) -
          MvPolynomial.C (IntermediateField.AdjoinSimple.gen ℚ t' ^ (l : ℕ)) *
            MvPolynomial.X (IsArtinGaloisLtPred2 M g b (i, 0))) 1
        ((isHomogeneous_X _ _).sub ((isHomogeneous_X _ _).C_mul _)) (by
          simp only [map_sub, map_mul, aeval_X, aeval_C, map_pow,
            IntermediateField.AdjoinSimple.algebraMap_gen]
          rw [hx i l, sub_self])
      simp only [eval₂_sub, eval₂_mul, eval₂_X, eval₂_pow, eval₂_C, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, map_pow, hσ'] at h
      exact sub_eq_zero.mp h
    have h_eq_hyp_2418 : f z = IsCoreArithmeticEqPred10 M g b (σ θ) (fun i => f z (IsArtinGaloisLtPred2 M g b (i, 0))) := by
      funext k
      obtain ⟨⟨i, l⟩, rfl⟩ := (IsArtinGaloisLtPred2 M g b).surjective k
      rw [matrix_coeff_eq_zero_of_sum_lem, Equiv.symm_apply_apply, h_step_hyp_46074]
    have zmodDef_48 : ∀ c (P : MvPolynomial (Option (Fin (M + 1))) ℤ), P.totalDegree ≤ g + 1 →
        aeval (f z) (mvpoly_poly_eq_lem_4 M g b c P) =
          f z (IsArtinGaloisLtPred2 M g b (c, 0)) * value_2 (σ θ) (fun i => f z (IsArtinGaloisLtPred2 M g b (i, 0))) P :=
      fun c P hP => abelian_heights_eq_of_mvpoly_poly_lem_22 M g b c P hP (f z) (σ θ) _ h_step_hyp_46074
    have coeff_ne_zero_of_val_lem : (fun i => f z (IsArtinGaloisLtPred2 M g b (i, 0))) ≠ 0 := by
      intro h0; apply h_step_hyp_21172; rw [h_eq_hyp_2418, h0, map_zero]
    refine ⟨h_eq_hyp_2418, coeff_ne_zero_of_val_lem, ?_, ?_⟩
    · intro i
      have IsPolyCoeffNatDegLePred6 : (E i).totalDegree ≤ g + 1 := by have := (hE i).2.1; omega
      have hX : value_2 t' (fun i => X.x (IsArtinGaloisLtPred2 M g b (i, 0))) (E i) = 0 := by
        have h := hrel (mvpoly_poly_eq_lem_4 M g b b (E i))
          (supp_coeff_le_of_mvpoly_poly_lem_80 (h := g + 1) (by omega)
            ⟨(tot_deg_le_of_mvpoly_poly_lem_324 M g b b (E i)).trans (by have := (hE i).2.1; omega),
              (abelian_heights_le_of_mvpoly_poly_lem_6 M g b b (E i)).trans
                ((hE i).2.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))⟩)
          (by rw [abelian_heights_eq_of_mvpoly_poly_lem_34 M g b b θ y (E i) (hE i), h_submodule_mem_hyp_62 i]; simp)
        rw [abelian_heights_eq_of_mvpoly_poly_lem_22 M g b b (E i) IsPolyCoeffNatDegLePred6 X.x t' _ hx, hx0, one_mul] at h
        exact h
      obtain ⟨c, hc⟩ := Function.ne_iff.mp coeff_ne_zero_of_val_lem
      have h := h_step_hyp_42404 (MvPolynomial.map (algebraMap ℤ (IntermediateField.adjoin ℚ {t'}))
          (mvpoly_poly_eq_lem_4 M g b c (E i))) (a i + 1) ((abelian_heights_prop_of_mvpoly_poly_lem_74 M g b c (E i) (hE i).1).map _) (by
        rw [aeval_map_algebraMap, abelian_heights_eq_of_mvpoly_poly_lem_22 M g b c (E i) IsPolyCoeffNatDegLePred6 X.x t' _ hx, hX, mul_zero])
      rw [eval₂_map, hcomp, ← aeval_def, zmodDef_48 c _ IsPolyCoeffNatDegLePred6] at h
      exact (mul_eq_zero.mp h).resolve_left hc
    · refine ⟨(finProdFinEquiv.symm j').1, ?_⟩
      rw [zmodDef_48 _ _ (by have := (hB (finProdFinEquiv.symm j').1).2.1; omega)] at hj'
      exact right_ne_zero_of_mul hj'
  have h0 := matrix_linear_exists_lem_288 0 (Metric.mem_ball_self one_pos)
  have core_arithmetic_eq_zero_lem_46 : DifferentiableOn ℂ (fun z => fun i => f z (IsArtinGaloisLtPred2 M g b (i, 0))) (Metric.ball 0 1) :=
    differentiableOn_pi.mpr fun i => differentiableOn_pi.mp hf _
  have h_eq_hyp_4204 := h_step_hyp_30148 _ core_arithmetic_eq_zero_lem_46 fun z hz => (matrix_linear_exists_lem_288 z hz).2
  rw [deriv_eq_of_diff_on_diff_lem M g b (σ θ) f _ core_arithmetic_eq_zero_lem_46 fun z hz => (matrix_linear_exists_lem_288 z hz).1, h0.1, abelian_heights_eq_lem_122]
  exact h_eq_hyp_4204.trans (by exact_mod_cast (by omega : g ≤ g'))

theorem matrix_linear_le_lem_2 (g M r : ℕ) (h : M + r ≤ g) : dim M g + r * (M + 1) + 0 ≤ (g + 2) ^ (g + 3) := by
  have h1 : dim M g ≤ (M + 1) * (g + 2) := Nat.sub_le _ _
  have h2 : (g + 2) ^ 3 ≤ (g + 2) ^ (g + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : (M + 1) * (g + 2) ≤ (g + 2) * (g + 2) := Nat.mul_le_mul_right _ (by omega)
  have h4 : r * (M + 1) ≤ (g + 2) * (g + 2) := Nat.mul_le_mul (by omega) (by omega)
  have h5 : (g + 2) * (g + 2) + (g + 2) * (g + 2) ≤ (g + 2) ^ 3 := by
    have : 2 ≤ g + 2 := by omega
    calc (g + 2) * (g + 2) + (g + 2) * (g + 2) = 2 * ((g + 2) * (g + 2)) := by ring
      _ ≤ (g + 2) * ((g + 2) * (g + 2)) := Nat.mul_le_mul_right _ this
      _ = (g + 2) ^ 3 := by ring
  calc dim M g + r * (M + 1) + 0 ≤ (g + 2) * (g + 2) + (g + 2) * (g + 2) := by
        rw [add_zero]; exact Nat.add_le_add (h1.trans h3) h4
    _ ≤ _ := h5.trans h2

end AbelianHeightsNs506
theorem AbelianHeightsNs506 : IsArtinGaloisEqPred1470 := by
  intro _ G G' h_step_hyp_58680 h_le_hyp_8720 g M r s E a B e hMr hE hB F _ _ σ θ hθ h_step_hyp_30148 y hy
  obtain ⟨hy0, h_submodule_mem_hyp_62, h_mem_hyp_1420⟩ := hy
  obtain ⟨b, polynomial_rings_eq_lem_496⟩ := Function.ne_iff.mp hy0
  have hb : y b ≠ 0 := polynomial_rings_eq_lem_496
  have hg2 : g + 2 ≤ (g + 2) ^ (g + 3) := Nat.le_self_pow (by omega) _
  have h_step_hyp_12456 : Data2 ((g + 2) ^ (g + 3))
      (fun j : Fin (r * (M + 1)) => AbelianHeightsNs506.mvpoly_poly_eq_lem_4 M g b (finProdFinEquiv.symm j).2
        (B (finProdFinEquiv.symm j).1)) (fun j => e (finProdFinEquiv.symm j).1 + 1) ![] := by
    refine ⟨AbelianHeightsNs506.matrix_linear_le_lem_2 g M r hMr, fun j => ⟨AbelianHeightsNs506.abelian_heights_prop_of_mvpoly_poly_lem_74 _ _ _ _ _
      (hB _).1, ?_, ?_⟩, fun i => Fin.elim0 i⟩
    · exact (AbelianHeightsNs506.tot_deg_le_of_mvpoly_poly_lem_324 _ _ _ _ _).trans
        (by have := (hB (finProdFinEquiv.symm j).1).2.1; omega)
    · exact (AbelianHeightsNs506.abelian_heights_le_of_mvpoly_poly_lem_6 _ _ _ _ _).trans ((hB _).2.2.trans
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have h_ne_zero_hyp_1612 : AbelianHeightsNs506.lift M g b (θ : F) y 0 = 1 := by
    rw [← AbelianHeightsNs506.abelian_heights_eq_zero_lem_20 M g b, AbelianHeightsNs506.abelian_heights_eq_lem_3202]; simp [hb]
  have h_exists_hyp_76 : ∃ j, aeval (AbelianHeightsNs506.lift M g b (θ : F) y)
      (AbelianHeightsNs506.mvpoly_poly_eq_lem_4 M g b (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1)) ≠ 0 := by
    obtain ⟨ideal_zmod_eventually_lem, hj0⟩ := h_mem_hyp_1420
    refine ⟨finProdFinEquiv (ideal_zmod_eventually_lem, b), ?_⟩
    simp only [Equiv.symm_apply_apply]
    rw [AbelianHeightsNs506.abelian_heights_eq_of_mvpoly_poly_lem_34 M g b b (θ : F) y (B ideal_zmod_eventually_lem) (hB ideal_zmod_eventually_lem)]
    simp [hb, hj0]
  have key := h_le_hyp_8720 ((g + 2) ^ (g + 3)) (AbelianHeightsNs506.dim M g) (r * (M + 1)) _ _ h_step_hyp_12456 F
    (AbelianHeightsNs506.lift M g b (θ : F) y) h_ne_zero_hyp_1612 h_exists_hyp_76 fun X _ mvpoly_poly_submodule_exists_lem_6 hrel =>
      AbelianHeightsNs506.abelian_heights_prop_of_mvpoly_poly_lem_86 g _ hg2 E a B e hE hB σ (θ : F) hθ h_step_hyp_30148 y h_submodule_mem_hyp_62 b hb X mvpoly_poly_submodule_exists_lem_6 hrel
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hG := AbelianHeightsNs506.polynomial_rings_le_lem_68 G G' h_step_hyp_58680 g (finrank ℚ F) hd
  have hc := AbelianHeightsNs506.matrix_linear_prop_of_poly_inj_lem g θ B e hB y b hb h_mem_hyp_1420
  have h_le_hyp_2066 : 0 ≤ count_2 (fun j : Fin (r * (M + 1)) => AbelianHeightsNs506.mvpoly_poly_eq_lem_4 M g b
      (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1))
      (fun j => e (finProdFinEquiv.symm j).1 + 1) (AbelianHeightsNs506.lift M g b (θ : F) y) :=
    finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| := by
    refine Real.log_nonneg ?_
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
  calc logHeight y ≤ logHeight (AbelianHeightsNs506.lift M g b (θ : F) y) :=
        AbelianHeightsNs506.log_height_le_lem_152 M g b (θ : F) y hb
    _ ≤ _ := key
    _ ≤ _ := mul_le_mul (by exact_mod_cast hG) (by linarith) (by linarith) (by positivity)

end Arithmetic2.Brody
