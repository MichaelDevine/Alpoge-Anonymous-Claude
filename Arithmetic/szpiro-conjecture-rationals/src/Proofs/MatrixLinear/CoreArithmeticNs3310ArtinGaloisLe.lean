module
public import Proofs.WittSubspace.CoreArithmeticNs3310MvpolyPolyLe
public import Proofs.MatrixLinear.MatrixLinearNs1978SubmoduleAbsProd

@[expose] public section

namespace Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
open MvPolynomial MatrixLinearNs1978

private theorem artin_galois_le_lem_1256 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b < G b :=
  calc b < (b + 2) ^ 1 := by rw [pow_one]; omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private theorem polynomial_rings_le_lem_1486 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {c x y : ℕ} (hx : x ≤ c + 2)
    (hy : y ≤ c + 2) : x ^ y ≤ G c :=
  (Nat.pow_le_pow_left hx _).trans ((Nat.pow_le_pow_right (by omega) hy).trans (hG.2 c))

private theorem matrix_linear_le_lem_1192 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b i k : ℕ) :
    G^[i] b ≤ G^[i + k] b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact ih.trans (artin_galois_le_lem_1256 hG _).le

private theorem polynomial_rings_prop_of_finrank_lem {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    G (g + 1) ≤ G' g ∧ (2 ^ G (G (g + 1))).factorial ≤ G' g ∧ 2 ^ g ≤ G' g ∧
      G (g + 1) * ((G (g + 1) + 1) ^ g * ((2 ^ G (G (g + 1))).factorial * 2 ^ G (G (g + 1)))) *
        (2 ^ g) ^ G (g + 1) ≤ 2 ^ G' g := by
  obtain ⟨hG, hG'⟩ := h
  have hs : ∀ i, G^[i + 1] g = G (G^[i] g) := fun i => Function.iterate_succ_apply' _ _ _
  have hle : ∀ i, i ≤ 99 → G^[i] g ≤ G' g := fun i hi => by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hi
    exact (hk ▸ matrix_linear_le_lem_1192 hG g i k).trans (hG' g)
  have h1 : G g = G^[1] g := rfl
  have hB : G (g + 1) ≤ G^[2] g := by
    rw [hs 1, ← h1]
    exact hG.1 (artin_galois_le_lem_1256 hG g)
  have hg2 : g ≤ G^[2] g := matrix_linear_le_lem_1192 hG g 0 2
  have h_step_hyp_18880 : G (G (g + 1)) ≤ G^[3] g := by rw [hs 2]; exact hG.1 hB
  have hN : 2 ^ G (G (g + 1)) ≤ G^[4] g := by
    rw [hs 3]
    exact (polynomial_rings_le_lem_1486 hG (by omega) (by omega)).trans (hG.1 h_step_hyp_18880)
  have hR : (2 ^ G (G (g + 1))).factorial ≤ G^[5] g := by
    rw [hs 4]
    exact (Nat.factorial_le_pow _).trans ((polynomial_rings_le_lem_1486 hG (by omega) (by omega)).trans (hG.1 hN))
  have complex_analytic_lt_lem_12 : G^[3] g ≤ G^[4] g := matrix_linear_le_lem_1192 hG g 3 1
  have h_le_hyp_3688 : G^[4] g ≤ G^[5] g := matrix_linear_le_lem_1192 hG g 4 1
  have h_le_hyp_6742 : G^[2] g ≤ G^[3] g := matrix_linear_le_lem_1192 hG g 2 1
  have h_le_hyp_8224 : (G (g + 1) + 1) ^ g ≤ G^[3] g := by
    rw [hs 2]
    exact polynomial_rings_le_lem_1486 hG (by omega) (by omega)
  have matrix_linear_eq_lem_5150 : (2 ^ g) ^ G (g + 1) ≤ G^[4] g := by
    rw [← pow_mul, hs 3]
    refine polynomial_rings_le_lem_1486 hG (by omega) ?_
    have : g * G (g + 1) ≤ G^[3] g := by
      rw [hs 2]
      have hsq : G^[2] g * G^[2] g ≤ (G^[2] g + 2) ^ 2 := by nlinarith
      exact (Nat.mul_le_mul hg2 hB).trans (hsq.trans (polynomial_rings_le_lem_1486 hG (le_refl _) (by omega)))
    omega
  have h4 : 4 ≤ G^[5] g := by
    have h_norm_lt_hyp_10 : G^[1] g ≤ G^[5] g := matrix_linear_le_lem_1192 hG g 1 4
    rw [Function.iterate_one] at h_norm_lt_hyp_10
    refine le_trans ?_ ((hG.2 g).trans h_norm_lt_hyp_10)
    exact (Nat.pow_le_pow_left (by omega : 2 ≤ g + 2) 2).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have mvpoly_poly_tot_deg_le_lem_206 : G (g + 1) * ((G (g + 1) + 1) ^ g * ((2 ^ G (G (g + 1))).factorial *
      2 ^ G (G (g + 1)))) * (2 ^ g) ^ G (g + 1) ≤ (G^[5] g) ^ 5 := by
    calc _ ≤ G^[5] g * (G^[5] g * (G^[5] g * G^[5] g)) * G^[5] g :=
          Nat.mul_le_mul (Nat.mul_le_mul (hB.trans (h_le_hyp_6742.trans (complex_analytic_lt_lem_12.trans h_le_hyp_3688)))
            (Nat.mul_le_mul (h_le_hyp_8224.trans (complex_analytic_lt_lem_12.trans h_le_hyp_3688)) (Nat.mul_le_mul hR (hN.trans h_le_hyp_3688))))
            (matrix_linear_eq_lem_5150.trans h_le_hyp_3688)
      _ = (G^[5] g) ^ 5 := by ring
  refine ⟨hB.trans (hle 2 (by norm_num)), hR.trans (hle 5 (by norm_num)),
    (polynomial_rings_le_lem_1486 (c := g) hG (by omega) (by omega)).trans ((hG.1 hg2).trans ?_), ?_⟩
  · rw [← hs 2]
    exact hle 3 (by norm_num)
  · refine mvpoly_poly_tot_deg_le_lem_206.trans ((polynomial_rings_le_lem_1486 (c := G^[5] g) hG (by omega) (by omega)).trans ?_)
    rw [← hs 5]
    exact (hle 6 (by norm_num)).trans Nat.lt_two_pow_self.le

private theorem artin_galois_prop_of_mvpoly_poly_lem_342 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ}
    {p : MvPolynomial τ ℤ} (hp : Bounded2 g p) : AlgOfSize (g + 1) y (aeval y p) := by
  refine ⟨X none - rename some p, fun h0 => ?_, ⟨?_, ?_⟩, ?_⟩
  · have := congrArg (eval fun o : Option τ => o.elim (eval 0 p + 1) 0) h0
    simp [eval_rename, Function.comp_def] at this
  · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_X _).le.trans (by omega))
      ((totalDegree_rename_le _ _).trans (hp.1.trans (by omega))))
  · change mvpolyPolySuppDef_88 (X none - rename some p) ≤ 2 ^ (g + 1)
    have h_eq_hyp_9790 : mvpolyPolySuppDef_88 (rename some p) ≤ mvpolyPolySuppDef_88 p := by
      rw [rename_eq_aeval]
      refine (tot_deg_le_of_mvpoly_poly_lem_320 _ le_rfl (fun i => ?_) p).trans (by simp)
      simpa using (mvpoly_poly_le_lem_28 (some i) 1).le
    have hX : mvpolyPolySuppDef_88 (X none : MvPolynomial (Option τ) ℤ) = 1 := by simpa using mvpoly_poly_le_lem_28 none 1
    have := (supp_le_of_mvpoly_poly_lem_16 (X none) (-rename some p)).trans
      (Nat.add_le_add hX.le ((mvpoly_poly_supp_le_lem_164 _).le.trans (h_eq_hyp_9790.trans hp.2)))
    rw [sub_eq_add_neg, pow_succ]
    have := Nat.one_le_two_pow (n := g)
    omega
  · simp [aeval_rename, Function.comp_def]

private theorem matrix_linear_ne_zero_lem_710 {K : Type} [Field K] [CharZero K] {n : ℕ}
    {w : Empty → K} {x : K} (h : QuotOfSize n w x) : ∃ p q : ℤ, q ≠ 0 ∧ p.natAbs ≤ 2 ^ n ∧
      q.natAbs ≤ 2 ^ n ∧ (q : K) * x = p := by
  obtain ⟨a, b, ha, hb, polynomial_rings_eq_lem_496, hab⟩ := h
  have matrix_linear_eq_lem_13958 : aeval w a = (a.coeff 0 : K) := by
    conv_lhs => rw [a.eq_C_of_isEmpty]
    simp
  have artin_galois_le_lem_2990 : aeval w b = (b.coeff 0 : K) := by
    conv_lhs => rw [b.eq_C_of_isEmpty]
    simp
  rw [matrix_linear_eq_lem_13958, artin_galois_le_lem_2990] at hab
  rw [artin_galois_le_lem_2990] at polynomial_rings_eq_lem_496
  exact ⟨a.coeff 0, b.coeff 0, fun h => polynomial_rings_eq_lem_496 (by simp [h]),
    (coeff_le_of_mvpoly_poly_lem_66 a 0).trans ha.2, (coeff_le_of_mvpoly_poly_lem_66 b 0).trans hb.2, hab⟩

private theorem mvpoly_poly_eq_lem_2000 {ι K : Type} [CommRing K] [Algebra (MvPolynomial ι ℚ) K]
    (p : MvPolynomial ι ℤ) : aeval (fun i => algebraMap (MvPolynomial ι ℚ) K (X i)) p =
      algebraMap (MvPolynomial ι ℚ) K (map (Int.castRingHom ℚ) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem sum_eq_of_matrix_det_lem_6 {G G' : ℕ → ℕ} (hlift : Lift G G') (h_step_hyp_23118 : PolynomialRingsNs10.Quot G)
    (hInt : PolynomialRingsNs10.Integral G) {g m : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    (f : κ → MvPolynomial ι ℤ) (hcard : Fintype.card ι + Fintype.card κ + m ≤ g)
    (hf : ∀ k, (f k).IsHomogeneous m ∧ Bounded2 g (f k)) (hι : 1 ≤ Fintype.card ι)
    (h_step_hyp_29306 : ∀ i, IsIntegral (Algebra.adjoin ℚ (Set.range fun k =>
      map (Int.castRingHom ℚ) (f k))) (X i : MvPolynomial ι ℚ))
    (K : Type) [Field K] [CharZero K] [Algebra (MvPolynomial ι ℚ) K]
    (hK : Function.Injective (algebraMap (MvPolynomial ι ℚ) K)) (i : ι) :
    ∃ a : κ → MvPolynomial ι ℤ,
      (∀ k, (a k).IsHomogeneous (G (g + 1) - m) ∧ Bounded2 (G' g) (a k)) ∧
        ∑ k, a k * f k = C ((2 ^ G (G (g + 1))).factorial : ℤ) * X i ^ G (g + 1) := by
  classical
  obtain ⟨h_le_hyp_7698, -, -, mvpoly_poly_tot_deg_le_lem_206⟩ := polynomial_rings_prop_of_finrank_lem hlift g
  set B := G (g + 1) with h_step_hyp_21066
  set CoreArithmeticNs3504 := 2 ^ G B with h_le_hyp_12796
  set R := CoreArithmeticNs3504.factorial with h_eq_hyp_7114
  have hgB : g + 1 ≤ B := (artin_galois_le_lem_1256 hlift.1 (g + 1)).le
  let ψ := (algebraMap (MvPolynomial ι ℚ) K).toRatAlgHom
  let y : ι → K := fun j => algebraMap (MvPolynomial ι ℚ) K (X j)
  have hy : AlgebraicIndependent ℚ y := (algebraicIndependent_X ι ℚ).map' (f := ψ) hK
  let E : ArtinGaloisNs758 := { K := K, τ := ι, y := y, indep := hy }
  have hyp : ∀ p : MvPolynomial ι ℤ,
      aeval y p = algebraMap (MvPolynomial ι ℚ) K (map (Int.castRingHom ℚ) p) :=
    mvpoly_poly_eq_lem_2000
  have hinj : Function.Injective (aeval y : MvPolynomial ι ℤ → K) := fun p q h => by
    rw [hyp, hyp] at h
    exact map_injective _ Int.cast_injective (hK h)
  let z : κ → K := fun k => aeval y (f k)
  let c0 : Empty → K := fun e => e.elim
  have h_step_hyp_728 : E.ConvexMeasureNs1988 (g + 1) c0 := ⟨by change Fintype.card ι ≤ g + 1; omega, by simp,
    fun e => e.elim⟩
  have h_step_hyp_39868 : E.ConvexMeasureNs1988 (g + 1) z := ⟨by change Fintype.card ι ≤ g + 1; omega, by omega,
    fun k => artin_galois_prop_of_mvpoly_poly_lem_342 y (hf k).2⟩
  have h_step_hyp_37318 : E.ConvexMeasureNs1988 B c0 := ⟨by change Fintype.card ι ≤ B; omega, by simp, fun e => e.elim⟩
  have hx : AlgOfSize (g + 1) E.y (y i) := by
    have h_step_hyp_38152 : Bounded2 g (X i : MvPolynomial ι ℤ) := ⟨(totalDegree_X i).le.trans (by omega),
      by change mvpolyPolySuppDef_88 _ ≤ _; simpa using (mvpoly_poly_le_lem_28 i 1).le.trans Nat.one_le_two_pow⟩
    simpa using artin_galois_prop_of_mvpoly_poly_lem_342 y h_step_hyp_38152
  have hint : IsIntegral (Algebra.adjoin (gen c0) (Set.range z)) (y i) := by
    let PolynomialRingsNs498 := Algebra.adjoin ℚ (Set.range fun k => map (Int.castRingHom ℚ) (f k))
    let S0 := Algebra.adjoin (gen c0) (Set.range z)
    have hle : PolynomialRingsNs498 ≤ (S0.restrictScalars ℚ).comap ψ := Algebra.adjoin_le (by
      rintro _ ⟨k, rfl⟩
      rw [SetLike.mem_coe, Subalgebra.mem_comap, Subalgebra.mem_restrictScalars]
      have : ψ (map (Int.castRingHom ℚ) (f k)) = z k := (hyp (f k)).symm
      rw [this]
      exact Algebra.subset_adjoin ⟨k, rfl⟩)
    let φ : PolynomialRingsNs498 →+* S0 :=
      { toFun := fun r => ⟨ψ r, hle r.2⟩
        map_one' := Subtype.ext (map_one ψ)
        map_mul' := fun a b => Subtype.ext (map_mul ψ (a : MvPolynomial ι ℚ) b)
        map_zero' := Subtype.ext (map_zero ψ)
        map_add' := fun a b => Subtype.ext (map_add ψ (a : MvPolynomial ι ℚ) b) }
    exact IsIntegral.map_of_comp_eq φ ψ.toRingHom (RingHom.ext fun r => rfl) (h_step_hyp_29306 i)
  obtain ⟨W, h_step_hyp_59764, h_nat_deg_eq_hyp, h_cont_hyp_88, h_eq_hyp_1750⟩ := hInt E (g + 1) Empty κ c0 z (y i) h_step_hyp_728 h_step_hyp_39868 hx hint
  set d := W.natDegree with hd
  have hq : ∀ j α, ∃ e : ℤ, (e : K) = R * ((W.coeff j).coeff α : K) ∧ e.natAbs ≤ R * CoreArithmeticNs3504 := by
    intro j α
    obtain ⟨p, q, polynomial_rings_eq_lem_1442, hp, hqb, hpq⟩ := matrix_linear_ne_zero_lem_710
      (h_step_hyp_23118 E B Empty c0 _ h_step_hyp_37318 ((h_cont_hyp_88 j).2 α) ((W.coeff j).coeff α).2)
    have hdvd : q ∣ (R : ℤ) := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2
      (Nat.dvd_factorial (Int.natAbs_pos.2 polynomial_rings_eq_lem_1442) hqb))
    obtain ⟨t, ht⟩ := hdvd
    refine ⟨p * t, ?_, ?_⟩
    · have cardSumDef_10 : (R : K) = (q : K) * t := by exact_mod_cast ht
      rw [cardSumDef_10, Int.cast_mul, ← hpq]
      ring
    · have h_norm_le_hyp_128 : t.natAbs ≤ R := by
        have := congrArg Int.natAbs ht
        rw [Int.natAbs_mul, Int.natAbs_natCast] at this
        rw [this]
        exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.2 polynomial_rings_eq_lem_1442)
      rw [Int.natAbs_mul, mul_comm]
      exact Nat.mul_le_mul h_norm_le_hyp_128 hp
  choose cf hcf using hq
  let qp : ℕ → MvPolynomial κ ℤ := fun j => ∑ α ∈ (W.coeff j).support, monomial α (cf j α)
  have h_step_hyp_29984 : ∀ j, aeval z (qp j) = R * aeval z (W.coeff j) := by
    intro j
    conv_rhs => rw [(W.coeff j).as_sum]
    simp only [qp, map_sum, aeval_monomial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← mul_assoc]
    congr 1
    simp only [eq_intCast]
    exact (hcf j α).1
  have hrel : C (R : ℤ) * X i ^ d + ∑ j ∈ Finset.range d, aeval f (qp j) * X i ^ j = 0 := by
    apply hinj
    have haf : ∀ q, aeval y (aeval f q) = aeval z q := fun q => by
      rw [← AlgHom.comp_apply, comp_aeval]
    have hW := h_eq_hyp_1750
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, h_step_hyp_59764.coeff_natDegree] at hW
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_one, one_mul] at hW
    simp only [map_add, map_mul, map_pow, aeval_X, map_sum, haf, h_step_hyp_29984, map_zero]
    have zmodDef_324 : aeval y (C (R : ℤ)) = (R : K) := by simp
    rw [zmodDef_324]
    calc _ = (R : K) * (∑ j ∈ Finset.range d, aeval z (W.coeff j) * y i ^ j + y i ^ d) := by
          rw [mul_add, Finset.mul_sum, add_comm]
          congr 1
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [hW, mul_zero]
  choose s hs using fun j => mvpoly_poly_coeff_le_lem_4 (qp j)
  let b : κ → MvPolynomial ι ℤ := fun k => ∑ j ∈ Finset.range d, aeval f (s j k) * X i ^ j
  have h_finrank_hyp_56 : C (R : ℤ) * X i ^ d + ∑ j ∈ Finset.range d, C ((qp j).coeff 0) * X i ^ j +
      ∑ k, b k * f k = 0 := by
    rw [← hrel, add_assoc]
    congr 1
    have matrix_linear_eq_lem_5150 : ∀ j, aeval f (qp j) = C ((qp j).coeff 0) + ∑ k, aeval f (s j k) * f k := by
      intro j
      conv_lhs => rw [(hs j).1]
      simp [mul_comm]
    simp only [matrix_linear_eq_lem_5150, add_mul, Finset.sum_add_distrib, Finset.sum_mul, b]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  have hmid : homogeneousComponent d
      (∑ j ∈ Finset.range d, C ((qp j).coeff 0) * X i ^ j) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2
      (isHomogeneous_C_mul_X_pow _ _ _)), ite_eq_right]
    simp only [Finset.mem_range] at hj
    omega
  have hlast : homogeneousComponent d (∑ k, b k * f k) =
      ∑ k, if m ≤ d then homogeneousComponent (d - m) (b k) * f k else 0 := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => matrix_linear_eq_of_mvpoly_poly_lem_124 (hf k).1 d
  have h := congrArg (homogeneousComponent d) h_finrank_hyp_56
  rw [map_add, map_add, map_zero, homogeneousComponent_eq_self (isHomogeneous_C_mul_X_pow _ _ _),
    hmid, add_zero, hlast] at h
  have h_step_hyp_14068 : (R : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  by_cases h_finrank_le_hyp_74 : m ≤ d
  swap
  · simp only [h_finrank_le_hyp_74, ite_false, Finset.sum_const_zero, add_zero] at h
    rw [C_mul_X_pow_eq_monomial, monomial_eq_zero] at h
    exact absurd h h_step_hyp_14068
  simp only [h_finrank_le_hyp_74, ite_true] at h
  have h_step_hyp_38314 : d ≤ B := h_nat_deg_eq_hyp
  have h_nat_deg_eq_hyp_34 : ∀ j, (qp j).totalDegree ≤ B := fun j => by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_)
    exact (totalDegree_monomial_le _ _).trans ((le_totalDegree hα).trans (h_cont_hyp_88 j).1)
  have h_step_hyp_52588 : ∀ j, mvpolyPolySuppDef_88 (qp j) ≤ (B + 1) ^ g * (R * CoreArithmeticNs3504) := fun j => by
    refine (sum_le_of_mvpoly_poly_lem_62 _ _).trans ?_
    simp_rw [supp_le_lem_38]
    refine (Finset.sum_le_card_nsmul _ _ _ fun α _ => (hcf j α).2).trans ?_
    rw [smul_eq_mul]
    refine Nat.mul_le_mul_right _ ((card_supp_le_of_mvpoly_poly_lem_30 _).trans ?_)
    exact (Nat.pow_le_pow_left (by have := (h_cont_hyp_88 j).1; omega) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  refine ⟨fun k => -(X i ^ (B - d) * homogeneousComponent (d - m) (b k)), fun k => ?_, ?_⟩
  · have hhom : (-(X i ^ (B - d) * homogeneousComponent (d - m) (b k))).IsHomogeneous (B - m) := by
      have := ((isHomogeneous_X_pow (R := ℤ) i (B - d)).mul
        (homogeneousComponent_isHomogeneous (d - m) (b k))).neg
      rwa [show B - d + (d - m) = B - m by omega] at this
    refine ⟨hhom, hhom.totalDegree_le.trans (by omega), ?_⟩
    have h_abs_hyp_118 : ∀ j, mvpolyPolySuppDef_88 (aeval f (s j k)) ≤ (B + 1) ^ g * (R * CoreArithmeticNs3504) * (2 ^ g) ^ B := fun j =>
      (tot_deg_le_of_mvpoly_poly_lem_320 f Nat.one_le_two_pow (fun k => (hf k).2.2) _).trans
        (Nat.mul_le_mul (((hs j).2 k).1.trans (h_step_hyp_52588 j))
          (Nat.pow_le_pow_right (by positivity) ((((hs j).2 k).2).trans (h_nat_deg_eq_hyp_34 j))))
    have h_step_hyp_31696 : mvpolyPolySuppDef_88 (b k) ≤ B * ((B + 1) ^ g * (R * CoreArithmeticNs3504) * (2 ^ g) ^ B) := by
      refine (sum_le_of_mvpoly_poly_lem_62 _ _).trans ((Finset.sum_le_card_nsmul _ _
        ((B + 1) ^ g * (R * CoreArithmeticNs3504) * (2 ^ g) ^ B) fun j _ => ?_).trans ?_)
      · exact (mvpoly_poly_le_lem_294 _ _).trans (by rw [mvpoly_poly_le_lem_28, mul_one]; exact h_abs_hyp_118 j)
      · rw [Finset.card_range, smul_eq_mul]
        exact Nat.mul_le_mul_right _ h_step_hyp_38314
    change mvpolyPolySuppDef_88 _ ≤ _
    rw [mvpoly_poly_supp_le_lem_164]
    refine (mvpoly_poly_le_lem_294 _ _).trans ?_
    rw [mvpoly_poly_le_lem_28, one_mul]
    exact (matrix_linear_le_of_mvpoly_poly_lem_44 _ _).trans
      (h_step_hyp_31696.trans (le_trans (le_of_eq (by ring)) mvpoly_poly_tot_deg_le_lem_206))
  · calc ∑ k, -(X i ^ (B - d) * homogeneousComponent (d - m) (b k)) * f k
        = -(X i ^ (B - d) * ∑ k, homogeneousComponent (d - m) (b k) * f k) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = X i ^ (B - d) * (C (R : ℤ) * X i ^ d) := by
          rw [eq_neg_of_add_eq_zero_right h]
          ring
      _ = C (R : ℤ) * X i ^ B := by rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel h_step_hyp_38314]

theorem matrix_linear_eq_lem_2592 : IsWittSubspaceEqPred1118 := by
  intro G G' hlift h_eq_hyp_9320 g m ι κ _ _ f hcard hf witt_subspace_eq_zero_lem_174
  obtain ⟨-, -, -, -, h_step_hyp_23118, -, -, -, -, -, hInt, -⟩ := h_eq_hyp_9320
  obtain ⟨h_le_hyp_7698, h_eq_hyp_8782, h_le_hyp_1760, mvpoly_poly_tot_deg_le_lem_206⟩ := polynomial_rings_prop_of_finrank_lem hlift g
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨0, 1, 0, one_pos, Nat.one_le_two_pow.trans h_le_hyp_1760, fun i => isEmptyElim i⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  ·
    have hC : ∀ k, f k = C ((f k).coeff 0) := fun k =>
      totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 (hf k).1.totalDegree_le)
    obtain ⟨k₀, hk₀⟩ : ∃ k, (f k).coeff 0 ≠ 0 := by
      by_contra h
      push Not at h
      have := congrFun (witt_subspace_eq_zero_lem_174 (fun _ => 1) fun k => by rw [hC k, h k]; simp) i₀
      simp at this
    set c := (f k₀).coeff 0 with hc
    have h_inj_hyp_240 : f k₀ = C c := hC k₀
    refine ⟨0, c.natAbs, fun _ k => if k = k₀ then C c.sign else 0, Int.natAbs_pos.2 hk₀,
      (coeff_le_of_mvpoly_poly_lem_66 _ _).trans ((hf k₀).2.2.trans h_le_hyp_1760), fun i => ⟨fun k => ?_, ?_⟩⟩
    · dsimp only
      split_ifs
      · refine ⟨isHomogeneous_C _ _, (totalDegree_C _).le.trans (Nat.zero_le _), ?_⟩
        change mvpolyPolySuppDef_88 _ ≤ _
        rw [C_apply, supp_le_lem_38]
        refine le_trans ?_ Nat.one_le_two_pow
        rcases Int.sign_trichotomy c with h | h | h <;> simp [h]
      · exact ⟨isHomogeneous_zero _ _ _, by simp, by simp⟩
    · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [h_inj_hyp_240, ← C_mul, Int.sign_mul_self]
      simp
  · obtain ⟨N, hN⟩ := submodule_abs_prod_exists_lem_4 f witt_subspace_eq_zero_lem_174
    have coeff_ne_zero_of_val_lem : Nonempty ι := ⟨i₀⟩
    have hgB : g + 1 ≤ G (g + 1) := (artin_galois_le_lem_1256 hlift.1 (g + 1)).le
    choose a ha using sum_eq_of_matrix_det_lem_6 hlift h_step_hyp_23118 hInt f hcard hf Fintype.card_pos
      (mvpoly_poly_prop_lem_170 _ hm (fun k => (hf k).1.map _) hN)
      (FractionRing (MvPolynomial ι ℚ)) (IsFractionRing.injective _ _)
    exact ⟨G (g + 1) - m, _, a, Nat.factorial_pos _, h_eq_hyp_8782, fun i => ⟨fun k => (ha i).1 k, by
      rw [Nat.sub_add_cancel (by omega)]
      exact (ha i).2⟩⟩

end Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
