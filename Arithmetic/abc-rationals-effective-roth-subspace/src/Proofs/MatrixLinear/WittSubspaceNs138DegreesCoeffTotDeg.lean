import Proofs.WittSubspace.WittSubspaceNs138Poly94
import Proofs.MatrixLinear.ExplicitBoundsFinrankSumLe
import Proofs.WittSubspace.WittSubspaceDegreeNs4DegreeAbsSumProd
import Proofs.CoreArithmetic.WittSubspaceDegreeNs4ProdEqSum

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
open MvPolynomial WittJetPolynomials PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open Fintype (card)

section Degrees
variable {σ τ K : Type} [Field K]

private lemma coeff_tot_deg_le_of_mvpoly_poly_lem_26 {P Q : MvPolynomial τ (MvPolynomial σ K)} {a b : ℕ}
    (hP : ∀ c, (P.coeff c).totalDegree ≤ a) (hQ : ∀ c, (Q.coeff c).totalDegree ≤ b) (c : τ →₀ ℕ) :
    ((P * Q).coeff c).totalDegree ≤ a + b := by
  classical
  rw [coeff_mul]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (hP _) (hQ _))

private lemma coeff_tot_deg_le_of_mvpoly_poly_lem_34 {P : MvPolynomial τ (MvPolynomial σ K)} {a : ℕ}
    (hP : ∀ c, (P.coeff c).totalDegree ≤ a) (k : ℕ) (c : τ →₀ ℕ) :
    ((P ^ k).coeff c).totalDegree ≤ k * a := by
  classical
  induction k generalizing c with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact coeff_tot_deg_le_of_mvpoly_poly_lem_26 ih hP c

private lemma coeff_tot_deg_le_of_mvpoly_poly_lem_2 {ι : Type} (t : Finset ι)
    (P : ι → MvPolynomial τ (MvPolynomial σ K)) (a : ι → ℕ)
    (hP : ∀ i ∈ t, ∀ c, ((P i).coeff c).totalDegree ≤ a i) (c : τ →₀ ℕ) :
    ((∏ i ∈ t, P i).coeff c).totalDegree ≤ ∑ i ∈ t, a i := by
  classical
  induction t using Finset.induction_on generalizing c with
  | empty =>
    rw [Finset.prod_empty, coeff_one]
    split_ifs <;> simp
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact coeff_tot_deg_le_of_mvpoly_poly_lem_26 (hP j (Finset.mem_insert_self j t))
      (ih fun i hi => hP i (Finset.mem_insert_of_mem hi)) c

end Degrees

private lemma deriv_tot_deg_le_of_mvpoly_poly_lem_30 {R : Type} [CommRing R] {n : ℕ} (i : Fin n)
    (P : MvPolynomial (Fin n) R) : (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [pderiv_monomial]
  have h1 : ((s - Finsupp.single i 1).sum fun _ => id) ≤ s.sum fun _ e => e := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact Finset.sum_le_sum fun k _ => by simp
  exact (totalDegree_monomial_le _ _).trans (h1.trans (le_totalDegree hs))

private lemma tot_deg_le_of_mvpoly_poly_lem_118 {R S ι : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (P : MvPolynomial ι R) : (map f P).totalDegree ≤ P.totalDegree := by
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset f P)

private lemma det_card_le_of_mvpoly_poly_lem_14 {R : Type} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R)) (d : ℕ)
    (hM : ∀ i j, (M i j).totalDegree ≤ d) :
    M.det.totalDegree ≤ n * d := by
  rw [Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => ?_)
  have mvpoly_poly_tot_deg_le_lem_206 : (∏ i, M (π i) i).totalDegree ≤ n * d :=
    (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => hM (π i) i).trans (by simp))
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h]
  · rwa [one_smul]
  · rwa [Units.neg_smul, one_smul, totalDegree_neg]

private lemma matrix_linear_prop_of_mvpoly_poly_lem_274 {ι R : Type} [CommRing R] {w : ι → ℕ} {N : ℕ} {P : MvPolynomial ι R}
    (h : PolynomialRingsNs1934 w N P) (k : ℕ) : PolynomialRingsNs1934 w (k * N) (P ^ k) := by
  induction k with
  | zero => simpa using PolynomialRingsNs1934.C (w := w) 0 (1 : R)
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul h

section Spaces
variable (K : Type) [Field K]

private def finrankSubmoduleDef (n d : ℕ) : Submodule K (MvPolynomial (Fin n) K) :=
  Submodule.span K (Set.range fun k : Fin n → Fin (d + 1) =>
    monomial (Finsupp.equivFunOnFinite.symm fun i => (k i : ℕ)) (1 : K))

private lemma finrank_prop_lem_14 (n d : ℕ) : Module.finrank K (finrankSubmoduleDef K n d) ≤ (d + 1) ^ n :=
  (finrank_range_le_card (R := K) _).trans (by simp)

private lemma mvpoly_poly_supp_le_lem_140 (n d : ℕ) : Module.Finite K (finrankSubmoduleDef K n d) :=
  FiniteDimensional.span_of_finite K (Set.finite_range _)

private lemma matrix_linear_mem_of_mvpoly_poly_lem_158 {n d : ℕ} {P : MvPolynomial (Fin n) K}
    (h : ∀ c ∈ P.support, ∀ i, c i ≤ d) :
    P ∈ finrankSubmoduleDef K n d := by
  classical
  rw [P.as_sum]
  refine Submodule.sum_mem _ fun c hc => ?_
  have h_step_hyp_18768 : monomial c (P.coeff c) = P.coeff c • monomial c (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h_step_hyp_18768]
  refine Submodule.smul_mem _ _
    (Submodule.subset_span ⟨fun i => ⟨c i, Nat.lt_succ_of_le (h c hc i)⟩, ?_⟩)
  ext i
  simp

private lemma supp_le_of_mvpoly_poly_lem_10 {n d : ℕ} {P : MvPolynomial (Fin n) K} (h : P.totalDegree ≤ d) :
    ∀ c ∈ P.support, ∀ i, c i ≤ d := by
  intro c hc i
  refine le_trans ?_ ((le_totalDegree hc).trans h)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact Finset.single_le_sum (f := fun j => c j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

private def mvpolyPolyDef_1278 {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ) :
    (T × (Fin n → Fin (d + 1)) → K) →ₗ[K] WittSubspaceNs940.mvpolyPolyDef_128 (MvPolynomial (Fin n) K) n m :=
  Fintype.linearCombination K fun x =>
    monomial x.1.1 (monomial (Finsupp.equivFunOnFinite.symm fun i => (x.2 i : ℕ)) (1 : K))

variable {K}

private lemma matrix_linear_eq_of_coeff_sum_lem_2 {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ)
    (u : T × (Fin n → Fin (d + 1)) → K) (b : Fin n × Fin m →₀ ℕ) :
    (mvpolyPolyDef_1278 K T d u).coeff b = ∑ x : T × (Fin n → Fin (d + 1)), if x.1.1 = b then
      u x • monomial (Finsupp.equivFunOnFinite.symm fun i => (x.2 i : ℕ)) (1 : K) else 0 := by
  classical
  simp only [mvpolyPolyDef_1278, Fintype.linearCombination_apply, coeff_sum, coeff_smul, coeff_monomial]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

private lemma coeff_abs_le_lem_12 {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ)
    (u : T × (Fin n → Fin (d + 1)) → K) (b : Fin n × Fin m →₀ ℕ) :
    (mvpolyPolyDef_1278 K T d u).coeff b ∈ restrictSupport K {a | ∀ i, a i ≤ d} := by
  classical
  rw [matrix_linear_eq_of_coeff_sum_lem_2]
  refine Submodule.sum_mem _ fun x _ => ?_
  split_ifs
  · refine Submodule.smul_mem _ _ ((mem_restrictSupport_iff K).2 fun c hc => ?_)
    have hc' := Finset.mem_singleton.1 (support_monomial_subset hc)
    subst hc'
    intro i
    simpa using Nat.lt_succ_iff.1 (x.2 i).isLt
  · exact zero_mem _

private lemma matrix_linear_mem_of_supp_lem {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ)
    (u : T × (Fin n → Fin (d + 1)) → K) {b : Fin n × Fin m →₀ ℕ}
    (hb : b ∈ (mvpolyPolyDef_1278 K T d u).support) : b ∈ T := by
  classical
  by_contra hT
  refine (mem_support_iff.1 hb) ?_
  rw [matrix_linear_eq_of_coeff_sum_lem_2]
  refine Finset.sum_eq_zero fun x _ => ?_
  split_ifs with h
  · exact absurd (h ▸ x.1.2) hT
  · rfl

private lemma matrix_linear_ne_zero_lem_754 {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ)
    {u : T × (Fin n → Fin (d + 1)) → K} (hu : u ≠ 0) : mvpolyPolyDef_1278 K T d u ≠ 0 := by
  classical
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hu
  intro h
  have h1 := congrArg (fun q : WittSubspaceNs940.mvpolyPolyDef_128 (MvPolynomial (Fin n) K) n m =>
    (q.coeff x₀.1.1).coeff (Finsupp.equivFunOnFinite.symm fun i => (x₀.2 i : ℕ))) h
  simp only [matrix_linear_eq_of_coeff_sum_lem_2, coeff_eq_of_mvpoly_poly_lem_16, coeff_sum] at h1
  rw [Finset.sum_eq_single x₀] at h1
  · simp only [↓reduceIte, coeff_smul, coeff_monomial, smul_eq_mul, mul_one] at h1
    exact hx₀ h1
  · intro x _ hx
    split_ifs with hb
    · rw [coeff_smul, coeff_monomial]
      split_ifs with hk
      · exfalso
        apply hx
        have h2 : ∀ i, (x.2 i : ℕ) = x₀.2 i := fun i => by
          simpa using congrArg (fun f : Fin n →₀ ℕ => f i) hk
        exact Prod.ext (Subtype.ext hb) (funext fun i => Fin.ext (h2 i))
      · simp
    · simp
  · simp

end Spaces

private lemma sum_le_lem_124 {p n m : ℕ} (b : Fin n × Fin m →₀ ℕ) :
    Finsupp.weight (WittSubspaceNs940.wittSubspaceDef_150 p) b ≤ m * ∑ i, Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i)
        b := by
  simp only [WittSubspaceDegreeNs4.sum_eq_lem_38, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun v _ => ?_
  have hsum : ∑ i : Fin n, m * (b v * WittSubspaceNs940.IsWittPrimeMonoLePred p i v) = m * (b v * p ^ ((v.2 : ℕ) +
      1)) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    simp [WittSubspaceNs940.IsWittPrimeMonoLePred]
  rw [hsum, WittSubspaceNs940.wittSubspaceDef_150]
  have core_arithmetic_eq_lem_15176 : (v.2 : ℕ) + 1 ≤ m := v.2.isLt
  calc b v * (((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1))
        = ((v.2 : ℕ) + 1) * (b v * p ^ ((v.2 : ℕ) + 1)) := by ring
    _ ≤ m * (b v * p ^ ((v.2 : ℕ) + 1)) := Nat.mul_le_mul_right _ core_arithmetic_eq_lem_15176

private lemma supp_sum_mem_lem_18 {p n m : ℕ} (b : Fin n × Fin m →₀ ℕ) :
    Finsupp.weight (WittSubspaceNs940.wittSubspaceDef_150 p) b = ∑ v ∈ b.support, b v * WittSubspaceNs940.wittSubspaceDef_150 p v := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  simp only [smul_eq_mul]

private def mvpolyPolyMvpolyDef_46 (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → WittSubspaceNs940.mvpolyPolyDef_128 (MvPolynomial (Fin n) K) n m) (b : Fin n × Fin m →₀
        ℕ) :
    WittSubspaceNs940.mvpolyPolyDef_128 (MvPolynomial (Fin n) K) n m :=
  C ((∏ i, X i ^ (D * p ^ m - Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i) b)) *
    Δ ^ (2 * w - 2 * Finsupp.weight (WittSubspaceNs940.wittSubspaceDef_150 p) b)) * ∏ v ∈ b.support, η v ^ b v

private lemma coeff_sum_mem_of_mvpoly_poly_lem_14 (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ)
    (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → WittSubspaceNs940.mvpolyPolyDef_128 (MvPolynomial (Fin n) K) n m) (T : Finset (Fin n ×
        Fin m →₀ ℕ))
    (q : WittSubspaceNs940.mvpolyPolyDef_128 (MvPolynomial (Fin n) K) n m) (hq : ∀ b ∈ q.support, b ∈ T) :
    mvpolyPolyMvpolyDef_190 p K D w Δ η q = ∑ b ∈ T, q.coeff b • mvpolyPolyMvpolyDef_46 p K D w Δ η b := by
  unfold mvpolyPolyMvpolyDef_190
  rw [Finset.sum_subset (fun b hb => hq b hb) (fun b _ hb => by rw [notMem_support_iff.1 hb]; simp)]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [mvpolyPolyMvpolyDef_46, smul_eq_C_mul, map_mul, mul_assoc]

private lemma matrix_linear_lt_lem_18 {n g m D A P : ℕ} (hn : 0 < n) (hg : n ≤ g) (hm : 0 < m) (hD : 0 < D) :
    n * P + (n * (D * P) + 2 * (g * m * D * P) * (n * A) +
      4 * (n + 1) * (A + 1) * (g * m * D * P)) <
      7 * (g + 1) * (A + 1) * (g * m * D) * (P + 1) := by
  have val_fld_3716 : n ≤ g * m * D := by
    calc n = n * 1 * 1 := by ring
      _ ≤ g * m * D := Nat.mul_le_mul (Nat.mul_le_mul hg hm) hD
  have val_fld_2744 : n * D ≤ g * m * D := Nat.mul_le_mul_right _ (by nlinarith)
  have hB : n * A ≤ (g + 1) * (A + 1) := Nat.mul_le_mul (by omega) (by omega)
  have val_fld_2436 : 2 ≤ (g + 1) * (A + 1) := by nlinarith
  have e1 : n * P ≤ g * m * D * P := Nat.mul_le_mul_right _ val_fld_3716
  have e2 : n * (D * P) ≤ g * m * D * P := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ val_fld_2744
  have matrix_linear_eq_lem_9940 : 2 * (g * m * D * P) * (n * A) ≤ 2 * (g * m * D * P) * ((g + 1) * (A + 1)) :=
    Nat.mul_le_mul_left _ hB
  have matrix_linear_eq_lem_662 : 4 * (n + 1) * (A + 1) * (g * m * D * P) ≤ 4 * (g + 1) * (A + 1) * (g * m * D * P) := by
    gcongr
  have matrix_linear_eq_lem_8308 : 2 * (g * m * D * P) ≤ (g + 1) * (A + 1) * (g * m * D * P) := Nat.mul_le_mul_right _ val_fld_2436
  have core_arithmetic_eq_lem_18972 : 0 < (g + 1) * (A + 1) * (g * m * D) :=
    Nat.mul_pos (by positivity) (Nat.mul_pos (Nat.mul_pos (by omega) hm) hD)
  nlinarith

private lemma matrix_linear_le_lem_1306 : IsWittSubspaceLePred20 := by
  intro g δ l y n hn hy
  have h2 : ∀ k : ℕ, k + 1 ≤ 2 ^ k := fun k => Nat.lt_two_pow_self
  have a3 : l + 10 * g + 10 ≤ 2 ^ l * 2 ^ (4 * g + 4) := by
    have polynomial_rings_eq_lem_4406 : 10 * g + 10 ≤ 2 ^ (4 * g + 4) := by
      calc 10 * g + 10 ≤ (4 * g + 1) * 2 ^ 4 := by omega
        _ ≤ 2 ^ (4 * g) * 2 ^ 4 := Nat.mul_le_mul_right _ (h2 _)
        _ = 2 ^ (4 * g + 4) := (pow_add _ _ _).symm
    calc l + 10 * g + 10 ≤ (l + 1) * (10 * g + 10) := by nlinarith
      _ ≤ 2 ^ l * 2 ^ (4 * g + 4) := Nat.mul_le_mul (h2 l) polynomial_rings_eq_lem_4406
  have hF : 7 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10)) ≤
      2 ^ (2 * l + δ + 6 * g + 8) := by
    have a1 : g + 1 ≤ 2 ^ g := h2 g
    have a2 : 2 ^ δ + 1 ≤ 2 ^ (δ + 1) := by
      rw [pow_succ]
      have := Nat.one_le_two_pow (n := δ)
      omega
    calc 7 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10)) ≤
        2 ^ 3 * 2 ^ g * 2 ^ (δ + 1) * (2 ^ g * 2 ^ l * (2 ^ l * 2 ^ (4 * g + 4))) := by
          gcongr
          · norm_num
          · omega
      _ = 2 ^ (2 * l + δ + 6 * g + 8) := by ring
  have hn2 : n ≤ 2 ^ n := (Nat.le_succ n).trans (h2 n)
  have matrix_linear_eq_lem_5150 : 6 + n + (2 * l + δ + 6 * g + 8) * n ≤ 2 ^ y := by
    have := Nat.mul_le_mul_left (2 * l + δ + 6 * g + 8) hn
    nlinarith
  calc 64 * n * (7 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10))) ^ n ≤
      2 ^ 6 * 2 ^ n * (2 ^ (2 * l + δ + 6 * g + 8)) ^ n := by
        gcongr
        norm_num
    _ = 2 ^ (6 + n + (2 * l + δ + 6 * g + 8) * n) := by rw [← pow_mul]; ring
    _ ≤ 2 ^ 2 ^ y := Nat.pow_le_pow_right (by norm_num) matrix_linear_eq_lem_5150

private lemma coeff_tot_deg_le_of_mvpoly_poly_lem_46 (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w d A B : ℕ)
    (Δ : MvPolynomial (Fin n) K) (η : Fin n × Fin m → WittSubspaceNs940.mvpolyPolyDef_128 (MvPolynomial (Fin n)
        K) n m)
    (q : WittSubspaceNs940.mvpolyPolyDef_128 (MvPolynomial (Fin n) K) n m) (hq : ∀ b, (q.coeff b).totalDegree ≤
        d)
    (hΔ : Δ.totalDegree ≤ A) (hη : ∀ v c, ((η v).coeff c).totalDegree ≤ B * WittSubspaceNs940.wittSubspaceDef_150 p v)
    (hwt : ∀ b ∈ q.support, Finsupp.weight (WittSubspaceNs940.wittSubspaceDef_150 p) b ≤ w) (c : Fin n × Fin m →₀ ℕ) :
    ((mvpolyPolyMvpolyDef_190 p K D w Δ η q).coeff c).totalDegree ≤
      d + (n * (D * p ^ m) + 2 * w * A + B * w) := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_14 p K D w Δ η q.support q (fun b hb => hb), coeff_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
  rw [coeff_smul, smul_eq_mul]
  refine (totalDegree_mul _ _).trans (Nat.add_le_add (hq b) ?_)
  rw [mvpolyPolyMvpolyDef_46, coeff_C_mul]
  refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
  · refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
    · refine (totalDegree_finsetProd _ _).trans ?_
      exact (Finset.sum_le_sum (g := fun _ => D * p ^ m) fun i _ =>
        (totalDegree_X_pow _ _).le.trans (Nat.sub_le _ _)).trans (by simp)
    · exact (totalDegree_pow _ _).trans (Nat.mul_le_mul (Nat.sub_le _ _) hΔ)
  · refine (coeff_tot_deg_le_of_mvpoly_poly_lem_2 _ _ (fun v => b v * (B * WittSubspaceNs940.wittSubspaceDef_150 p v))
      (fun v _ c' => coeff_tot_deg_le_of_mvpoly_poly_lem_34 (hη v) _ c') c).trans ?_
    calc ∑ v ∈ b.support, b v * (B * WittSubspaceNs940.wittSubspaceDef_150 p v) = B * Finsupp.weight
          (WittSubspaceNs940.wittSubspaceDef_150 p) b := by
          rw [supp_sum_mem_lem_18, Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => by ring
      _ ≤ B * w := Nat.mul_le_mul_left _ (hwt b hb)

private lemma matrix_linear_prop_of_mvpoly_poly_lem_116 (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w N : ℕ)
    (Δ : MvPolynomial (Fin n) K) (η : Fin n × Fin m → WittSubspaceNs940.mvpolyPolyDef_128 (MvPolynomial (Fin n)
        K) n m)
    (q : WittSubspaceNs940.mvpolyPolyDef_128 (MvPolynomial (Fin n) K) n m) (hη : ∀ v, PolynomialRingsNs1934 (WittSubspaceNs940.wittSubspaceDef_150
        p) (WittSubspaceNs940.wittSubspaceDef_150 p v) (η v))
    (hwt : ∀ b ∈ q.support, Finsupp.weight (WittSubspaceNs940.wittSubspaceDef_150 p) b ≤ N) :
    PolynomialRingsNs1934 (WittSubspaceNs940.wittSubspaceDef_150 p) N (mvpolyPolyMvpolyDef_190 p K D w Δ η q) := by
  unfold mvpolyPolyMvpolyDef_190
  refine PolynomialRingsNs1934.core_arithmetic_prop_lem_8 fun b hb => ?_
  refine ((PolynomialRingsNs1934.C 0 _).mul (PolynomialRingsNs1934.sum_prod_mem_of_mvpoly_poly_lem fun v _ => matrix_linear_prop_of_mvpoly_poly_lem_274 (hη v) (b v))).mono ?_
  rw [zero_add, ← supp_sum_mem_lem_18]
  exact hwt b hb

private lemma matrix_linear_prop_of_mvpoly_poly_lem_42 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (hCS : IsSubmoduleCoeffMemPred p K)
    (h_lt_hyp_1882 : IsComputableCardExistsPred) (n l y g A : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin (2 ^ l) → WittSubspaceNs940.mvpolyPolyDef_128 (MvPolynomial (Fin n) K) n (2 ^ l))
    (hη : ∀ v, PolynomialRingsNs1934 (WittSubspaceNs940.wittSubspaceDef_150 p) (WittSubspaceNs940.wittSubspaceDef_150 p v) (η v) ∧
      ∀ b, ((η v).coeff b).totalDegree ≤ 4 * (n + 1) * (A + 1) * WittSubspaceNs940.wittSubspaceDef_150 p v)
    (hΔ : Δ.totalDegree ≤ n * A) (hn : 0 < n) (hg : n ≤ g) (hp : 2 * 2 ^ l ≤ p)
    (h_card_lt_hyp : 64 * n * (7 * (g + 1) * (A + 1) * (g * 2 ^ l * (l + 10 * g + 10))) ^ n ≤ 2 ^ 2 ^ y) :
    ∃ q : WittSubspaceNs940.mvpolyPolyDef_128 (MvPolynomial (Fin n) K) n (2 ^ l), q ≠ 0 ∧
      (∀ b, q.coeff b ∈ IsWittMvpolyPolyLePred30 p K n (2 ^ l)) ∧
      (∀ b ∈ q.support, ∀ i, Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i) b ≤ (l + 10 * n + 10) * p ^
          2 ^ l) ∧
      PolynomialRingsNs1934 (WittSubspaceNs940.wittSubspaceDef_150 p) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l) q ∧
      (∀ (e' : Fin n → ℤ) i₀, PolynomialRingsNs1934 (WittSubspaceNs940.IsWittPrimeMonoLePred p i₀) ((l + 10 * n + 10 + ∑ i, (e'
          i).natAbs) * p ^ 2 ^ l)
        (WittSubspaceNs940.prime_prop_lem_6 p _ (2 ^ l) e' i₀ q)) ∧
      ∀ b, (∃ i, Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l)
          →
        (mvpolyPolyMvpolyDef_190 p K (l + 10 * g + 10) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l) Δ η
          q).coeff b = 0 := by
  classical
  obtain ⟨w₀, hw⟩ := h_lt_hyp_1882 p n l y _ hn hp h_card_lt_hyp
  set P := p ^ 2 ^ l with hP
  set D := l + 10 * g + 10 with hD
  set W := g * 2 ^ l * D with hW
  set c := l + 10 * n + 10 with hc
  set T := 7 * (g + 1) * (A + 1) * W * (P + 1) with hT
  have hP0 : 0 < P := pow_pos (Fact.out : p.Prime).pos _
  have hm0 : 0 < 2 ^ l := by positivity
  have h_prod_ne_zero_hyp_6 : 0 < W := Nat.mul_pos (Nat.mul_pos (by omega) hm0) (by omega)
  have val_fld_2864 : 0 < T := Nat.mul_pos (Nat.mul_pos (by positivity) h_prod_ne_zero_hyp_6) (by omega)
  let G : Finset (Fin n × Fin (2 ^ l) →₀ ℕ) := (WittSubspaceDegreeNs4.card_ncard_abs_le_lem_4 (p := p) n (2 ^
      l) w₀).toFinset
  have hG : ∀ b, b ∈ G ↔ Finsupp.weight (WittSubspaceNs940.wittSubspaceDef_150 p) b ≤ w₀ :=
      fun b => Set.Finite.mem_toFinset _
  have h_step_hyp_39692 : ∀ (Q : (Fin n × Fin (2 ^ l) →₀ ℕ) → Prop) [DecidablePred Q],
      (∀ b, Q b → Finsupp.weight (WittSubspaceNs940.wittSubspaceDef_150 p) b ≤ w₀) → {b | Q b}.ncard = (G.filter
          Q).card := by
    intro Q _ hQ
    rw [← Set.ncard_coe_finset]
    congr 1
    ext b
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, hG]
    exact ⟨fun h => ⟨hQ b h, h⟩, fun h => h.2⟩
  let Typ := G.filter
      fun b => Finsupp.weight (WittSubspaceNs940.wittSubspaceDef_150 p) b ≤ w₀ ∧ ∀ i,
          Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i) b ≤ c * P
  let box : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(w₀ : ℤ)) w₀
  let CoreArithmeticNs2740 : (Fin n → ℤ) × Fin n → Finset (Fin n × Fin (2 ^ l) →₀ ℕ) := fun matrixLinearDef_166 => G.filter fun b =>
    Finsupp.weight (WittSubspaceNs940.wittSubspaceDef_150 p) b ≤ w₀ ∧ (c + ∑ i, (matrixLinearDef_166.1 i).natAbs) * P < Finsupp.weight
        (WittSubspaceNs940.IsWittPrimeMonoLePred p matrixLinearDef_166.2) b
  let polynomialRingsDef_1182 := (box ×ˢ (Finset.univ : Finset (Fin n))).sigma CoreArithmeticNs2740
  let coreArithmeticDef_2008 := G.filter fun b => Finsupp.weight (WittSubspaceNs940.wittSubspaceDef_150 p) b ≤ w₀ ∧
    ∃ i, Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i) b + (y + 4) * P < l * P
  have prod_prop_lem : ∀ (e : Fin n → ℤ) (i₀ : Fin n) (b : Fin n × Fin (2 ^ l) →₀ ℕ),
      Finsupp.weight (WittSubspaceNs940.wittSubspaceDef_150 p) b ≤ w₀ →
      (c + ∑ i, (e i).natAbs) * P < Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i₀) b → e ∈ box := by
    intro e i₀ b hb hlt
    have h1 : Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i₀) b ≤ w₀ :=
        (WittSubspaceDegreeNs4.witt_subspace_le_lem_988 (WittSubspaceDegreeNs4.sum_le_lem_420 p i₀) b).trans hb
    have h2 : ∑ i, (e i).natAbs ≤ (c + ∑ i, (e i).natAbs) * P :=
      (Nat.le_mul_of_pos_right _ hP0).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
    have h3 : (e i).natAbs ≤ w₀ :=
      (Finset.single_le_sum (fun j _ => Nat.zero_le ((e j).natAbs)) (Finset.mem_univ i)).trans
        (by omega)
    rcases Int.natAbs_eq (e i) with h4 | h4 <;> constructor <;> omega
  have h_sum_hyp_234 : (∑ᶠ (e : Fin n → ℤ) (i₀ : Fin n),
      {b : Fin n × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (WittSubspaceNs940.wittSubspaceDef_150 p) b ≤ w₀ ∧
        (c + ∑ i, (e i).natAbs) * P < Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i₀) b}.ncard) =
            polynomialRingsDef_1182.card := by
    rw [Finset.card_sigma]
    simp_rw [finsum_eq_sum_of_fintype]
    rw [finsum_eq_sum_of_support_subset _ (s := box) ?_, Finset.sum_product]
    · exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i₀ _ => h_step_hyp_39692 _ fun b h => h.1
    · intro e he
      obtain ⟨i₀, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Function.mem_support.1 he)
      obtain ⟨b, hb⟩ := Set.nonempty_of_ncard_ne_zero hi
      exact Finset.mem_coe.2 (prod_prop_lem e i₀ b hb.1 hb.2)
  have h_abs_le_hyp_162 : {b : Fin n × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (WittSubspaceNs940.wittSubspaceDef_150 p) b ≤ w₀ ∧
      ∀ i, Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i) b ≤ c * P}.ncard = Typ.card := h_step_hyp_39692 _
          fun b h => h.1
  have has_deriv_eq_lem_70 : {b : Fin n × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (WittSubspaceNs940.wittSubspaceDef_150 p) b ≤ w₀ ∧
      ∃ i, Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i) b + (y + 4) * P < l * P}.ncard = coreArithmeticDef_2008.card :=
    h_step_hyp_39692 _ fun b h => h.1
  rw [h_sum_hyp_234, h_abs_le_hyp_162, has_deriv_eq_lem_70] at hw
  let h_eq_hyp_4344 := mvpolyPolyDef_1278 K Typ P
  have hQs : ∀ u b, b ∈ (h_eq_hyp_4344 u).support → b ∈ Typ :=
    fun u b hb => matrix_linear_mem_of_supp_lem Typ P u hb
  have matrix_linear_eq_lem_12664 : ∀ u b, (h_eq_hyp_4344 u).coeff b ∈ IsWittMvpolyPolyLePred30 p K n (2 ^ l) :=
    fun u b => coeff_abs_le_lem_12 Typ P u b
  have h_step_hyp_24324 : ∀ u b, ((h_eq_hyp_4344 u).coeff b).totalDegree ≤ n * P := by
    intro u b
    have hmem := (mem_restrictSupport_iff K).1 (matrix_linear_eq_lem_12664 u b)
    unfold totalDegree
    refine Finset.sup_le fun a ha => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact (Finset.sum_le_sum (g := fun _ => P) fun i _ => hmem ha i).trans (by simp)
  have h_mem_hyp_160 : ∀ b ∈ Typ, Finsupp.weight (WittSubspaceNs940.wittSubspaceDef_150 p) b ≤ W * P := by
    intro b hb
    have h := (Finset.mem_filter.1 hb).2.2
    calc Finsupp.weight (WittSubspaceNs940.wittSubspaceDef_150 p) b ≤ 2 ^ l * ∑ i, Finsupp.weight
          (WittSubspaceNs940.IsWittPrimeMonoLePred p i) b := sum_le_lem_124 b
      _ ≤ 2 ^ l * ∑ _i : Fin n, c * P := Nat.mul_le_mul_left _ (Finset.sum_le_sum fun i _ => h i)
      _ = n * 2 ^ l * c * P := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
      _ ≤ g * 2 ^ l * D * P := Nat.mul_le_mul_right _
          (Nat.mul_le_mul (Nat.mul_le_mul_right _ hg) (by simp only [hc, hD]; omega))
  have h_mem_hyp_416 : ∀ u, ∀ b ∈ (h_eq_hyp_4344 u).support, Finsupp.weight (WittSubspaceNs940.wittSubspaceDef_150 p) b ≤ w₀ :=
    fun u b hb => (hG b).1 (Finset.mem_filter.1 (hQs u b hb)).1
  let Z := mvpolyPolyMvpolyDef_46 p K D (W * P) Δ η
  let PolynomialRingsChainNs4 : WittSubspaceNs940.mvpolyPolyDef_128 (MvPolynomial (Fin n) K) n (2 ^ l) →ₗ[K] WittSubspaceNs940.mvpolyPolyDef_128
      (MvPolynomial (Fin n) K) n (2 ^ l) :=
    ∑ a ∈ Typ, ((lcoeff (MvPolynomial (Fin n) K) a).smulRight (Z a)).restrictScalars K
  have h_step_hyp_9506 : ∀ q, PolynomialRingsChainNs4 q = ∑ a ∈ Typ, q.coeff a • Z a := fun q => by
    simp [PolynomialRingsChainNs4]
  let ι := {x // x ∈ polynomialRingsDef_1182} ⊕ {x // x ∈ coreArithmeticDef_2008}
  let f : ι → (Typ × (Fin n → Fin (P + 1)) → K) →ₗ[K] MvPolynomial (Fin n) K := Sum.elim
    (fun x => ((lcoeff (MvPolynomial (Fin n) K) x.1.2).comp
      (WittSubspaceNs940.prime_prop_lem_6 p (MvPolynomial (Fin n) K) (2 ^ l) x.1.1.1
          x.1.1.2).toLinearMap).restrictScalars K ∘ₗ
        h_eq_hyp_4344)
    (fun x => (lcoeff (MvPolynomial (Fin n) K) x.1).restrictScalars K ∘ₗ PolynomialRingsChainNs4 ∘ₗ h_eq_hyp_4344)
  let h_submodule_hyp_58 : ι → Submodule K (MvPolynomial (Fin n) K) :=
    Sum.elim (fun _ => finrankSubmoduleDef K n P) (fun _ => finrankSubmoduleDef K n (T - 1))
  have hf1 : ∀ x u, f (Sum.inl x) u = (WittSubspaceNs940.prime_prop_lem_6 p _ (2 ^ l) x.1.1.1 x.1.1.2 (h_eq_hyp_4344
      u)).coeff x.1.2 :=
    fun _ _ => rfl
  have hf2 : ∀ x u, f (Sum.inr x) u = (mvpolyPolyMvpolyDef_190 p K D (W * P) Δ η (h_eq_hyp_4344 u)).coeff x.1 := by
    intro x u
    change (PolynomialRingsChainNs4 (h_eq_hyp_4344 u)).coeff x.1 = _
    rw [h_step_hyp_9506, coeff_sum_mem_of_mvpoly_poly_lem_14 p K D (W * P) Δ η Typ (h_eq_hyp_4344 u) (hQs u)]
  have h_mem_hyp_1966 : ∀ k u, f k u ∈ h_submodule_hyp_58 k := by
    rintro (x | x) u
    · rw [hf1]
      refine matrix_linear_mem_of_mvpoly_poly_lem_158 K fun c' hc' i => ?_
      have h := (hCS n (2 ^ l) (MvPolynomial (Fin n) K) x.1.1.1 x.1.1.2 (h_eq_hyp_4344 u)).2.1
        (IsWittMvpolyPolyLePred30 p K n (2 ^ l)) (matrix_linear_eq_lem_12664 u) x.1.2
      exact (mem_restrictSupport_iff K).1 h hc' i
    · rw [hf2]
      refine matrix_linear_mem_of_mvpoly_poly_lem_158 K (supp_le_of_mvpoly_poly_lem_10 K ?_)
      have h := coeff_tot_deg_le_of_mvpoly_poly_lem_46 p K D (W * P) (n * P) (n * A)
        (4 * (n + 1) * (A + 1)) Δ η
        (h_eq_hyp_4344 u) (h_step_hyp_24324 u) hΔ (fun v c' => (hη v).2 c') (fun b hb => h_mem_hyp_160 b (hQs u b hb)) x.1
      have h2 := matrix_linear_lt_lem_18 (A := A) (P := P) hn hg hm0 (show 0 < D by omega)
      exact Nat.le_sub_one_of_lt (lt_of_le_of_lt h h2)
  have h_finite_hyp_196 : ∀ k, Module.Finite K (h_submodule_hyp_58 k) := by
    rintro (x | x) <;> exact mvpoly_poly_supp_le_lem_140 K n _
  have hcard : Module.finrank K (Typ × (Fin n → Fin (P + 1)) → K) = Typ.card * (P + 1) ^ n := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have val_fld_5822 : T - 1 + 1 = T := Nat.sub_add_cancel val_fld_2864
  have h_card_hyp_132 : ∑ k, Module.finrank K (h_submodule_hyp_58 k) <
      Module.finrank K (Typ × (Fin n → Fin (P + 1)) → K) := by
    rw [hcard, Fintype.sum_sum_type]
    calc _ ≤ polynomialRingsDef_1182.card * (P + 1) ^ n + coreArithmeticDef_2008.card * (T - 1 + 1) ^ n := by
          refine Nat.add_le_add ?_ ?_
          · refine (Finset.sum_le_sum (g := fun _ => (P + 1) ^ n) fun x _ =>
              finrank_prop_lem_14 K n P).trans ?_
            simp
          · refine (Finset.sum_le_sum (g := fun _ => (T - 1 + 1) ^ n) fun x _ =>
              finrank_prop_lem_14 K n (T - 1)).trans ?_
            simp
      _ = (polynomialRingsDef_1182.card + (7 * (g + 1) * (A + 1) * W) ^ n * coreArithmeticDef_2008.card) * (P + 1) ^ n := by
          rw [val_fld_5822, hT, mul_pow]
          ring
      _ < Typ.card * (P + 1) ^ n := Nat.mul_lt_mul_of_pos_right hw (by positivity)
  obtain ⟨u, hu0, hu⟩ := matrix_linear_exists_of_finrank_submodule_lem_6 (K := K) (ι := ι)
      (fun _ => 0) f h_submodule_hyp_58 h_finite_hyp_196 (fun k u _ => h_mem_hyp_1966 k u)
    h_card_hyp_132
  refine ⟨h_eq_hyp_4344 u, matrix_linear_ne_zero_lem_754 Typ P hu0, matrix_linear_eq_lem_12664 u,
    fun b hb i => (Finset.mem_filter.1 (hQs u b hb)).2.2 i, fun b hb => h_mem_hyp_160 b (hQs u b hb),
    fun e i₀ b hb => ?_, fun b h_step_hyp_47216 => ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    have hwb : Finsupp.weight (WittSubspaceNs940.wittSubspaceDef_150 p) b ≤ w₀ := (hCS n (2 ^ l) _ e i₀ (h_eq_hyp_4344 u)).1 w₀
        (h_mem_hyp_416 u) b hb
    have hmem : (⟨(e, i₀), b⟩ : (_ : (Fin n → ℤ) × Fin n) × (Fin n × Fin (2 ^ l) →₀ ℕ)) ∈ polynomialRingsDef_1182 :=
      Finset.mem_sigma.2 ⟨Finset.mem_product.2 ⟨prod_prop_lem e i₀ b hwb hlt, Finset.mem_univ _⟩,
        Finset.mem_filter.2 ⟨(hG b).2 hwb, hwb, hlt⟩⟩
    have h0 := hu (Sum.inl ⟨_, hmem⟩)
    rw [hf1] at h0
    exact (mem_support_iff.1 hb) h0
  · by_cases hwb : Finsupp.weight (WittSubspaceNs940.wittSubspaceDef_150 p) b ≤ w₀
    · have hmem : b ∈ coreArithmeticDef_2008 := Finset.mem_filter.2 ⟨(hG b).2 hwb, hwb, h_step_hyp_47216⟩
      have h0 := hu (Sum.inr ⟨b, hmem⟩)
      rwa [hf2] at h0
    · by_contra h0
      exact hwb (matrix_linear_prop_of_mvpoly_poly_lem_116 p K D (W * P) w₀ Δ η (h_eq_hyp_4344 u) (fun v => (hη v).1) (h_mem_hyp_416 u) b
        (mem_support_iff.2 h0))

theorem tot_deg_le_lem_178 : IsWittMvpolyPolyLePred22 := by
  intro p _ K σ ν _ _ _ _ _ _ ρ g δ l y e hCS h_lt_hyp_1882 η hη hν hg hρ hp hy
  have hf : ∀ i, (wittMvpolyPolyDef_76 e ρ i).totalDegree ≤ 2 ^ δ := by
    intro i
    unfold wittMvpolyPolyDef_76
    rcases e.symm i with s | k
    · simp only [Sum.elim_inl, totalDegree_X]
      exact Nat.one_le_two_pow
    · simp only [Sum.elim_inr]
      exact (totalDegree_rename_le _ _).trans (hρ k)
  have hΔ : (mvpolyPolyWittDef_2 (p := p) (wittMvpolyPolyDef_76 e ρ)).totalDegree ≤ card (σ ⊕ ν) * 2 ^ δ := by
    unfold mvpolyPolyWittDef_2
    refine (tot_deg_le_of_mvpoly_poly_lem_118 _ _).trans (det_card_le_of_mvpoly_poly_lem_14 _ _ fun i j => ?_)
    exact (deriv_tot_deg_le_of_mvpoly_poly_lem_30 _ _).trans (hf i)
  have hn : 0 < card (σ ⊕ ν) := by
    rw [Fintype.card_sum]
    omega
  exact matrix_linear_prop_of_mvpoly_poly_lem_42 p K hCS h_lt_hyp_1882 (card (σ ⊕ ν)) l y g (2 ^ δ) _ η hη hΔ hn hg hp
    (matrix_linear_le_lem_1306 g δ l y _ hg hy)

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
