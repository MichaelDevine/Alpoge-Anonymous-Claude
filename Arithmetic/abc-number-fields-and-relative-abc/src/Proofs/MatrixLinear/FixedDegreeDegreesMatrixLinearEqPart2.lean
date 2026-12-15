import Proofs.WittSubspace.FixedDegreeDefsIndexPart2
import Proofs.PolynomialRings.WittSubspaceNs66WeightedBelowPart2
import Proofs.WittSubspace.WittSubspaceNs42WittCoeffStruct

noncomputable section

namespace Arithmetic2.FixedDegree
open MvPolynomial WittJetPolynomials PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 wittMvpolyPolyDef_6 IsConvexMeasureLePred100)
open Fintype (card)

private lemma matrix_linear_eq_of_witt_mvpoly_lem {p : ℕ} [Fact p.Prime] {K S α β : Type} [Field K] [CommRing S]
    [Algebra K S] (f : α → β) (x : β → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    wittMvpolyPolyDef_6 p K x (rename f P) = wittMvpolyPolyDef_6 p K (x ∘ f) P := by
  simp only [wittMvpolyPolyDef_6, coe_eval₂Hom, eval₂_rename]

private lemma witt_coeff_eq_of_mvpoly_lem_14 {p : ℕ} [Fact p.Prime] {K S α : Type} [Field K]
    [CommRing S] [Algebra K S] (x : α → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    aeval (fun l => (x l).coeff 0) (P.map (WittVector.constantCoeff (p := p) (R := K))) =
      (wittMvpolyPolyDef_6 p K x P).coeff 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [wittMvpolyPolyDef_6, WittVector.map_coeff]
  | add P Q hP hQ => simp only [map_add, hP, hQ, WittVector.add_coeff_zero]
  | mul_X P i h => simp only [map_X, map_mul, aeval_X, h,
      WittVector.mul_coeff_zero, wittMvpolyPolyDef_6, coe_eval₂Hom, eval₂_X]

private lemma matrix_det_eq_of_witt_mvpoly_lem {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K] [Fintype ν]
    [DecidableEq ν] {n : ℕ} (e : σ ⊕ ν ≃ Fin n)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) :
    (Matrix.of fun i j => pderiv j (wittMvpolyPolyDef_76 e ρ i)).det = rename e (matrixDetDerivDef ρ) := by
  classical
  have : Fintype σ := Fintype.ofInjective (fun s => e (.inl s)) fun _ _ h =>
    Sum.inl_injective (e.injective h)
  rw [← Matrix.det_submatrix_equiv_self e]
  have h : (Matrix.of fun i j => pderiv j (wittMvpolyPolyDef_76 e ρ i)).submatrix e e =
      Matrix.fromBlocks 1 0 (Matrix.of fun (k : ν) (s : σ) => rename e (pderiv (.inl s) (ρ k)))
        ((Matrix.of fun i j => pderiv (.inr j) (ρ i)).map (rename e)) := by
    ext a b
    rcases a with s | k <;> rcases b with t | k' <;>
      simp [wittMvpolyPolyDef_76, Matrix.one_apply, pderiv_X, Pi.single_apply, pderiv_rename e.injective]
  rw [h, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, matrixDetDerivDef, AlgHom.map_det]
  rfl

private lemma coeff_eq_lem_948 {p : ℕ} {K ι : Type} [Field K] (m : ℕ) (a : ι) :
    (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K a).coeff 0 = X (polyDef_94 m a) := by
  simp only [PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.threeSiteGhzOrWittVar, WittVector.coeff_mk, Nat.succ_pos, ↓reduceDIte]
  rfl

private lemma coeff_eq_lem_158 {p : ℕ} {K ι : Type} [Field K] (m : ℕ) (a : ι) (j : Fin m) :
    (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K a).coeff ((j : ℕ) + 1) = X (mvpolyPolyDef_342 m (a, j)) := by
  have h : (j : ℕ) + 1 < m + 1 := by omega
  simp only [PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.threeSiteGhzOrWittVar, WittVector.coeff_mk, h, ↓reduceDIte]
  rfl

private lemma matrix_linear_eq_of_mvpoly_poly_lem_268 {p : ℕ} {K A : Type} [Field K] [CommRing A]
    [Algebra K A] {n M : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin M → ArtinGaloisNs2104 (MvPolynomial (Fin n) K) n M) (q : ArtinGaloisNs2104 (MvPolynomial (Fin n) K) n M)
    (x₀ : Fin n → A) (g y : Fin n × Fin M → A)
    (hη : ∀ v, aeval x₀ Δ ^ (2 * wittMvpolyPolyDef_78 p v) * y v = eval₂ (aeval x₀).toRingHom g (η v))
    (hw : WittJetPolynomials.PolynomialRingsNs1934 (wittMvpolyPolyDef_78 p) w q) :
    eval₂ (aeval x₀).toRingHom g (mvpolyPolyMvpolyDef_190 p K D w Δ η q) = aeval x₀ Δ ^ (2 * w) *
      ∑ b ∈ q.support, aeval x₀ (q.coeff b) *
        (∏ i, x₀ i ^ (D * p ^ M - Finsupp.weight (wittSubspaceDef_192 p i) b)) * ∏ v ∈ b.support, y v ^ b v := by
  unfold mvpolyPolyMvpolyDef_190
  rw [eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have val_fld_128 : ∀ v, eval₂ ((aeval x₀ : MvPolynomial (Fin n) K →ₐ[K] A) : _ →+* A) g (η v) =
      aeval x₀ Δ ^ (2 * wittMvpolyPolyDef_78 p v) * y v := fun v => (hη v).symm
  simp only [eval₂_mul, eval₂_C, eval₂_prod, eval₂_pow, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, map_mul, map_prod, map_pow, aeval_X, val_fld_128]
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ v ∈ b.support, (aeval x₀ Δ ^ (2 * wittMvpolyPolyDef_78 p v) * y v) ^ b v =
      aeval x₀ Δ ^ (2 * Finsupp.weight (wittMvpolyPolyDef_78 p) b) * ∏ v ∈ b.support, y v ^ b v := by
    rw [Finset.prod_congr rfl fun v _ => by rw [mul_pow, ← pow_mul], Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [smul_eq_mul]
    ring
  have deriv_coeff_nat_deg_le_lem_6 : aeval x₀ Δ ^ (2 * w - 2 * Finsupp.weight (wittMvpolyPolyDef_78 p) b) *
      aeval x₀ Δ ^ (2 * Finsupp.weight (wittMvpolyPolyDef_78 p) b) = aeval x₀ Δ ^ (2 * w) := by
    rw [← pow_add, Nat.sub_add_cancel (by have := hw b hb; omega)]
  rw [mvpoly_poly_tot_deg_le_lem_206, ← deriv_coeff_nat_deg_le_lem_6]
  ring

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

private lemma supp_sum_mem_lem_18 {p n m : ℕ} (b : Fin n × Fin m →₀ ℕ) :
    Finsupp.weight (wittMvpolyPolyDef_78 p) b = ∑ v ∈ b.support, b v * wittMvpolyPolyDef_78 p v := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  simp only [smul_eq_mul]

private def mvpolyPolyMvpolyDef_46 (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → ArtinGaloisNs2104 (MvPolynomial (Fin n) K) n m) (b : Fin n × Fin m →₀ ℕ) :
    ArtinGaloisNs2104 (MvPolynomial (Fin n) K) n m :=
  C ((∏ i, X i ^ (D * p ^ m - Finsupp.weight (wittSubspaceDef_192 p i) b)) *
    Δ ^ (2 * w - 2 * Finsupp.weight (wittMvpolyPolyDef_78 p) b)) * ∏ v ∈ b.support, η v ^ b v

private lemma coeff_sum_mem_of_mvpoly_poly_lem_14 (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ)
    (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → ArtinGaloisNs2104 (MvPolynomial (Fin n) K) n m) (T : Finset (Fin n × Fin m →₀ ℕ))
    (q : ArtinGaloisNs2104 (MvPolynomial (Fin n) K) n m) (hq : ∀ b ∈ q.support, b ∈ T) :
    mvpolyPolyMvpolyDef_190 p K D w Δ η q = ∑ b ∈ T, q.coeff b • mvpolyPolyMvpolyDef_46 p K D w Δ η b := by
  unfold mvpolyPolyMvpolyDef_190
  rw [Finset.sum_subset (fun b hb => hq b hb) (fun b _ hb => by rw [notMem_support_iff.1 hb]; simp)]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [mvpolyPolyMvpolyDef_46, smul_eq_C_mul, map_mul, mul_assoc]

private lemma coeff_tot_deg_le_of_mvpoly_poly_lem_46 (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w d A B : ℕ)
    (Δ : MvPolynomial (Fin n) K) (η : Fin n × Fin m → ArtinGaloisNs2104 (MvPolynomial (Fin n) K) n m)
    (q : ArtinGaloisNs2104 (MvPolynomial (Fin n) K) n m) (hq : ∀ b, (q.coeff b).totalDegree ≤ d)
    (hΔ : Δ.totalDegree ≤ A) (hη : ∀ v c, ((η v).coeff c).totalDegree ≤ B * wittMvpolyPolyDef_78 p v)
    (hwt : ∀ b ∈ q.support, Finsupp.weight (wittMvpolyPolyDef_78 p) b ≤ w) (c : Fin n × Fin m →₀ ℕ) :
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
  · refine (coeff_tot_deg_le_of_mvpoly_poly_lem_2 _ _ (fun v => b v * (B * wittMvpolyPolyDef_78 p v))
      (fun v _ c' => coeff_tot_deg_le_of_mvpoly_poly_lem_34 (hη v) _ c') c).trans ?_
    calc ∑ v ∈ b.support, b v * (B * wittMvpolyPolyDef_78 p v) = B * Finsupp.weight (wittMvpolyPolyDef_78 p) b := by
          rw [supp_sum_mem_lem_18, Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => by ring
      _ ≤ B * w := Nat.mul_le_mul_left _ (hwt b hb)

private lemma matrix_linear_prop_of_mvpoly_poly_lem_116 (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w N : ℕ)
    (Δ : MvPolynomial (Fin n) K) (η : Fin n × Fin m → ArtinGaloisNs2104 (MvPolynomial (Fin n) K) n m)
    (q : ArtinGaloisNs2104 (MvPolynomial (Fin n) K) n m) (hη : ∀ v, PolynomialRingsNs1934 (wittMvpolyPolyDef_78 p) (wittMvpolyPolyDef_78 p v) (η v))
    (hwt : ∀ b ∈ q.support, Finsupp.weight (wittMvpolyPolyDef_78 p) b ≤ N) :
    PolynomialRingsNs1934 (wittMvpolyPolyDef_78 p) N (mvpolyPolyMvpolyDef_190 p K D w Δ η q) := by
  unfold mvpolyPolyMvpolyDef_190
  refine PolynomialRingsNs1934.core_arithmetic_prop_lem_8 fun b hb => ?_
  refine ((PolynomialRingsNs1934.C 0 _).mul (PolynomialRingsNs1934.sum_prod_mem_of_mvpoly_poly_lem fun v _ => matrix_linear_prop_of_mvpoly_poly_lem_274 (hη v) (b v))).mono ?_
  rw [zero_add, ← supp_sum_mem_lem_18]
  exact hwt b hb

private lemma matrix_linear_prop_of_sum_lem_108 {p : ℕ} {n M : ℕ} (b : Fin n × Fin M →₀ ℕ) (i : Fin n) :
    Finsupp.weight (wittSubspaceDef_192 p i) b = ∑ j : Fin M, b (i, j) * p ^ ((j : ℕ) + 1) := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type,
    Fintype.sum_eq_single i fun i' hi' => by simp [wittSubspaceDef_192, hi']]
  simp [wittSubspaceDef_192]

private lemma sum_le_lem_1146 {p n M : ℕ} (b : Fin n × Fin M →₀ ℕ) :
    ∑ i, Finsupp.weight (wittSubspaceDef_192 p i) b ≤ Finsupp.weight (wittMvpolyPolyDef_78 p) b := by
  classical
  simp only [matrix_linear_prop_of_sum_lem_108]
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  simp only [wittMvpolyPolyDef_78, smul_eq_mul]
  calc b (i, j) * p ^ ((j : ℕ) + 1) = b (i, j) * (1 * p ^ ((j : ℕ) + 1)) := by ring
    _ ≤ b (i, j) * (((j : ℕ) + 1) * p ^ ((j : ℕ) + 1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

section h_step_hyp_3790

variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K] {dep : ι → ℕ} {ω : ι → ℝ}

private lemma matrix_linear_mem_lem_974 {γ γ' : ℝ} (h : γ ≤ γ') {Q : CoreArithmeticNs16 K dep} (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω γ) :
    Q ∈ IsSubmoduleAbsLePred p dep K ω γ' :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans h

private lemma matrix_linear_mem_lem_890 {γ γ' : ℝ} (h : γ' ≤ γ) {Q : CoreArithmeticNs16 K dep} (hQ : Q ∈ IsSubmoduleAbsLePred4 p dep K ω γ) :
    Q ∈ IsSubmoduleAbsLePred4 p dep K ω γ' :=
  supp_iff_lem_72.2 fun a ha => h.trans (supp_iff_lem_72.1 hQ a ha)

private lemma matrix_linear_eq_zero_of_supp_lem {r : K} {a : CombinatoricsGraphNs4 dep} (ha : a ∈ (C r : CoreArithmeticNs16 K dep).support) :
    a = 0 := by
  classical
  rw [support_C] at ha
  split_ifs at ha <;> simp_all

private lemma supp_coeff_sum_mem_lem_50 (r : K) : (C r : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K ω 0 :=
  supp_iff_lem_50.2 fun _ ha => by rw [matrix_linear_eq_zero_of_supp_lem ha, deg_ne_lem, map_zero]

private lemma sum_prod_mem_of_witt_lem {α : Type} (s : Finset α) (f : α → CoreArithmeticNs16 K dep) (γ : α → ℝ)
    (h : ∀ i ∈ s, f i ∈ IsSubmoduleAbsLePred p dep K ω (γ i) ∧ f i ∈ IsSubmoduleAbsLePred4 p dep K ω (γ i)) :
    ∏ i ∈ s, f i ∈ IsSubmoduleAbsLePred p dep K ω (∑ i ∈ s, γ i) ∧ ∏ i ∈ s, f i ∈ IsSubmoduleAbsLePred4 p dep K ω (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, ← C_1]
    exact ⟨supp_coeff_sum_mem_lem_50 1, supp_iff_lem_72.2 fun _ ha => by rw [matrix_linear_eq_zero_of_supp_lem ha, deg_ne_lem, map_zero]⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (by simp [hj])
    exact ⟨witt_subspace_mem_lem_190 (h i (by simp)).1 h1, witt_subspace_mem_lem_158 (h i (by simp)).2 h2⟩

private lemma matrix_linear_mem_lem_1114 (v : ConvexMeasureNs106 dep) (c : ℕ) :
    (X v ^ c : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K ω (c * (ω v.1.1 * val_iff_lem_160 p v)) ∧
      (X v ^ c : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred4 p dep K ω (c * (ω v.1.1 * val_iff_lem_160 p v)) := by
  classical
  have h : ∀ a ∈ (X v ^ c : CoreArithmeticNs16 K dep).support, deg_ne_lem p ω a = c * (ω v.1.1 * val_iff_lem_160 p v) := by
    intro a ha
    rw [X_pow_eq_monomial, support_monomial] at ha
    simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at ha
    subst ha
    simp [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum_single_index]
  exact ⟨supp_iff_lem_50.2 fun a ha => (h a ha).le, supp_iff_lem_72.2 fun a ha => (h a ha).ge⟩

end h_step_hyp_3790

private lemma matrix_linear_eq_of_prime_lem_76 {p : ℕ} [Fact p.Prime] {τ : Type} {M : ℕ} (a : τ) (j : Fin M) :
    val_iff_lem_160 p (mvpolyPolyDef_342 M (a, j)) = (p : ℝ) ^ ((j : ℕ) + 1) / (p : ℝ) ^ M := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  change (p : ℝ) ^ ((j : ℕ) + 1 + 1) / (p : ℝ) ^ (M + 1) = _
  rw [pow_succ _ ((j : ℕ) + 1), pow_succ _ M, mul_div_mul_right _ _ hp.ne']

private lemma matrix_linear_eq_of_prime_lem_94 {p : ℕ} [Fact p.Prime] {τ : Type} {M : ℕ} (a : τ) :
    val_iff_lem_160 p (polyDef_94 M a) = 1 / (p : ℝ) ^ M := by
  change (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (M + 1) = _
  rw [zero_add, pow_one, pow_succ, div_mul_cancel_right₀ (by exact_mod_cast
    (Fact.out : p.Prime).ne_zero), one_div]

private lemma sum_prod_mem_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {K τ α : Type} [Field K] [Fintype α]
    (M : ℕ) (t : α → τ) (c : α → Fin M → ℕ) :
    (∏ a, ∏ j : Fin M, X (mvpolyPolyDef_342 M (t a, j)) ^ c a j : CoreArithmeticNs16 K (fun _ : τ => M + 1)) ∈
        IsSubmoduleAbsLePred p (fun _ : τ => M + 1) K 1
          (((∑ a, ∑ j : Fin M, c a j * p ^ ((j : ℕ) + 1) : ℕ) : ℝ) / (p : ℝ) ^ M) ∧
      (∏ a, ∏ j : Fin M, X (mvpolyPolyDef_342 M (t a, j)) ^ c a j : CoreArithmeticNs16 K (fun _ : τ => M + 1)) ∈
        IsSubmoduleAbsLePred4 p (fun _ : τ => M + 1) K 1
          (((∑ a, ∑ j : Fin M, c a j * p ^ ((j : ℕ) + 1) : ℕ) : ℝ) / (p : ℝ) ^ M) := by
  have hγ : (((∑ a, ∑ j : Fin M, c a j * p ^ ((j : ℕ) + 1) : ℕ) : ℝ) / (p : ℝ) ^ M) =
      ∑ a, ∑ j : Fin M, (c a j : ℝ) * ((1 : τ → ℝ) (mvpolyPolyDef_342 M (t a, j)).1.1 *
      val_iff_lem_160 p (mvpolyPolyDef_342 M (t a, j))) := by
    simp only [Pi.one_apply, one_mul, matrix_linear_eq_of_prime_lem_76]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hγ]
  exact sum_prod_mem_of_witt_lem _ _ _ fun a _ => sum_prod_mem_of_witt_lem _ _ _ fun j _ => matrix_linear_mem_lem_1114 _ _

private lemma tot_deg_mem_of_mvpoly_poly_lem_10 {p : ℕ} [Fact p.Prime] {K τ : Type} [Field K] {n : ℕ}
    (M : ℕ) (φ : Fin n → τ) (c : MvPolynomial (Fin n) K) :
    rename (fun i => polyDef_94 M (φ i)) c ∈
      IsSubmoduleAbsLePred p (fun _ : τ => M + 1) K 1 ((c.totalDegree : ℝ) / (p : ℝ) ^ M) := by
  classical
  have hp : (0 : ℝ) < (p : ℝ) ^ M := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) M
  rw [show rename (fun i => polyDef_94 M (φ i)) c = ∑ a ∈ c.support,
      rename (fun i => polyDef_94 M (φ i)) (monomial a (c.coeff a)) by
    rw [← map_sum, ← c.as_sum]]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [rename_monomial, monomial_eq]
  refine matrix_linear_mem_lem_974 ?_ (witt_subspace_mem_lem_190 (supp_coeff_sum_mem_lem_50 _) (sum_prod_mem_of_witt_lem
    (a.mapDomain fun i => polyDef_94 M (φ i)).support _ _ fun v _ => matrix_linear_mem_lem_1114 v _).1)
  rw [zero_add]
  change ∑ v ∈ (a.mapDomain fun i => polyDef_94 M (φ i)).support,
      ((a.mapDomain fun i => polyDef_94 M (φ i)) v : ℝ) * ((1 : τ → ℝ) v.1.1 * val_iff_lem_160 p v) ≤ _
  have hsum : ∑ v ∈ (a.mapDomain fun i => polyDef_94 M (φ i)).support,
      ((a.mapDomain fun i => polyDef_94 M (φ i)) v : ℝ) * ((1 : τ → ℝ) v.1.1 * val_iff_lem_160 p v) =
      (a.mapDomain fun i => polyDef_94 M (φ i)).sum
        (fun v e => (e : ℝ) * ((1 : τ → ℝ) v.1.1 * val_iff_lem_160 p v)) := rfl
  rw [hsum, Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by push_cast; ring)]
  simp only [Pi.one_apply, one_mul, matrix_linear_eq_of_prime_lem_94]
  rw [Finsupp.sum, ← Finset.sum_mul, ← div_eq_mul_one_div]
  refine div_le_div_of_nonneg_right ?_ hp.le
  have h2 := le_totalDegree ha
  rw [Finsupp.sum] at h2
  exact_mod_cast h2

private lemma matrix_linear_le_lem_434 {n g l δ : ℕ} (hg : n ≤ g) (P : ℕ) :
    n * P + (n * ((l + 10 * g + 10) * P) + 2 * (g * 2 ^ l * (l + 10 * g + 10) * P) * (n * 2 ^ δ) +
      4 * (n + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10) * P)) +
      g * 2 ^ l * (l + 10 * g + 10) * P ≤
    10 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10)) * P := by
  set D := l + 10 * g + 10 with hD
  set W := g * 2 ^ l * D with hW
  set A := 2 ^ δ with hA
  have hm : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have hD1 : 1 ≤ D := by omega
  have a1 : n + n * D ≤ 2 * W := by
    calc n + n * D = n * (1 + D) := by ring
      _ ≤ g * (2 * D) := Nat.mul_le_mul hg (by omega)
      _ = 2 * (g * 1 * D) := by ring
      _ ≤ 2 * W := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm))
  have hB : n * A ≤ (g + 1) * (A + 1) := Nat.mul_le_mul (by omega) (by omega)
  have a2 : 2 * W * (n * A) ≤ 2 * W * ((g + 1) * (A + 1)) := Nat.mul_le_mul_left _ hB
  have a3 : 4 * (n + 1) * (A + 1) * W ≤ 4 * (g + 1) * (A + 1) * W := by gcongr
  have hB1 : 1 ≤ (g + 1) * (A + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have polynomial_rings_le_lem_1128 : W ≤ (g + 1) * (A + 1) * W := Nat.le_mul_of_pos_left _ hB1
  have inner : n + n * D + 2 * W * (n * A) + 4 * (n + 1) * (A + 1) * W + W ≤
      10 * (g + 1) * (A + 1) * W := by nlinarith
  calc n * P + (n * (D * P) + 2 * (W * P) * (n * A) + 4 * (n + 1) * (A + 1) * (W * P)) + W * P
        = (n + n * D + 2 * W * (n * A) + 4 * (n + 1) * (A + 1) * W + W) * P := by ring
    _ ≤ 10 * (g + 1) * (A + 1) * W * P := Nat.mul_le_mul_right _ inner

private lemma matrix_linear_prop_of_mvpoly_poly_lem_28 {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K]
    [Finite σ] [Fintype ν] {n M : ℕ} (e : σ ⊕ ν ≃ Fin n) (R : ArtinGaloisNs1088 p ν (MatrixLinearNs166 K (M + 1) (σ ⊕ ν)))
    (f : MvPolynomial (Fin n) K →+* MatrixLinearNs166 K (M + 1) (σ ⊕ ν))
    (hf : ∀ c, f c ∈ IsSubmoduleAbsLePred p (fun _ : σ ⊕ ν => M + 1) K 1 ((c.totalDegree : ℝ) / (p : ℝ) ^ M))
    (g : Fin n × Fin M → MatrixLinearNs166 K (M + 1) (σ ⊕ ν))
    (hgν : ∀ k (j : Fin M), g (e (.inr k), j) = (R k).coeff ((j : ℕ) + 1))
    (h_step_hyp_31686 : ∀ s (j : Fin M), g (e (.inl s), j) = X (mvpolyPolyDef_342 M (.inl s, j)))
    (L V k : ℕ) (b : Fin n × Fin M →₀ ℕ) (c : MvPolynomial (Fin n) K)
    (hL : ∀ i, L * p ^ M ≤ Finsupp.weight (wittSubspaceDef_192 p i) b)
    (hV : ∑ i, Finsupp.weight (wittSubspaceDef_192 p i) b ≤ V * p ^ M) (h_le_hyp_12146 : V ≤ k)
    (h_eq_hyp_9468 : c.totalDegree + V * p ^ M ≤ k * p ^ M) :
    eval₂ f g (monomial b c) ∈ IsConvexMeasureLePred100 p K (M + 1) ((card ν * L : ℕ) : ℝ) k R *
      IsSubmoduleAbsLePred p (fun _ : σ ⊕ ν => M + 1) K 1 k := by
  classical
  have := Fintype.ofFinite σ
  have hP : (0 : ℝ) < (p : ℝ) ^ M := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) M
  have hsplit : ∑ i, Finsupp.weight (wittSubspaceDef_192 p i) b =
      ∑ s : σ, Finsupp.weight (wittSubspaceDef_192 p (e (.inl s))) b +
        ∑ k' : ν, Finsupp.weight (wittSubspaceDef_192 p (e (.inr k'))) b := by
    rw [← e.sum_comp, Fintype.sum_sum_type]
  have h_sum_hyp_242 : ∑ s : σ, ∑ j : Fin M, b (e (.inl s), j) * p ^ ((j : ℕ) + 1) =
      ∑ s : σ, Finsupp.weight (wittSubspaceDef_192 p (e (.inl s))) b := by simp only [matrix_linear_prop_of_sum_lem_108]
  have h_sum_hyp_278 : ∑ k' : ν, ∑ j : Fin M, b (e (.inr k'), j) * p ^ ((j : ℕ) + 1) =
      ∑ k' : ν, Finsupp.weight (wittSubspaceDef_192 p (e (.inr k'))) b := by simp only [matrix_linear_prop_of_sum_lem_108]
  have h_sum_le_hyp_128 : card ν * L * p ^ M ≤ ∑ k' : ν, Finsupp.weight (wittSubspaceDef_192 p (e (.inr k'))) b := by
    calc card ν * L * p ^ M = ∑ h_step_hyp_47710 : ν, L * p ^ M := by simp [Finset.card_univ]; ring
      _ ≤ _ := Finset.sum_le_sum fun k' _ => hL _
  obtain ⟨h_eq_hyp_9616, h_step_hyp_44618⟩ := sum_prod_mem_of_prime_lem_2 (p := p) (K := K) (τ := ν) M (fun k' => k')
    (fun k' j => b (e (.inr k'), j))
  obtain ⟨h_step_hyp_2640, -⟩ := sum_prod_mem_of_prime_lem_2 (p := p) (K := K) (τ := σ ⊕ ν) M Sum.inl
    (fun s j => b (e (.inl s), j))
  rw [h_sum_hyp_278] at h_eq_hyp_9616 h_step_hyp_44618
  rw [h_sum_hyp_242] at h_step_hyp_2640
  rw [eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_prod_type,
    ← e.prod_comp (fun i => ∏ j : Fin M, g (i, j) ^ b (i, j)), Fintype.prod_sum_type]
  simp only [hgν, h_step_hyp_31686]
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∏ k' : ν, ∏ j : Fin M, ((R k').coeff ((j : ℕ) + 1)) ^ b (e (.inr k'), j) =
      ev K (fun _ : ν => M + 1) R
        (∏ k' : ν, ∏ j : Fin M, X (mvpolyPolyDef_342 M (k', j)) ^ b (e (.inr k'), j)) := by
    simp only [map_prod, map_pow, PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.ideal_eq_lem_354]
    rfl
  rw [matrix_linear_eq_of_mvpoly_poly_lem_12, show ∀ x y z : MatrixLinearNs166 K (M + 1) (σ ⊕ ν), x * (y * z) = z * (x * y) from
    fun x y z => by ring]
  refine Submodule.mul_mem_mul ⟨_, Submodule.mem_inf.2 ⟨matrix_linear_mem_lem_890 ?_ h_step_hyp_44618, matrix_linear_mem_lem_974 ?_ h_eq_hyp_9616⟩,
    rfl⟩ (matrix_linear_mem_lem_974 ?_ (witt_subspace_mem_lem_190 (hf c) h_step_hyp_2640))
  · rw [le_div_iff₀ hP]
    exact_mod_cast h_sum_le_hyp_128
  · rw [div_le_iff₀ hP]
    exact_mod_cast (show _ ≤ k * p ^ M by
      have := Nat.mul_le_mul_right (p ^ M) h_le_hyp_12146
      omega)
  · rw [← add_div, div_le_iff₀ hP]
    exact_mod_cast (show c.totalDegree + _ ≤ k * p ^ M by omega)

theorem matrix_linear_prop_of_witt_mvpoly_lem_2 (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K]
    [Fintype σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (g δ l y : ℕ)
    (e : σ ⊕ ν ≃ Fin (card (σ ⊕ ν)))
    (η : Fin (card (σ ⊕ ν)) × Fin (2 ^ l) →
      ArtinGaloisNs2104 (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l))
    (hη : ∀ (A : Type) [CommRing A] [Algebra K A] (x : ArtinGaloisNs1088 p (Fin (card (σ ⊕ ν))) A)
      (v : Fin (card (σ ⊕ ν)) × Fin (2 ^ l)),
      (wittMvpolyPolyDef_6 p K x (Matrix.of fun i j => pderiv j (wittMvpolyPolyDef_76 e ρ i)).det).coeff 0 ^
          (2 * wittMvpolyPolyDef_78 p v) * (x v.1).coeff (v.2 + 1) = eval₂ (aeval fun l => (x l).coeff 0).toRingHom
        (fun v' => (wittMvpolyPolyDef_6 p K x (wittMvpolyPolyDef_76 e ρ v'.1)).coeff (v'.2 + 1)) (η v))
    (h_step_hyp_23556 : ∀ v, PolynomialRingsNs1934 (wittMvpolyPolyDef_78 p) (wittMvpolyPolyDef_78 p v) (η v) ∧
      ∀ b, ((η v).coeff b).totalDegree ≤ 4 * (card (σ ⊕ ν) + 1) * (2 ^ δ + 1) * wittMvpolyPolyDef_78 p v)
    (hg : card (σ ⊕ ν) ≤ g) (hρ : ∀ i, (ρ i).totalDegree ≤ 2 ^ δ)
    (q : ArtinGaloisNs2104 (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l))
    (hq : ∀ b, q.coeff b ∈ IsWittMvpolyPolyLePred30 p K (card (σ ⊕ ν)) (2 ^ l))
    (hw : PolynomialRingsNs1934 (wittMvpolyPolyDef_78 p) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l) q)
    (h_mem_hyp_1406 : ∀ b, (∃ i, Finsupp.weight (wittSubspaceDef_192 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) →
      (mvpolyPolyMvpolyDef_190 p K (l + 10 * g + 10) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l)
        (mvpolyPolyWittDef_2 (p := p) (wittMvpolyPolyDef_76 e ρ)) η q).coeff b = 0) :
    IsWittMvpolyPropPred4 p (2 ^ l) ρ (card ν * (l - y - 4))
      (10 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10)))
      (mvpolyPolyDef_234 p K e (2 ^ l) (l + 10 * g + 10) q) := by
  classical
  set U := PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => 2 ^ l + 1) K with hU
  set x : ArtinGaloisNs1088 p (Fin (card (σ ⊕ ν))) (MatrixLinearNs166 K (2 ^ l + 1) (σ ⊕ ν)) := fun i => U (e.symm i) with hx
  have hxe : x ∘ e = U := funext fun a => by simp [hx]
  have hΔ : (wittMvpolyPolyDef_6 p K x (Matrix.of fun i j => pderiv j (wittMvpolyPolyDef_76 e ρ i)).det).coeff 0 =
      (wittMvpolyPolyDef_6 p K U (matrixDetDerivDef ρ)).coeff 0 := by
    rw [matrix_det_eq_of_witt_mvpoly_lem, matrix_linear_eq_of_witt_mvpoly_lem, hxe]
  have h_step_hyp_52592 : aeval (fun l => (x l).coeff 0) (mvpolyPolyWittDef_2 (p := p) (wittMvpolyPolyDef_76 e ρ)) =
      (wittMvpolyPolyDef_6 p K x (Matrix.of fun i j => pderiv j (wittMvpolyPolyDef_76 e ρ i)).det).coeff 0 :=
    witt_coeff_eq_of_mvpoly_lem_14 x _
  have hlift : (wittMvpolyPolyDef_6 p K U (matrixDetDerivDef ρ)).coeff 0 ^
        (2 * (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l)) *
        mvpolyPolyDef_234 p K e (2 ^ l) (l + 10 * g + 10) q =
      eval₂ (aeval fun l => (x l).coeff 0).toRingHom
        (fun v' => (wittMvpolyPolyDef_6 p K x (wittMvpolyPolyDef_76 e ρ v'.1)).coeff (v'.2 + 1))
        (mvpolyPolyMvpolyDef_190 p K (l + 10 * g + 10) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l)
          (mvpolyPolyWittDef_2 (p := p) (wittMvpolyPolyDef_76 e ρ)) η q) := by
    generalize g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l = w at hw ⊢
    generalize l + 10 * g + 10 = D
    rw [matrix_linear_eq_of_mvpoly_poly_lem_268 _ _ _ η q _ _ (fun v => (x v.1).coeff (v.2 + 1))
      (fun v => by rw [h_step_hyp_52592]; exact hη _ x v) hw, h_step_hyp_52592, hΔ]
    refine congrArg (fun t => _ * t) ?_
    unfold mvpolyPolyDef_234
    refine Finset.sum_congr rfl fun b _ => ?_
    have h_eq_hyp_9790 : (aeval fun i => (X (polyDef_94 (2 ^ l) (e.symm i)) :
        MatrixLinearNs166 K (2 ^ l + 1) (σ ⊕ ν))) = rename fun i => polyDef_94 (2 ^ l) (e.symm i) :=
      algHom_ext fun i => by simp
    simp only [hx, hU, coeff_eq_lem_948, coeff_eq_lem_158, h_eq_hyp_9790]
  set R := mvpolyPolyMvpolyDef_190 p K (l + 10 * g + 10) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l)
    (mvpolyPolyWittDef_2 (p := p) (wittMvpolyPolyDef_76 e ρ)) η q with hR
  have hf : ∀ i, (wittMvpolyPolyDef_76 e ρ i).totalDegree ≤ 2 ^ δ := by
    intro i
    unfold wittMvpolyPolyDef_76
    rcases e.symm i with s | k
    · simp only [Sum.elim_inl, totalDegree_X]
      exact Nat.one_le_two_pow
    · simp only [Sum.elim_inr]
      exact (totalDegree_rename_le _ _).trans (hρ k)
  have matrix_eq_zero_lem_168 : (mvpolyPolyWittDef_2 (p := p) (wittMvpolyPolyDef_76 e ρ)).totalDegree ≤
      card (σ ⊕ ν) * 2 ^ δ := by
    unfold mvpolyPolyWittDef_2
    refine (tot_deg_le_of_mvpoly_poly_lem_118 _ _).trans (det_card_le_of_mvpoly_poly_lem_14 _ _ fun i j => ?_)
    exact (deriv_tot_deg_le_of_mvpoly_poly_lem_30 _ _).trans (hf i)
  have h_nat_deg_hyp_38 : ∀ b, (q.coeff b).totalDegree ≤ card (σ ⊕ ν) * p ^ 2 ^ l := by
    intro b
    have hmem := (mem_restrictSupport_iff K).1 (hq b)
    unfold totalDegree
    refine Finset.sup_le fun a ha => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact (Finset.sum_le_sum (g := fun _ => p ^ 2 ^ l) fun i _ => hmem ha i).trans (by simp)
  have h_weighted_homog_hyp_12 : PolynomialRingsNs1934 (wittMvpolyPolyDef_78 p) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l) R :=
    matrix_linear_prop_of_mvpoly_poly_lem_116 p K _ _ _ _ η q (fun v => (h_step_hyp_23556 v).1) (fun b hb => hw b hb)
  have hfl : ∀ c : MvPolynomial (Fin (card (σ ⊕ ν))) K,
      (aeval fun l => (x l).coeff 0).toRingHom c ∈
        IsSubmoduleAbsLePred p (fun _ : σ ⊕ ν => 2 ^ l + 1) K 1 ((c.totalDegree : ℝ) / (p : ℝ) ^ 2 ^ l) := by
    intro c
    have h_eq_hyp_9790 : (aeval fun i => (x i).coeff 0 :
        MvPolynomial (Fin (card (σ ⊕ ν))) K →ₐ[K] MatrixLinearNs166 K (2 ^ l + 1) (σ ⊕ ν)) =
        rename fun i => polyDef_94 (2 ^ l) (e.symm i) :=
      algHom_ext fun i => by simp [hx, hU, coeff_eq_lem_948]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h_eq_hyp_9790]
    exact tot_deg_mem_of_mvpoly_poly_lem_10 (2 ^ l) e.symm c
  have hk : 2 * (g * 2 ^ l * (l + 10 * g + 10)) ≤
      10 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10)) := by
    have h1 : 1 ≤ (g + 1) * (2 ^ δ + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc 2 * (g * 2 ^ l * (l + 10 * g + 10)) ≤
        10 * ((g + 1) * (2 ^ δ + 1)) * (g * 2 ^ l * (l + 10 * g + 10)) :=
          Nat.mul_le_mul (by omega) le_rfl
      _ = _ := by ring
  refine ⟨2 * (g * 2 ^ l * (l + 10 * g + 10)), hk, ?_⟩
  rw [show 2 * (g * 2 ^ l * (l + 10 * g + 10)) * p ^ 2 ^ l =
    2 * (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l) by ring, hlift]
  rw [show R = ∑ b ∈ R.support, monomial b (R.coeff b) from R.as_sum, eval₂_sum]
  refine Submodule.sum_mem _ fun b hb => ?_
  have core_arithmetic_eq_lem_7230 : ¬ ∃ i, Finsupp.weight (wittSubspaceDef_192 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l :=
    fun h => (mem_support_iff.1 hb) (h_mem_hyp_1406 b h)
  simp only [not_exists, not_lt] at core_arithmetic_eq_lem_7230
  have h1 := coeff_tot_deg_le_of_mvpoly_poly_lem_46 p K (l + 10 * g + 10)
    (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l) (card (σ ⊕ ν) * p ^ 2 ^ l)
    (card (σ ⊕ ν) * 2 ^ δ) (4 * (card (σ ⊕ ν) + 1) * (2 ^ δ + 1)) _ η q h_nat_deg_hyp_38 matrix_eq_zero_lem_168
    (fun v c => (h_step_hyp_23556 v).2 c) (fun b hb => hw b hb) b
  have h2 := matrix_linear_le_lem_434 (n := card (σ ⊕ ν)) (g := g) (l := l) (δ := δ) hg (p ^ 2 ^ l)
  refine matrix_linear_prop_of_mvpoly_poly_lem_28 e (fun i => wittMvpolyPolyDef_6 p K U (ρ i)) _ hfl _ (fun k j => ?_)
    (fun s j => ?_) (l - y - 4) (g * 2 ^ l * (l + 10 * g + 10)) _ b (R.coeff b) (fun i => ?_)
    ((sum_le_lem_1146 b).trans (h_weighted_homog_hyp_12 b hb)) (Nat.le_mul_of_pos_left _ ?_)
    ((Nat.add_le_add_right h1 _).trans h2)
  · simp only [hx]
    rw [show wittMvpolyPolyDef_76 e ρ (e (.inr k)) = rename e (ρ k) by simp [wittMvpolyPolyDef_76],
      matrix_linear_eq_of_witt_mvpoly_lem, hxe]
  · simp only [hx]
    rw [show wittMvpolyPolyDef_76 e ρ (e (.inl s)) = X (e (.inl s)) by simp [wittMvpolyPolyDef_76]]
    simp only [wittMvpolyPolyDef_6, coe_eval₂Hom, eval₂_X, Equiv.symm_apply_apply]
    exact coeff_eq_lem_158 (2 ^ l) (Sum.inl s) j
  · rw [Nat.sub_sub, Nat.sub_mul]
    exact Nat.sub_le_iff_le_add.2 (core_arithmetic_eq_lem_7230 i)
  · exact Nat.mul_pos (Nat.mul_pos (by omega) (by positivity)) (by positivity)

end Arithmetic2.FixedDegree
