import Proofs.WittSubspace.WittSubspaceNs66DefsPoly94
import Proofs.MatrixLinear.WittSubspaceNs66DegreesCoeffTotDegPart2
import Proofs.WittSubspace.WittSubspaceNs66CoreArithmetic3846
import Proofs.WittSubspace.WittSubspaceNs66WittSubspaceMvpolyPart3

section

namespace Arithmetic2.V.WittSubspaceNs66
open MvPolynomial WittJetPolynomials PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166)

private lemma mvpoly_poly_eq_lem_774 {K σ τ : Type} [Field K] (c : MvPolynomial σ K) :
    aeval (fun i => (C (X i) : MvPolynomial τ (MvPolynomial σ K))) c = C c := by
  induction c using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_apply]
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

theorem polynomial_rings_eq_lem_6632 : IsMvpolyPolyPrimeNeZeroPred6 := by
  classical
  intro p _ K _ ι n e m D q _ hq
  obtain ⟨b, hb⟩ := ne_zero_iff.mp hq
  let Φ : MatrixLinearNs166 K (m + 1) ι →ₐ[K] ArtinGaloisNs2104 (MvPolynomial (Fin n) K) n m :=
    aeval fun v => if h : (v.1.2 : ℕ) = 0 then C (X (e v.1.1)) else
      X (e v.1.1, ⟨v.1.2 - 1, by have h' : v.1.2 < m + 1 := v.2; omega⟩)
  have hsum : ∀ b' : Fin n × Fin m →₀ ℕ,
      Φ (rename (fun i => polyDef_94 m (e.symm i)) (q.coeff b') *
        (∏ i, X (polyDef_94 m (e.symm i)) ^ (D * p ^ m - Finsupp.weight (wittSubspaceDef_192 p i) b')) *
        ∏ v ∈ b'.support, X (mvpolyPolyDef_342 m (e.symm v.1, v.2)) ^ b' v) =
      C (q.coeff b' * ∏ i, X i ^ (D * p ^ m - Finsupp.weight (wittSubspaceDef_192 p i) b')) * monomial b' 1 := by
    intro b'
    have h1 : Φ (rename (fun i => polyDef_94 m (e.symm i)) (q.coeff b')) = C (q.coeff b') := by
      simp only [Φ, aeval_rename]
      convert mvpoly_poly_eq_lem_774 (τ := Fin n × Fin m) (q.coeff b') using 2
      congr 1
      funext i
      change C (X (e (e.symm i))) = C (X i)
      rw [e.apply_symm_apply]
    have h2 : Φ (∏ i, X (polyDef_94 m (e.symm i)) ^ (D * p ^ m - Finsupp.weight (wittSubspaceDef_192 p i) b')) =
        C (∏ i, X i ^ (D * p ^ m - Finsupp.weight (wittSubspaceDef_192 p i) b')) := by
      rw [map_prod, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow, map_pow]
      congr 1
      simp only [Φ]
      rw [aeval_X]
      simp [polyDef_94]
    have h3 :
        Φ (∏ v ∈ b'.support, X (mvpolyPolyDef_342 m (e.symm v.1, v.2)) ^ b' v) = monomial b' 1 := by
      rw [← prod_X_pow_eq_monomial]
      simp only [Φ, map_prod, map_pow, aeval_X]
      refine Finset.prod_congr rfl fun v _ => ?_
      simp [mvpolyPolyDef_342]
    rw [map_mul, map_mul, h1, h2, h3, map_mul]
  intro h0
  have key : (Φ (mvpolyPolyDef_234 p K e m D q)).coeff b =
      q.coeff b * ∏ i, X i ^ (D * p ^ m - Finsupp.weight (wittSubspaceDef_192 p i) b) := by
    unfold mvpolyPolyDef_234
    rw [map_sum, coeff_sum, Finset.sum_eq_single b]
    · rw [hsum, coeff_C_mul, coeff_monomial, ite_eq_left_iff.mpr (fun h => absurd rfl h), mul_one]
    · intro b' _ coeff_ne_zero_of_val_lem
      rw [hsum, coeff_C_mul, coeff_monomial, ite_eq_right_iff.mpr fun h => absurd h coeff_ne_zero_of_val_lem, mul_zero]
    · intro hb'
      exact absurd (mem_support_iff.mpr hb) hb'
  rw [h0, map_zero, coeff_eq_of_mvpoly_poly_lem_16] at key
  exact mul_ne_zero hb (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (X_ne_zero i)) key.symm

end Arithmetic2.V.WittSubspaceNs66

end

section

noncomputable section

namespace Arithmetic2.V.WittSubspaceNs66

open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 wittMvpolyPolyDef_6)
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
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, Nat.succ_pos, ↓reduceDIte]
  rfl

private lemma coeff_eq_lem_158 {p : ℕ} {K ι : Type} [Field K] (m : ℕ) (a : ι) (j : Fin m) :
    (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K a).coeff ((j : ℕ) + 1) = X (mvpolyPolyDef_342 m (a, j)) := by
  have h : (j : ℕ) + 1 < m + 1 := by omega
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, h, ↓reduceDIte]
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

section Degree

variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K] {dep : ι → ℕ} {ω : ι → ℝ}

private lemma witt_subspace_mem_lem_130 {γ γ' : ℝ} (h : γ' ≤ γ) {Q : CoreArithmeticNs16 K dep} (hQ : Q ∈ IsSubmoduleAbsLePred4 p dep K ω γ) :
    Q ∈ IsSubmoduleAbsLePred4 p dep K ω γ' :=
  supp_iff_lem_72.2 fun a ha => h.trans (supp_iff_lem_72.1 hQ a ha)

private lemma witt_subspace_eq_zero_lem_176 : (1 : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred4 p dep K ω 0 := by
  classical
  refine supp_iff_lem_72.2 fun a ha => ?_
  have ha0 : a = 0 := by
    by_contra h
    exact (mem_support_iff.1 ha) (by rw [← C_1, coeff_C]; simp [Ne.symm h])
  subst ha0
  simp [deg_ne_lem]

private lemma sum_prod_mem_lem_164 {α : Type} (s : Finset α) (f : α → CoreArithmeticNs16 K dep) (γ : α → ℝ)
    (h : ∀ i ∈ s, f i ∈ IsSubmoduleAbsLePred4 p dep K ω (γ i)) : ∏ i ∈ s, f i ∈ IsSubmoduleAbsLePred4 p dep K ω (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (witt_subspace_eq_zero_lem_176 : (1 : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred4 p dep K ω 0)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact witt_subspace_mem_lem_158 (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

private lemma witt_subspace_mem_lem_122 (v : ConvexMeasureNs106 dep) (c : ℕ) :
    (X v ^ c : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred4 p dep K ω (c * (ω v.1.1 * val_iff_lem_160 p v)) := by
  classical
  refine supp_iff_lem_72.2 fun a ha => ?_
  rw [X_pow_eq_monomial, support_monomial] at ha
  simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at ha
  subst ha
  simp [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum_single_index]

end Degree

private lemma matrix_linear_prop_of_sum_lem_108 {p : ℕ} {n M : ℕ} (b : Fin n × Fin M →₀ ℕ) (i : Fin n) :
    Finsupp.weight (wittSubspaceDef_192 p i) b = ∑ j : Fin M, b (i, j) * p ^ ((j : ℕ) + 1) := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type,
    Fintype.sum_eq_single i fun i' hi' => by simp [wittSubspaceDef_192, hi']]
  simp [wittSubspaceDef_192]

private lemma ideal_abs_mem_of_mvpoly_poly_lem {p : ℕ} [Fact p.Prime] {K σ ν A : Type} [Field K] [CommRing A]
    [Algebra K A] [Fintype ν] {n M : ℕ} (e : σ ⊕ ν ≃ Fin n) (R : ArtinGaloisNs1088 p ν A)
    (f : MvPolynomial (Fin n) K →+* A) (g : Fin n × Fin M → A)
    (hg : ∀ k (j : Fin M), g (e (.inr k), j) = (R k).coeff ((j : ℕ) + 1)) (L : ℕ)
    (b : Fin n × Fin M →₀ ℕ) (hb : ∀ i, L * p ^ M ≤ Finsupp.weight (wittSubspaceDef_192 p i) b) :
    eval₂ f g (monomial b 1) ∈ Ideal.span (ev K (fun _ : ν => M + 1) R ''
      {P | P ∈ IsSubmoduleAbsLePred4 p (fun _ : ν => M + 1) K 1 (card ν * L : ℕ)}) := by
  classical
  have : Fintype σ := Fintype.ofInjective (fun s => e (.inl s)) fun _ _ h =>
    Sum.inl_injective (e.injective h)
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h_step_hyp_42908 : ∀ (k : ν) (j : Fin M),
      val_iff_lem_160 p (mvpolyPolyDef_342 M (k, j)) = (p : ℝ) ^ ((j : ℕ) + 1) / p ^ M := by
    intro k j
    change (p : ℝ) ^ ((j : ℕ) + 1 + 1) / p ^ (M + 1) = _
    rw [pow_succ _ ((j : ℕ) + 1), pow_succ _ M, mul_div_mul_right _ _ hp.ne']
  have key : ∀ i, (L : ℝ) ≤
      ∑ j : Fin M, (b (i, j) : ℝ) * ((p : ℝ) ^ ((j : ℕ) + 1) / p ^ M) := by
    intro i
    have h := hb i
    rw [matrix_linear_prop_of_sum_lem_108] at h
    simp_rw [mul_div_assoc']
    rw [← Finset.sum_div, le_div_iff₀ (pow_pos hp M)]
    exact_mod_cast h
  rw [eval₂_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_prod_type, ← e.prod_comp (fun i => ∏ j : Fin M, g (i, j) ^ b (i, j)),
    Fintype.prod_sum_type]
  refine Ideal.mul_mem_left _ _ (Ideal.subset_span
    ⟨∏ k, ∏ j : Fin M, X (mvpolyPolyDef_342 M (k, j)) ^ b (e (.inr k), j), ?_, ?_⟩)
  · refine witt_subspace_mem_lem_130 ?_ (sum_prod_mem_lem_164 _ _ _ fun k _ => sum_prod_mem_lem_164 _ _ _ fun j _ =>
      witt_subspace_mem_lem_122 (mvpolyPolyDef_342 M (k, j)) (b (e (.inr k), j)))
    calc ((card ν * L : ℕ) : ℝ) = ∑ _k : ν, (L : ℝ) := by simp [Finset.card_univ]
      _ ≤ _ := Finset.sum_le_sum fun k _ => (key (e (.inr k))).trans (le_of_eq
          (Finset.sum_congr rfl fun j _ => by rw [h_step_hyp_42908]; simp))
  · simp only [map_prod, map_pow, ideal_eq_lem_354, hg]
    rfl

private lemma ideal_mem_of_mvpoly_poly_lem_58 {p : ℕ} [Fact p.Prime] {K σ ν A : Type} [Field K] [CommRing A]
    [Algebra K A] [Fintype ν] {n M : ℕ} (e : σ ⊕ ν ≃ Fin n) (R : ArtinGaloisNs1088 p ν A)
    (f : MvPolynomial (Fin n) K →+* A) (g : Fin n × Fin M → A)
    (hg : ∀ k (j : Fin M), g (e (.inr k), j) = (R k).coeff ((j : ℕ) + 1)) (L : ℕ)
    (T : ArtinGaloisNs2104 (MvPolynomial (Fin n) K) n M)
    (hT : ∀ b ∈ T.support, ∀ i, L * p ^ M ≤ Finsupp.weight (wittSubspaceDef_192 p i) b) :
    eval₂ f g T ∈ Ideal.span (ev K (fun _ : ν => M + 1) R ''
      {P | P ∈ IsSubmoduleAbsLePred4 p (fun _ : ν => M + 1) K 1 (card ν * L : ℕ)}) := by
  rw [T.as_sum, eval₂_sum]
  refine Ideal.sum_mem _ fun b hb => ?_
  rw [show monomial b (T.coeff b) = C (T.coeff b) * monomial b 1 by rw [C_mul_monomial, mul_one],
    eval₂_mul, eval₂_C]
  exact Ideal.mul_mem_left _ _ (ideal_abs_mem_of_mvpoly_poly_lem e R f g hg L b (hT b hb))

theorem witt_subspace_eq_lem_3380 : IsWittMvpolyPolyEqPred10 := by
  intro p _ K σ ν _ _ _ _ _ _ ρ l y D w e η hη q _ hw h_mem_hyp_1406
  set U := threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => 2 ^ l + 1) K with hU
  set x : ArtinGaloisNs1088 p (Fin (card (σ ⊕ ν))) (MatrixLinearNs166 K (2 ^ l + 1) (σ ⊕ ν)) := fun i => U (e.symm i) with hx
  have hxe : x ∘ e = U := funext fun a => by simp [hx]
  have hΔ : (wittMvpolyPolyDef_6 p K x (Matrix.of fun i j => pderiv j (wittMvpolyPolyDef_76 e ρ i)).det).coeff 0 =
      (wittMvpolyPolyDef_6 p K U (matrixDetDerivDef ρ)).coeff 0 := by
    rw [matrix_det_eq_of_witt_mvpoly_lem, matrix_linear_eq_of_witt_mvpoly_lem, hxe]
  have h_step_hyp_52592 : aeval (fun l => (x l).coeff 0) (mvpolyPolyWittDef_2 (p := p) (wittMvpolyPolyDef_76 e ρ)) =
      (wittMvpolyPolyDef_6 p K x (Matrix.of fun i j => pderiv j (wittMvpolyPolyDef_76 e ρ i)).det).coeff 0 :=
    witt_coeff_eq_of_mvpoly_lem_14 x _
  have hlift : (wittMvpolyPolyDef_6 p K U (matrixDetDerivDef ρ)).coeff 0 ^ (2 * w) * mvpolyPolyDef_234 p K e (2 ^ l) D q =
      eval₂ (aeval fun l => (x l).coeff 0).toRingHom
        (fun v' => (wittMvpolyPolyDef_6 p K x (wittMvpolyPolyDef_76 e ρ v'.1)).coeff (v'.2 + 1))
        (mvpolyPolyMvpolyDef_190 p K D w (mvpolyPolyWittDef_2 (p := p) (wittMvpolyPolyDef_76 e ρ)) η q) := by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_268 D w _ η q _ _ (fun v => (x v.1).coeff (v.2 + 1))
      (fun v => by rw [h_step_hyp_52592]; exact hη _ x v) hw, h_step_hyp_52592, hΔ]
    refine congrArg (_ * ·) ?_
    unfold mvpolyPolyDef_234
    refine Finset.sum_congr rfl fun b _ => ?_
    have h_eq_hyp_9790 : (aeval fun i => (X (polyDef_94 (2 ^ l) (e.symm i)) : MatrixLinearNs166 K (2 ^ l + 1) (σ ⊕ ν))) =
        rename fun i => polyDef_94 (2 ^ l) (e.symm i) := algHom_ext fun i => by simp
    simp only [hx, hU, coeff_eq_lem_948, coeff_eq_lem_158, h_eq_hyp_9790]
  unfold IsWittMvpolyPropPred12
  refine ⟨2 * w, ?_⟩
  rw [hlift]
  refine ideal_mem_of_mvpoly_poly_lem_58 e (fun i => wittMvpolyPolyDef_6 p K U (ρ i)) _ _ (fun k j => ?_) (l - y - 4) _
    fun b hb i => ?_
  · simp only [hx]
    rw [show wittMvpolyPolyDef_76 e ρ (e (.inr k)) = rename e (ρ k) by simp [wittMvpolyPolyDef_76],
      matrix_linear_eq_of_witt_mvpoly_lem, hxe]
  · have core_arithmetic_eq_lem_7230 : ¬ ∃ i, Finsupp.weight (wittSubspaceDef_192 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l :=
      fun h => (mem_support_iff.1 hb) (h_mem_hyp_1406 b h)
    simp only [not_exists, not_lt] at core_arithmetic_eq_lem_7230
    rw [Nat.sub_sub, Nat.sub_mul]
    exact Nat.sub_le_iff_le_add.2 (core_arithmetic_eq_lem_7230 i)

end Arithmetic2.V.WittSubspaceNs66

end

end

section

namespace Arithmetic2.V.WittSubspaceNs66
open MvPolynomial WittJetPolynomials PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4
open Fintype (card)

theorem polynomial_rings_eq_lem_5720 : IsWittSubspaceEqPred1060 := by
  intro hU h_step_hyp_57022 coeff_ne_zero_of_val_lem h_mem_hyp_1406 h_step_hyp_44314 hch h_card_hyp_132 hinv p _ K σ ν _ _ _ _ _ _ ρ g δ l y hν hg hρ hp hy
  set e := Fintype.equivFin (σ ⊕ ν)
  have hf : ∀ i, (wittMvpolyPolyDef_76 e ρ i).totalDegree ≤ 2 ^ δ := by
    intro i
    unfold wittMvpolyPolyDef_76
    rcases e.symm i with s | k
    · simp only [Sum.elim_inl, totalDegree_X]
      exact Nat.one_le_two_pow
    · simp only [Sum.elim_inr]
      exact (totalDegree_rename_le _ _).trans (hρ k)
  obtain ⟨η, h_deg_mem_hyp_2, h_eventually_hyp_204⟩ := hinv p K (card (σ ⊕ ν)) (2 ^ l) (2 ^ δ) (wittMvpolyPolyDef_76 e ρ) hf
  obtain ⟨q, polynomial_rings_eq_lem_1442, hc, ht, hw, h_step_hyp_48792, hk⟩ :=
    hU p K σ ν ρ g δ l y e (hch p K).1 h_card_hyp_132 η h_deg_mem_hyp_2 hν hg hρ hp hy
  have ht' : ∀ b ∈ q.support, ∀ i, Finsupp.weight (wittSubspaceDef_192 p i) b ≤ (l + 10 * g + 10) * p ^ 2 ^ l :=
    fun b hb i => (ht b hb i).trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨mvpolyPolyDef_234 p K e (2 ^ l) (l + 10 * g + 10) q, coeff_ne_zero_of_val_lem p K _ _ e _ _ q ht' polynomial_rings_eq_lem_1442,
    h_step_hyp_57022 p K _ _ e _ _ q hc ht', h_mem_hyp_1406 p K σ ν ρ l y _ _ e η h_eventually_hyp_204 q ht' hw hk, ?_⟩
  exact h_step_hyp_44314 p K ⟨(hch p K).2.1, (hch p K).2.2.1, (hch p K).2.2.2⟩ _ e l g _ _ _ q hg (by omega)
    (le_trans hg (by rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)))
    hc ht' hw h_step_hyp_48792

end Arithmetic2.V.WittSubspaceNs66

end

section

namespace Arithmetic2.V.WittSubspaceNs66

theorem core_arithmetic_eq_lem_4166 : IsPrimeEqPred88 :=
  polynomial_rings_eq_lem_5720 tot_deg_le_lem_178 witt_subspace_eq_lem_2078 polynomial_rings_eq_lem_6632
    witt_subspace_eq_lem_3380 witt_subspace_eq_lem_3120

end Arithmetic2.V.WittSubspaceNs66

end
