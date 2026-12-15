module
public import Proofs.WittSubspace.WittSubspaceNs1084MvpolyPoly1186

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs1084
open AbcStatement MvPolynomial

theorem linear_recurrence_eq_zero_lem_82 {K L : Type} [Field K] [NumberField K] [Field L] [CharZero L]
    (D : Derivation ℚ L L) (ι : K →+* L) (c : K) : D (ι c) = 0 := by
  have hint : IsIntegral ℚ (ι c) := (Algebra.IsIntegral.isIntegral (R := ℚ) c).map ι.toRatAlgHom
  have h0 : Polynomial.aeval (ι c) (minpoly ℚ (ι c)) = 0 := minpoly.aeval ℚ (ι c)
  have hsep : (minpoly ℚ (ι c)).Separable := (minpoly.irreducible hint).separable
  have hd := D.map_aeval (minpoly ℚ (ι c)) (ι c)
  rw [h0, map_zero] at hd
  exact (smul_eq_zero.mp hd.symm).resolve_left (hsep.aeval_derivative_ne_zero h0)

theorem deriv_sum_eq_of_mvpoly_poly_lem_136 {K L σ : Type} [CommRing K] [Field L] [CharZero L] [Fintype σ] [DecidableEq σ]
    (D : Derivation ℚ L L) (ι : K →+* L) (hι : ∀ c, D (ι c) = 0) (z : σ → L) (p : MvPolynomial σ K) :
    D (eval₂ ι z p) = ∑ l, eval₂ ι z (pderiv l p) * D (z l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [hι]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p k hp =>
    simp [Derivation.leibniz, hp, pderiv_X, Pi.single_apply, add_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]
    rw [add_comm]
    congr 1
    simp [apply_ite (eval₂ ι z)]

theorem linear_recurrence_eq_of_mvpoly_poly_lem_2 {K L σ : Type} [CommRing K] [CommRing L] [Fintype σ]
    {p : MvPolynomial σ K} {d : ℕ} (hp : p.IsHomogeneous d) (ι : K →+* L) (c : L) (w : σ → L) :
    eval₂ ι (fun l => c * w l) p = c ^ d * eval₂ ι w p := by
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' : ∑ i, s i = d := by
    have := hp (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hs']
  ring

theorem matrix_det_eq_lem_32 {R : Type} [CommRing R] {n : ℕ} (k : Fin (n + 1)) (c : R)
    (polynomial_rings_eq_lem_4394 : Fin n → Fin (n + 1) → R) :
    (Matrix.of (Fin.cons (Pi.single k c) polynomial_rings_eq_lem_4394 : Fin (n + 1) → Fin (n + 1) → R)).det =
      (-1) ^ (k : ℕ) * c * (Matrix.of fun r l => polynomial_rings_eq_lem_4394 r (k.succAbove l)).det := by
  rw [Matrix.det_succ_row _ 0, Finset.sum_eq_single k]
  · simp [Matrix.submatrix]
  · intro l _ hl
    simp [Pi.single_apply, hl]
  · simp

theorem det_eq_of_matrix_lem_152 {R : Type} [CommRing R] {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (i : Fin (n + 1)) (h0 : M 0 i = 1) (hs : ∀ a : Fin n, M a.succ i = 0) :
    M.det = (-1) ^ (i : ℕ) * (M.submatrix Fin.succ i.succAbove).det := by
  rw [Matrix.det_succ_column _ i, Fin.sum_univ_succ]
  simp [h0, hs]

theorem matrix_det_eq_of_sum_lem_20 {R : Type} [CommRing R] {n : ℕ} (polynomial_rings_eq_lem_4394 : Fin n → Fin (n + 1) → R)
    (v : Fin (n + 1) → R) (core_arithmetic_eq_lem_15176 : ∀ r, ∑ l, polynomial_rings_eq_lem_4394 r l * v l = 0) (k k' : Fin (n + 1)) :
    (Matrix.of (Fin.cons (Pi.single k' 1) polynomial_rings_eq_lem_4394 : Fin (n + 1) → Fin (n + 1) → R)).det * v k =
      (Matrix.of (Fin.cons (Pi.single k 1) polynomial_rings_eq_lem_4394 : Fin (n + 1) → Fin (n + 1) → R)).det * v k' := by
  set A := Matrix.of (Fin.cons (Pi.single k' 1) polynomial_rings_eq_lem_4394 : Fin (n + 1) → Fin (n + 1) → R) with hA
  have hAv : A.mulVec v = Pi.single 0 (v k') := by
    funext r
    refine Fin.cases ?_ (fun r => ?_) r
    · simp [hA, Matrix.mulVec, dotProduct, Pi.single_apply]
    · simp [hA, Matrix.mulVec, dotProduct, core_arithmetic_eq_lem_15176 r, Pi.single_apply, Fin.succ_ne_zero]
  have h := congrArg (fun u => (A.adjugate.mulVec u) k) hAv
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h
  have h_det_eq_hyp_6 : A.updateRow 0 (Pi.single k 1) =
      Matrix.of (Fin.cons (Pi.single k 1) polynomial_rings_eq_lem_4394 : Fin (n + 1) → Fin (n + 1) → R) := by
    ext r l
    refine Fin.cases ?_ (fun r => ?_) r
    · simp
    · simp [hA, Matrix.updateRow_ne (Fin.succ_ne_zero r)]
  rw [← h_det_eq_hyp_6, ← Matrix.adjugate_apply]
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm] using h

theorem matrix_det_eq_lem_78 {R : Type} [CommRing R] {n : ℕ} (z : Fin (n + 2) → R)
    (CombinatoricsGraphNs140 : Fin n → Fin (n + 2) → R) (h0 : z 0 = 1) (hD0 : ∀ a, CombinatoricsGraphNs140 a 0 = 0)
    (hD : ∀ a c : Fin n, CombinatoricsGraphNs140 a c.succ.castSucc = if c = a then 1 else 0) :
    (Matrix.of (Fin.cons (Pi.single (Fin.last _) 1) (Fin.cons z CombinatoricsGraphNs140) : Fin (n + 2) → Fin (n + 2) → R)).det =
      (-1) ^ (n + 1) := by
  rw [matrix_det_eq_lem_32, det_eq_of_matrix_lem_152 _ 0]
  · have h1 : ((Matrix.of fun r l => (Fin.cons z CombinatoricsGraphNs140 : Fin (n + 1) → Fin (n + 2) → R) r
        ((Fin.last _).succAbove l)).submatrix Fin.succ (0 : Fin (n + 1)).succAbove) = 1 := by
      ext a c
      simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.cons_succ, Fin.succAbove_last, Fin.succAbove_zero,
        hD, Matrix.one_apply]
      by_cases h : a = c
      · simp [h]
      · simp [h, Ne.symm h]
    rw [h1]
    simp
  · simp [h0]
  · intro a
    simp [hD0]

theorem sum_eq_of_matrix_lem_236 {R : Type} [CommRing R] {n : ℕ} (y z w : Fin (n + 2) → R) (CombinatoricsGraphNs140 PolynomialRingsNs1498 : Fin n → Fin (n + 2) → R)
    (c : R) (d : Fin n → R) (hz : ∀ l, z l = c * w l) (hD : ∀ a l, CombinatoricsGraphNs140 a l = d a * w l + c * PolynomialRingsNs1498 a l) :
    (Matrix.of (Fin.cons y (Fin.cons z CombinatoricsGraphNs140) : Fin (n + 2) → Fin (n + 2) → R)) =
      Matrix.of (Fin.cons (Pi.single 0 1) (Fin.cons (c • Pi.single 1 1)
        fun a => d a • Pi.single 1 1 + c • Pi.single a.succ.succ 1) : Fin (n + 2) → Fin (n + 2) → R) *
      Matrix.of (Fin.cons y (Fin.cons w PolynomialRingsNs1498) : Fin (n + 2) → Fin (n + 2) → R) := by
  ext r l
  rw [Matrix.mul_apply]
  refine Fin.cases ?_ (fun r => ?_) r
  · simp [Pi.single_apply]
  · refine Fin.cases ?_ (fun a => ?_) r
    · simp [Pi.single_apply, hz]
    · simp [Pi.single_apply, add_mul, Finset.sum_add_distrib, hD]

theorem matrix_det_eq_lem_246 {R : Type} [CommRing R] {n : ℕ} (c : R) (d : Fin n → R) :
    (Matrix.of (Fin.cons (Pi.single 0 1) (Fin.cons (c • Pi.single 1 1)
      fun a => d a • Pi.single 1 1 + c • Pi.single a.succ.succ 1) : Fin (n + 2) → Fin (n + 2) → R)).det =
      c ^ (n + 1) := by
  have matrix_linear_le_lem_796 : ∀ l : Fin (n + 1), Fin.succ l = 1 ↔ l = 0 := fun l => by
    rw [← Fin.succ_zero_eq_one, Fin.succ_inj]
  have e1 : (Matrix.of fun r l => (Fin.cons (c • Pi.single 1 1)
      fun a => d a • Pi.single 1 1 + c • Pi.single a.succ.succ 1 : Fin (n + 1) → Fin (n + 2) → R) r
        ((0 : Fin (n + 2)).succAbove l)) =
      Matrix.of (Fin.cons (Pi.single 0 c) (fun a => d a • Pi.single 0 1 + c • Pi.single a.succ 1) :
        Fin (n + 1) → Fin (n + 1) → R) := by
    ext r l
    refine Fin.cases ?_ (fun a => ?_) r
    · simp [Pi.single_apply, matrix_linear_le_lem_796]
    · simp [Pi.single_apply, matrix_linear_le_lem_796, Fin.succ_inj]
  have e2 : (Matrix.of fun (a : Fin n) (l : Fin n) =>
      (d a • Pi.single 0 1 + c • Pi.single a.succ 1 : Fin (n + 1) → R) ((0 : Fin (n + 1)).succAbove l)) =
      c • (1 : Matrix (Fin n) (Fin n) R) := by
    ext a l
    simp [Pi.single_apply, Matrix.one_apply, Fin.succ_ne_zero, eq_comm]
  rw [matrix_det_eq_lem_32, e1, matrix_det_eq_lem_32, e2, Matrix.det_smul, Matrix.det_one]
  simp only [Fin.val_zero, pow_zero, one_mul, Fintype.card_fin, mul_one]
  ring

theorem linear_recurrence_eq_zero_of_ideal_prime_lem {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℚ R]
    [Algebra.FiniteType ℚ R] (ιR : K →+* R) (p : Ideal R) [hp : p.IsPrime] :
    ∃ ψ : R →+* AlgebraicClosure K, ψ.comp ιR = algebraMap K (AlgebraicClosure K) ∧ ∀ r ∈ p, ψ r = 0 := by
  obtain ⟨m, hm, matrix_linear_eq_lem_7668⟩ := Ideal.exists_le_maximal p hp.ne_top
  letI : Field (R ⧸ m) := Ideal.Quotient.field m
  haveI : Algebra.FiniteType ℚ (R ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℚ m) (Ideal.Quotient.mkₐ_surjective ℚ m)
  haveI : Module.Finite ℚ (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℚ (R ⧸ m)
  letI : Algebra K (R ⧸ m) := ((Ideal.Quotient.mk m).comp ιR).toAlgebra
  haveI : IsScalarTower ℚ K (R ⧸ m) := IsScalarTower.of_algebraMap_eq fun x =>
    RingHom.congr_fun (RingHom.ext_rat _ ((algebraMap K (R ⧸ m)).comp (algebraMap ℚ K))) x
  haveI : Algebra.IsAlgebraic K (R ⧸ m) := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  let φ : (R ⧸ m) →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  refine ⟨φ.toRingHom.comp (Ideal.Quotient.mk m), ?_, fun r hr => ?_⟩
  · ext c
    exact φ.commutes c
  · simp [Ideal.Quotient.eq_zero_iff_mem.mpr (matrix_linear_eq_lem_7668 hr)]

theorem linear_recurrence_exists_lem_60 : MvpolyPolyDerivStruct10 := by
  intro K _ _ P N F X hN hF hsmooth i b q
  classical
  obtain ⟨k, rfl⟩ : ∃ k, N = P.n + 3 + k := ⟨N - (P.n + 3), by omega⟩
  have h_ne_zero_hyp_430 : ∀ l, X.z l ≠ 0 := by
    intro l
    obtain ⟨c, hc⟩ := X.combinatorics_graph_eq_lem_462 l
    have h := P.x_ne c
    rw [X.polynomial_rings_eq_lem_5546, hc] at h
    exact right_ne_zero_of_mul h
  have hγ_ne : ∀ c, X.ι (X.γ c) ≠ 0 := fun c => left_ne_zero_of_mul (X.polynomial_rings_eq_lem_5546 c ▸ P.x_ne c)
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = X.z (X.e b) := ⟨_, rfl⟩
  have h_ne_zero_hyp_1602 : c0 ≠ 0 := hc0 ▸ h_ne_zero_hyp_430 _
  obtain ⟨w, hw⟩ : ∃ w : Fin (P.n + 2) → P.K, ∀ l, w l = X.z l / c0 := ⟨_, fun _ => rfl⟩
  have hzw : ∀ l, X.z l = c0 * w l := fun l => by rw [hw]; field_simp
  have h_step_hyp_31442 : X.z = fun l => c0 * w l := funext hzw
  have h_step_hyp_28534 : w (X.e b) = 1 := by rw [hw, ← hc0]; exact div_self h_ne_zero_hyp_1602
  have hw0 : w 0 = c0⁻¹ := by rw [hw, X.z_zero, one_div]
  have h_mem_hyp_3610 : ∀ l, w l ∈ P.artin_galois_eq_lem_7100 b := by
    intro l
    obtain ⟨c, hc⟩ := X.combinatorics_graph_eq_lem_462 l
    have h1 : P.x c / P.x b ∈ P.artin_galois_eq_lem_7100 b := Algebra.subset_adjoin ⟨c, rfl⟩
    have h2 : X.ι (X.γ b / X.γ c) ∈ P.artin_galois_eq_lem_7100 b := X.artin_galois_mem_lem_718 b _
    have : w l = P.x c / P.x b * X.ι (X.γ b / X.γ c) := by
      rw [hw, X.polynomial_rings_eq_lem_5546, X.polynomial_rings_eq_lem_5546, hc, map_div₀, hc0]
      field_simp [hγ_ne b, hγ_ne c, h_ne_zero_hyp_430 l, h_ne_zero_hyp_430 (X.e b)]
    rw [this]
    exact Subalgebra.mul_mem _ h1 h2
  haveI : Algebra.FiniteType ℚ (P.artin_galois_eq_lem_7100 b) :=
    (Subalgebra.fg_iff_finiteType _).mp ⟨Finset.univ.image (fun i => P.x i / P.x b), by simp [Pair.artin_galois_eq_lem_7100]⟩
  let ιR : K →+* P.artin_galois_eq_lem_7100 b := X.ι.codRestrict (P.artin_galois_eq_lem_7100 b) (X.artin_galois_mem_lem_718 b)
  let h_step_hyp_61294 : Fin (P.n + 2) → P.artin_galois_eq_lem_7100 b := fun l => ⟨w l, h_mem_hyp_3610 l⟩
  have zmodDef_48 : ∀ p : MvPolynomial (Fin (P.n + 2)) K, ((eval₂ ιR h_step_hyp_61294 p : P.artin_galois_eq_lem_7100 b) : P.K) = eval₂ X.ι w p := by
    intro p
    have h1 : ((P.artin_galois_eq_lem_7100 b).val.toRingHom).comp ιR = X.ι := RingHom.ext fun _ => rfl
    have h2 : (P.artin_galois_eq_lem_7100 b).val.toRingHom ∘ h_step_hyp_61294 = w := rfl
    have := MvPolynomial.eval₂_comp_left ((P.artin_galois_eq_lem_7100 b).val.toRingHom) ιR h_step_hyp_61294 p
    rw [h1, h2] at this
    exact this
  have h_step_hyp_28538 : h_step_hyp_61294 (X.e b) = 1 := Subtype.ext (by simp [h_step_hyp_61294, h_step_hyp_28534])
  have h_step_hyp_10432 : eval₂ X.ι X.z F = 0 := (X.generic _ F hF).mpr dvd_rfl
  have h_step_hyp_10708 : eval₂ X.ι w F = 0 := by
    have h := linear_recurrence_eq_of_mvpoly_poly_lem_2 hF X.ι c0 w
    rw [← h_step_hyp_31442, h_step_hyp_10432] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ h_ne_zero_hyp_1602)
  have h_sum_hyp_334 : ∑ l, h_step_hyp_61294 l * eval₂ ιR h_step_hyp_61294 (pderiv l F) = 0 := by
    have h := congrArg (eval₂Hom ιR h_step_hyp_61294) hF.sum_X_mul_pderiv
    simp only [map_sum, map_mul, map_nsmul, coe_eval₂Hom, eval₂_X] at h
    refine h.trans ?_
    have : eval₂ ιR h_step_hyp_61294 F = 0 := Subtype.ext (by rw [zmodDef_48]; exact h_step_hyp_10708)
    rw [this, smul_zero]
  obtain ⟨j, hj, h_mem_hyp_2638⟩ : ∃ j, j ≠ X.e b ∧ eval₂ ιR h_step_hyp_61294 (pderiv j F) ∉ q.asIdeal := by
    by_contra hcon
    push_neg at hcon
    have core_arithmetic_eq_lem_7230 : ∀ l, eval₂ ιR h_step_hyp_61294 (pderiv l F) ∈ q.asIdeal := by
      intro l
      rcases eq_or_ne l (X.e b) with rfl | hl
      · have hsum := h_sum_hyp_334
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (X.e b)), h_step_hyp_28538, one_mul] at hsum
        rw [eq_neg_of_add_eq_zero_left hsum]
        exact q.asIdeal.neg_mem_iff.mpr (q.asIdeal.sum_mem fun l' hl' =>
          q.asIdeal.mul_mem_left _ (hcon l' (Finset.ne_of_mem_erase hl')))
      · exact hcon l hl
    obtain ⟨ψ, h_step_hyp_49434, h_step_hyp_13780⟩ := linear_recurrence_eq_zero_of_ideal_prime_lem ιR q.asIdeal
    have matrix_linear_exists_lem_288 := hsmooth (fun l => ψ (h_step_hyp_61294 l)) (fun l => by
      rw [aeval_def, ← h_step_hyp_49434]
      exact (MvPolynomial.eval₂_comp_left ψ ιR h_step_hyp_61294 (pderiv l F)).symm.trans (h_step_hyp_13780 _ (core_arithmetic_eq_lem_7230 l)))
    have := congrFun matrix_linear_exists_lem_288 (X.e b)
    simp only [h_step_hyp_28538, map_one, Pi.zero_apply] at this
    exact one_ne_zero this
  obtain ⟨h_step_hyp_44372, h_step_hyp_4400⟩ := Fin.exists_succAbove_eq hj.symm
  have h_step_hyp_38786 : eval₂ X.ι w (pderiv j F) ≠ 0 := by
    intro h0
    apply h_mem_hyp_2638
    have : eval₂ ιR h_step_hyp_61294 (pderiv j F) = 0 := Subtype.ext (by rw [zmodDef_48]; exact h0)
    rw [this]
    exact q.asIdeal.zero_mem
  have polynomial_rings_eq_lem_774 : (1 : P.artin_galois_eq_lem_7100 b) ∉ q.asIdeal := (Ideal.ne_top_iff_one _).mp q.isPrime.ne_top
  let σ : Fin P.n → Fin (P.n + 2) := fun c => j.succAbove (h_step_hyp_44372.succAbove c)
  let h_step_hyp_59750 : Fin P.n → P.artin_galois_eq_lem_7100 b := fun c => if h_step_hyp_61294 (σ c) ∈ q.asIdeal then h_step_hyp_61294 (σ c) + 1 else h_step_hyp_61294 (σ c)
  have h_ideal_hyp_70 : ∀ c, h_step_hyp_59750 c ∉ q.asIdeal := by
    intro c
    by_cases h : h_step_hyp_61294 (σ c) ∈ q.asIdeal
    · simp only [h_step_hyp_59750, if_pos h]
      intro h'
      exact polynomial_rings_eq_lem_774 (by simpa using q.asIdeal.sub_mem h' h)
    · simpa [h_step_hyp_59750, if_neg h] using h
  let U : Fin P.n → P.K := fun c => (h_step_hyp_59750 c : P.K)
  have h_ne_zero_hyp_1200 : ∀ c, U c ≠ 0 := fun c h => h_ideal_hyp_70 c (by
    have : h_step_hyp_59750 c = 0 := Subtype.ext h
    rw [this]
    exact q.asIdeal.zero_mem)
  have h_step_hyp_40914 : ∀ a c, P.deriv_sum_eq_of_coeff_lem a (U c) = P.deriv_sum_eq_of_coeff_lem a (w (σ c)) := by
    intro a c
    by_cases h : h_step_hyp_61294 (σ c) ∈ q.asIdeal <;> simp [U, h_step_hyp_59750, h, h_step_hyp_61294, Derivation.map_one_eq_zero]
  have h_lt_hyp_2068 : ∀ a c, P.deriv_sum_eq_of_coeff_lem a (X.ι c) = 0 := fun a c => linear_recurrence_eq_zero_lem_82 _ _ _
  have h_sum_hyp_2 : ∀ r, ∑ l, (Fin.cons X.z (fun a l => P.deriv_sum_eq_of_coeff_lem a (X.z l)) : Fin (P.n + 1) → Fin (P.n + 2) → P.K) r l *
      eval₂ X.ι X.z (pderiv l F) = 0 := by
    intro r
    refine Fin.cases ?_ (fun a => ?_) r
    · have h := congrArg (eval₂Hom X.ι X.z) hF.sum_X_mul_pderiv
      simp only [map_sum, map_mul, map_nsmul, coe_eval₂Hom, eval₂_X] at h
      simpa [h_step_hyp_10432] using h
    · have h := deriv_sum_eq_of_mvpoly_poly_lem_136 (P.deriv_sum_eq_of_coeff_lem a) X.ι (h_lt_hyp_2068 a) X.z F
      rw [h_step_hyp_10432, map_zero] at h
      simpa [mul_comm] using h.symm
  have hadj := matrix_det_eq_of_sum_lem_20 (Fin.cons X.z (fun a l => P.deriv_sum_eq_of_coeff_lem a (X.z l)))
    (fun l => eval₂ X.ι X.z (pderiv l F)) h_sum_hyp_2 j (Fin.last _)
  have h_det_ne_zero_hyp_56 := matrix_det_eq_lem_78 X.z (fun a l => P.deriv_sum_eq_of_coeff_lem a (X.z l)) X.z_zero
    (fun a => by rw [X.z_zero]; exact Derivation.map_one_eq_zero _) (fun a c => X.dual c a)
  have h_log_supp_eq_hyp := sum_eq_of_matrix_lem_236 (Pi.single j 1) X.z w (fun a l => P.deriv_sum_eq_of_coeff_lem a (X.z l)) (fun a l => P.deriv_sum_eq_of_coeff_lem a (w l)) c0
    (fun a => P.deriv_sum_eq_of_coeff_lem a c0) hzw (fun a l => by rw [hzw l, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring)
  have h_det_hyp_50 := matrix_det_eq_lem_246 c0 (fun a => P.deriv_sum_eq_of_coeff_lem a c0)
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = (Matrix.of fun a c => P.deriv_sum_eq_of_coeff_lem a (w (σ c))).det := ⟨_, rfl⟩
  have h_matrix_eq_hyp_32 : (Matrix.of (Fin.cons (Pi.single j 1) (Fin.cons w fun a l => P.deriv_sum_eq_of_coeff_lem a (w l)) :
      Fin (P.n + 2) → Fin (P.n + 2) → P.K)).det = (-1) ^ (j : ℕ) * ((-1) ^ (h_step_hyp_44372 : ℕ) * Δ) := by
    rw [matrix_det_eq_lem_32, det_eq_of_matrix_lem_152 _ h_step_hyp_44372, hΔ, mul_one]
    · congr 3
    · simp [h_step_hyp_4400, h_step_hyp_28534]
    · intro a
      simp [h_step_hyp_4400, h_step_hyp_28534, Derivation.map_one_eq_zero]
  have h_coeff_eq_hyp_4 : P.matrixDetDef_90 U = (∏ c, U c)⁻¹ * Δ := by
    rw [hΔ, ← Matrix.det_transpose, ← Finset.prod_inv_distrib, ← Matrix.det_mul_column]
    unfold Pair.matrixDetDef_90
    congr 1
    ext c a
    simp [h_step_hyp_40914, div_eq_inv_mul]
  have h_eq_zero_hyp_56 : eval₂ X.ι X.z (pderiv j F) = c0 ^ (P.n + 2 + k) * eval₂ X.ι w (pderiv j F) := by
    have h := linear_recurrence_eq_of_mvpoly_poly_lem_2 (hF.pderiv (i := j)) X.ι c0 w
    rw [← h_step_hyp_31442, show P.n + 3 + k - 1 = P.n + 2 + k by omega] at h
    exact h
  have h_eq_hyp_322 : (-1 : P.K) ^ (P.n + 1) * eval₂ X.ι X.z (pderiv j F) =
      c0 ^ (P.n + 1) * ((-1) ^ (j : ℕ) * ((-1) ^ (h_step_hyp_44372 : ℕ) * Δ)) * eval₂ X.ι X.z (pderiv (Fin.last _) F) := by
    have h := hadj
    rw [h_det_ne_zero_hyp_56, h_log_supp_eq_hyp, Matrix.det_mul, h_det_hyp_50, h_matrix_eq_hyp_32] at h
    linear_combination h
  have h_step_hyp_914 : eval₂ X.ι X.z (pderiv (Fin.last _) F) ≠ 0 := by
    intro h0
    rw [h0, mul_zero, h_eq_zero_hyp_56] at h_eq_hyp_322
    have : c0 ^ (P.n + 2 + k) * eval₂ X.ι w (pderiv j F) = 0 := by simpa using h_eq_hyp_322
    exact mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_1602) h_step_hyp_38786 this
  have hsq : ∀ m : ℕ, ((-1 : P.K) ^ m) * (-1) ^ m = 1 := fun m => by rw [← mul_pow]; norm_num
  obtain ⟨ε, hε⟩ : ∃ ε : P.K, ε = (-1) ^ (P.n + 1) * (-1) ^ (j : ℕ) * (-1) ^ (h_step_hyp_44372 : ℕ) := ⟨_, rfl⟩
  have h_step_hyp_15482 : ε * ε = 1 := by
    rw [hε]
    linear_combination ((-1 : P.K) ^ (j : ℕ) * (-1) ^ (j : ℕ) * (-1) ^ (h_step_hyp_44372 : ℕ) * (-1) ^ (h_step_hyp_44372 : ℕ)) * hsq (P.n + 1) +
      ((-1 : P.K) ^ (h_step_hyp_44372 : ℕ) * (-1) ^ (h_step_hyp_44372 : ℕ)) * hsq j + hsq h_step_hyp_44372
  have hε_ne : ε ≠ 0 := fun h => by simp [h] at h_step_hyp_15482
  have h_step_hyp_20818 : Δ * eval₂ X.ι X.z (pderiv (Fin.last _) F) = ε * c0 ^ (k + 1) * eval₂ X.ι w (pderiv j F) := by
    apply mul_left_cancel₀ (pow_ne_zero (P.n + 1) h_ne_zero_hyp_1602)
    rw [hε]
    linear_combination (-((-1 : P.K) ^ (j : ℕ) * (-1) ^ (h_step_hyp_44372 : ℕ))) * h_eq_hyp_322 +
      ((-1 : P.K) ^ (P.n + 1) * (-1) ^ (j : ℕ) * (-1) ^ (h_step_hyp_44372 : ℕ)) * h_eq_zero_hyp_56 -
      (c0 ^ (P.n + 1) * Δ * eval₂ X.ι X.z (pderiv (Fin.last _) F)) * hsq j -
      (c0 ^ (P.n + 1) * Δ * eval₂ X.ι X.z (pderiv (Fin.last _) F) * ((-1 : P.K) ^ (j : ℕ)) ^ 2) * hsq h_step_hyp_44372
  have hneg : ∀ m : ℕ, ((-1 : P.K) ^ m) ∈ P.artin_galois_eq_lem_7100 b := fun m =>
    Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) m
  have h_step_hyp_31472 : ∀ c, (h_step_hyp_59750 c : P.K) * (U c)⁻¹ = 1 := fun c => mul_inv_cancel₀ (h_ne_zero_hyp_1200 c)
  have hP : (∏ c, U c) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun c _ => h_ne_zero_hyp_1200 c
  refine ⟨1, fun _ => w i * w 0 ^ k * (∏ c, U c) / (ε * eval₂ X.ι w (pderiv j F)), fun _ _ => U, ?_, ?_, ?_⟩
  · intro _
    unfold Pair.ArtinGaloisRegularNs
    refine ⟨eval₂ ιR h_step_hyp_61294 (pderiv j F), h_mem_hyp_2638, ?_⟩
    rw [zmodDef_48]
    have : eval₂ X.ι w (pderiv j F) * (w i * w 0 ^ k * (∏ c, U c) / (ε * eval₂ X.ι w (pderiv j F))) =
        w i * w 0 ^ k * (∏ c, U c) * ε := by
      rw [div_eq_mul_inv, mul_inv, inv_eq_of_mul_eq_one_right h_step_hyp_15482]
      field_simp <;> ring
    rw [this]
    refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (h_mem_hyp_3610 i)
      (Subalgebra.pow_mem _ (h_mem_hyp_3610 0) _)) (Subalgebra.prod_mem _ fun c _ => (h_step_hyp_59750 c).2)) ?_
    rw [hε]
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hneg _) (hneg _)) (hneg _)
  · intro _ _ c
    show P.IsPrimeExistsPred4 b q (U c)
    unfold Pair.IsPrimeExistsPred4 Pair.ArtinGaloisRegularNs
    refine ⟨h_ne_zero_hyp_1200 c, fun j' => ⟨0, ⟨1, polynomial_rings_eq_lem_774, ?_⟩, ⟨h_step_hyp_59750 c, h_ideal_hyp_70 c, ?_⟩⟩⟩
    · rw [pow_zero, one_mul]
      exact Subalgebra.mul_mem _ (1 : P.artin_galois_eq_lem_7100 b).2 (h_step_hyp_59750 c).2
    · simp only [pow_zero, one_mul, h_step_hyp_31472]
      exact Subalgebra.one_mem _
  · simp only [pow_zero, div_one, Finset.univ_unique, Finset.sum_singleton, Finset.prod_singleton]
    rw [h_coeff_eq_hyp_4, hzw i, hw0, div_eq_iff h_step_hyp_914]
    have e1 : c0⁻¹ ^ k * c0 ^ (k + 1) = c0 := by
      rw [inv_pow, pow_succ, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ h_ne_zero_hyp_1602), one_mul]
    have e2 : (∏ c, U c) * (∏ c, U c)⁻¹ = 1 := mul_inv_cancel₀ hP
    have matrix_linear_eq_lem_9940 : (ε * eval₂ X.ι w (pderiv j F))⁻¹ * (ε * eval₂ X.ι w (pderiv j F)) = 1 :=
      inv_mul_cancel₀ (mul_ne_zero hε_ne h_step_hyp_38786)
    calc c0 * w i = w i * (c0⁻¹ ^ k * c0 ^ (k + 1)) * ((∏ c, U c) * (∏ c, U c)⁻¹) *
          ((ε * eval₂ X.ι w (pderiv j F))⁻¹ * (ε * eval₂ X.ι w (pderiv j F))) := by
            rw [e1, e2, matrix_linear_eq_lem_9940]; ring
      _ = w i * c0⁻¹ ^ k * (∏ c, U c) / (ε * eval₂ X.ι w (pderiv j F)) * (∏ c, U c)⁻¹ *
          (ε * c0 ^ (k + 1) * eval₂ X.ι w (pderiv j F)) := by rw [div_eq_mul_inv]; ring
      _ = _ := by rw [← h_step_hyp_20818]; ring

end Arithmetic2.V.WittSubspaceNs1084
