import Proofs.CoreArithmetic.CoreArithmeticNs1874MatrixLinear1312
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452.CoreArithmeticNs1874
open Matrix PureShimura.L MatrixLinearNs2 IsLocalRing Polynomial
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open CoreArithmeticNs1734 (WittSubspaceNs282)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {Λ : ArtinGaloisFramesNs l} {ν μ : Fin l → ℤ}
@[to_additive add_shift]
theorem shift {M : Type} [CommMonoid M] {e : ℕ} (f : ℕ → M) (h : f e = f 0) :
    ∏ i ∈ Finset.range e, f (i + 1) = ∏ i ∈ Finset.range e, f i := by
  cases e with
  | zero => rfl
  | succ e => rw [Finset.prod_range_succ, h, Finset.prod_range_succ']
theorem sum_exists_of_matrix_lem_2 {R σ : Type} [CommRing R] [Fintype σ] (S : Subring R) (x : σ → R) (a : ∀ j, ∑ i, x i ^ (j + 1) ∈ S)
    (b : ∀ N : ℕ, 0 < N → N ≤ Fintype.card σ → ∀ y : R, N * y ∈ S → y ∈ S) (j) : (∏ i, (X - C (x i))).coeff j ∈ S := by
  classical
  have k : ∀ N ≤ Fintype.card σ, MvPolynomial.aeval x (MvPolynomial.esymm σ ℤ N) ∈ S := fun N => by
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro h
    obtain rfl | z := N.eq_zero_or_pos
    · simp
    have := congrArg (MvPolynomial.aeval x) (MvPolynomial.mul_esymm_eq_sum σ ℤ N)
    simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, MvPolynomial.psum, MvPolynomial.aeval_X] at this
    refine b N z h _ (this ▸ mul_mem (pow_mem (neg_mem (one_mem _)) _) (sum_mem fun c m => ?_))
    obtain ⟨c1, c2⟩ := Finset.mem_filter.1 m
    replace c1 := Finset.HasAntidiagonal.mem_antidiagonal.1 c1
    refine mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _) (ih _ c2 (by omega))) ?_
    rw [show c.2 = c.2 - 1 + 1 by omega]
    exact a _
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim (coeff _ j) 0]
    exact zero_mem S
  rw [show ∏ i, (X - C (x i)) = ((Finset.univ.val.map x).map fun r => X - C r).prod by rw [Multiset.map_map]; rfl]
  rcases le_or_gt j (Finset.univ.val.map x).card with h | h
  · rw [Multiset.prod_X_sub_C_coeff _ h, ← MvPolynomial.aeval_esymm_eq_multiset_esymm σ ℤ]
    exact mul_mem (pow_mem (neg_mem (one_mem _)) _) (k _ (by simp))
  · rw [coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_multiset_prod_X_sub_C_eq_card])]
    exact zero_mem S
section
variable {R : Type} [CommRing R] {A : Subring R}
theorem polynomial_rings_eq_lem_6676 {g : CoreArithmeticNs1920 n R} {w} (h : CombinatoricsGraphNs4 H w g) {f f' : (Fin l → ℤ) → R} (e : ∀ v, f' (w v) = f v) :
    g * diagonal (fun a => f (H.wt a)) = diagonal (fun a => f' (H.wt a)) * g := Matrix.ext fun a b => by
  rw [mul_diagonal, diagonal_mul]
  by_cases k : H.wt a = w (H.wt b)
  · rw [k, e, mul_comm]
  · rw [h a b k, zero_mul, mul_zero]
theorem polynomial_rings_exists_lem_256 {g : CoreArithmeticNs1920 n R} (h : g ∈ G H Λ A) : ∃ e ∈ U H A Λ, ∃ t ∈ T H A, g = e * t :=
  MatrixLinearNs2.matrix_linear_prop_lem_2156 (P := fun g => ∃ e ∈ U H A Λ, ∃ t ∈ T H A, g = e * t)
    (fun u a => ⟨1, one_mem _, _, coeff_iff_lem_50.2 ⟨u, a, rfl⟩, (one_mul _).symm⟩)
    (fun _ a b _ d => ⟨_, MatrixLinearNs2.matrix_linear_ne_zero_lem_592 a b d, 1, one_mem _, (mul_one _).symm⟩) (by
      rintro _ _ ⟨e, a, t, b, rfl⟩ ⟨e', a', t', b', rfl⟩
      obtain ⟨y, c, d⟩ := matrix_linear_exists_lem_1222 b a'
      exact ⟨_, mul_mem a c, _, mul_mem b b', by rw [mul_assoc, ← mul_assoc t, d, mul_assoc, mul_assoc]⟩) h
theorem polynomial_rings_lt_lem_158 (γ : ArtinGaloisNs636 H R[X]) {g : CoreArithmeticNs1920 n R[X]} (h : g ∈ G H Λ ⊤) (b : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) {v : R}
    (k : ∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → X - C v ∣ g i j) (i j) : (X - C v) ^ (H.wt j ⬝ᵥ μ - H.wt i ⬝ᵥ μ).toNat ∣ g i j := by
  obtain ⟨g', -, e⟩ := matrix_linear_exists_lem_162 γ h
  have d1 : ∀ M N : CoreArithmeticNs1920 n R[X], (M * N).map derivative = M.map derivative * N + M * N.map derivative := fun M N =>
    Matrix.ext fun a b => by simp only [map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, derivative_mul, Finset.sum_add_distrib]
  have d2 : ∀ y : IsPolynomialRingsEqPred490 n R[X], (ad H.L R[X] y).map derivative = ad H.L R[X] fun i => derivative (y i) := fun y =>
    Matrix.ext fun a b => by simp [PureShimura.ad, Matrix.sum_apply, derivative_sum]
  obtain ⟨y, hy⟩ := γ.tot_deg_ne_zero_lem_2 (δ := g.map derivative * g') fun s => by
    have := congrArg (fun M => M.map derivative * g') (matrix_linear_mem_lem_466 γ h (g' *ᵥ Pi.single s 1))
    have f := (d1 g g').symm.trans (congrArg (fun M => M.map derivative) e)
    simp only [d1, d2, mulVec_mulVec, e, one_mulVec] at this
    rw [show (fun i => derivative ((g' *ᵥ Pi.single s 1) i)) = g'.map derivative *ᵥ Pi.single s 1 from by
        rw [mulVec_single_one, mulVec_single_one]; rfl,
      show (fun i => derivative ((Pi.single s 1 : IsPolynomialRingsEqPred490 n R[X]) i)) = 0 from funext fun i => by by_cases z : i = s <;> simp [z],
      sum_eq_zero_lem_176, zero_mul, zero_add, matrix_linear_mem_lem_466 γ h, add_mul, mul_assoc, mul_assoc, mul_assoc, e, mul_one, ← (matrix_linear_mem_lem_466 γ h).core_arithmetic_eq_lem_90 e, mulVec_mulVec,
      eq_neg_of_add_eq_zero_right (f.trans (Matrix.ext fun a b => by by_cases z : a = b <;> simp [z])), neg_mulVec,
      matrix_linear_eq_lem_11984] at this
    rw [← this, mul_assoc]
    abel
  have mvpoly_poly_eq_lem_1986 := abs_le.1 (b i)
  have polynomial_rings_eq_lem_4406 := abs_le.1 (b j)
  obtain z | z | z : (H.wt j ⬝ᵥ μ - H.wt i ⬝ᵥ μ).toNat = 0 ∨ H.wt j ⬝ᵥ μ - H.wt i ⬝ᵥ μ = 1 ∨ H.wt j ⬝ᵥ μ - H.wt i ⬝ᵥ μ = 2 := by omega
  · rw [z, pow_zero]; exact one_dvd _
  · rw [z]; exact (pow_one _).dvd.trans (k i j (by omega))
  have : X - C v ∣ g.map derivative i j := by
    rw [← mul_one (g.map _), ← mul_eq_one_comm.1 e, ← mul_assoc, hy, Matrix.mul_apply]
    refine Finset.dvd_sum fun s _ => (lt_or_ge (H.wt s ⬝ᵥ μ) (H.wt j ⬝ᵥ μ)).elim (fun f => (k s j f).mul_left _) fun f => ?_
    rw [submodule_eq_zero_lem_20 (S := Set.range H.wt) (fun i f => (f ⟨i, rfl⟩).elim) i s (fun ⟨c, q⟩ => by
      have := abs_le.1 (b c)
      rw [q, sub_dotProduct] at this
      omega), zero_mul]
    exact dvd_zero _
  obtain ⟨q, f⟩ := k i j (by omega)
  rw [map_apply, f, derivative_mul, derivative_X_sub_C, one_mul, dvd_add_left (dvd_mul_right _ _)] at this
  rw [z, f]
  exact (sq _).dvd.trans (mul_dvd_mul_left _ this)
def val_lt_lem_128 {ϱ h_step_hyp_29182 : CoreArithmeticNs1920 n R} (e : ϱ * h_step_hyp_29182 = 1) : (Fin n → R) →+* CoreArithmeticNs1920 n R where
  toFun d := ϱ * diagonal d * h_step_hyp_29182
  map_one' := (congrArg (· * h_step_hyp_29182) (mul_one ϱ)).trans e
  map_mul' a b := by
    have : ϱ * diagonal a * h_step_hyp_29182 * (ϱ * diagonal b * h_step_hyp_29182) = ϱ * (diagonal a * diagonal b) * h_step_hyp_29182 := by
      simp only [mul_assoc, ← mul_assoc h_step_hyp_29182 ϱ, mul_eq_one_comm.1 e, one_mul]
    rw [this, diagonal_mul_diagonal]
    rfl
  map_zero' := by rw [diagonal_zero', mul_zero, zero_mul]
  map_add' a b := by rw [← add_mul, ← mul_add, diagonal_add]; rfl
end
variable {p ε : ℕ} {K F : Type} [Field K] [Field F] (E : WittSubspaceNs282 p ε K F)
theorem core_arithmetic_eq_of_prime_lem_4 {N : ℕ} (h : N.Coprime p) : IsUnit (N : E.W.toSubring) := by
  obtain ⟨a, b, e⟩ : IsCoprime (N : E.W.toSubring) p := h.cast
  refine (isUnit_or_isUnit_of_add_one e).elim isUnit_of_mul_isUnit_right fun u => absurd (isUnit_of_mul_isUnit_right u)
    ((val_lt_of_mvpoly_poly_lem_10 E.val_exists_of_mvpoly_poly_lem.1 _).2 ?_)
  rw [show ((p : E.W.toSubring) : K) = E.ϖ.1 from E.val_exists_of_mvpoly_poly_lem.2.2.1.symm, Units.inv_mul]
  exact one_mem _
abbrev IsPolynomialRingsLtPred158 : E.W →+* F := E.ι.comp E.W.subtype
theorem polynomial_rings_mem_lem_202 {a : F} {r : ℤ} (h : E.τ a = a) (k : a * (E.v ^ r).1 ∈ E.O) (b : r < ε) : a ∈ (IsPolynomialRingsLtPred158 E).range := by
  obtain ⟨a, rfl⟩ := (E.galois_mem_lem_4.2.2.2.2.2.2.1 a).1 h
  exact ⟨⟨a, matrix_linear_exists_lem_686 E k b⟩, rfl⟩
theorem deriv_norm_integral_le_lem_2 {M : CoreArithmeticNs1920 n F} (h : M.map E.τ = M) : ∃ g : CoreArithmeticNs1920 n K, g.map E.ι = M := by
  choose g hg using fun i j => (E.galois_mem_lem_4.2.2.2.2.2.2.1 _).1 (artinGaloisDef_934 h i j)
  exact ⟨of g, Matrix.ext hg⟩
def submoduleDef_176 (i : ℕ) : Fˣ := E.ζ ^ i * E.v
theorem polynomial_rings_eq_lem_530 : submoduleDef_176 E 0 = E.v := by simp [submoduleDef_176]
theorem polynomial_rings_eq_lem_1586 : submoduleDef_176 E ε = submoduleDef_176 E 0 := by simp [submoduleDef_176, E.galois_mem_lem_4.2.2.2.2.2.1]
theorem polynomial_rings_mem_lem_484 (i) : E.τ (submoduleDef_176 E i) = submoduleDef_176 E (i + 1) := by simp [submoduleDef_176, E.galois_mem_lem_4.2.2.1, E.galois_mem_lem_4.2.2.2.1, pow_succ, mul_assoc]
theorem zmod_mem_lem_8 : E.ζ ∈ E.O.toSubring.toSubmonoid.units := by
  obtain ⟨r, u, a, e⟩ := (core_arithmetic_eq_lem_4108 E.val_exists_of_mvpoly_poly_lem.2.1).fac E.ζ
  have h := E.galois_mem_lem_4.2.2.2.2.2.1
  rw [e, mul_pow, ← zpow_natCast, ← _root_.zpow_mul, mul_eq_one_iff_eq_inv] at h
  have h1 := ((core_arithmetic_eq_lem_4108 E.val_exists_of_mvpoly_poly_lem.2.1).pow (r * ε)).1 (by rw [h]; exact (pow_mem a ε).2)
  have h2 := ((core_arithmetic_eq_lem_4108 E.val_exists_of_mvpoly_poly_lem.2.1).pow (-(r * ε))).1 (by rw [_root_.zpow_neg, h, inv_inv]; exact (pow_mem a ε).1)
  rwa [e, (mul_eq_zero.1 (show r * ε = 0 by omega)).resolve_right (absDef_32 E).ne', zpow_zero, one_mul]
theorem deriv_val_exists_of_mvpoly_poly_lem : IsPrimitiveRoot E.ζ.1 ε := ⟨by rw [← Units.val_pow_eq_pow_val, E.galois_mem_lem_4.2.2.2.2.2.1, Units.val_one],
  fun i h => E.galois_mem_lem_4.2.2.2.2.2.2.2 i (by simp [h])⟩
theorem norm_exists_lem_70 : X ^ ε - C (p : F) = ∏ i ∈ Finset.range ε, (X - C (submoduleDef_176 E i).1) := by
  simpa only [submoduleDef_176, Units.val_mul, Units.val_pow_eq_pow_val] using X_pow_sub_C_eq_prod (deriv_val_exists_of_mvpoly_poly_lem E) E.val_exists_of_mvpoly_poly_lem.2.2.2.2.2 E.val_exists_of_mvpoly_poly_lem.2.2.2.1
theorem polynomial_rings_dvd_lem_48 {P : E.W[X]} {j : ℕ} (h : (X - C E.v.1) ^ j ∣ P.map (IsPolynomialRingsLtPred158 E)) : (p : E.W) ^ j ∣ P.eval 0 := by
  have k : ∀ i, (X - C (submoduleDef_176 E i).1) ^ j ∣ P.map (IsPolynomialRingsLtPred158 E) := fun i => by
    induction i with
    | zero => rwa [polynomial_rings_eq_lem_530]
    | succ i ih =>
      have := Polynomial.map_dvd (E.τ : F →+* F) ih
      rwa [Polynomial.map_map, show (E.τ : F →+* F).comp (IsPolynomialRingsLtPred158 E) = IsPolynomialRingsLtPred158 E from RingHom.ext fun a =>
        (E.galois_mem_lem_4.2.2.2.2.2.2.1 _).2 ⟨a.1, rfl⟩, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, RingHom.coe_coe, polynomial_rings_mem_lem_484] at this
  have := Finset.prod_dvd_of_coprime (t := Finset.range ε) (fun a b c d f => (isCoprime_X_sub_C_of_isUnit_sub
    (sub_ne_zero.2 fun z => f ((deriv_val_exists_of_mvpoly_poly_lem E).pow_inj (Finset.mem_range.1 b) (Finset.mem_range.1 d) (by
      simpa [submoduleDef_176] using z))).isUnit).pow) fun i _ => k i
  rw [Finset.prod_pow, ← norm_exists_lem_70, show (X ^ ε - C (p : F)) ^ j = ((X ^ ε - C (p : E.W)) ^ j).map (IsPolynomialRingsLtPred158 E) by simp,
    map_dvd_map _ (fun _ _ h => Subtype.ext (E.ι.injective h)) ((monic_X_pow_sub_C _ E.val_exists_of_mvpoly_poly_lem.2.2.2.2.2.ne').pow j)] at this
  replace this := eval_dvd (x := 0) this
  rw [eval_pow, eval_sub, eval_pow, eval_X, eval_C, zero_pow E.val_exists_of_mvpoly_poly_lem.2.2.2.2.2.ne', zero_sub] at this
  exact (pow_dvd_pow_of_dvd (dvd_neg.2 dvd_rfl) j).trans this
def coeff_abs_eq_zero_lem (m : ℕ → Fin l → ℤ) (s : Fin l) : Fˣ := ∏ i ∈ Finset.range ε, (-submoduleDef_176 E i) ^ m i s
theorem prod_mem_lem_172 (m : ℕ → Fin l → ℤ) (v) : complex_analytic_eq_lem_4 (coeff_abs_eq_zero_lem E m) v = ∏ i ∈ Finset.range ε, (-submoduleDef_176 E i) ^ (v ⬝ᵥ m i) := by
  simp only [← sum_prod_mem_lem_58, complex_analytic_eq_lem_4, coeff_abs_eq_zero_lem, ← Finset.prod_zpow]
  exact Finset.prod_comm
variable {k ϱ h_step_hyp_29182 : CoreArithmeticNs1920 n F} {w : coreArithmeticDef_664 l} {m : ℕ → Fin l → ℤ} (e : ϱ * h_step_hyp_29182 = 1) (hw : CombinatoricsGraphNs4 H w (h_step_hyp_29182 * ϱ.map E.τ))
include hw
theorem polynomial_rings_eq_lem_4172 {f : (Fin l → ℤ) → F} (h : ∀ v, f (w v) = E.τ (f v)) :
    (val_lt_lem_128 e fun a => f (H.wt a)).map E.τ = val_lt_lem_128 e fun a => f (H.wt a) := by
  show (ϱ * _ * h_step_hyp_29182).map _ = ϱ * _ * h_step_hyp_29182
  rw [Matrix.map_mul, Matrix.map_mul, diagonal_map (map_zero _), ← one_mul (ϱ.map _), ← e, mul_assoc ϱ, mul_assoc ϱ,
    polynomial_rings_eq_lem_6676 hw h, mul_assoc, mul_assoc, mul_assoc, ← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _), mul_one,
    mul_assoc]
variable (γ : CoreArithmeticNs1036 H E.W.toSubring) (hν : ∀ i, |H.wt i ⬝ᵥ ν| ≤ ε) (hk : k ∈ G H Λ E.O.toSubring) (h_lt_hyp_82 : ϱ = H.tensorPower ν E.v * k)
  (m1 : ∀ i v, w v ⬝ᵥ m (i + 1) = v ⬝ᵥ m i) (log_sum_prod_exists_lem : m ε = m 0)
include γ hν hk h_lt_hyp_82 m1 log_sum_prod_exists_lem
theorem matrix_linear_mem_lem_394 (j : ℕ) : (val_lt_lem_128 e fun a => ∑ i ∈ Finset.range ε, (H.wt a ⬝ᵥ m i : ℤ) * (submoduleDef_176 E i).1 ^ (j + 1)) ∈ matrixLinearDef_1312 (IsPolynomialRingsLtPred158 E).range := by
  have h_matrix_hyp_46 := (diffOnDiffProdDef E γ).d.toArtinGaloisNs636
  have f := polynomial_rings_eq_lem_4172 E e hw (f := fun v => ∑ i ∈ Finset.range ε, (v ⬝ᵥ m i : ℤ) * (submoduleDef_176 E i).1 ^ (j + 1)) fun v => by
    rw [← add_shift (fun i => (w v ⬝ᵥ m i : ℤ) * (submoduleDef_176 E i).1 ^ (j + 1)) (by rw [log_sum_prod_exists_lem, polynomial_rings_eq_lem_1586])]
    simp only [map_sum, map_mul, map_pow, map_intCast, polynomial_rings_mem_lem_484, m1]
  have matrix_linear_mem_lem_1776 : E.ζ.1 ∈ E.O.toSubring := (zmod_mem_lem_8 E).1
  obtain ⟨y, hy⟩ := (core_arithmetic_eq_lem_11810 E γ).d.toArtinGaloisNs636.tot_deg_ne_zero_lem_2 (core_arithmetic_eq_zero_lem_442 fun s => ∑ i ∈ Finset.range ε,
    (m i s : E.O.toSubring) * ((⟨_, matrix_linear_mem_lem_1776⟩ : E.O.toSubring) ^ i * ((⟨_, matrix_linear_mem_lem_1776⟩ : E.O.toSubring) ^ i * ⟨_, (core_arithmetic_eq_lem_4108 E.val_exists_of_mvpoly_poly_lem.2.1).mem⟩) ^ j))
  replace hy := congrArg (fun M => E.v.1 • E.O.toSubring.subtype.mapMatrix M) hy
  have q : (val_lt_lem_128 e fun a => ∑ i ∈ Finset.range ε, (H.wt a ⬝ᵥ m i : ℤ) * (submoduleDef_176 E i).1 ^ (j + 1)) =
      ad H.L F (ϱ *ᵥ E.v.1 • fun i => (y i).1) := by
    simp only [MatrixLinearNs2.matrix_sum_eq_lem_132] at hy
    rw [(matrix_linear_mem_lem_466 h_matrix_hyp_46 (h_lt_hyp_82 ▸ mul_mem (MatrixLinearNs2.matrix_linear_ne_zero_lem_222 (core_arithmetic_mem_lem_1110 _ _)) (convex_measure_prop_lem_922 le_top hk))).matrix_linear_eq_lem_11628 e, matrix_linear_eq_zero_lem_1314]
    refine congrArg (ϱ * · * h_step_hyp_29182) (Eq.trans ?_ hy)
    rw [matrix_linear_le_lem_12, RingHom.mapMatrix_apply, diagonal_map (map_zero _), ← diagonal_smul]
    refine congrArg diagonal (funext fun a => ?_)
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, map_pow, map_intCast, Finset.mul_sum, Int.cast_sum,
      Int.cast_mul, Finset.sum_mul, submoduleDef_176, Units.val_mul, Units.val_pow_eq_pow_val, Subring.subtype_apply]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  rw [q] at f ⊢
  have f2 := sub_eq_zero.1 (h_matrix_hyp_46.inj ((matrix_linear_eq_lem_7996 _ _).trans (sub_eq_zero.2 ((MatrixLinearNs2.matrix_sum_eq_lem_132 (E.τ : F →+* F) _).symm.trans f))))
  refine core_arithmetic_iff_lem_516.2 (matrix_mem_lem_140 fun a => polynomial_rings_mem_lem_202 E (congrFun f2 a) (r := -(1 + H.wt a ⬝ᵥ ν)) ?_ (by have := abs_le.1 (hν a); omega))
  rw [h_lt_hyp_82, mulVec_smul, ← mulVec_mulVec, ArtinGaloisNs1828.tensorPower, Pi.smul_apply, mulVec_diagonal, smul_eq_mul, ← mul_assoc, ← Units.val_mul,
    ← _root_.zpow_one_add, mul_right_comm, _root_.zpow_neg, Units.mul_inv, one_mul]
  simp only [mulVec, dotProduct]
  exact sum_mem fun c _ => mul_mem (MatrixLinearNs2.matrix_linear_mem_lem_2114 (core_arithmetic_eq_lem_11810 E γ).d.two hk a c) (y c).2
end PureShimura.MatrixLinearNs1452.CoreArithmeticNs1874
