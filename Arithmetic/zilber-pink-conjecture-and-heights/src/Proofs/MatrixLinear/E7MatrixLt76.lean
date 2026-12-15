import Mathlib
import Proofs.ArtinGalois.E7PrimeCoprimeLe

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix Complex ComplexConjugate

theorem matrix_lt_lem_76 {n : ℕ} (M : CoreArithmeticNs1920 n ℝ) (hM : M.PosDef) (v : Fin n → ℂ) (core_arithmetic_eq_lem_15176 : v ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ star v ⬝ᵥ (Complex.ofRealHom.mapMatrix M *ᵥ v) = (t : ℂ) := by
  set a : Fin n → ℝ := fun i => (v i).re with ha
  set b : Fin n → ℝ := fun i => (v i).im with hb
  have hsym : ∀ i j, M j i = M i j := fun i j => by
    have := congrFun (congrFun hM.1 i) j
    simpa [Matrix.conjTranspose_apply] using this
  have e1 : star v ⬝ᵥ (Complex.ofRealHom.mapMatrix M *ᵥ v) =
      ∑ i, ∑ j, star (v i) * ((M i j : ℂ) * v j) := by
    simp [dotProduct, mulVec, Finset.mul_sum, RingHom.mapMatrix_apply]
  have h_step_hyp_47634 : ∀ i j, (star (v i) * ((M i j : ℂ) * v j)).re = M i j * (a i * a j + b i * b j) := by
    intro i j; simp [ha, hb, Complex.mul_re, Complex.mul_im]; ring
  have h_step_hyp_28668 : ∀ i j, (star (v i) * ((M i j : ℂ) * v j)).im = M i j * (a i * b j - b i * a j) := by
    intro i j; simp [ha, hb, Complex.mul_re, Complex.mul_im]; ring
  have core_arithmetic_eq_of_has_deriv_lem_2 : a ⬝ᵥ (M *ᵥ a) + b ⬝ᵥ (M *ᵥ b) = ∑ i, ∑ j, M i j * (a i * a j + b i * b j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have core_arithmetic_eq_of_has_deriv_lem : ∑ i, ∑ j, M i j * (a i * b j - b i * a j) = 0 := by
    have hswap : ∑ i, ∑ j, M i j * (b i * a j) = ∑ i, ∑ j, M i j * (a i * b j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsym j i]; ring
    simp only [mul_sub, Finset.sum_sub_distrib, hswap, sub_self]
  have hM' := Matrix.posDef_iff_dotProduct_mulVec.1 hM
  have hnn : ∀ w : Fin n → ℝ, 0 ≤ w ⬝ᵥ (M *ᵥ w) := by
    intro w
    by_cases hw : w = 0
    · simp [hw]
    · have := hM'.2 hw
      simpa using this.le
  have hpos : 0 < a ⬝ᵥ (M *ᵥ a) + b ⬝ᵥ (M *ᵥ b) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 core_arithmetic_eq_lem_15176
    by_cases hai : a = 0
    · have matrix_linear_eq_lem_7622 : b ≠ 0 := by
        intro hbz
        apply hi
        apply Complex.ext
        · simpa [ha] using congrFun hai i
        · simpa [hb] using congrFun hbz i
      have := hM'.2 matrix_linear_eq_lem_7622
      have h2 := hnn a
      simp only [star_trivial] at this
      linarith
    · have := hM'.2 hai
      have h2 := hnn b
      simp only [star_trivial] at this
      linarith
  refine ⟨_, hpos, ?_⟩
  rw [e1]
  apply Complex.ext
  · rw [Complex.re_sum, Complex.ofReal_re, core_arithmetic_eq_of_has_deriv_lem_2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ => h_step_hyp_47634 i j
  · rw [Complex.im_sum, Complex.ofReal_im, ← core_arithmetic_eq_of_has_deriv_lem]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.im_sum]
    exact Finset.sum_congr rfl fun j _ => h_step_hyp_28668 i j

theorem matrix_linear_eq_lem_2778 : MatrixLinearNs986 := by
  intro n L x hx s hK hA hc hfin
  obtain ⟨N, hN, hsN⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
  set A := ad L ℂ (mvpoly_poly_eq_lem_10 x) with h_step_hyp_60346
  set h_supp_sum_mem_hyp_2 : CoreArithmeticNs1920 n ℝ := -(matrix_linear_mem_lem_2370 L ℝ * (1 + (2 : ℝ) • ad L ℝ x ^ 2)) with h_step_hyp_29968
  have h_eq_hyp_6570 : h_supp_sum_mem_hyp_2.PosDef := hx.2
  set Q : CoreArithmeticNs1920 n ℂ := Complex.ofRealHom.mapMatrix h_supp_sum_mem_hyp_2 with h_step_hyp_55996
  have h_cont_hyp_248 : Complex.ofRealHom.mapMatrix (matrix_linear_mem_lem_2370 L ℝ) = matrix_linear_mem_lem_2370 L ℂ := by
    ext i j; simp [matrix_linear_mem_lem_2370, RingHom.mapMatrix_apply]
  have hac : Complex.ofRealHom.mapMatrix (ad L ℝ x) = A := by
    ext i j; simp [h_step_hyp_60346, ad, mvpoly_poly_eq_lem_10, RingHom.mapMatrix_apply, Matrix.sum_apply]
  have hQ : Q = -(matrix_linear_mem_lem_2370 L ℂ * (1 + (A ^ 2 + A ^ 2))) := by
    rw [h_step_hyp_55996, h_step_hyp_29968, two_smul]
    simp only [map_neg, map_mul, map_add, map_one, map_pow, h_cont_hyp_248, hac]
  have hX : Commute s (1 + (A ^ 2 + A ^ 2)) :=
    (Commute.one_right s).add_right ((hA.pow_right 2).add_right (hA.pow_right 2))
  have hinv : sᵀ * Q * s = Q := by
    rw [hQ]
    calc sᵀ * -(matrix_linear_mem_lem_2370 L ℂ * (1 + (A ^ 2 + A ^ 2))) * s
        = -(sᵀ * matrix_linear_mem_lem_2370 L ℂ * ((1 + (A ^ 2 + A ^ 2)) * s)) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(sᵀ * matrix_linear_mem_lem_2370 L ℂ * (s * (1 + (A ^ 2 + A ^ 2)))) := by rw [hX.eq]
      _ = -((sᵀ * matrix_linear_mem_lem_2370 L ℂ * s) * (1 + (A ^ 2 + A ^ 2))) := by simp only [Matrix.mul_assoc]
      _ = -(matrix_linear_mem_lem_2370 L ℂ * (1 + (A ^ 2 + A ^ 2))) := by rw [hK]
  have deriv_coeff_nat_deg_le_lem_6 : ∀ k : ℕ, (s ^ k)ᵀ * Q * s ^ k = Q := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.transpose_mul]
      calc sᵀ * (s ^ k)ᵀ * Q * (s ^ k * s) = sᵀ * ((s ^ k)ᵀ * Q * s ^ k) * s := by
            simp only [Matrix.mul_assoc]
        _ = Q := by rw [ih, hinv]
  set C : CoreArithmeticNs1920 n ℂ →+* CoreArithmeticNs1920 n ℂ := (starRingEnd ℂ).mapMatrix with h_step_hyp_33144
  set artin_galois_le_lem_2234 : CoreArithmeticNs1920 n ℂ := s.map star with finrank_le_lem_260
  have hCs : C s = artin_galois_le_lem_2234 := by ext i j; simp [h_step_hyp_33144, finrank_le_lem_260, RingHom.mapMatrix_apply]
  have h_det_ne_zero_hyp_2 : C Q = Q := by ext i j; simp [h_step_hyp_33144, h_step_hyp_55996, RingHom.mapMatrix_apply]
  have h_step_hyp_23234 : ∀ M : CoreArithmeticNs1920 n ℂ, C Mᵀ = (C M)ᵀ := fun M => by
    ext i j; simp [h_step_hyp_33144, RingHom.mapMatrix_apply]
  have h_mem_hyp_950 : ∀ k : ℕ, (artin_galois_le_lem_2234 ^ k)ᵀ * Q * artin_galois_le_lem_2234 ^ k = Q := by
    intro k
    have := congrArg C (deriv_coeff_nat_deg_le_lem_6 k)
    rwa [map_mul, map_mul, h_step_hyp_23234, map_pow, hCs, h_det_ne_zero_hyp_2] at this
  have h_step_hyp_43690 : artin_galois_le_lem_2234 ^ N = 1 := by rw [← hCs, ← map_pow, hsN, map_one]
  have hcomm : Commute artin_galois_le_lem_2234 s := hc.symm
  have he : ∀ k : ℕ, (artin_galois_le_lem_2234 ^ k)ᵀ * Q = Q * artin_galois_le_lem_2234 ^ (k * (N - 1)) := by
    intro k
    have h1 : artin_galois_le_lem_2234 ^ (k * N) = 1 := by rw [mul_comm, pow_mul, h_step_hyp_43690, one_pow]
    have h2 : artin_galois_le_lem_2234 ^ k * artin_galois_le_lem_2234 ^ (k * (N - 1)) = 1 := by
      rw [← pow_add, ← h1]
      congr 1
      obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    calc (artin_galois_le_lem_2234 ^ k)ᵀ * Q = (artin_galois_le_lem_2234 ^ k)ᵀ * Q * (artin_galois_le_lem_2234 ^ k * artin_galois_le_lem_2234 ^ (k * (N - 1))) := by rw [h2, Matrix.mul_one]
      _ = ((artin_galois_le_lem_2234 ^ k)ᵀ * Q * artin_galois_le_lem_2234 ^ k) * artin_galois_le_lem_2234 ^ (k * (N - 1)) := by simp only [Matrix.mul_assoc]
      _ = Q * artin_galois_le_lem_2234 ^ (k * (N - 1)) := by rw [h_mem_hyp_950]
  set P : CoreArithmeticNs1920 n ℂ := artin_galois_le_lem_2234 ^ (N - 1) * s with h_step_hyp_50862
  have h_mem_hyp_1110 : ∀ k : ℕ, P ^ k = artin_galois_le_lem_2234 ^ (k * (N - 1)) * s ^ k := by
    intro k
    rw [h_step_hyp_50862, ((hcomm.pow_left (N - 1))).mul_pow, ← pow_mul, Nat.mul_comm (N - 1) k]
  have hH : ∀ k : ℕ, (s ^ k)ᴴ * Q * s ^ k = Q * P ^ k := by
    intro k
    have : (s ^ k)ᴴ = (artin_galois_le_lem_2234 ^ k)ᵀ := by
      rw [← hCs, ← map_pow]
      ext i j; simp [h_step_hyp_33144, RingHom.mapMatrix_apply, Matrix.conjTranspose_apply]
    rw [this, he, h_mem_hyp_1110, Matrix.mul_assoc]
  have sumDef_264 : ∀ (k : ℕ) (v : Fin n → ℂ),
      star (s ^ k *ᵥ v) ⬝ᵥ (Q *ᵥ (s ^ k *ᵥ v)) = star v ⬝ᵥ (Q *ᵥ (P ^ k *ᵥ v)) := by
    intro k v
    have h1 : star (s ^ k *ᵥ v) ⬝ᵥ (Q *ᵥ (s ^ k *ᵥ v)) = star v ⬝ᵥ (((s ^ k)ᴴ * Q * s ^ k) *ᵥ v) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1, hH, ← Matrix.mulVec_mulVec]
  have hinj : ∀ (k : ℕ) (v : Fin n → ℂ), v ≠ 0 → s ^ k *ᵥ v ≠ 0 := by
    intro k v core_arithmetic_eq_lem_15176 h0
    apply core_arithmetic_eq_lem_15176
    have h1 : s ^ (N * k - k) * s ^ k = 1 := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_mul_of_pos_left k hN), pow_mul, hsN, one_pow]
    rw [← Matrix.one_mulVec v, ← h1, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  set S : CoreArithmeticNs1920 n ℂ := ∑ k ∈ Finset.range N, P ^ k with h_step_hyp_43226
  have h_inj_hyp_204 : ∀ v : Fin n → ℂ, S *ᵥ v = 0 → v = 0 := by
    intro v core_arithmetic_eq_lem_15176
    by_contra abs_sum_le_lem_246
    have hsum : star v ⬝ᵥ (Q *ᵥ (S *ᵥ v)) =
        ∑ k ∈ Finset.range N, star (s ^ k *ᵥ v) ⬝ᵥ (Q *ᵥ (s ^ k *ᵥ v)) := by
      rw [h_step_hyp_43226, Matrix.sum_mulVec, Matrix.mulVec_sum, dotProduct_sum]
      exact Finset.sum_congr rfl fun k _ => (sumDef_264 k v).symm
    rw [core_arithmetic_eq_lem_15176, Matrix.mulVec_zero, dotProduct_zero] at hsum
    choose t ht h_step_hyp_8640 using fun k => matrix_lt_lem_76 h_supp_sum_mem_hyp_2 h_eq_hyp_6570 (s ^ k *ᵥ v) (hinj k v abs_sum_le_lem_246)
    have : (0 : ℂ) = ((∑ k ∈ Finset.range N, t k : ℝ) : ℂ) := by
      rw [hsum, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun k _ => h_step_hyp_8640 k
    have hpos : 0 < ∑ k ∈ Finset.range N, t k :=
      Finset.sum_pos (fun k _ => ht k) ⟨0, Finset.mem_range.2 hN⟩
    have := congrArg Complex.re this
    simp only [Complex.zero_re, Complex.ofReal_re] at this
    linarith
  have hPN : P ^ N = 1 := by
    rw [h_mem_hyp_1110, hsN, Matrix.mul_one, pow_mul, h_step_hyp_43690, one_pow]
  have h_eq_hyp_9550 : S * (P - 1) = 0 := by
    rw [h_step_hyp_43226, geom_sum_mul, hPN, sub_self]
  have hP1 : P = 1 := by
    have : Matrix.toLin' (P - 1) = 0 := by
      apply LinearMap.ext
      intro w
      rw [Matrix.toLin'_apply, LinearMap.zero_apply]
      apply h_inj_hyp_204
      rw [Matrix.mulVec_mulVec, h_eq_hyp_9550, Matrix.zero_mulVec]
    have h2 : P - 1 = 0 := Matrix.toLin'.injective (by rw [this, map_zero])
    exact sub_eq_zero.1 h2
  have : artin_galois_le_lem_2234 * P = artin_galois_le_lem_2234 := by rw [hP1, Matrix.mul_one]
  rw [h_step_hyp_50862, ← Matrix.mul_assoc, ← pow_succ', Nat.sub_add_cancel hN, h_step_hyp_43690, Matrix.one_mul] at this
  exact this.symm

end PureShimura.E7
