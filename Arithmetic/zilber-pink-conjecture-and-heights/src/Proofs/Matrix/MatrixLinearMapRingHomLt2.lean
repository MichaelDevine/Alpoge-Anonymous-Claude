import Mathlib
import Proofs.Galois.GaloisNumberFieldMatrix41

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.E7
open Matrix Complex ComplexConjugate

theorem complex_lt_lem_10 {n : ℕ} (M : aux_sym_5046 n ℝ) (hM : M.PosDef) (v : Fin n → ℂ) (aux_sym_6589 : v ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ star v ⬝ᵥ (Complex.ofRealHom.mapMatrix M *ᵥ v) = (t : ℂ) := by
  set a : Fin n → ℝ := fun i => (v i).re with ha
  set b : Fin n → ℝ := fun i => (v i).im with hb
  have hsym : ∀ i j, M j i = M i j := fun i j => by
    have := congrFun (congrFun hM.1 i) j
    simpa [Matrix.conjTranspose_apply] using this
  have e1 : star v ⬝ᵥ (Complex.ofRealHom.mapMatrix M *ᵥ v) =
      ∑ i, ∑ j, star (v i) * ((M i j : ℂ) * v j) := by
    simp [dotProduct, mulVec, Finset.mul_sum, RingHom.mapMatrix_apply]
  have h_step_42122 : ∀ i j, (star (v i) * ((M i j : ℂ) * v j)).re = M i j * (a i * a j + b i * b j) := by
    intro i j; simp [ha, hb, Complex.mul_re, Complex.mul_im]; ring
  have h_step_25334 : ∀ i j, (star (v i) * ((M i j : ℂ) * v j)).im = M i j * (a i * b j - b i * a j) := by
    intro i j; simp [ha, hb, Complex.mul_re, Complex.mul_im]; ring
  have aux_sym_8919 : a ⬝ᵥ (M *ᵥ a) + b ⬝ᵥ (M *ᵥ b) = ∑ i, ∑ j, M i j * (a i * a j + b i * b j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have aux_sym_6739 : ∑ i, ∑ j, M i j * (a i * b j - b i * a j) = 0 := by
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
    obtain ⟨i, hi⟩ := Function.ne_iff.1 aux_sym_6589
    by_cases hai : a = 0
    · have aux_sym_6026 : b ≠ 0 := by
        intro hbz
        apply hi
        apply Complex.ext
        · simpa [ha] using congrFun hai i
        · simpa [hb] using congrFun hbz i
      have := hM'.2 aux_sym_6026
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
  · rw [Complex.re_sum, Complex.ofReal_re, aux_sym_8919]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ => h_step_42122 i j
  · rw [Complex.im_sum, Complex.ofReal_im, ← aux_sym_6739]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.im_sum]
    exact Finset.sum_congr rfl fun j _ => h_step_25334 i j

theorem aux_lem_6681 : AuxNs2552 := by
  intro n L x hx s hK hA hc hfin
  obtain ⟨N, hN, hsN⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
  set A := ad L ℂ (aux_sym_135 x) with h_step_53407
  set h_step_18045 : aux_sym_5046 n ℝ := -(aux_sym_9261 L ℝ * (1 + (2 : ℝ) • ad L ℝ x ^ 2)) with h_step_26458
  have h_step_37700 : h_step_18045.PosDef := hx.2
  set Q : aux_sym_5046 n ℂ := Complex.ofRealHom.mapMatrix h_step_18045 with h_step_49587
  have h_step_48542 : Complex.ofRealHom.mapMatrix (aux_sym_9261 L ℝ) = aux_sym_9261 L ℂ := by
    ext i j; simp [aux_sym_9261, RingHom.mapMatrix_apply]
  have hac : Complex.ofRealHom.mapMatrix (ad L ℝ x) = A := by
    ext i j; simp [h_step_53407, ad, aux_sym_135, RingHom.mapMatrix_apply, Matrix.sum_apply]
  have hQ : Q = -(aux_sym_9261 L ℂ * (1 + (A ^ 2 + A ^ 2))) := by
    rw [h_step_49587, h_step_26458, two_smul]
    simp only [map_neg, map_mul, map_add, map_one, map_pow, h_step_48542, hac]
  have hX : Commute s (1 + (A ^ 2 + A ^ 2)) :=
    (Commute.one_right s).add_right ((hA.pow_right 2).add_right (hA.pow_right 2))
  have hinv : sᵀ * Q * s = Q := by
    rw [hQ]
    calc sᵀ * -(aux_sym_9261 L ℂ * (1 + (A ^ 2 + A ^ 2))) * s
        = -(sᵀ * aux_sym_9261 L ℂ * ((1 + (A ^ 2 + A ^ 2)) * s)) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(sᵀ * aux_sym_9261 L ℂ * (s * (1 + (A ^ 2 + A ^ 2)))) := by rw [hX.eq]
      _ = -((sᵀ * aux_sym_9261 L ℂ * s) * (1 + (A ^ 2 + A ^ 2))) := by simp only [Matrix.mul_assoc]
      _ = -(aux_sym_9261 L ℂ * (1 + (A ^ 2 + A ^ 2))) := by rw [hK]
  have aux_sym_5406 : ∀ k : ℕ, (s ^ k)ᵀ * Q * s ^ k = Q := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.transpose_mul]
      calc sᵀ * (s ^ k)ᵀ * Q * (s ^ k * s) = sᵀ * ((s ^ k)ᵀ * Q * s ^ k) * s := by
            simp only [Matrix.mul_assoc]
        _ = Q := by rw [ih, hinv]
  set C : aux_sym_5046 n ℂ →+* aux_sym_5046 n ℂ := (starRingEnd ℂ).mapMatrix with h_step_29206
  set aux_sym_6682 : aux_sym_5046 n ℂ := s.map star with aux_sym_8090
  have hCs : C s = aux_sym_6682 := by ext i j; simp [h_step_29206, aux_sym_8090, RingHom.mapMatrix_apply]
  have h_step_5702 : C Q = Q := by ext i j; simp [h_step_29206, h_step_49587, RingHom.mapMatrix_apply]
  have h_step_20556 : ∀ M : aux_sym_5046 n ℂ, C Mᵀ = (C M)ᵀ := fun M => by
    ext i j; simp [h_step_29206, RingHom.mapMatrix_apply]
  have h_step_11772 : ∀ k : ℕ, (aux_sym_6682 ^ k)ᵀ * Q * aux_sym_6682 ^ k = Q := by
    intro k
    have := congrArg C (aux_sym_5406 k)
    rwa [map_mul, map_mul, h_step_20556, map_pow, hCs, h_step_5702] at this
  have h_step_38593 : aux_sym_6682 ^ N = 1 := by rw [← hCs, ← map_pow, hsN, map_one]
  have hcomm : Commute aux_sym_6682 s := hc.symm
  have he : ∀ k : ℕ, (aux_sym_6682 ^ k)ᵀ * Q = Q * aux_sym_6682 ^ (k * (N - 1)) := by
    intro k
    have h1 : aux_sym_6682 ^ (k * N) = 1 := by rw [mul_comm, pow_mul, h_step_38593, one_pow]
    have h2 : aux_sym_6682 ^ k * aux_sym_6682 ^ (k * (N - 1)) = 1 := by
      rw [← pow_add, ← h1]
      congr 1
      obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    calc (aux_sym_6682 ^ k)ᵀ * Q = (aux_sym_6682 ^ k)ᵀ * Q * (aux_sym_6682 ^ k * aux_sym_6682 ^ (k * (N - 1))) := by rw [h2, Matrix.mul_one]
      _ = ((aux_sym_6682 ^ k)ᵀ * Q * aux_sym_6682 ^ k) * aux_sym_6682 ^ (k * (N - 1)) := by simp only [Matrix.mul_assoc]
      _ = Q * aux_sym_6682 ^ (k * (N - 1)) := by rw [h_step_11772]
  set P : aux_sym_5046 n ℂ := aux_sym_6682 ^ (N - 1) * s with h_step_45036
  have h_step_13890 : ∀ k : ℕ, P ^ k = aux_sym_6682 ^ (k * (N - 1)) * s ^ k := by
    intro k
    rw [h_step_45036, ((hcomm.pow_left (N - 1))).mul_pow, ← pow_mul, Nat.mul_comm (N - 1) k]
  have hH : ∀ k : ℕ, (s ^ k)ᴴ * Q * s ^ k = Q * P ^ k := by
    intro k
    have : (s ^ k)ᴴ = (aux_sym_6682 ^ k)ᵀ := by
      rw [← hCs, ← map_pow]
      ext i j; simp [h_step_29206, RingHom.mapMatrix_apply, Matrix.conjTranspose_apply]
    rw [this, he, h_step_13890, Matrix.mul_assoc]
  have aux_sym_4336 : ∀ (k : ℕ) (v : Fin n → ℂ),
      star (s ^ k *ᵥ v) ⬝ᵥ (Q *ᵥ (s ^ k *ᵥ v)) = star v ⬝ᵥ (Q *ᵥ (P ^ k *ᵥ v)) := by
    intro k v
    have h1 : star (s ^ k *ᵥ v) ⬝ᵥ (Q *ᵥ (s ^ k *ᵥ v)) = star v ⬝ᵥ (((s ^ k)ᴴ * Q * s ^ k) *ᵥ v) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1, hH, ← Matrix.mulVec_mulVec]
  have hinj : ∀ (k : ℕ) (v : Fin n → ℂ), v ≠ 0 → s ^ k *ᵥ v ≠ 0 := by
    intro k v aux_sym_6589 h0
    apply aux_sym_6589
    have h1 : s ^ (N * k - k) * s ^ k = 1 := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_mul_of_pos_left k hN), pow_mul, hsN, one_pow]
    rw [← Matrix.one_mulVec v, ← h1, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  set S : aux_sym_5046 n ℂ := ∑ k ∈ Finset.range N, P ^ k with h_step_38171
  have h_step_35122 : ∀ v : Fin n → ℂ, S *ᵥ v = 0 → v = 0 := by
    intro v aux_sym_6589
    by_contra aux_sym_10642
    have hsum : star v ⬝ᵥ (Q *ᵥ (S *ᵥ v)) =
        ∑ k ∈ Finset.range N, star (s ^ k *ᵥ v) ⬝ᵥ (Q *ᵥ (s ^ k *ᵥ v)) := by
      rw [h_step_38171, Matrix.sum_mulVec, Matrix.mulVec_sum, dotProduct_sum]
      exact Finset.sum_congr rfl fun k _ => (aux_sym_4336 k v).symm
    rw [aux_sym_6589, Matrix.mulVec_zero, dotProduct_zero] at hsum
    choose t ht h_step_7602 using fun k => complex_lt_lem_10 h_step_18045 h_step_37700 (s ^ k *ᵥ v) (hinj k v aux_sym_10642)
    have : (0 : ℂ) = ((∑ k ∈ Finset.range N, t k : ℝ) : ℂ) := by
      rw [hsum, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun k _ => h_step_7602 k
    have hpos : 0 < ∑ k ∈ Finset.range N, t k :=
      Finset.sum_pos (fun k _ => ht k) ⟨0, Finset.mem_range.2 hN⟩
    have := congrArg Complex.re this
    simp only [Complex.zero_re, Complex.ofReal_re] at this
    linarith
  have hPN : P ^ N = 1 := by
    rw [h_step_13890, hsN, Matrix.mul_one, pow_mul, h_step_38593, one_pow]
  have h_step_54523 : S * (P - 1) = 0 := by
    rw [h_step_38171, geom_sum_mul, hPN, sub_self]
  have hP1 : P = 1 := by
    have : Matrix.toLin' (P - 1) = 0 := by
      apply LinearMap.ext
      intro w
      rw [Matrix.toLin'_apply, LinearMap.zero_apply]
      apply h_step_35122
      rw [Matrix.mulVec_mulVec, h_step_54523, Matrix.zero_mulVec]
    have h2 : P - 1 = 0 := Matrix.toLin'.injective (by rw [this, map_zero])
    exact sub_eq_zero.1 h2
  have : aux_sym_6682 * P = aux_sym_6682 := by rw [hP1, Matrix.mul_one]
  rw [h_step_45036, ← Matrix.mul_assoc, ← pow_succ', Nat.sub_add_cancel hN, h_step_38593, Matrix.one_mul] at this
  exact this.symm

end aux_sym_6671.E7
