import Proofs.PolynomialRings.PureShimuraBoundsArtinGaloisNs818
import Proofs.PolynomialRings.ArtinGaloisNs2210CoreArithmeticLt
import Proofs.MatrixLinear.ArtinGaloisNs1516MatrixMatrix208

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1402.ArtinGaloisNs2428
open PureShimura PureShimura.PolynomialRingsNs280 Matrix PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.CoreArithmeticNs3740.U Submodule
open PureShimura.W (MatrixLinearReductionNs)
open scoped PureShimura.N.CoreArithmeticNs3758

def IsPolynomialRingsNeZeroPred10 (b : ℝ) (i : ℕ) {n : ℕ} (v : IsPolynomialRingsEqPred490 n ℝ) : Prop := ∀ k, |v k| ≤ b ^ i
section
variable {n i j : ℕ} {b : ℝ} {D : PolynomialRingsNs280}
theorem matrix_det_sum_eq_lem (l : (n : ℝ) ≤ b) {u v : IsPolynomialRingsEqPred490 n ℝ} (p : IsPolynomialRingsNeZeroPred10 b i u) (q : IsPolynomialRingsNeZeroPred10 b j v) : |u ⬝ᵥ v| ≤ b ^ (i + j + 1) :=
  have matrix_linear_eq_lem_4104 := n.cast_nonneg.trans l
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (b ^ (i + j)) fun k _ => by
    rw [abs_mul, pow_add]; exact mul_le_mul (p k) (q k) (abs_nonneg _) (pow_nonneg matrix_linear_eq_lem_4104 _)).trans (by
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ']; exact mul_le_mul_of_nonneg_right l (pow_nonneg matrix_linear_eq_lem_4104 _)))
theorem artin_galois_exists_lem_488 (l : (D.n : ℝ) ≤ b) (t : 2 ≤ b) (c : ∀ i j k, |(D.L.c i j k : ℝ)| ≤ b ^ 1) {x v : IsPolynomialRingsEqPred490 D.n ℝ} (p : IsPolynomialRingsNeZeroPred10 b 4 x) (q : IsPolynomialRingsNeZeroPred10 b 1 v) :
    𝐐[D, x] v v ≤ b ^ 24 := by
  have a : ∀ i, IsPolynomialRingsNeZeroPred10 b 6 (ad D.L ℝ x i) := fun i j => by
    have := matrix_det_sum_eq_lem l p (v := fun k => (D.L.c k i j : ℝ)) (j := 1) fun k => c k i j
    simpa [ad, Matrix.sum_apply, dotProduct] using this
  have k : ∀ i, IsPolynomialRingsNeZeroPred10 b 4 (matrix_linear_mem_lem_2370 D.L ℝ i) := fun i j => by
    have := matrix_det_sum_eq_lem l (u := fun _ => 1) (i := 0) (v := fun k => (fun m => (D.L.c i k m : ℝ)) ⬝ᵥ fun m => (D.L.c j m k : ℝ)) (j := 3)
      (fun _ => by simp) fun k => matrix_det_sum_eq_lem (i := 1) (j := 1) l (c i k) fun m => c j m k
    simpa [matrix_linear_mem_lem_2370, trace, mul_apply, dotProduct] using this
  have h : IsPolynomialRingsNeZeroPred10 b 15 (ad D.L ℝ x *ᵥ ad D.L ℝ x *ᵥ v) := fun i => matrix_det_sum_eq_lem (j := 8) l (a i) fun j => matrix_det_sum_eq_lem l (a j) q
  have w : IsPolynomialRingsNeZeroPred10 b 17 (matrixDef_210 D.L x *ᵥ v) := fun i => by
    rw [matrixDef_210, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, two_smul]
    exact (abs_add_le _ _).trans (core_arithmetic_eq_lem_14088 (i := 16) t ((q i).trans (computable_le_lem_16 t (by norm_num))) ((abs_add_le _ _).trans (core_arithmetic_eq_lem_14088 t (h i) (h i))))
  exact (neg_le_abs (v ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ matrixDef_210 D.L x *ᵥ v)).trans (matrix_det_sum_eq_lem (j := 22) l q fun i => matrix_det_sum_eq_lem l (k i) w)
end
variable {D : PolynomialRingsNs280} {b i j : ℕ} {x : IsPolynomialRingsEqPred490 D.n ℝ}
theorem diff_deriv_eq_lem {P : matrixLinearDef_768 D.n} (r : D.PolynomialRingsNs6 P (1 / b) x) (h : MatrixLinearReductionNs D (b ^ i) x) (matrix_linear_eq_lem_4104 : (0 : ℝ) < b) (m : IsPolynomialRingsEqPred490 D.n ℤ)
    (q : 𝐐[D, x] (card_iff_lem_18 (P.1 *ᵥ m)) (card_iff_lem_18 (P.1 *ᵥ m)) ≤ b ^ j) : IsPolynomialRingsNeZeroPred10 b (i + j + 2) (card_iff_lem_18 m) := fun k => by
  obtain ⟨-, χ, -, c0, c1, c2⟩ := r
  have e : ∀ m : IsPolynomialRingsEqPred490 D.n ℤ, card_iff_lem_18 m ⬝ᵥ ((artinGaloisDef_1108 ℝ P)ᵀ * D.exp_norm_exists_lem_6 x * artinGaloisDef_1108 ℝ P) *ᵥ card_iff_lem_18 m = card_iff_lem_18 (P.1 *ᵥ m) ⬝ᵥ D.exp_norm_exists_lem_6 x *ᵥ card_iff_lem_18 (P.1 *ᵥ m) := fun m => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, submodule_abs_exists_lem_46]
  have h1 := h.2 (P.1 *ᵥ Pi.single k 1) fun z => by
    have := congrArg (P⁻¹.1 *ᵥ ·) z
    simp only [mulVec_mulVec, P.inv_mul, one_mulVec, mulVec_zero] at this
    simpa using congrFun this k
  have h2 := (e (Pi.single k 1)).symm
  rw [show card_iff_lem_18 (Pi.single k 1 : IsPolynomialRingsEqPred490 D.n ℤ) = Pi.single k 1 from funext fun l => by simp [Pi.single_apply], mulVec_single_one (_ * _),
    single_dotProduct, one_mul] at h2
  replace h1 : (1 : ℝ) ≤ (b ^ i : ℕ) * _ := h1.trans_eq (congrArg _ h2)
  have h3 := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun l => χ l * card_iff_lem_18 m l ^ 2)
    (fun l _ => mul_nonneg (c0 l).le (sq_nonneg _)) (Finset.mem_univ k)) (one_div_pos.2 matrix_linear_eq_lem_4104).le).trans
      ((c2 (card_iff_lem_18 m)).trans ((e m).trans_le ((PureShimura.N.CoreArithmeticNs3758.ideal_eq_lem_78 x _ _).ge.trans q)))
  have h4 := (mul_le_mul_of_nonneg_left (le_abs_self _) (one_div_pos.2 matrix_linear_eq_lem_4104).le).trans (c1 k k)
  rw [one_div, inv_mul_le_iff₀ matrix_linear_eq_lem_4104] at h3 h4
  have h5 : |card_iff_lem_18 m k| ≤ card_iff_lem_18 m k ^ 2 := by rw [matrix_eq_lem_2058, ← sq_abs]; exact_mod_cast Int.le_self_sq |m k|
  have core_arithmetic_eq_lem_23628 := h1.trans (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _))
  rw [Nat.cast_pow] at core_arithmetic_eq_lem_23628
  calc _ ≤ 1 * card_iff_lem_18 m k ^ 2 := h5.trans_eq (one_mul _).symm
    _ ≤ b ^ i * (b * χ k) * card_iff_lem_18 m k ^ 2 := mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_23628 (sq_nonneg _)
    _ = b ^ i * b * (χ k * card_iff_lem_18 m k ^ 2) := by ring
    _ ≤ b ^ i * b * (b * b ^ j) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring
theorem PolynomialRingsStruct202 (r : IsArtinGaloisExistsPred506 D b) (l : D.n ≤ b) (t : (2 : ℝ) ≤ b) {ι : Type} (v : ι → IsPolynomialRingsEqPred490 D.n ℤ) (m : x ∈ D.X)
    (q : ∀ s, 𝐐[D, x] (card_iff_lem_18 (v s)) (card_iff_lem_18 (v s)) ≤ b ^ (j + 1)) (sp : x ∈ span ℝ (Set.range fun s => card_iff_lem_18 (v s))) :
    ∃ δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ s, IsPolynomialRingsNeZeroPred10 b (1 + ((j + 1) * b + (j + 1) + 2) + 1) (card_iff_lem_18 (δ.1 *ᵥ v s)) := by
  obtain ⟨δ, d, P, p, r⟩ := r x m
  have q' : ∀ s, 𝐐[D, arithmeticAction δ x] (card_iff_lem_18 (δ.1 *ᵥ v s)) (card_iff_lem_18 (δ.1 *ᵥ v s)) ≤ b ^ (j + 1) := fun s => by
    rw [submodule_abs_exists_lem_46]; exact (matrix_linear_exists_lem_320 (matrix_linear_eq_lem_4614 d).1 x _ _).trans_le (q s)
  have h : MatrixLinearReductionNs D (b ^ ((j + 1) * b)) (arithmeticAction δ x) := MatrixLinearNs1676.ArtinGaloisNs1516.IsConvexMeasureLePred100 (T := b ^ (j + 1)) l (t.trans (le_self_pow₀ (by linarith) j.succ_ne_zero)) r.1
    ((span_le (p := comap (artinGaloisDef_1108 ℝ δ).mulVecLin (span ℝ _))).2 (Set.range_subset_iff.2 fun s => subset_span
      (show artinGaloisDef_1108 ℝ δ *ᵥ card_iff_lem_18 (v s) ∈ MatrixLinearNs1676.ArtinGaloisNs1516.PolynomialRingsNs1906 D _ _ from submodule_abs_exists_lem_46 δ.1 (v s) ▸ ⟨matrix_linear_mem_lem_484 _, q' s⟩)) sp) (by rw [Nat.cast_pow, pow_mul])
  refine ⟨δ, d, fun s k => ?_⟩
  have e : δ.1 *ᵥ v s = P.1 *ᵥ P⁻¹.1 *ᵥ δ.1 *ᵥ v s := by rw [mulVec_mulVec _ P.1, P.mul_inv, one_mulVec]
  rw [e, submodule_abs_exists_lem_46]
  exact matrix_det_sum_eq_lem (Nat.cast_le.2 l) (u := artinGaloisDef_1108 ℝ P k) (fun i => show |((P.1 k i : ℤ) : ℝ)| ≤ b ^ 1 by
    rw [pow_one]; exact_mod_cast (p k i).1) (diff_deriv_eq_lem r h (by linarith) _ (e ▸ q' s))
theorem tensorKronecker {n M R : ℕ} (𝓜 : Set (IsPolynomialRingsEqPred490 n ℤ)) (h : ∀ m ∈ 𝓜, ∀ i, |m i| ≤ M) (l : n ≤ R) : ∃ a : Fin n → IsPolynomialRingsEqPred490 n ℤ,
    (∀ j i, |a j i| ≤ ((2 * (R * M) + 1) ^ 2 ^ R : ℕ)) ∧ (∀ j, ∀ m ∈ 𝓜, ∑ i, m i * submoduleDef_248 (a j) i = 0) ∧
      ∀ x : IsPolynomialRingsEqPred490 n ℚ, (∀ m ∈ 𝓜, ∑ i, m i * x i = 0) → ∃ c : IsPolynomialRingsEqPred490 n ℚ, x = ∑ j, c j • submoduleDef_248 (a j) := by
  obtain ⟨s, a, p, q, r⟩ := K.ArtinGaloisNs2210.card_eq_lem_12 𝓜 (C := 2 * (R * M) + 1) h (by
    have := Nat.mul_le_mul_right M l; rw [Fintype.card_fin]; omega) (by omega) R Finset.univ
    (fun j i => if j = i then 1 else 0) 1 (by simpa using l) fun j i => by split_ifs <;> simp
  rw [mul_one] at p
  refine ⟨fun j => if j ∈ s then a j else 0, fun j i => ?_, fun j m u => ?_, fun x u => ?_⟩
  · dsimp only
    split_ifs
    exacts [p j i, abs_zero.trans_le (Nat.cast_nonneg _)]
  · dsimp only
    split_ifs with k
    · simp only [submoduleDef_248]
      exact_mod_cast q j k m u
    · simp [submoduleDef_248]
  have : K.ArtinGaloisNs2210.IsCoreArithmeticLtPred24 Finset.univ (fun j i => if j = i then 1 else 0) x = x := funext fun i => by simp [K.ArtinGaloisNs2210.IsCoreArithmeticLtPred24]
  obtain ⟨c, e⟩ := r x (by rw [this]; exact u)
  refine ⟨c, (e.trans this).symm.trans (funext fun i => ?_)⟩
  simp [K.ArtinGaloisNs2210.IsCoreArithmeticLtPred24, submoduleDef_248, Finset.sum_apply, ite_apply]

end PureShimuraBounds.PolynomialRingsNs1402.ArtinGaloisNs2428
