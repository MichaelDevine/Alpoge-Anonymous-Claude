import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
import Proofs.PolynomialRings.ArtinGaloisNs2226PolynomialRingsEq
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisMem
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisIff
import Proofs.ArtinGalois.ConeConvexMeasureNs108

noncomputable section

namespace Arithmetic2.MilnorWood.Cone

open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs966
open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs966

namespace MatrixLinearNs864

section
variable {K Ω : Type} [Field K] [Field Ω]

theorem tensor_liouville_eq_zero_lem_2 {O : ValuationSubring Ω} {x : Ω} (hx : x ≠ 0) (h1 : x ∈ O) (h2 : x⁻¹ ∈ O) :
    O.valuation x = 1 := by
  have a := (O.valuation_le_one_iff x).2 h1
  have b := (O.valuation_le_one_iff _).2 h2
  refine le_antisymm a ?_
  calc (1 : O.ValueGroup) = O.valuation (x * x⁻¹) := by rw [mul_inv_cancel₀ hx, map_one]
    _ = O.valuation x * O.valuation x⁻¹ := map_mul _ _ _
    _ ≤ O.valuation x * 1 := mul_le_mul_right b _
    _ = O.valuation x := mul_one _

theorem matrix_linear_ne_zero_of_val_lem_6 {O : ValuationSubring Ω} {x : Ω} (h : O.valuation x = 1) :
    x ≠ 0 ∧ x ∈ O ∧ x⁻¹ ∈ O := by
  refine ⟨?_, (O.valuation_le_one_iff x).1 h.le, (O.valuation_le_one_iff _).1 ?_⟩
  · rintro rfl
    simp at h
  · rw [map_inv₀, h, inv_one]

theorem sum_eq_lem_64 [CharZero Ω] {ι : Type} (s : Finset ι) (D : ι → Derivation ℚ Ω Ω) (x : Ω) :
    (∑ k ∈ s, D k) x = ∑ k ∈ s, D k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, Derivation.add_apply, ih]

theorem artin_galois_exists_lem_222 (O : ValuationSubring Ω) (f : K →+* Ω) {w : Ω} (hw : O.valuation w = 1)
    (P : Polynomial K) {M : O.ValueGroup} (hM : ∀ i, O.valuation (f (P.coeff i)) ≤ M) :
    O.valuation (P.eval₂ f w) ≤ M := by
  simp only [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow, hw, one_pow, mul_one]
  exact hM i

theorem val_le_of_poly_coeff_lem [CharZero Ω] (O : ValuationSubring Ω) (f : K →+* Ω) {w : Ω}
    (hw : O.valuation w = 1)
    (D : Derivation ℚ Ω Ω) {c : Ω} (hc : O.valuation c ≤ 1) (hD : D w = c * w)
    (P : Polynomial K) {M : O.ValueGroup} (hM : ∀ i, O.valuation (f (P.coeff i)) ≤ M)
    (hM' : ∀ i, O.valuation (D (f (P.coeff i))) ≤ M) :
    O.valuation (D (P.eval₂ f w)) ≤ M := by
  simp only [Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow, hD]
  refine Valuation.map_add_le _ ?_ ?_
  · have hi : O.valuation (i : Ω) ≤ 1 := (O.valuation_le_one_iff _).2 (natCast_mem O i)
    have h1 : O.valuation (i • w ^ (i - 1) • (c * w)) ≤ 1 := by
      rw [nsmul_eq_mul, smul_eq_mul, map_mul, map_mul, map_mul, map_pow, hw, one_pow, one_mul,
        mul_one]
      exact mul_le_one' hi hc
    rw [smul_eq_mul, map_mul]
    calc _ ≤ O.valuation (f (P.coeff i)) * 1 := mul_le_mul_right h1 _
      _ ≤ M := by rw [mul_one]; exact hM i
  · rw [smul_eq_mul, map_mul, map_pow, hw, one_pow, one_mul]
    exact hM' i

theorem witt_subspace_prop_lem_2 {O : ValuationSubring Ω} {z : Ω} (hz : z ≠ 0) {A B : O.ValueGroup}
    (h : O.valuation z * A ≤ O.valuation z * B) : A ≤ B := by
  have core_arithmetic_eq_lem_15176 : O.valuation z ≠ 0 := (Valuation.ne_zero_iff _).2 hz
  have := mul_le_mul_right h (O.valuation z)⁻¹
  rwa [inv_mul_cancel_left₀ core_arithmetic_eq_lem_15176, inv_mul_cancel_left₀ core_arithmetic_eq_lem_15176] at this

theorem matrix_linear_eq_lem_978 [CharZero Ω] (D : Derivation ℚ Ω Ω) {y z : Ω} (hz : z ≠ 0) :
    z * D (y / z) = D y - y / z * D z := by
  obtain ⟨q, rfl⟩ : ∃ q, y = q * z := ⟨y / z, by rw [div_mul_cancel₀ _ hz]⟩
  rw [mul_div_assoc, div_self hz, mul_one, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

theorem matrix_linear_le_lem_744 [CharZero Ω] (O : ValuationSubring Ω) (D : Derivation ℚ Ω Ω) {y z : Ω} (hz : z ≠ 0)
    (hy : O.valuation (D y) ≤ O.valuation y) (hz' : O.valuation (D z) ≤ O.valuation z) :
    O.valuation (D (y / z)) ≤ O.valuation (y / z) := by
  have h_eq_hyp_3178 : O.valuation y = O.valuation (y / z) * O.valuation z := by
    rw [← map_mul, div_mul_cancel₀ _ hz]
  refine witt_subspace_prop_lem_2 hz ?_
  rw [← map_mul, matrix_linear_eq_lem_978 D hz, mul_comm (O.valuation z), ← h_eq_hyp_3178]
  refine Valuation.map_sub_le _ hy ?_
  rw [map_mul, h_eq_hyp_3178]
  exact mul_le_mul_right hz' _

theorem val_le_lem_30 [CharZero Ω] (O : ValuationSubring Ω) (D : Derivation ℚ Ω Ω) {y z : Ω}
    (hz : z ≠ 0)
    (h_step_hyp_30824 : O.valuation z = 1) (hyz : O.valuation (y / z) ≤ 1)
    (hy : O.valuation (D y) ≤ 1) (hz' : O.valuation (D z) ≤ 1) :
    O.valuation (D (y / z)) ≤ 1 := by
  have : O.valuation (z * D (y / z)) ≤ 1 := by
    rw [matrix_linear_eq_lem_978 D hz]
    refine Valuation.map_sub_le _ hy ?_
    rw [map_mul]
    exact mul_le_one' hyz hz'
  rwa [map_mul, h_step_hyp_30824, one_mul] at this

theorem poly_eq_lem_206 (f : K →+* Ω) (w : Ω) {ξ : Ω}
    (h : ξ ∈ Subfield.closure (insert w (Set.range f))) :
    ∃ P Q : Polynomial K, ξ = P.eval₂ f w / Q.eval₂ f w := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 h
  have hle : Subring.closure (insert w (Set.range f)) ≤ (Polynomial.eval₂RingHom f w).range := by
    rw [Subring.closure_le]
    rintro x (rfl | ⟨c, rfl⟩)
    · exact ⟨Polynomial.X, by simp⟩
    · exact ⟨Polynomial.C c, by simp⟩
  obtain ⟨P, rfl⟩ := hle hy
  obtain ⟨Q, rfl⟩ := hle hz
  exact ⟨P, Q, rfl⟩

theorem det_card_le_of_matrix_lem (O : ValuationSubring Ω) {m : ℕ} (M : Matrix (Fin m) (Fin m) Ω)
    (h : ∀ i j, O.valuation (M i j) ≤ 1) : O.valuation M.det ≤ 1 := by
  rw [O.valuation_le_one_iff]
  let M' : Matrix (Fin m) (Fin m) O := fun i j => ⟨M i j, (O.valuation_le_one_iff _).1 (h i j)⟩
  have hM : M = O.subtype.mapMatrix M' := by ext i j; rfl
  rw [hM, ← RingHom.map_det]
  exact (M'.det).2

theorem log_le_lem_222 [CharZero Ω] (O : ValuationSubring Ω) (f : K →+* Ω) {w : Ω}
    (hw : O.valuation w = 1)
    (hg : ∀ (P : Polynomial K) i, O.valuation (f (P.coeff i)) ≤ O.valuation (P.eval₂ f w))
    (D : Derivation ℚ Ω Ω) {c : Ω} (hc : O.valuation c ≤ 1) (hD : D w = c * w)
    (hf : ∀ y, O.valuation (D (f y)) ≤ O.valuation (f y))
    {ξ : Ω} (hξ : ξ ∈ Subfield.closure (insert w (Set.range f))) :
    O.valuation (D ξ / ξ) ≤ 1 := by
  obtain ⟨P, Q, rfl⟩ := poly_eq_lem_206 f w hξ
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ P : Polynomial K, O.valuation (D (P.eval₂ f w)) ≤ O.valuation (P.eval₂ f w) :=
    fun P => val_le_of_poly_coeff_lem O f hw D hc hD P (hg P) fun i => (hf _).trans (hg P i)
  by_cases hQ : Q.eval₂ f w = 0
  · simp [hQ]
  have := matrix_linear_le_lem_744 O D hQ (matrix_linear_eq_of_mvpoly_poly_lem_444 P) (matrix_linear_eq_of_mvpoly_poly_lem_444 Q)
  set ξ := P.eval₂ f w / Q.eval₂ f w
  rw [map_div₀]
  by_cases h0 : O.valuation ξ = 0
  · rw [h0, div_zero]
    exact zero_le
  · calc O.valuation (D ξ) / O.valuation ξ ≤ O.valuation ξ / O.valuation ξ := by
          simp only [div_eq_mul_inv]
          exact mul_le_mul_left this _
      _ = 1 := div_self h0

theorem tensor_liouville_le_lem_148 [CharZero Ω] (O : ValuationSubring Ω) (f : K →+* Ω) {w : Ω}
    (hw : O.valuation w = 1)
    (hg : ∀ (P : Polynomial K) i, O.valuation (f (P.coeff i)) ≤ O.valuation (P.eval₂ f w))
    (D : Derivation ℚ Ω Ω) {c : Ω} (hc : O.valuation c ≤ 1) (hD : D w = c * w)
    (hf : ∀ y, O.valuation (f y) ≤ 1 → O.valuation (D (f y)) ≤ 1)
    {ξ : Ω} (hξ : ξ ∈ Subfield.closure (insert w (Set.range f))) (h1 : O.valuation ξ = 1) :
    O.valuation (D ξ / ξ) ≤ 1 := by
  obtain ⟨P, Q, rfl⟩ := poly_eq_lem_206 f w hξ
  have hQ : Q.eval₂ f w ≠ 0 := by
    intro h
    rw [h, div_zero, map_zero] at h1
    exact zero_ne_one h1
  have h_ne_zero_hyp_604 : Q ≠ 0 := by
    rintro rfl
    exact hQ (Polynomial.eval₂_zero _ _)
  obtain ⟨k, hk, hmax⟩ := Q.support.exists_max_image (fun i => O.valuation (f (Q.coeff i)))
    (Polynomial.nonempty_support_iff.2 h_ne_zero_hyp_604)
  have hd : Q.coeff k ≠ 0 := Polynomial.mem_support_iff.1 hk
  have hfd : f (Q.coeff k) ≠ 0 := (map_ne_zero f).2 hd
  have h_eq_hyp_6104 : O.valuation (f (Q.coeff k)) ≠ 0 := (Valuation.ne_zero_iff _).2 hfd
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ S : Polynomial K, (Polynomial.C (Q.coeff k)⁻¹ * S).eval₂ f w =
      (f (Q.coeff k))⁻¹ * S.eval₂ f w := by
    intro S
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, map_inv₀]
  have h_step_hyp_30254 : P.eval₂ f w / Q.eval₂ f w = (Polynomial.C (Q.coeff k)⁻¹ * P).eval₂ f w /
      (Polynomial.C (Q.coeff k)⁻¹ * Q).eval₂ f w := by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12, matrix_linear_eq_of_mvpoly_poly_lem_12, mul_div_mul_left _ _ (inv_ne_zero hfd)]
  rw [h_step_hyp_30254] at h1 ⊢
  have matrix_linear_eq_lem_12664 : ∀ i, O.valuation (f ((Polynomial.C (Q.coeff k)⁻¹ * Q).coeff i)) ≤ 1 := by
    intro i
    rw [Polynomial.coeff_C_mul, map_mul, map_mul, map_inv₀, map_inv₀]
    by_cases hi : i ∈ Q.support
    · calc _ ≤ (O.valuation (f (Q.coeff k)))⁻¹ * O.valuation (f (Q.coeff k)) :=
            mul_le_mul_right (hmax i hi) _
        _ = 1 := inv_mul_cancel₀ h_eq_hyp_6104
    · rw [Polynomial.notMem_support_iff.1 hi, map_zero, map_zero, mul_zero]
      exact zero_le
  have h_step_hyp_9322 : O.valuation ((Polynomial.C (Q.coeff k)⁻¹ * Q).eval₂ f w) = 1 := by
    refine le_antisymm (artin_galois_exists_lem_222 O f hw _ matrix_linear_eq_lem_12664) ?_
    have := hg (Polynomial.C (Q.coeff k)⁻¹ * Q) k
    rwa [Polynomial.coeff_C_mul, inv_mul_cancel₀ hd, map_one, map_one] at this
  have h_step_hyp_37808 : (Polynomial.C (Q.coeff k)⁻¹ * Q).eval₂ f w ≠ 0 := by
    intro h
    rw [h, map_zero] at h_step_hyp_9322
    exact zero_ne_one h_step_hyp_9322
  have hP1 : O.valuation ((Polynomial.C (Q.coeff k)⁻¹ * P).eval₂ f w) = 1 := by
    rw [← div_mul_cancel₀ ((Polynomial.C (Q.coeff k)⁻¹ * P).eval₂ f w) h_step_hyp_37808, map_mul, h1, h_step_hyp_9322,
      one_mul]
  have hPc : ∀ i, O.valuation (f ((Polynomial.C (Q.coeff k)⁻¹ * P).coeff i)) ≤ 1 :=
    fun i => hP1 ▸ hg _ i
  have h_eq_hyp_7458 := val_le_of_poly_coeff_lem O f hw D hc hD _ hPc fun i => hf _ (hPc i)
  have h_submodule_eq_hyp_14 := val_le_of_poly_coeff_lem O f hw D hc hD _ matrix_linear_eq_lem_12664 fun i => hf _ (matrix_linear_eq_lem_12664 i)
  rw [map_div₀, h1, div_one]
  exact val_le_lem_30 O D h_step_hyp_37808 h_step_hyp_9322 h1.le h_eq_hyp_7458 h_submodule_eq_hyp_14

end

section
variable {n : ℕ} {X Y : CoreArithmeticNs2252 n} (ι : Y.K →+* X.K) (R : ConvexMeasureNs108 X) (a : X.K)

abbrev IsCoreArithmeticEqPred10 : Y.K →+* R.Ω := (algebraMap X.K R.Ω).comp ι

def IsWittProdEqZeroPred (k : Fin n) : R.Ω := algebraMap X.K R.Ω (X.D k a / a)

def matrixDef_10 (c : Matrix (Fin n) (Fin n) Y.K) : Fin (n + 1) → Derivation ℚ R.Ω R.Ω :=
  Fin.cons (α := fun _ => Derivation ℚ R.Ω R.Ω) (R.D 0) fun j =>
    ∑ k, IsCoreArithmeticEqPred10 ι R (c j k) • (R.D k.succ - IsWittProdEqZeroPred R a k • R.D 0)

def change (c : Matrix (Fin n) (Fin n) Y.K) : Matrix (Fin (n + 1)) (Fin (n + 1)) R.Ω :=
  Matrix.of (Fin.cons (α := fun _ => Fin (n + 1) → R.Ω) (Fin.cons (α := fun _ => R.Ω) 1 0)
    fun j => Fin.cons (α := fun _ => R.Ω) (-∑ k, IsCoreArithmeticEqPred10 ι R (c j k) * IsWittProdEqZeroPred R a k)
      fun k => IsCoreArithmeticEqPred10 ι R (c j k))

theorem sum_eq_of_matrix_lem_32 (c : Matrix (Fin n) (Fin n) Y.K) (j : Fin n) (x : R.Ω) :
    matrixDef_10 ι R a c j.succ x = ∑ k, IsCoreArithmeticEqPred10 ι R (c j k) * (R.D k.succ x - IsWittProdEqZeroPred R a k * R.D 0 x) := by
  simp only [matrixDef_10, Fin.cons_succ, sum_eq_lem_64, Derivation.smul_apply, Derivation.sub_apply,
    smul_eq_mul]

theorem matrix_det_eq_lem_258 (c : Matrix (Fin n) (Fin n) Y.K) : (change ι R a c).det = IsCoreArithmeticEqPred10 ι R c.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, RingHom.map_det]
  simp [change, Matrix.submatrix, RingHom.mapMatrix_apply, Matrix.map]

theorem matrix_eq_lem_2676 (c : Matrix (Fin n) (Fin n) Y.K) (ξ : Fin (n + 1) → R.Ω) :
    (Matrix.of fun i l => matrixDef_10 ι R a c i (ξ l) / ξ l) =
      change ι R a c * Matrix.of fun i l => R.D i (ξ l) / ξ l := by
  ext i l
  induction i using Fin.cases with
  | zero => simp [Matrix.mul_apply, Fin.sum_univ_succ, change, matrixDef_10]
  | succ j =>
    rw [Matrix.of_apply, sum_eq_of_matrix_lem_32, Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [change, Matrix.of_apply, Fin.cons_succ, Fin.cons_zero]
    rw [Finset.sum_div, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

theorem det_eq_of_matrix_lem_54 (c : Matrix (Fin n) (Fin n) Y.K) (ξ : Fin (n + 1) → R.Ω) :
    matrixLinearDef_1496 (matrixDef_10 ι R a c) ξ = IsCoreArithmeticEqPred10 ι R c.det * matrixLinearDef_1496 R.D ξ := by
  unfold matrixLinearDef_1496
  rw [matrix_eq_lem_2676, Matrix.det_mul, matrix_det_eq_lem_258]

theorem sum_exists_lem_8 (F : Derivation ℚ Y.K Y.K) (y : Y.K) : F y = ∑ k, Y.D.repr F k * Y.D k y := by
  conv_lhs => rw [← Y.D.sum_repr F]
  rw [sum_eq_lem_64]
  simp [Derivation.smul_apply]

def coeffDef_2 (E : Fin n → Derivation ℚ Y.K Y.K) : Matrix (Fin n) (Fin n) Y.K :=
  Matrix.of fun j k => Y.D.repr (E j) k

theorem det_eq_lem_218 (E : Fin n → Derivation ℚ Y.K Y.K) (v : Fin n → Y.K) :
    matrixLinearDef_1496 E v = (coeffDef_2 E).det * matrixLinearDef_1496 Y.D v := by
  unfold matrixLinearDef_1496
  rw [← Matrix.det_mul]
  congr 1
  ext j i
  simp [Matrix.mul_apply, coeffDef_2, sum_exists_lem_8 (E j), Finset.sum_div, mul_div_assoc]

end

end MatrixLinearNs864

theorem MatrixLinearNs864 : IsArtinGaloisEqPred1472 := by
  intro hML core_arithmetic_eq_lem_21894 n X Y ι R a O hτ ha hG log_height_le_lem_26
  have hD : ∀ k y, ι (Y.D k y) = X.D k (ι y) := ((hML n X).1 Y ι hτ).1
  obtain ⟨hw1, h_step_hyp_43754⟩ := hG
  have matrix_linear_dvd_of_ideal_prime_lem : ∀ (P : Polynomial Y.K) i, O.valuation (MatrixLinearNs864.IsCoreArithmeticEqPred10 ι R (P.coeff i)) ≤
      O.valuation (P.eval₂ (MatrixLinearNs864.IsCoreArithmeticEqPred10 ι R) (R.u * algebraMap X.K R.Ω a)) := by
    intro P i
    have := h_step_hyp_43754 (P.map ι) i
    rwa [Polynomial.coeff_map, Polynomial.aeval_def, Polynomial.eval₂_map] at this
  have e0 : ∀ x : X.K, R.D 0 (algebraMap X.K R.Ω x) = 0 := R.euler.2
  have e1 : ∀ (k : Fin n) (x : X.K),
      R.D k.succ (algebraMap X.K R.Ω x) = algebraMap X.K R.Ω (X.D k x) :=
    fun k => (R.extend k).2
  have hw0 : R.D 0 (R.u * algebraMap X.K R.Ω a) = 1 * (R.u * algebraMap X.K R.Ω a) := by
    rw [Derivation.leibniz, e0, R.euler.1, smul_eq_mul, smul_eq_mul]
    ring
  have hws : ∀ (c : Matrix (Fin n) (Fin n) Y.K) (j : Fin n),
      MatrixLinearNs864.matrixDef_10 ι R a c j.succ (R.u * algebraMap X.K R.Ω a) =
        0 * (R.u * algebraMap X.K R.Ω a) := by
    intro c j
    rw [MatrixLinearNs864.sum_eq_of_matrix_lem_32, zero_mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk : MatrixLinearNs864.IsWittProdEqZeroPred R a k * algebraMap X.K R.Ω a =
        algebraMap X.K R.Ω (X.D k a) := by
      rw [MatrixLinearNs864.IsWittProdEqZeroPred, ← map_mul, div_mul_cancel₀ _ ha]
    rw [Derivation.leibniz, Derivation.leibniz, e0, e1, (R.extend k).1, R.euler.1, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    linear_combination (-(MatrixLinearNs864.IsCoreArithmeticEqPred10 ι R (c j k) * R.u)) * hk
  have core_arithmetic_eq_zero_lem_46 : ∀ y, R.D 0 (MatrixLinearNs864.IsCoreArithmeticEqPred10 ι R y) = 0 := fun y => e0 (ι y)
  have matrix_eq_lem_1888 : ∀ (c : Matrix (Fin n) (Fin n) Y.K) (j : Fin n) (y : Y.K),
      MatrixLinearNs864.matrixDef_10 ι R a c j.succ (MatrixLinearNs864.IsCoreArithmeticEqPred10 ι R y) =
        MatrixLinearNs864.IsCoreArithmeticEqPred10 ι R (∑ k, c j k * Y.D k y) := by
    intro c j y
    rw [MatrixLinearNs864.sum_eq_of_matrix_lem_32, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [core_arithmetic_eq_zero_lem_46, mul_zero, sub_zero, map_mul]
    simp only [MatrixLinearNs864.IsCoreArithmeticEqPred10, RingHom.comp_apply, e1, hD]
  obtain ⟨⟨E, u, h_step_hyp_57612, hE⟩, ⟨E', u', h_step_hyp_32250, hu', h_exp_le_hyp_114⟩⟩ := core_arithmetic_eq_lem_21894 n Y _ log_height_le_lem_26
  have h_closed_hyp_24 : ∀ (F : Fin n → Derivation ℚ Y.K Y.K) (j : Fin n) (y : Y.K),
      ∑ k, MatrixLinearNs864.coeffDef_2 F j k * Y.D k y = F j y := by
    intro F j y
    rw [MatrixLinearNs864.sum_exists_lem_8 (F j) y]
    rfl
  have key : ∀ (c : Matrix (Fin n) (Fin n) Y.K) (v : Fin n → Y.K) (ξ : Fin (n + 1) → R.Ω),
      c.det * matrixLinearDef_1496 Y.D v = 1 →
      (∀ i l, O.valuation (MatrixLinearNs864.matrixDef_10 ι R a c i (ξ l) / ξ l) ≤ 1) →
      O.valuation (matrixLinearDef_1496 R.D ξ) ≤
        O.valuation (algebraMap X.K R.Ω (ι (matrixLinearDef_1496 Y.D v))) := by
    intro c v ξ hc h_step_hyp_1538
    have h1 := MatrixLinearNs864.det_eq_of_matrix_lem_54 ι R a c ξ
    have h2 : matrixLinearDef_1496 R.D ξ = MatrixLinearNs864.IsCoreArithmeticEqPred10 ι R (matrixLinearDef_1496 Y.D v) *
        matrixLinearDef_1496 (MatrixLinearNs864.matrixDef_10 ι R a c) ξ := by
      rw [h1, ← mul_assoc, ← map_mul, mul_comm (matrixLinearDef_1496 Y.D v), hc, map_one, one_mul]
    have h3 : O.valuation (matrixLinearDef_1496 (MatrixLinearNs864.matrixDef_10 ι R a c) ξ) ≤ 1 := by
      unfold matrixLinearDef_1496
      exact MatrixLinearNs864.det_card_le_of_matrix_lem O _ fun i l => h_step_hyp_1538 i l
    rw [h2, map_mul]
    calc _ ≤ O.valuation (MatrixLinearNs864.IsCoreArithmeticEqPred10 ι R (matrixLinearDef_1496 Y.D v)) * 1 :=
          mul_le_mul_right h3 _
      _ = _ := mul_one _
  refine ⟨u, u', fun i => ?_, fun ξ hξ => ⟨?_, fun h1 => ?_⟩⟩
  · obtain ⟨h0, hm, hinv⟩ := MatrixLinearNs864.matrix_linear_ne_zero_of_val_lem_6 (hu' i)
    refine MatrixLinearNs864.tensor_liouville_eq_zero_lem_2 ((map_ne_zero (MatrixLinearNs864.IsCoreArithmeticEqPred10 ι R)).2 h0)
      (ValuationSubring.mem_comap.1 hm) ?_
    have := ValuationSubring.mem_comap.1 hinv
    rwa [map_inv₀] at this
  · refine key (MatrixLinearNs864.coeffDef_2 E) u ξ ?_ fun i l => ?_
    · rw [← MatrixLinearNs864.det_eq_lem_218, h_step_hyp_57612]
    induction i using Fin.cases with
    | zero =>
      refine MatrixLinearNs864.log_le_lem_222 O _ hw1 matrix_linear_dvd_of_ideal_prime_lem (R.D 0) (c := 1) (by simp) hw0 (fun y => ?_)
        (hξ l)
      rw [core_arithmetic_eq_zero_lem_46, map_zero]
      exact zero_le
    | succ j =>
      refine MatrixLinearNs864.log_le_lem_222 O _ hw1 matrix_linear_dvd_of_ideal_prime_lem _ (c := 0) (by simp) (hws _ j) (fun y => ?_)
        (hξ l)
      rw [matrix_eq_lem_1888, h_closed_hyp_24]
      by_cases hy : y = 0
      · simp [hy]
      have h := (O.valuation_le_one_iff _).2 (ValuationSubring.mem_comap.1 (hE j y))
      rw [map_div₀, map_div₀] at h
      have core_arithmetic_eq_lem_15176 : O.valuation (MatrixLinearNs864.IsCoreArithmeticEqPred10 ι R y) ≠ 0 :=
        (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hy)
      calc _ = O.valuation (MatrixLinearNs864.IsCoreArithmeticEqPred10 ι R (E j y)) /
              O.valuation (MatrixLinearNs864.IsCoreArithmeticEqPred10 ι R y) * O.valuation (MatrixLinearNs864.IsCoreArithmeticEqPred10 ι R y) :=
            (div_mul_cancel₀ _ core_arithmetic_eq_lem_15176).symm
        _ ≤ 1 * O.valuation (MatrixLinearNs864.IsCoreArithmeticEqPred10 ι R y) := mul_le_mul_left h _
        _ = _ := one_mul _
  · refine key (MatrixLinearNs864.coeffDef_2 E') u' ξ ?_ fun i l => ?_
    · rw [← MatrixLinearNs864.det_eq_lem_218, h_step_hyp_32250]
    induction i using Fin.cases with
    | zero =>
      refine MatrixLinearNs864.tensor_liouville_le_lem_148 O _ hw1 matrix_linear_dvd_of_ideal_prime_lem (R.D 0) (c := 1) (by simp) hw0
        (fun y _ => ?_) (hξ l) (h1 l)
      rw [core_arithmetic_eq_zero_lem_46, map_zero]
      exact zero_le
    | succ j =>
      refine MatrixLinearNs864.tensor_liouville_le_lem_148 O _ hw1 matrix_linear_dvd_of_ideal_prime_lem _ (c := 0) (by simp) (hws _ j)
        (fun y hy => ?_) (hξ l) (h1 l)
      rw [matrix_eq_lem_1888, h_closed_hyp_24]
      have hm : y ∈ O.comap (MatrixLinearNs864.IsCoreArithmeticEqPred10 ι R) :=
        ValuationSubring.mem_comap.2 ((O.valuation_le_one_iff _).1 hy)
      exact (O.valuation_le_one_iff _).2 (ValuationSubring.mem_comap.1 (h_exp_le_hyp_114 j y hm))

end Arithmetic2.MilnorWood.Cone
