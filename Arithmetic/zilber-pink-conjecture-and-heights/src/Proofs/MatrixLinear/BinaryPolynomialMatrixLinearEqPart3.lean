import Mathlib
import Proofs.MatrixLinear.BinaryPolynomialCoreArithmeticNs226

set_option autoImplicit false

noncomputable section
namespace PureShimura.BinaryPolynomial
open Matrix

section
variable {n : ℕ} (L : MatrixMatrixSumStruct n)

theorem matrix_linear_eq_lem_2686 (R : Type) [CommRing R] (i j : Fin n) :
    trace ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)) =
      (((L.c i * L.c j).trace : ℤ) : R) := by
  simp [Matrix.trace, Matrix.mul_apply]

theorem matrix_linear_eq_lem_1860 (R : Type) [CommRing R] (x : IsPolynomialRingsEqPred490 n R) (k : Fin n) :
    (matrix_linear_mem_lem_2370 L R *ᵥ x) k = trace ((L.c k).map (Int.cast : ℤ → R) * ad L R x) := by
  have : ad L R x = ∑ j, x j • (L.c j).map (Int.cast : ℤ → R) := rfl
  rw [this, Finset.mul_sum, Matrix.trace_sum]
  simp only [mulVec, dotProduct, matrix_linear_mem_lem_2370, Matrix.of_apply, Matrix.mul_smul, Matrix.trace_smul, matrix_linear_eq_lem_2686, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem matrix_linear_eq_lem_6228 (R : Type) [CommRing R] (x y : IsPolynomialRingsEqPred490 n R) :
    x ⬝ᵥ matrix_linear_mem_lem_2370 L R *ᵥ y = trace (ad L R x * ad L R y) := by
  have : ad L R x = ∑ k, x k • (L.c k).map (Int.cast : ℤ → R) := rfl
  rw [this, Finset.sum_mul, Matrix.trace_sum]
  simp only [dotProduct, matrix_linear_eq_lem_1860, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

theorem det_ne_zero_lem_98 (R : Type) [CommRing R] : matrix_linear_mem_lem_2370 L R = (matrix_linear_mem_lem_2370 L ℤ).map (Int.castRingHom R) := by
  ext i j; simp [matrix_linear_mem_lem_2370]

theorem det_ne_zero_lem_20 (J : IsPolynomialRingsEqPred490 n ℝ) (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L) : (matrix_linear_mem_lem_2370 L ℤ).det ≠ 0 := by
  intro h0
  have h1 : (matrix_linear_mem_lem_2370 L ℝ).det = 0 := by
    rw [det_ne_zero_lem_98, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  have h2 := matrix_eq_zero_lem_168.2.det_pos
  rw [det_neg, det_mul, h1] at h2
  simp at h2

theorem matrix_det_ne_zero_lem_14 (hdk : (matrix_linear_mem_lem_2370 L ℤ).det ≠ 0) : (matrix_linear_mem_lem_2370 L ℂ).det = ((matrix_linear_mem_lem_2370 L ℤ).det : ℂ) := by
  rw [det_ne_zero_lem_98, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; simp

theorem det_ne_zero_lem_46 (hdk : (matrix_linear_mem_lem_2370 L ℤ).det ≠ 0) (x : IsPolynomialRingsEqPred490 n ℂ) (hx : ad L ℂ x = 0) : x = 0 := by
  have hk : (matrix_linear_mem_lem_2370 L ℂ).det ≠ 0 := by rw [matrix_det_ne_zero_lem_14 L hdk]; exact_mod_cast hdk
  apply Matrix.eq_zero_of_mulVec_eq_zero hk
  funext k; simp [matrix_linear_eq_lem_1860, hx]

def matrixLinearDef_830 (R : Type) [CommRing R] : IsPolynomialRingsEqPred490 n R →ₗ[R] CoreArithmeticNs1920 n R where
  toFun := ad L R
  map_add' x y := by simp [ad, add_smul, Finset.sum_add_distrib]
  map_smul' s x := by simp [ad, Finset.smul_sum, smul_smul]

theorem det_eq_lem_374 (x : IsPolynomialRingsEqPred490 n ℂ) :
    ((matrix_linear_mem_lem_2370 L ℤ).det : ℂ) • x = ((matrix_linear_mem_lem_2370 L ℤ).adjugate.map (Int.castRingHom ℂ)) *ᵥ (matrix_linear_mem_lem_2370 L ℂ *ᵥ x) := by
  have h1 : ((matrix_linear_mem_lem_2370 L ℤ).adjugate.map (Int.castRingHom ℂ)) * matrix_linear_mem_lem_2370 L ℂ = ((matrix_linear_mem_lem_2370 L ℤ).det : ℂ) • (1 : CoreArithmeticNs1920 n ℂ) := by
    rw [det_ne_zero_lem_98 L ℂ, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, RingHom.map_adjugate,
      Matrix.adjugate_mul, ← RingHom.map_det]; simp
  rw [Matrix.mulVec_mulVec, h1, Matrix.smul_mulVec, Matrix.one_mulVec]

end

theorem poly_sum_eq_lem_4 {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {e : ι → CoreArithmeticNs1920 n ℂ}
    (he : CompleteOrthogonalIdempotents e) (t : ι → ℂ) (χ : ι) (q : Polynomial ℤ) :
    e χ * Polynomial.aeval (∑ ψ, t ψ • e ψ) q = Polynomial.aeval (t χ) q • e χ := by
  have hA : e χ * (∑ ψ, t ψ • e ψ) = t χ • e χ := by
    simp [Finset.mul_sum, mul_smul_comm, he.toOrthogonalIdempotents.mul_eq]
  induction q using Polynomial.induction_on with
  | C a =>
    have h1 : Polynomial.aeval (∑ ψ, t ψ • e ψ) (Polynomial.C a) = (a : CoreArithmeticNs1920 n ℂ) := by simp
    have h2 : Polynomial.aeval (t χ) (Polynomial.C a) = (a : ℂ) := by simp
    rw [h1, h2, ← zsmul_eq_mul', Int.cast_smul_eq_zsmul]
  | add p q hp hq => rw [map_add, map_add, mul_add, hp, hq, add_smul]
  | monomial m a ih =>
    have e1 : Polynomial.C a * Polynomial.X ^ (m + 1) = (Polynomial.C a * Polynomial.X ^ m) * Polynomial.X := by ring
    rw [e1, map_mul (Polynomial.aeval (∑ ψ, t ψ • e ψ)) (Polynomial.C a * Polynomial.X ^ m) Polynomial.X,
      map_mul (Polynomial.aeval (t χ)) (Polynomial.C a * Polynomial.X ^ m) Polynomial.X, ← mul_assoc, ih, Polynomial.aeval_X, Polynomial.aeval_X, smul_mul_assoc, hA, smul_smul]

theorem abs_sum_le_of_submodule_lem {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {e : ι → CoreArithmeticNs1920 n ℂ}
    (he : CompleteOrthogonalIdempotents e) (c : ℕ) (A : CoreArithmeticNs1920 n ℂ) (hA : A ∈ Submodule.span ℂ (Set.range e))
    (IsConvexMeasureExistsPred82 : MatrixLinearNs2588 c A) : ∃ a : ι → ℤ, A = ∑ χ, (a χ : ℂ) • e χ ∧ ∀ χ, |a χ| ≤ c := by
  obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hA
  unfold MatrixLinearNs2588 at IsConvexMeasureExistsPred82
  have key : ∀ χ, ∃ a : ℤ, |a| ≤ c ∧ t χ • e χ = (a : ℂ) • e χ := by
    intro χ
    by_cases h0 : e χ = 0
    · exact ⟨0, by simp, by simp [h0]⟩
    have h1 := poly_sum_eq_lem_4 he t χ (∏ i ∈ Finset.Icc (-c : ℤ) c, (Polynomial.X - Polynomial.C i))
    rw [IsConvexMeasureExistsPred82, mul_zero, eq_comm, smul_eq_zero] at h1
    rcases h1 with h1 | h1
    · simp only [map_prod, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, algebraMap_int_eq, eq_intCast, map_intCast] at h1
      obtain ⟨i, hi, matrix_linear_eq_zero_lem_1390⟩ := Finset.prod_eq_zero_iff.1 h1
      exact ⟨i, abs_le.2 (Finset.mem_Icc.1 hi), by rw [sub_eq_zero.1 matrix_linear_eq_zero_lem_1390]⟩
    · exact absurd h1 h0
  choose a ha using key
  exact ⟨a, Finset.sum_congr rfl fun χ _ => (ha χ).2, fun χ => (ha χ).1⟩

theorem matrix_linear_eq_zero_lem_160 {n : ℕ} {e : CoreArithmeticNs1920 n ℂ} (h : IsIdempotentElem e) :
    ∃ r : ℕ, trace e = r ∧ (r = 0 → e = 0) := by
  have hi : IsIdempotentElem (Matrix.toLin' e) := by
    unfold IsIdempotentElem; rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h.eq]
  refine ⟨Module.finrank ℂ (LinearMap.range (Matrix.toLin' e)), ?_, fun h0 => ?_⟩
  · rw [← Matrix.trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ hi).trace]
  · rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h0
    exact Matrix.toLin'.map_eq_zero_iff.1 h0

theorem matrix_linear_ne_of_padic_norm_prime_lem (q : ℚ) (h : ∀ (l : ℕ) [Fact l.Prime], padicNorm l q ≤ 1) : ∃ z : ℤ, q = z := by
  by_contra hq
  have hd : q.den ≠ 1 := fun h1 => hq ⟨q.num, (Rat.coe_int_num_of_den_eq_one h1).symm⟩
  obtain ⟨l, hl, h_diff_hyp_84⟩ := Nat.exists_prime_and_dvd hd
  haveI := Fact.mk hl
  have h2 : padicNorm l (q.num : ℚ) < 1 := by
    rw [← Rat.mul_den_eq_num, padicNorm.mul]
    calc padicNorm l q * padicNorm l (q.den : ℚ) ≤ 1 * padicNorm l (q.den : ℚ) :=
          mul_le_mul_of_nonneg_right (h l) (padicNorm.nonneg _)
      _ < 1 := by rw [one_mul]; exact (padicNorm.nat_lt_one_iff _).2 h_diff_hyp_84
  have h3 := (padicNorm.int_lt_one_iff _).1 h2
  have h4 : l ∣ q.num.natAbs := Int.natCast_dvd.1 h3
  exact hl.ne_one (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left h4 q.reduced) h_diff_hyp_84)

section
variable {n : ℕ} (L : MatrixMatrixSumStruct n)

theorem sum_eq_lem_2510 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {e : ι → CoreArithmeticNs1920 n ℂ}
    (he : CompleteOrthogonalIdempotents e) (r : ι → ℕ) (hr : ∀ χ, trace (e χ) = r χ)
    (w : κ → IsPolynomialRingsEqPred490 n ℂ) (a : κ → ι → ℤ) (ha : ∀ i, ad L ℂ (w i) = ∑ χ, (a i χ : ℂ) • e χ) (i j : κ) :
    w i ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ w j = ((∑ χ, a i χ * a j χ * (r χ : ℤ) : ℤ) : ℂ) := by
  have hmul : ∀ χ ψ, trace (e χ * e ψ) = if χ = ψ then (r χ : ℂ) else 0 := by
    intro χ ψ; rw [he.toOrthogonalIdempotents.mul_eq]; split_ifs <;> simp [hr]
  rw [matrix_linear_eq_lem_6228, ha, ha, Finset.sum_mul, Matrix.trace_sum]
  push_cast
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [Finset.mul_sum, Matrix.trace_sum]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, hmul, smul_eq_mul]
  simp [mul_comm, mul_left_comm, mul_assoc]

theorem sum_eq_lem_2402 {ι : Type} [Fintype ι] [DecidableEq ι] {e : ι → CoreArithmeticNs1920 n ℂ}
    (he : CompleteOrthogonalIdempotents e) (r : ι → ℕ) (hr : ∀ χ, trace (e χ) = r χ) : ∑ χ, r χ = n := by
  have : ((∑ χ, r χ : ℕ) : ℂ) = n := by
    push_cast; simp_rw [← hr]; rw [← Matrix.trace_sum, he.complete, Matrix.trace_one]; simp
  exact_mod_cast this

theorem abs_sum_le_lem_20 {ι κ : Type} [Fintype ι] [DecidableEq ι] {e : ι → CoreArithmeticNs1920 n ℂ}
    (he : CompleteOrthogonalIdempotents e) (r : ι → ℕ) (hr : ∀ χ, trace (e χ) = r χ)
    (c : ℕ) (a : κ → ι → ℤ) (hac : ∀ i χ, |a i χ| ≤ c) (i j : κ) :
    |∑ χ, a i χ * a j χ * (r χ : ℤ)| ≤ ((c ^ 2 * n : ℕ) : ℤ) := by
  calc |∑ χ, a i χ * a j χ * (r χ : ℤ)| ≤ ∑ χ, |a i χ * a j χ * (r χ : ℤ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ χ, (c : ℤ) ^ 2 * (r χ : ℤ) := Finset.sum_le_sum fun χ _ => by
        rw [abs_mul, abs_mul, Nat.abs_cast, pow_two]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hac i χ) (hac j χ) (abs_nonneg _) (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)
    _ = ((c ^ 2 * n : ℕ) : ℤ) := by
        rw [← Finset.mul_sum, ← Nat.cast_sum, sum_eq_lem_2402 he r hr]; push_cast; ring

theorem matrix_det_ne_zero_of_lin_indep_lem_6 (hdk : (matrix_linear_mem_lem_2370 L ℤ).det ≠ 0) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {e : ι → CoreArithmeticNs1920 n ℂ} (r : ι → ℕ) (hr0 : ∀ χ, r χ = 0 → e χ = 0)
    (w : κ → IsPolynomialRingsEqPred490 n ℂ) (hw : LinearIndependent ℂ w) (a : κ → ι → ℤ)
    (ha : ∀ i, ad L ℂ (w i) = ∑ χ, (a i χ : ℂ) • e χ) :
    (Matrix.of fun i j : κ => ∑ χ, a i χ * a j χ * (r χ : ℤ)).det ≠ 0 := by
  intro h0
  set G := Matrix.of fun i j : κ => ∑ χ, a i χ * a j χ * (r χ : ℤ) with hG
  have hq : (G.map (Int.castRingHom ℚ)).det = 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  obtain ⟨v, abs_sum_le_lem_246, core_arithmetic_eq_lem_15176⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hq
  have hsq : ∑ χ, (r χ : ℚ) * (∑ i, v i * a i χ) ^ 2 = 0 := by
    have h1 : v ⬝ᵥ (G.map (Int.castRingHom ℚ)) *ᵥ v = 0 := by rw [core_arithmetic_eq_lem_15176, dotProduct_zero]
    rw [← h1]
    simp only [dotProduct, mulVec, Matrix.map_apply, hG, Matrix.of_apply, pow_two, Finset.mul_sum, Finset.sum_mul,
      eq_intCast, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun χ _ => ?_
    ring
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun χ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)).1 hsq
  have matrix_det_le_of_cont_lem : ad L ℂ (∑ i, (v i : ℂ) • w i) = 0 := by
    have h2 : ad L ℂ (∑ i, (v i : ℂ) • w i) = ∑ i, (v i : ℂ) • ad L ℂ (w i) := by
      change matrixLinearDef_830 L ℂ (∑ i, (v i : ℂ) • w i) = ∑ i, (v i : ℂ) • matrixLinearDef_830 L ℂ (w i)
      rw [map_sum]; simp only [map_smul]
    rw [h2]
    simp only [ha, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun χ _ => ?_
    rw [← Finset.sum_smul]
    rcases mul_eq_zero.1 (hz χ (Finset.mem_univ _)) with h3 | h3
    · rw [hr0 χ (by exact_mod_cast h3), smul_zero]
    · have h4 : (∑ i, (v i : ℂ) * (a i χ : ℂ)) = ((∑ i, v i * a i χ : ℚ) : ℂ) := by push_cast; rfl
      rw [h4, pow_eq_zero_iff (by norm_num) |>.1 h3, Rat.cast_zero, zero_smul]
  have h5 := Fintype.linearIndependent_iff.1 hw (fun i => (v i : ℂ)) (det_ne_zero_lem_46 L hdk _ matrix_det_le_of_cont_lem)
  exact abs_sum_le_lem_246 (funext fun i => by exact_mod_cast h5 i)

theorem matrix_linear_exists_lem_100 (V : MatrixLinearNs1520 n) (hnd : ∀ v ∈ V, (∀ x ∈ V, v ⬝ᵥ matrix_linear_mem_lem_2370 L ℚ *ᵥ x = 0) → v = 0) (a : IsPolynomialRingsEqPred490 n ℚ) :
    ∃ p ∈ V, ∀ x ∈ V, (a - p) ⬝ᵥ matrix_linear_mem_lem_2370 L ℚ *ᵥ x = 0 := by
  let B : V →ₗ[ℚ] Module.Dual ℚ V := LinearMap.mk₂ ℚ (fun v x : V => (v : IsPolynomialRingsEqPred490 n ℚ) ⬝ᵥ matrix_linear_mem_lem_2370 L ℚ *ᵥ (x : IsPolynomialRingsEqPred490 n ℚ))
    (fun _ _ _ => by simp [add_dotProduct]) (fun _ _ _ => by simp [smul_dotProduct])
    (fun _ _ _ => by simp [mulVec_add, dotProduct_add]) (fun _ _ _ => by simp [mulVec_smul, dotProduct_smul])
  have hinj : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v core_arithmetic_eq_lem_15176
    exact (Submodule.coe_eq_zero).1 (hnd v v.2 fun x hx => by simpa [B] using LinearMap.congr_fun core_arithmetic_eq_lem_15176 ⟨x, hx⟩)
  have hsurj : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Subspace.dual_finrank_eq).symm).1 hinj
  let φ : Module.Dual ℚ V :=
    { toFun := fun x => a ⬝ᵥ matrix_linear_mem_lem_2370 L ℚ *ᵥ (x : IsPolynomialRingsEqPred490 n ℚ)
      map_add' := fun _ _ => by simp [mulVec_add, dotProduct_add]
      map_smul' := fun _ _ => by simp [mulVec_smul, dotProduct_smul] }
  obtain ⟨p, hp⟩ := hsurj φ
  refine ⟨p, p.2, fun x hx => ?_⟩
  have h1 := LinearMap.congr_fun hp ⟨x, hx⟩
  simp only [B, φ, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk] at h1
  rw [sub_dotProduct, h1, sub_self]

theorem matrix_linear_eq_lem_3438 (u x : IsPolynomialRingsEqPred490 n ℚ) :
    mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 u) ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x) = ((u ⬝ᵥ matrix_linear_mem_lem_2370 L ℚ *ᵥ x : ℚ) : ℂ) := by
  simp [dotProduct, mulVec, matrix_linear_mem_lem_2370, mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26]

theorem matrix_linear_eq_zero_lem_1026 (V : MatrixLinearNs1520 n) (u : IsPolynomialRingsEqPred490 n ℚ) (hu : ∀ x ∈ V, u ⬝ᵥ matrix_linear_mem_lem_2370 L ℚ *ᵥ x = 0) :
    ∀ z ∈ core_arithmetic_le_lem V, mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 u) ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ z = 0 := by
  intro z hz
  unfold core_arithmetic_le_lem at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    rw [matrix_linear_eq_lem_3438, hu x hx, Rat.cast_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [mulVec_add, dotProduct_add, hx, hy, add_zero]
  | smul s x _ hx => rw [mulVec_smul, dotProduct_smul, hx, smul_zero]

theorem matrix_det_eq_of_submodule_lem {κ : Type} [Fintype κ] [DecidableEq κ] (w : κ → IsPolynomialRingsEqPred490 n ℂ) (u : IsPolynomialRingsEqPred490 n ℂ)
    (hu : u ∈ Submodule.span ℂ (Set.range w)) :
    (Matrix.of fun i j => w i ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ w j).det • u =
      ∑ j, (((Matrix.of fun i j => w i ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ w j)ᵀ).adjugate *ᵥ
        fun i => u ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ w i) j • w j := by
  obtain ⟨s, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hu
  set G := Matrix.of fun i j => w i ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ w j with hG
  have hg : (fun i => (∑ j, s j • w j) ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ w i) = Gᵀ *ᵥ s := by
    funext i
    rw [sum_dotProduct]
    simp only [smul_dotProduct, smul_eq_mul]
    simp only [mulVec, dotProduct, Matrix.transpose_apply, hG, Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hg, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.det_transpose, Matrix.smul_mulVec,
    Matrix.one_mulVec, Finset.smul_sum]
  simp [smul_smul]

end

def IsSubmoduleMatrixDetNeZeroPred {n : ℕ} (L : MatrixMatrixSumStruct n) (c : ℕ) : ℕ := n.factorial * (c ^ 2 * n + 1) ^ n * (matrix_linear_mem_lem_2370 L ℤ).det.natAbs

section
variable {n : ℕ} (L : MatrixMatrixSumStruct n)

theorem matrix_linear_prop_of_submodule_matrix_lem_22 (hdk : (matrix_linear_mem_lem_2370 L ℤ).det ≠ 0) {κ : Type} [Fintype κ] [DecidableEq κ]
    (w : κ → IsPolynomialRingsEqPred490 n ℂ) (CombinatoricsGraphNs1094 : Matrix κ κ ℤ)
    (hG : (Matrix.of fun i j => w i ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ w j) = CombinatoricsGraphNs1094.map (Int.castRingHom ℂ))
    (V : MatrixLinearNs1520 n) (h_submodule_hyp_54 : Submodule.span ℂ (Set.range w) = core_arithmetic_le_lem V) (hwV : ∀ i, w i ∈ core_arithmetic_le_lem V)
    (c : ℕ) (h_step_hyp_25176 : ∀ i, MatrixLinearNs2588 c (ad L ℂ (w i))) (b : ℕ) (O : ValuationSubring ℂ) (e : Fin n → CoreArithmeticNs1920 n ℂ)
    (he : CompleteOrthogonalIdempotents e) (h_mem_hyp_2528 : ∀ χ, IsMatrixMemPred10 O ((b : ℂ) • e χ))
    (mvpoly_poly_submodule_exists_lem_6 : ∀ s ∈ core_arithmetic_le_lem V, ad L ℂ s ∈ Submodule.span ℂ (Set.range e))
    (a0 : IsPolynomialRingsEqPred490 n ℤ) (p : IsPolynomialRingsEqPred490 n ℚ) (hpV : p ∈ V) (hp : ∀ x ∈ V, (submoduleDef_248 a0 - p) ⬝ᵥ matrix_linear_mem_lem_2370 L ℚ *ᵥ x = 0) (k : Fin n) :
    ((((CombinatoricsGraphNs1094.det * (matrix_linear_mem_lem_2370 L ℤ).det * (b : ℤ) ^ 2 : ℤ) : ℚ) * p k : ℚ) : ℂ) ∈ O := by
  choose a ha _ using fun i => abs_sum_le_of_submodule_lem he c _ (mvpoly_poly_submodule_exists_lem_6 _ (hwV i)) (h_step_hyp_25176 i)
  have h_step_hyp_8044 : ∀ i r s, (b : ℂ) * ad L ℂ (w i) r s ∈ O := by
    intro i r s
    rw [ha i]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine sum_mem fun χ _ => ?_
    have h1 := h_mem_hyp_2528 χ r s
    simp only [Matrix.smul_apply, smul_eq_mul] at h1
    rw [mul_left_comm]
    exact mul_mem (intCast_mem _ _) h1
  have h_step_hyp_16402 : ∀ i m, (b : ℂ) * (matrix_linear_mem_lem_2370 L ℂ *ᵥ w i) m ∈ O := by
    intro i m
    rw [matrix_linear_eq_lem_1860]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
    refine sum_mem fun r _ => sum_mem fun s _ => ?_
    rw [mul_left_comm]
    exact mul_mem (by simp only [Matrix.map_apply]; exact intCast_mem _ _) (h_step_hyp_8044 i s r)
  have h_ideal_mem_hyp_32 : ∀ i m, ((b : ℂ) * (matrix_linear_mem_lem_2370 L ℤ).det) * w i m ∈ O := by
    intro i m
    have h1 := congr_fun (det_eq_lem_374 L (w i)) m
    set kw := matrix_linear_mem_lem_2370 L ℂ *ᵥ w i with h_le_hyp_5788
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Matrix.map_apply, eq_intCast] at h1
    rw [mul_assoc, h1, Finset.mul_sum]
    refine sum_mem fun t _ => ?_
    rw [mul_left_comm]
    exact mul_mem (intCast_mem _ _) (h_step_hyp_16402 i t)
  have hu : mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 p) ∈ Submodule.span ℂ (Set.range w) := by
    rw [h_submodule_hyp_54]; exact Submodule.subset_span ⟨p, hpV, rfl⟩
  have h1 := matrix_det_eq_of_submodule_lem L w (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 p)) hu
  have diff_det_eq_of_matrix_lem_6 : (CombinatoricsGraphNs1094.map (Int.castRingHom ℂ)).det = (CombinatoricsGraphNs1094.det : ℂ) := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; simp
  have hadj : ((CombinatoricsGraphNs1094.map (Int.castRingHom ℂ))ᵀ).adjugate = (CombinatoricsGraphNs1094ᵀ.adjugate).map (Int.castRingHom ℂ) := by
    rw [← Matrix.transpose_map, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, RingHom.map_adjugate]
  rw [hG, diff_det_eq_of_matrix_lem_6, hadj] at h1
  set g := fun i => mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 p) ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ w i with h_step_hyp_50890
  have h_mem_hyp_4208 : ∀ i, (b : ℂ) * g i ∈ O := by
    intro i
    have h1 := matrix_linear_eq_zero_lem_1026 L V (submoduleDef_248 a0 - p) hp (w i) (hwV i)
    have h2 : mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a0 - p)) = mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a0)) - mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 p) := by funext m; simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26]
    rw [h2, sub_dotProduct, sub_eq_zero] at h1
    simp only [h_step_hyp_50890]
    rw [← h1]
    simp only [dotProduct, Finset.mul_sum]
    refine sum_mem fun m _ => ?_
    have h3 : mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a0)) m = (a0 m : ℂ) := by simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26, submoduleDef_248]
    rw [h3, mul_left_comm]
    exact mul_mem (intCast_mem _ _) (h_step_hyp_16402 i m)
  have h2 := congr_fun h1 k
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mulVec, dotProduct, Matrix.map_apply, eq_intCast] at h2
  have hp' : mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 p) k = (p k : ℂ) := by simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26]
  rw [hp'] at h2
  have h3 : ((((CombinatoricsGraphNs1094.det * (matrix_linear_mem_lem_2370 L ℤ).det * (b : ℤ) ^ 2 : ℤ) : ℚ) * p k : ℚ) : ℂ) =
      ∑ j, ∑ i, ((CombinatoricsGraphNs1094ᵀ.adjugate j i : ℤ) : ℂ) * ((b : ℂ) * g i) * (((b : ℂ) * (matrix_linear_mem_lem_2370 L ℤ).det) * w j k) := by
    calc _ = ((matrix_linear_mem_lem_2370 L ℤ).det : ℂ) * (b : ℂ) ^ 2 * ((CombinatoricsGraphNs1094.det : ℂ) * (p k : ℂ)) := by
          clear * -
          generalize CombinatoricsGraphNs1094.det = x
          generalize (matrix_linear_mem_lem_2370 L ℤ).det = y
          push_cast
          ring
      _ = _ := by
        rw [h2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
  rw [h3]
  exact sum_mem fun j _ => sum_mem fun i _ => mul_mem (mul_mem (intCast_mem _ _) (h_mem_hyp_4208 i)) (h_ideal_mem_hyp_32 j k)

theorem matrix_linear_eq_lem_9634 (x : ℤ) (b b' : ℕ) :
    (((x * x).natAbs * b ^ 2 * b' ^ 2 : ℕ) : ℚ) = ((x * (b : ℤ) ^ 2 : ℤ) : ℚ) * ((x * (b' : ℤ) ^ 2 : ℤ) : ℚ) := by
  have h := Int.natAbs_of_nonneg (mul_self_nonneg x)
  have h2 : (((x * x).natAbs : ℕ) : ℚ) = (x : ℚ) * x := by
    rw [← Int.cast_natCast, h]; push_cast; ring
  push_cast; rw [h2]; ring

theorem matrix_linear_prop_of_padic_norm_submodule_lem (hdk : (matrix_linear_mem_lem_2370 L ℤ).det ≠ 0) (V : MatrixLinearNs1520 n) (c : ℕ)
    (hV : core_arithmetic_le_lem V ≤ Submodule.span ℂ {z | z ∈ core_arithmetic_le_lem V ∧ MatrixLinearNs2588 c (ad L ℂ z)}) (b₁ b₂ : ℕ) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hl : ∀ (l : ℕ) [Fact l.Prime], ∃ b, (b = b₁ ∨ b = b₂) ∧ ∃ O : ValuationSubring ℂ,
      (∀ q : ℚ, (q : ℂ) ∈ O → padicNorm l q ≤ 1) ∧ ∃ e : Fin n → CoreArithmeticNs1920 n ℂ, CompleteOrthogonalIdempotents e ∧
        (∀ χ, IsMatrixMemPred10 O ((b : ℂ) • e χ)) ∧ ∀ s ∈ core_arithmetic_le_lem V, ad L ℂ s ∈ Submodule.span ℂ (Set.range e)) :
    ∃ N : ℕ, 0 < N ∧ N ≤ IsSubmoduleMatrixDetNeZeroPred L c ^ 2 * b₁ ^ 2 * b₂ ^ 2 ∧ ∀ a, ∃ b, submoduleDef_248 b ∈ V ∧
      ∀ x ∈ V, ((N : ℚ) • submoduleDef_248 a - submoduleDef_248 b) ⬝ᵥ matrix_linear_mem_lem_2370 L ℚ *ᵥ x = 0 := by
  classical
  obtain ⟨B, hBt, h_step_hyp_39960, h_lin_indep_hyp_110⟩ := exists_linearIndependent ℂ {z | z ∈ core_arithmetic_le_lem V ∧ MatrixLinearNs2588 c (ad L ℂ z)}
  have h_prod_eq_hyp_14 : Submodule.span ℂ B = core_arithmetic_le_lem V := by
    rw [h_step_hyp_39960]; exact le_antisymm (Submodule.span_le.2 fun z hz => hz.1) hV
  haveI : Fintype B := h_lin_indep_hyp_110.setFinite.fintype
  let w : B → IsPolynomialRingsEqPred490 n ℂ := Subtype.val
  have h_submodule_hyp_54 : Submodule.span ℂ (Set.range w) = core_arithmetic_le_lem V := by rw [Subtype.range_coe]; exact h_prod_eq_hyp_14
  have hwV : ∀ i, w i ∈ core_arithmetic_le_lem V := fun i => (hBt i.2).1
  have h_step_hyp_25176 : ∀ i, MatrixLinearNs2588 c (ad L ℂ (w i)) := fun i => (hBt i.2).2
  have hcard : Fintype.card B ≤ n := by simpa using h_lin_indep_hyp_110.fintype_card_le_finrank
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨-, -, -, -, e0, he0, -, h_ne_zero_hyp_1978⟩ := hl 2
  choose a0 ha0 h_step_hyp_18334 using fun i => abs_sum_le_of_submodule_lem he0 c _ (h_ne_zero_hyp_1978 _ (hwV i)) (h_step_hyp_25176 i)
  choose r hr hr0 using fun χ => matrix_linear_eq_zero_lem_160 (he0.idem χ)
  set CombinatoricsGraphNs1094 : Matrix B B ℤ := Matrix.of fun i j => ∑ χ, a0 i χ * a0 j χ * (r χ : ℤ) with h_step_hyp_8710
  have hG : (Matrix.of fun i j => w i ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ w j) = CombinatoricsGraphNs1094.map (Int.castRingHom ℂ) := by
    ext i j; simp only [Matrix.of_apply, Matrix.map_apply, h_step_hyp_8710, eq_intCast]; exact sum_eq_lem_2510 L he0 r hr w a0 ha0 i j
  have h_det_le_hyp_4 : CombinatoricsGraphNs1094.det ≠ 0 := matrix_det_ne_zero_of_lin_indep_lem_6 L hdk r hr0 w h_lin_indep_hyp_110 a0 ha0
  have h_le_hyp_14222 : CombinatoricsGraphNs1094.det.natAbs ≤ n.factorial * (c ^ 2 * n + 1) ^ n := by
    have h1 := Matrix.det_le (abv := AbsoluteValue.abs) (A := CombinatoricsGraphNs1094) (x := ((c ^ 2 * n : ℕ) : ℤ))
      fun i j => abs_sum_le_lem_20 he0 r hr c a0 h_step_hyp_18334 i j
    have h2 : (Fintype.card B).factorial * (c ^ 2 * n) ^ Fintype.card B ≤ n.factorial * (c ^ 2 * n + 1) ^ n :=
      Nat.mul_le_mul (Nat.factorial_le hcard)
        ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hcard))
    have h3 : (CombinatoricsGraphNs1094.det.natAbs : ℤ) ≤ ((Fintype.card B).factorial * (c ^ 2 * n) ^ Fintype.card B : ℕ) := by
      rw [Int.natCast_natAbs]; simpa [nsmul_eq_mul] using h1
    exact Int.ofNat_le.1 (h3.trans (Int.ofNat_le.2 h2))
  have h_det_eq_hyp_12 : (Matrix.of fun i j => w i ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ w j).det = (CombinatoricsGraphNs1094.det : ℂ) := by
    rw [hG, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; simp
  have hnd : ∀ v ∈ V, (∀ x ∈ V, v ⬝ᵥ matrix_linear_mem_lem_2370 L ℚ *ᵥ x = 0) → v = 0 := by
    intro v core_arithmetic_eq_lem_15176 hvx
    have hu : mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 v) ∈ Submodule.span ℂ (Set.range w) := by
      rw [h_submodule_hyp_54]; exact Submodule.subset_span ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
    have h1 := matrix_det_eq_of_submodule_lem L w (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 v)) hu
    have hz : (fun i => mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 v) ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ w i) = 0 := funext fun i => matrix_linear_eq_zero_lem_1026 L V v hvx _ (hwV i)
    rw [hz, mulVec_zero, h_det_eq_hyp_12] at h1
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, smul_eq_zero, Int.cast_eq_zero, h_det_le_hyp_4, false_or] at h1
    funext m
    have := congr_fun h1 m
    simpa [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26] using this
  have hx0 : CombinatoricsGraphNs1094.det * (matrix_linear_mem_lem_2370 L ℤ).det ≠ 0 := mul_ne_zero h_det_le_hyp_4 hdk
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = (CombinatoricsGraphNs1094.det * (matrix_linear_mem_lem_2370 L ℤ).det * (CombinatoricsGraphNs1094.det * (matrix_linear_mem_lem_2370 L ℤ).det)).natAbs * b₁ ^ 2 * b₂ ^ 2 :=
    ⟨_, rfl⟩
  refine ⟨N, ?_, ?_, fun a => ?_⟩
  · have : 0 < (CombinatoricsGraphNs1094.det * (matrix_linear_mem_lem_2370 L ℤ).det * (CombinatoricsGraphNs1094.det * (matrix_linear_mem_lem_2370 L ℤ).det)).natAbs := Int.natAbs_pos.2 (mul_ne_zero hx0 hx0)
    rw [hN]; positivity
  · rw [hN]; unfold IsSubmoduleMatrixDetNeZeroPred
    rw [Int.natAbs_mul, Int.natAbs_mul]
    calc _ = (CombinatoricsGraphNs1094.det.natAbs * (matrix_linear_mem_lem_2370 L ℤ).det.natAbs) ^ 2 * b₁ ^ 2 * b₂ ^ 2 := by ring
      _ ≤ _ := by gcongr
  · obtain ⟨p, hpV, hp⟩ := matrix_linear_exists_lem_100 L V hnd (submoduleDef_248 a)
    have h_dvd_hyp_224 : ∀ k, ∃ z : ℤ, (N : ℚ) * p k = z := by
      intro k
      apply matrix_linear_ne_of_padic_norm_prime_lem
      intro l _
      obtain ⟨b, hb, O, hO, e, he, h_mem_hyp_2528, mvpoly_poly_submodule_exists_lem_6⟩ := hl l
      have h1 := hO _ (matrix_linear_prop_of_submodule_matrix_lem_22 L hdk w CombinatoricsGraphNs1094 hG V h_submodule_hyp_54 hwV c h_step_hyp_25176 b O e he h_mem_hyp_2528 mvpoly_poly_submodule_exists_lem_6 a p hpV hp k)
      have h2 : ∃ b' : ℕ, (N : ℚ) = ((CombinatoricsGraphNs1094.det * (matrix_linear_mem_lem_2370 L ℤ).det * (b : ℤ) ^ 2 : ℤ) : ℚ) *
          ((CombinatoricsGraphNs1094.det * (matrix_linear_mem_lem_2370 L ℤ).det * (b' : ℤ) ^ 2 : ℤ) : ℚ) := by
        rw [hN]
        rcases hb with rfl | rfl
        · exact ⟨b₂, matrix_linear_eq_lem_9634 _ _ _⟩
        · exact ⟨b₁, by rw [matrix_linear_eq_lem_9634, mul_comm]⟩
      obtain ⟨b', hb'⟩ := h2
      rw [hb', mul_right_comm, padicNorm.mul]
      calc _ ≤ (1 : ℚ) * 1 := mul_le_mul h1 (padicNorm.of_int _) (padicNorm.nonneg _) zero_le_one
        _ = 1 := one_mul 1
    choose z hz using h_dvd_hyp_224
    have hcz : submoduleDef_248 z = (N : ℚ) • p := funext fun k => by simp [submoduleDef_248, ← hz k]
    refine ⟨z, ?_, fun x hx => ?_⟩
    · rw [hcz]; exact V.smul_mem _ hpV
    · rw [hcz, ← smul_sub, smul_dotProduct, hp x hx, smul_zero]

end

theorem matrix_linear_eq_lem_12312 (S : WittSubspaceNs1120) : IsLinearRecurrenceEqPred48 S := by
  intro h_step_hyp_42366 h_step_hyp_1930 h_step_hyp_49380 D U₀ prop_fld_1984
  obtain ⟨c0, hc0⟩ := h_step_hyp_1930 D
  obtain ⟨matrix_linear_le_lem_368, hct⟩ := h_step_hyp_49380 D U₀ prop_fld_1984
  have hdk := det_ne_zero_lem_20 D.L D.y₀ D.mem
  refine ⟨2 * IsSubmoduleMatrixDetNeZeroPred D.L c0 + 4 * matrix_linear_le_lem_368, fun y hy k η core_arithmetic_prop_lem_2620 h_le_hyp_1424 => ?_⟩
  obtain ⟨p, b, s, hp, -, hb, hpb, -, hP⟩ := hct y hy k η core_arithmetic_prop_lem_2620 h_le_hyp_1424 1
  obtain ⟨p', b', s', hp', hpp', hb', h_step_hyp_62988, -, hP'⟩ := hct y hy k η core_arithmetic_prop_lem_2620 h_le_hyp_1424 p
  have hV := (hc0 y core_arithmetic_prop_lem_2620.1).2.2.1
  have hl : ∀ (l : ℕ) [Fact l.Prime], ∃ matrix_det_ne_zero_of_lin_indep_lem_4, (matrix_det_ne_zero_of_lin_indep_lem_4 = b ∨ matrix_det_ne_zero_of_lin_indep_lem_4 = b') ∧ ∃ O : ValuationSubring ℂ,
      (∀ q : ℚ, (q : ℂ) ∈ O → padicNorm l q ≤ 1) ∧ ∃ e : Fin D.n → CoreArithmeticNs1920 D.n ℂ, CompleteOrthogonalIdempotents e ∧
        (∀ χ, IsMatrixMemPred10 O ((matrix_det_ne_zero_of_lin_indep_lem_4 : ℂ) • e χ)) ∧ ∀ s ∈ core_arithmetic_le_lem (submoduleDef_176 y), ad D.L ℂ s ∈ Submodule.span ℂ (Set.range e) := by
    intro l _
    obtain ⟨P⟩ := (h_step_hyp_42366 l).1
    have hO : ∀ q : ℚ, (q : ℂ) ∈ P.O → padicNorm l q ≤ 1 := by
      intro q hq
      have h1 := (P.int (q : ℚ_[l])).1 (by rwa [map_ratCast])
      rw [Padic.eq_padicNorm] at h1
      exact_mod_cast h1
    by_cases combinatorics_graph_ne_zero_lem_98 : l = p
    · obtain ⟨e, ⟨he, h_mem_hyp_2528, 𝔱, -, -, mvpoly_poly_submodule_exists_lem_6⟩, -⟩ := hP' l P (fun h => hpp' (h.symm.trans combinatorics_graph_ne_zero_lem_98))
      exact ⟨b', Or.inr rfl, P.O, hO, e, he, h_mem_hyp_2528, fun s hs => mvpoly_poly_submodule_exists_lem_6 s (Submodule.mem_sup_right hs)⟩
    · obtain ⟨e, ⟨he, h_mem_hyp_2528, 𝔱, -, -, mvpoly_poly_submodule_exists_lem_6⟩, -⟩ := hP l P combinatorics_graph_ne_zero_lem_98
      exact ⟨b, Or.inl rfl, P.O, hO, e, he, h_mem_hyp_2528, fun s hs => mvpoly_poly_submodule_exists_lem_6 s (Submodule.mem_sup_right hs)⟩
  obtain ⟨N, val_fld_4070, h_abs_le_hyp_192, h_step_hyp_31622⟩ := matrix_linear_prop_of_padic_norm_submodule_lem D.L hdk (submoduleDef_176 y) c0 hV b b' hb hb' hl
  refine ⟨N, ⟨val_fld_4070, h_step_hyp_31622⟩, ?_⟩
  have hη : 0 ≤ η := h_le_hyp_1424.1
  have hX2 : (2 : ℝ) ≤ (Module.finrank ℚ k : ℝ) + η + 2 := by
    have := (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)); linarith
  have h_le_hyp_12828 : ∀ (q matrix_det_ne_zero_of_lin_indep_lem_4 : ℕ), q.Prime → (q : ℝ) * matrix_det_ne_zero_of_lin_indep_lem_4 ≤ ((Module.finrank ℚ k : ℝ) + η + 2) ^ matrix_linear_le_lem_368 →
      (matrix_det_ne_zero_of_lin_indep_lem_4 : ℝ) ≤ ((Module.finrank ℚ k : ℝ) + η + 2) ^ matrix_linear_le_lem_368 := by
    intro q matrix_det_ne_zero_of_lin_indep_lem_4 hq h
    refine le_trans ?_ h
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_lt.le
    nlinarith [Nat.cast_nonneg (α := ℝ) matrix_det_ne_zero_of_lin_indep_lem_4]
  have hK : (IsSubmoduleMatrixDetNeZeroPred D.L c0 : ℝ) ≤ ((Module.finrank ℚ k : ℝ) + η + 2) ^ IsSubmoduleMatrixDetNeZeroPred D.L c0 := by
    calc (IsSubmoduleMatrixDetNeZeroPred D.L c0 : ℝ) ≤ 2 ^ IsSubmoduleMatrixDetNeZeroPred D.L c0 := by exact_mod_cast (Nat.lt_two_pow_self).le
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hX2 _
  calc (N : ℝ) ≤ (IsSubmoduleMatrixDetNeZeroPred D.L c0 : ℝ) ^ 2 * (b : ℝ) ^ 2 * (b' : ℝ) ^ 2 := by exact_mod_cast h_abs_le_hyp_192
    _ ≤ (((Module.finrank ℚ k : ℝ) + η + 2) ^ IsSubmoduleMatrixDetNeZeroPred D.L c0) ^ 2 * (((Module.finrank ℚ k : ℝ) + η + 2) ^ matrix_linear_le_lem_368) ^ 2 *
        (((Module.finrank ℚ k : ℝ) + η + 2) ^ matrix_linear_le_lem_368) ^ 2 := by
        gcongr
        · exact h_le_hyp_12828 p b hp (by exact_mod_cast hpb)
        · exact h_le_hyp_12828 p' b' hp' (by exact_mod_cast h_step_hyp_62988)
    _ = ((Module.finrank ℚ k : ℝ) + η + 2) ^ (2 * IsSubmoduleMatrixDetNeZeroPred D.L c0 + 4 * matrix_linear_le_lem_368) := by ring

end PureShimura.BinaryPolynomial
