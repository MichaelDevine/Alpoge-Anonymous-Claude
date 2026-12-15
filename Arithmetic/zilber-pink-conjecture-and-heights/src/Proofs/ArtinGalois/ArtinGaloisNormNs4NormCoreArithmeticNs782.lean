import Mathlib
import Proofs.ArtinGalois.CoreArithmeticNs1968MatrixLinearNs1736
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968.ArtinGaloisNormNs4

section
open Matrix

variable {n : ℕ} (L : MatrixMatrixSumStruct n)

abbrev CoreArithmeticNs782 (R : Type) [CommRing R] (i : Fin n) : Matrix (Fin n) (Fin n) R := (L.c i).map (Int.cast : ℤ → R)

theorem sum_eq_lem_794 (R : Type) [CommRing R] (x : Fin n → R) : ad L R x = ∑ i, x i • CoreArithmeticNs782 L R i := rfl

theorem core_arithmetic_eq_lem_188 (R : Type) [CommRing R] (x : Fin n → R) (a b : Fin n) :
    ad L R x a b = ∑ i, x i * (L.c i a b : R) := by
  simp [ad, Matrix.sum_apply]

theorem matrix_linear_eq_lem_7480 (R : Type) [CommRing R] (x z : Fin n → R) : ad L R (x + z) = ad L R x + ad L R z := by
  simp [ad, add_smul, Finset.sum_add_distrib]

theorem matrix_linear_eq_zero_lem_1314 (R : Type) [CommRing R] (a : R) (x : Fin n → R) : ad L R (a • x) = a • ad L R x := by
  simp [ad, Finset.smul_sum, smul_smul]

theorem sum_mem_lem_2116 (R : Type) [CommRing R] {ι : Type} (s : Finset ι) (f : ι → Fin n → R) :
    ad L R (∑ k ∈ s, f k) = ∑ k ∈ s, ad L R (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ad]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, matrix_linear_eq_lem_7480, ih]

theorem sum_eq_lem_1588 (R : Type) [CommRing R] (i j : Fin n) :
    CoreArithmeticNs782 L R i * CoreArithmeticNs782 L R j - CoreArithmeticNs782 L R j * CoreArithmeticNs782 L R i = ∑ k, (L.c i k j : R) • CoreArithmeticNs782 L R k := by
  have h := congrArg (Int.castRingHom R).mapMatrix (L.jac i j)
  simp only [map_sub, map_mul, map_sum, map_zsmul, RingHom.mapMatrix_apply] at h
  simpa [CoreArithmeticNs782, Int.cast_smul_eq_zsmul] using h

theorem sum_eq_lem_2622 (R : Type) [CommRing R] (x z : Fin n → R) :
    ad L R x *ᵥ z = ∑ i, ∑ j, (x i * z j) • (fun k => (L.c i k j : R)) := by
  ext k
  simp only [Matrix.mulVec, dotProduct, core_arithmetic_eq_lem_188, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem artin_galois_eq_lem_2730 (R : Type) [CommRing R] (i j : Fin n) :
    ad L R (fun k => (L.c i k j : R)) = CoreArithmeticNs782 L R i * CoreArithmeticNs782 L R j - CoreArithmeticNs782 L R j * CoreArithmeticNs782 L R i := by
  rw [sum_eq_lem_1588]; rfl

theorem artin_galois_eq_lem_1978 (R : Type) [CommRing R] (x z : Fin n → R) :
    ad L R (ad L R x *ᵥ z) = ad L R x * ad L R z - ad L R z * ad L R x := by
  rw [sum_eq_lem_2622, sum_mem_lem_2116]
  simp only [sum_mem_lem_2116, matrix_linear_eq_zero_lem_1314, artin_galois_eq_lem_2730]
  rw [sum_eq_lem_794, sum_eq_lem_794, Finset.sum_mul_sum, Finset.sum_mul_sum]
  have h2 : ∑ i, ∑ j, (z i • CoreArithmeticNs782 L R i) * (x j • CoreArithmeticNs782 L R j) = ∑ i, ∑ j, (z j • CoreArithmeticNs782 L R j) * (x i • CoreArithmeticNs782 L R i) :=
    Finset.sum_comm
  rw [h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_sub, mul_comm (z j) (x i)]

theorem matrix_linear_eq_zero_lem_782 (R : Type) [CommRing R] (x z : Fin n → R) : ad L R x *ᵥ z = -(ad L R z *ᵥ x) := by
  ext k
  simp only [Matrix.mulVec, dotProduct, core_arithmetic_eq_lem_188, Pi.neg_apply, Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [L.alt i j k]; push_cast; ring

theorem matrix_eq_lem_1446 (R : Type) [CommRing R] (a b : Fin n) : matrix_linear_mem_lem_2370 L R a b = (CoreArithmeticNs782 L R a * CoreArithmeticNs782 L R b).trace := by
  simp only [matrix_linear_mem_lem_2370, Matrix.of_apply, CoreArithmeticNs782, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply]
  push_cast; rfl

theorem matrix_eq_lem_1636 (R : Type) [CommRing R] (x : Fin n → R) :
    (ad L R x)ᵀ * matrix_linear_mem_lem_2370 L R = -(matrix_linear_mem_lem_2370 L R * ad L R x) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply, matrix_eq_lem_1446, core_arithmetic_eq_lem_188]
  have e1 : ∑ k, (∑ i, x i * (L.c i k a : R)) * (CoreArithmeticNs782 L R k * CoreArithmeticNs782 L R b).trace =
      ∑ i, x i * ((CoreArithmeticNs782 L R i * CoreArithmeticNs782 L R a - CoreArithmeticNs782 L R a * CoreArithmeticNs782 L R i) * CoreArithmeticNs782 L R b).trace := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_eq_lem_1588, Finset.sum_mul, Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]; ring
  have e2 : ∑ k, (CoreArithmeticNs782 L R a * CoreArithmeticNs782 L R k).trace * (∑ i, x i * (L.c i k b : R)) =
      ∑ i, x i * (CoreArithmeticNs782 L R a * (CoreArithmeticNs782 L R i * CoreArithmeticNs782 L R b - CoreArithmeticNs782 L R b * CoreArithmeticNs782 L R i)).trace := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_eq_lem_1588, Finset.mul_sum, Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul]; ring
  rw [e1, e2, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : (CoreArithmeticNs782 L R a * (CoreArithmeticNs782 L R b * CoreArithmeticNs782 L R i)).trace = (CoreArithmeticNs782 L R i * (CoreArithmeticNs782 L R a * CoreArithmeticNs782 L R b)).trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have : ((CoreArithmeticNs782 L R i * CoreArithmeticNs782 L R a - CoreArithmeticNs782 L R a * CoreArithmeticNs782 L R i) * CoreArithmeticNs782 L R b).trace +
      (CoreArithmeticNs782 L R a * (CoreArithmeticNs782 L R i * CoreArithmeticNs782 L R b - CoreArithmeticNs782 L R b * CoreArithmeticNs782 L R i)).trace = 0 := by
    have matrix_linear_eq_lem_9940 : (CoreArithmeticNs782 L R i * CoreArithmeticNs782 L R a * CoreArithmeticNs782 L R b).trace = (CoreArithmeticNs782 L R i * (CoreArithmeticNs782 L R a * CoreArithmeticNs782 L R b)).trace := by
      rw [Matrix.mul_assoc]
    have matrix_linear_eq_lem_662 : (CoreArithmeticNs782 L R a * CoreArithmeticNs782 L R i * CoreArithmeticNs782 L R b).trace = (CoreArithmeticNs782 L R a * (CoreArithmeticNs782 L R i * CoreArithmeticNs782 L R b)).trace := by
      rw [Matrix.mul_assoc]
    rw [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, hc]; ring
  linear_combination x i * this

end

section
open Matrix Polynomial

variable {n : ℕ}

theorem artin_galois_eq_of_matrix_lem_48 (G A : Matrix (Fin n) (Fin n) ℝ) (h : Aᵀ * G = -(G * A)) (k : ℕ) :
    (A ^ k)ᵀ * G = G * (-A) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.transpose_mul, Matrix.mul_assoc, ih, ← Matrix.mul_assoc, h, pow_succ']
    simp [Matrix.mul_assoc]

theorem artin_galois_eq_of_matrix_lem_66 (G A : Matrix (Fin n) (Fin n) ℝ) (h : Aᵀ * G = -(G * A)) (r : ℚ[X]) :
    (aeval A r)ᵀ * G = G * aeval (-A) r := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Matrix.transpose_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.transpose_smul, smul_mul_assoc, artin_galois_eq_of_matrix_lem_48 G A h, mul_smul_comm]

theorem artin_galois_eq_of_matrix_lem_94 (G M : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    (M *ᵥ z) ⬝ᵥ (G *ᵥ (M *ᵥ z)) = z ⬝ᵥ ((Mᵀ * G * M) *ᵥ z) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec z, Matrix.vecMul_transpose]

theorem artin_galois_eq_zero_of_matrix_lem (G A : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (h : Aᵀ * G = -(G * A)) (r : ℚ[X])
    (v : Fin n → ℝ) (core_arithmetic_eq_lem_15176 : (aeval A r) *ᵥ ((aeval A r) *ᵥ v) = 0) : aeval A r *ᵥ v = 0 := by
  set N := aeval A r
  set N' := aeval (-A) r
  have h' : (-A)ᵀ * G = -(G * (-A)) := by
    rw [Matrix.transpose_neg, Matrix.neg_mul, h, Matrix.mul_neg]
  have hN : Nᵀ * G = G * N' := artin_galois_eq_of_matrix_lem_66 G A h r
  have hN' : N'ᵀ * G = G * N := by
    have := artin_galois_eq_of_matrix_lem_66 G (-A) h' r; rwa [neg_neg] at this
  have hcomm : N * N' = N' * N := by
    have e : N' = aeval A (r.comp (-X)) := by simp [N', aeval_comp]
    rw [e]; simp only [N, ← map_mul, mul_comm]
  have hQ : ∀ w, (N *ᵥ w) ⬝ᵥ (G *ᵥ (N *ᵥ w)) = (N' *ᵥ w) ⬝ᵥ (G *ᵥ (N' *ᵥ w)) := by
    intro w
    rw [artin_galois_eq_of_matrix_lem_94, artin_galois_eq_of_matrix_lem_94, hN, hN', Matrix.mul_assoc, Matrix.mul_assoc, hcomm]
  have pos : ∀ w : Fin n → ℝ, w ⬝ᵥ (G *ᵥ w) = 0 → w = 0 := by
    intro w hw
    by_contra coeff_ne_zero_of_val_lem
    have := hG.dotProduct_mulVec_pos coeff_ne_zero_of_val_lem
    simp only [star_trivial] at this
    linarith
  have h1 : N' *ᵥ (N *ᵥ v) = 0 := by
    apply pos
    rw [← hQ, core_arithmetic_eq_lem_15176]; simp
  apply pos
  rw [artin_galois_eq_of_matrix_lem_94, hN, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1]
  simp

theorem artin_galois_prop_of_matrix_lem (A : Matrix (Fin n) (Fin n) ℚ)
    (det_exists_lem_30 : ∀ (r : ℚ[X]) (v : Fin n → ℚ), aeval A r *ᵥ (aeval A r *ᵥ v) = 0 → aeval A r *ᵥ v = 0) :
    Squarefree (minpoly ℚ A) := by
  have hint : IsIntegral ℚ A := Algebra.IsIntegral.isIntegral A
  have core_arithmetic_eq_zero_lem_46 : minpoly ℚ A ≠ 0 := minpoly.ne_zero hint
  intro r hr
  obtain ⟨h, hh⟩ := hr
  have hM : aeval A (r * h) = 0 := by
    ext i j
    have core_arithmetic_eq_lem_15176 : aeval A r *ᵥ (aeval A r *ᵥ (aeval A h *ᵥ Pi.single j 1)) = 0 := by
      have e : aeval A r * aeval A r * aeval A h = aeval A (minpoly ℚ A) := by
        rw [hh]; simp only [map_mul]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, e, minpoly.aeval, Matrix.zero_mulVec]
    have := congrFun (det_exists_lem_30 r _ core_arithmetic_eq_lem_15176) i
    rw [Matrix.mulVec_mulVec, ← map_mul] at this
    simpa [Matrix.mulVec_single] using this
  have hd : minpoly ℚ A ∣ r * h := minpoly.dvd ℚ A hM
  rw [hh] at hd core_arithmetic_eq_zero_lem_46
  have h_mvpoly_poly_hyp_12 : r * h ≠ 0 := by
    intro e; apply core_arithmetic_eq_zero_lem_46; rw [mul_assoc, e, mul_zero]
  have := Polynomial.natDegree_le_of_dvd hd h_mvpoly_poly_hyp_12
  have hr0 : r ≠ 0 := by rintro rfl; simp at core_arithmetic_eq_zero_lem_46
  have infPlaceFinPlaceDiscrDef : h ≠ 0 := by rintro rfl; simp at core_arithmetic_eq_zero_lem_46
  rw [mul_assoc, Polynomial.natDegree_mul hr0 (mul_ne_zero hr0 infPlaceFinPlaceDiscrDef), Polynomial.natDegree_mul hr0 infPlaceFinPlaceDiscrDef] at this
  have IsPolyCoeffNatDegLePred6 : r.natDegree = 0 := by omega
  rw [Polynomial.natDegree_eq_zero] at IsPolyCoeffNatDegLePred6
  obtain ⟨c, rfl⟩ := IsPolyCoeffNatDegLePred6
  have hc : c ≠ 0 := by rintro rfl; simp at hr0
  exact (Polynomial.isUnit_C.mpr (IsUnit.mk0 c hc))

end

section
open Polynomial

section CoreArithmeticNs3162
variable {K : Type} [Field K] (p : ℕ)

def CoreArithmeticNs3162 : Set K := {z | ∃ b : ℕ, ¬ p ∣ b ∧ (b : K) * z ∈ integralClosure ℤ K}

variable {p}

theorem prime_mem_lem_32 (hp : p.Prime) {z : K} (hz : z ∈ integralClosure ℤ K) : z ∈ CoreArithmeticNs3162 (K := K) p :=
  ⟨1, hp.not_dvd_one, by simpa using hz⟩

theorem artin_galois_mem_of_prime_lem_44 (hp : p.Prime) {z w : K} (hz : z ∈ CoreArithmeticNs3162 (K := K) p) (hw : w ∈ CoreArithmeticNs3162 (K := K) p) :
    z + w ∈ CoreArithmeticNs3162 (K := K) p := by
  obtain ⟨b, hb, hbz⟩ := hz
  obtain ⟨c, hc, h_step_hyp_22396⟩ := hw
  refine ⟨b * c, fun h => (hp.dvd_mul.mp h).elim hb hc, ?_⟩
  have : ((b * c : ℕ) : K) * (z + w) = (c : K) * ((b : K) * z) + (b : K) * ((c : K) * w) := by
    push_cast; ring
  rw [this]
  exact add_mem (mul_mem (Subalgebra.natCast_mem _ c) hbz) (mul_mem (Subalgebra.natCast_mem _ b) h_step_hyp_22396)

theorem artin_galois_mem_of_prime_lem (hp : p.Prime) {z w : K} (hz : z ∈ CoreArithmeticNs3162 (K := K) p) (hw : w ∈ CoreArithmeticNs3162 (K := K) p) :
    z * w ∈ CoreArithmeticNs3162 (K := K) p := by
  obtain ⟨b, hb, hbz⟩ := hz
  obtain ⟨c, hc, h_step_hyp_22396⟩ := hw
  refine ⟨b * c, fun h => (hp.dvd_mul.mp h).elim hb hc, ?_⟩
  have : ((b * c : ℕ) : K) * (z * w) = ((b : K) * z) * ((c : K) * w) := by push_cast; ring
  rw [this]; exact mul_mem hbz h_step_hyp_22396

theorem artin_galois_mem_lem_1326 {z : K} (hz : z ∈ CoreArithmeticNs3162 (K := K) p) : -z ∈ CoreArithmeticNs3162 (K := K) p := by
  obtain ⟨b, hb, hbz⟩ := hz
  exact ⟨b, hb, by rw [mul_neg]; exact neg_mem hbz⟩

theorem artin_galois_mem_of_prime_lem_32 (hp : p.Prime) {z w : K} (hz : z ∈ CoreArithmeticNs3162 (K := K) p) (hw : w ∈ CoreArithmeticNs3162 (K := K) p) :
    z - w ∈ CoreArithmeticNs3162 (K := K) p := by
  rw [sub_eq_add_neg]; exact artin_galois_mem_of_prime_lem_44 hp hz (artin_galois_mem_lem_1326 hw)

theorem sum_mem_of_prime_lem_38 (hp : p.Prime) {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ CoreArithmeticNs3162 (K := K) p) :
    ∑ i ∈ s, f i ∈ CoreArithmeticNs3162 (K := K) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using prime_mem_lem_32 hp (zero_mem _)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact artin_galois_mem_of_prime_lem_44 hp (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem artin_galois_dvd_of_prime_lem_2 [CharZero K] (hp : p.Prime) (q : ℚ) (hq : algebraMap ℚ K q ∈ CoreArithmeticNs3162 (K := K) p) : ¬ p ∣ q.den := by
  obtain ⟨b, hb, hbq⟩ := hq
  have polynomial_rings_eq_lem_496 : b ≠ 0 := by rintro rfl; exact hb (dvd_zero p)
  have h1 : IsIntegral ℤ ((b : ℚ) * q) := by
    have : algebraMap ℚ K ((b : ℚ) * q) = (b : K) * algebraMap ℚ K q := by simp
    have h2 : IsIntegral ℤ (algebraMap ℚ K ((b : ℚ) * q)) := by
      rw [this]; exact (mem_integralClosure_iff ℤ K).mp hbq
    exact (isIntegral_algHom_iff ((Algebra.ofId ℚ K).restrictScalars ℤ) (algebraMap ℚ K).injective).mp h2
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp h1
  have hq : q = (t : ℚ) / (b : ℚ) := by
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast polynomial_rings_eq_lem_496
    rw [eq_div_iff hb']; simp at ht; rw [ht]; ring
  intro hpd
  have hd : ((q.den : ℤ)) ∣ (b : ℤ) := by
    have e : (t : ℚ) / (b : ℚ) = Rat.divInt t (b : ℤ) := by rw [Rat.divInt_eq_div]; push_cast; rfl
    rw [hq, e]
    exact Rat.den_dvd t b
  exact hb (Int.natCast_dvd_natCast.mp ((Int.natCast_dvd_natCast.mpr hpd).trans hd))

end CoreArithmeticNs3162

section Norm
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : ℕ}

theorem artin_galois_mem_lem_128 (σ : K ≃ₐ[ℚ] K) {a : K} (ha : a ∈ integralClosure ℤ K) :
    σ a ∈ integralClosure ℤ K := by
  rw [mem_integralClosure_iff] at *
  exact ha.map ((σ : K →ₐ[ℚ] K).restrictScalars ℤ)

theorem artin_galois_ne_zero_of_prime_lem_6 (hp : p.Prime) (m : ℤ) {a : K} (ha : a ∈ integralClosure ℤ K) :
    (1 + ((p : K) * m) * a) ≠ 0 ∧ (1 + ((p : K) * m) * a)⁻¹ ∈ CoreArithmeticNs3162 (K := K) p := by
  classical
  set s : K := (p : K) * m with hs
  set u : K := 1 + s * a with hu
  have h_step_hyp_59778 : s ∈ integralClosure ℤ K := mul_mem (Subalgebra.natCast_mem _ p) (Subalgebra.intCast_mem _ m)
  have h_step_hyp_29036 : u ∈ integralClosure ℤ K := add_mem (one_mem _) (mul_mem h_step_hyp_59778 ha)
  have hσ : ∀ σ : K ≃ₐ[ℚ] K, σ u = 1 + s * σ a := by intro σ; simp [hu, hs, map_add, map_mul]
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ T : Finset (K ≃ₐ[ℚ] K), ∃ y ∈ integralClosure ℤ K, ∏ σ ∈ T, σ u = 1 + s * y := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨0, zero_mem _, by simp⟩
    | insert τ T hτ ih =>
      obtain ⟨y, hy, e⟩ := ih
      refine ⟨τ a + y + s * τ a * y, add_mem (add_mem (artin_galois_mem_lem_128 τ ha) hy)
        (mul_mem (mul_mem h_step_hyp_59778 (artin_galois_mem_lem_128 τ ha)) hy), ?_⟩
      rw [Finset.prod_insert hτ, e, hσ]; ring
  obtain ⟨y, hy, hN⟩ := mvpoly_poly_tot_deg_le_lem_206 Finset.univ
  have hnorm : algebraMap ℚ K (Algebra.norm ℚ u) = 1 + s * y :=
    (Algebra.norm_eq_prod_automorphisms ℚ u).trans hN
  set q := Algebra.norm ℚ u with h_step_hyp_4582
  have h_nat_deg_eq_hyp_32 : (p : K) ≠ 0 := by exact_mod_cast hp.ne_zero
  have polynomial_rings_eq_lem_774 : IsIntegral ℤ ((q - 1) / p) := by
    have e : algebraMap ℚ K ((q - 1) / p) = (m : K) * y := by
      rw [map_div₀, map_sub, hnorm, map_one, map_natCast, hs]
      field_simp; ring
    have h2 : IsIntegral ℤ (algebraMap ℚ K ((q - 1) / p)) := by
      rw [e]; exact (mem_integralClosure_iff ℤ K).mp (mul_mem (Subalgebra.intCast_mem _ m) hy)
    exact (isIntegral_algHom_iff ((Algebra.ofId ℚ K).restrictScalars ℤ) (algebraMap ℚ K).injective).mp h2
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp polynomial_rings_eq_lem_774
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  set z : ℤ := 1 + p * t with hz
  have hqt : q = (z : ℚ) := by
    simp only [algebraMap_int_eq, eq_intCast] at ht
    rw [hz]; push_cast; rw [ht]; field_simp; ring
  have hnd : ¬ (p : ℤ) ∣ z := by
    intro h
    have h1 : (p : ℤ) ∣ 1 := (Int.dvd_add_left (dvd_mul_right (p : ℤ) t)).mp h
    have := Int.le_of_dvd one_pos h1
    have := hp.two_le
    omega
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := by
    intro h0; rw [hqt] at h0; apply hnd
    have : z = 0 := by exact_mod_cast h0
    rw [this]; exact dvd_zero _
  have hu0 : u ≠ 0 := by
    intro h0
    have : algebraMap ℚ K q = 0 := by
      rw [h_step_hyp_4582, Algebra.norm_eq_prod_automorphisms]
      exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp [h0])
    exact polynomial_rings_eq_lem_1442 ((map_eq_zero_iff _ (algebraMap ℚ K).injective).mp this)
  refine ⟨hu0, z.natAbs, fun h => hnd (Int.natCast_dvd.mpr h), ?_⟩
  have h_prod_hyp_22 : algebraMap ℚ K q = u * ∏ σ ∈ Finset.univ.erase (1 : K ≃ₐ[ℚ] K), σ u := by
    rw [h_step_hyp_4582, Algebra.norm_eq_prod_automorphisms, ← Finset.mul_prod_erase _ _ (Finset.mem_univ 1)]; rfl
  have hI : ∏ σ ∈ Finset.univ.erase (1 : K ≃ₐ[ℚ] K), σ u ∈ integralClosure ℤ K :=
    prod_mem fun σ _ => artin_galois_mem_lem_128 σ h_step_hyp_29036
  have h_mem_hyp_3330 : algebraMap ℚ K q = (z : K) := by rw [hqt]; simp
  have e1 : ((z.natAbs : ℕ) : K) = ((|z| : ℤ) : K) := by rw [← Int.natCast_natAbs]; simp
  rcases abs_choice z with h | h <;> rw [e1, h]
  · rw [← h_mem_hyp_3330, h_prod_hyp_22, mul_comm u, mul_assoc, mul_inv_cancel₀ hu0, mul_one]; exact hI
  · push_cast; rw [← h_mem_hyp_3330, h_prod_hyp_22, neg_mul, mul_comm u, mul_assoc, mul_inv_cancel₀ hu0, mul_one]; exact neg_mem hI

theorem artin_galois_eq_lem_2388 {z : K} {m : ℕ} (hm : 0 < m) (hz : z ^ m = 1) :
    z ^ NumberField.Units.torsionOrder K = 1 := by
  have hi : IsIntegral ℤ z := IsIntegral.of_pow hm (by rw [hz]; exact isIntegral_one)
  let w : NumberField.RingOfIntegers K := ⟨z, hi⟩
  have hw : w ^ m = 1 := by
    apply NumberField.RingOfIntegers.ext
    rw [NumberField.RingOfIntegers.coe_eq_algebraMap, NumberField.RingOfIntegers.coe_eq_algebraMap, map_pow,
      map_one, ← NumberField.RingOfIntegers.coe_eq_algebraMap]
    exact hz
  let v : (NumberField.RingOfIntegers K)ˣ := Units.ofPowEqOne w m hw hm.ne'
  have core_arithmetic_eq_lem_15176 : v ∈ NumberField.Units.torsion K := by
    rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    exact ⟨m, hm, Units.pow_ofPowEqOne _ _⟩
  have h1 := NumberField.Units.pow_torsionOrder_eq_one (K := K) core_arithmetic_eq_lem_15176
  have h2 : w ^ NumberField.Units.torsionOrder K = 1 := by
    have := congrArg Units.val h1
    rwa [Units.val_pow_eq_pow_val, Units.val_ofPowEqOne, Units.val_one] at this
  have h3 := congrArg (algebraMap (NumberField.RingOfIntegers K) K) h2
  rw [map_pow, map_one, ← NumberField.RingOfIntegers.coe_eq_algebraMap] at h3
  exact h3

end Norm

section PolynomialRingsNs1974
variable {K : Type} [Field K]

theorem prod_ne_zero_of_inj_lem {G : Type} [Fintype G] [DecidableEq G] (a : G → K) (ha : Function.Injective a)
    (ha0 : ∀ σ, a σ ≠ 0) (k : G → ℤ) (h_step_hyp_7516 : G) (hk : k h_step_hyp_7516 ≠ 0) :
    ∃ T : Finset K, ∀ s : K, (∀ σ, 1 + s * a σ ≠ 0) → ∏ σ, (1 + s * a σ) ^ (k σ) = 1 → s ∈ T := by
  classical
  set MatrixLinearNs2128 : K[X] := ∏ σ, (1 + X * C (a σ)) ^ (k σ).toNat
  set Pm : K[X] := ∏ σ, (1 + X * C (a σ)) ^ (-k σ).toNat
  set abelianHeightsDef_526 : K := -(a h_step_hyp_7516)⁻¹
  have hr0 : 1 + abelianHeightsDef_526 * a h_step_hyp_7516 = 0 := by simp [abelianHeightsDef_526, ha0 h_step_hyp_7516]
  have h_ne_hyp_92 : ∀ σ, σ ≠ h_step_hyp_7516 → 1 + abelianHeightsDef_526 * a σ ≠ 0 := by
    intro σ hσ h
    apply hσ; apply ha
    have : a σ = a h_step_hyp_7516 := by
      have h0 := ha0 h_step_hyp_7516
      simp only [abelianHeightsDef_526, neg_mul] at h
      field_simp at h
      linear_combination -h
    exact this
  have coeff_ne_zero_of_val_lem : MatrixLinearNs2128 - Pm ≠ 0 := by
    intro h
    have e := congrArg (eval abelianHeightsDef_526) h
    simp only [eval_sub, eval_zero, sub_eq_zero, MatrixLinearNs2128, Pm, eval_prod, eval_pow, eval_add, eval_one, eval_mul,
      eval_X, eval_C] at e
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have matrix_linear_mem_lem_1776 : ∏ σ, (1 + abelianHeightsDef_526 * a σ) ^ (-k σ).toNat = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ h_step_hyp_7516) (by rw [hr0]; exact zero_pow (by omega))
      have matrix_linear_ne_zero_lem_38 : ∏ σ, (1 + abelianHeightsDef_526 * a σ) ^ (k σ).toNat ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]; intro σ _
        by_cases hσ : σ = h_step_hyp_7516
        · subst hσ; rw [show (k σ).toNat = 0 by omega]; simp
        · exact pow_ne_zero _ (h_ne_hyp_92 σ hσ)
      exact matrix_linear_ne_zero_lem_38 (e.trans matrix_linear_mem_lem_1776)
    · have matrix_linear_mem_lem_1776 : ∏ σ, (1 + abelianHeightsDef_526 * a σ) ^ (k σ).toNat = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ h_step_hyp_7516) (by rw [hr0]; exact zero_pow (by omega))
      have matrix_linear_ne_zero_lem_38 : ∏ σ, (1 + abelianHeightsDef_526 * a σ) ^ (-k σ).toNat ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]; intro σ _
        by_cases hσ : σ = h_step_hyp_7516
        · subst hσ; rw [show (-k σ).toNat = 0 by omega]; simp
        · exact pow_ne_zero _ (h_ne_hyp_92 σ hσ)
      exact matrix_linear_ne_zero_lem_38 (e.symm.trans matrix_linear_mem_lem_1776)
  refine ⟨(MatrixLinearNs2128 - Pm).roots.toFinset, fun s hs h1 => ?_⟩
  rw [Multiset.mem_toFinset, mem_roots coeff_ne_zero_of_val_lem, IsRoot, eval_sub, sub_eq_zero]
  have hz : ∀ σ, (1 + s * a σ) ^ (k σ) = (1 + s * a σ) ^ (k σ).toNat * ((1 + s * a σ) ^ (-k σ).toNat)⁻¹ := by
    intro σ
    conv_lhs => rw [← Int.toNat_sub_toNat_neg (k σ)]
    rw [zpow_sub₀ (hs σ), zpow_natCast, zpow_natCast, div_eq_mul_inv]
  rw [Finset.prod_congr rfl (fun σ _ => hz σ), Finset.prod_mul_distrib, Finset.prod_inv_distrib] at h1
  have hm0 : ∏ σ, (1 + s * a σ) ^ (-k σ).toNat ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun σ _ => pow_ne_zero _ (hs σ)
  rw [mul_inv_eq_one₀ hm0] at h1
  simp only [MatrixLinearNs2128, Pm, eval_prod, eval_pow, eval_add, eval_one, eval_mul, eval_X, eval_C]
  exact h1

end PolynomialRingsNs1974
end

section
open Polynomial

section IsMvpolyPolyNcardExistsPred6
variable {K : Type} [Field K] [DecidableEq K]

def abelianHeightsDef_396 (h_lt_hyp_268 : Finset K) (ν : K) : K := ∏ μ ∈ h_lt_hyp_268.erase ν, (ν - μ)
def CoreArithmeticNs226 (h_lt_hyp_268 : Finset K) (ν : K) : K[X] := ∏ μ ∈ h_lt_hyp_268.erase ν, (X - C μ)
def artin_galois_eq_lem_492 (h_lt_hyp_268 : Finset K) (c : K → K) : K[X] := 1 + ∑ ν ∈ h_lt_hyp_268, C ((c ν - 1) * (abelianHeightsDef_396 h_lt_hyp_268 ν)⁻¹) * CoreArithmeticNs226 h_lt_hyp_268 ν

variable {h_lt_hyp_268 : Finset K}

theorem prod_ne_zero_lem_44 {ν : K} : abelianHeightsDef_396 h_lt_hyp_268 ν ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun μ hμ => sub_ne_zero.mpr (Finset.ne_of_mem_erase hμ).symm

theorem prod_mem_lem_148 (ν ν' : K) : (CoreArithmeticNs226 h_lt_hyp_268 ν).eval ν' = ∏ μ ∈ h_lt_hyp_268.erase ν, (ν' - μ) := by
  simp [CoreArithmeticNs226, eval_prod]

theorem artin_galois_eq_zero_lem_984 (ν : K) : (CoreArithmeticNs226 h_lt_hyp_268 ν).eval ν = abelianHeightsDef_396 h_lt_hyp_268 ν := by rw [prod_mem_lem_148]; rfl

theorem artin_galois_eq_zero_lem_486 {ν ν' : K} (hν' : ν' ∈ h_lt_hyp_268) (h : ν' ≠ ν) : (CoreArithmeticNs226 h_lt_hyp_268 ν).eval ν' = 0 := by
  rw [prod_mem_lem_148]; exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, hν'⟩) (sub_self _)

theorem artin_galois_eq_lem_6580 (c : K → K) {ν' : K} (hν' : ν' ∈ h_lt_hyp_268) : (artin_galois_eq_lem_492 h_lt_hyp_268 c).eval ν' = c ν' := by
  simp only [artin_galois_eq_lem_492, eval_add, eval_one, eval_finset_sum, eval_mul, eval_C]
  rw [Finset.sum_eq_single ν']
  · rw [artin_galois_eq_zero_lem_984]; have := prod_ne_zero_lem_44 (h_lt_hyp_268 := h_lt_hyp_268) (ν := ν'); field_simp; ring
  · intro ν _ coeff_ne_zero_of_val_lem; rw [artin_galois_eq_zero_lem_486 hν' (Ne.symm coeff_ne_zero_of_val_lem), mul_zero]
  · intro h; exact absurd hν' h

theorem artin_galois_eq_lem_5464 (σ : K ≃+* K) (h_step_hyp_61992 : ∀ ν, ν ∈ h_lt_hyp_268 ↔ σ ν ∈ h_lt_hyp_268) (ν : K) :
    (CoreArithmeticNs226 h_lt_hyp_268 ν).map (σ : K →+* K) = CoreArithmeticNs226 h_lt_hyp_268 (σ ν) := by
  simp only [CoreArithmeticNs226, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
  refine Finset.prod_nbij' (fun μ => σ μ) (fun μ => σ.symm μ) ?_ ?_ ?_ ?_ ?_
  · intro μ hμ
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hμ
    exact Finset.mem_erase.mpr ⟨fun e => h1 (σ.injective e), (h_step_hyp_61992 μ).mp h2⟩
  · intro μ hμ
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hμ
    refine Finset.mem_erase.mpr ⟨fun e => h1 (by rw [← e]; simp), ?_⟩
    rw [h_step_hyp_61992]; simpa using h2
  · intro μ _; simp
  · intro μ _; simp
  · intro μ _; rfl

theorem artin_galois_eq_lem_1822 (σ : K ≃+* K) (h_step_hyp_61992 : ∀ ν, ν ∈ h_lt_hyp_268 ↔ σ ν ∈ h_lt_hyp_268) (ν : K) : σ (abelianHeightsDef_396 h_lt_hyp_268 ν) = abelianHeightsDef_396 h_lt_hyp_268 (σ ν) := by
  simp only [abelianHeightsDef_396, map_prod, map_sub]
  refine Finset.prod_nbij' (fun μ => σ μ) (fun μ => σ.symm μ) ?_ ?_ ?_ ?_ ?_
  · intro μ hμ
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hμ
    exact Finset.mem_erase.mpr ⟨fun e => h1 (σ.injective e), (h_step_hyp_61992 μ).mp h2⟩
  · intro μ hμ
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hμ
    refine Finset.mem_erase.mpr ⟨fun e => h1 (by rw [← e]; simp), ?_⟩
    rw [h_step_hyp_61992]; simpa using h2
  · intro μ _; simp
  · intro μ _; simp
  · intro μ _; rfl

theorem artin_galois_eq_lem_2890 (σ : K ≃+* K) (h_step_hyp_61992 : ∀ ν, ν ∈ h_lt_hyp_268 ↔ σ ν ∈ h_lt_hyp_268) (c : K → K)
    (hc : ∀ ν ∈ h_lt_hyp_268, σ (c ν) = c (σ ν)) : (artin_galois_eq_lem_492 h_lt_hyp_268 c).map (σ : K →+* K) = artin_galois_eq_lem_492 h_lt_hyp_268 c := by
  simp only [artin_galois_eq_lem_492, Polynomial.map_add, Polynomial.map_one, Polynomial.map_sum, Polynomial.map_mul, map_C]
  congr 1
  refine Finset.sum_nbij' (fun ν => σ ν) (fun ν => σ.symm ν) ?_ ?_ ?_ ?_ ?_
  · intro ν hν; exact (h_step_hyp_61992 ν).mp hν
  · intro ν hν; rw [h_step_hyp_61992]; simpa using hν
  · intro ν _; simp
  · intro ν _; simp
  · intro ν hν
    rw [artin_galois_eq_lem_5464 σ h_step_hyp_61992]
    congr 2
    simp only [RingEquiv.coe_toRingHom, map_mul, map_sub, map_one, map_inv₀, hc ν hν, artin_galois_eq_lem_1822 σ h_step_hyp_61992]

theorem poly_mem_lem_40 (h_step_hyp_61992 : ∀ μ ∈ h_lt_hyp_268, μ ∈ integralClosure ℤ K) (ν : K) :
    CoreArithmeticNs226 h_lt_hyp_268 ν ∈ Polynomial.lifts (algebraMap (integralClosure ℤ K) K) := by
  refine Subsemiring.prod_mem _ fun μ hμ => ?_
  exact Polynomial.mem_lifts _ |>.mpr ⟨X - C ⟨μ, h_step_hyp_61992 μ (Finset.mem_of_mem_erase hμ)⟩, by simp⟩

end IsMvpolyPolyNcardExistsPred6
end

section
open Polynomial
variable {K : Type} [Field K]

theorem artin_galois_eq_zero_lem_584 [Algebra ℚ K] [FiniteDimensional ℚ K] (S : Finset K) (hS : (0 : K) ∉ S) :
    ∃ ℓ : K →ₗ[ℚ] ℚ, ∀ x ∈ S, ℓ x ≠ 0 := by
  classical
  let b := Module.finBasis ℚ K
  let P : K → ℚ[X] := fun x => ∑ i, C (b.repr x i) * X ^ (i : ℕ)
  have hP : ∀ x ∈ S, P x ≠ 0 := by
    intro x hx h
    apply hS
    have hr : b.repr x = 0 := by
      ext i
      have h2 := congrArg (fun q : ℚ[X] => q.coeff (i : ℕ)) h
      simp only [P, finset_sum_coeff, coeff_C_mul_X_pow, coeff_zero] at h2
      rw [Finset.sum_eq_single i] at h2
      · simpa using h2
      · intro j _ hj; rw [if_neg]; intro e; exact hj (Fin.ext e.symm)
      · intro h3; exact absurd (Finset.mem_univ i) h3
    have hx0 : x = 0 := b.repr.injective (hr.trans (map_zero _).symm)
    rw [hx0] at hx; exact hx
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ x ∈ S, P x ≠ 0 := Finset.prod_ne_zero_iff.mpr hP
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ((∏ x ∈ S, P x).roots.toFinset)
  refine ⟨∑ i : Fin (Module.finrank ℚ K), t ^ (i : ℕ) • b.coord i, fun x hx h0 => ht ?_⟩
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : (∑ i : Fin (Module.finrank ℚ K), t ^ (i : ℕ) • b.coord i) x = (P x).eval t := by
    simp only [P, LinearMap.sum_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
      smul_eq_mul, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [Multiset.mem_toFinset, mem_roots mvpoly_poly_tot_deg_le_lem_206, IsRoot, eval_prod]
  exact Finset.prod_eq_zero hx (by rw [← matrix_linear_eq_of_mvpoly_poly_lem_12]; exact h0)

theorem artin_galois_eq_lem_9314 (q : ℚ) (N : ℕ) (h : q.den ∣ N) : ∃ z : ℤ, (N : ℚ) * q = z := by
  obtain ⟨k, rfl⟩ := h
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  refine ⟨k * q.num, ?_⟩
  push_cast
  calc (q.den : ℚ) * k * q = k * (q.den * (q.num / q.den)) := by rw [Rat.num_div_den]; ring
    _ = k * q.num := by field_simp

theorem artin_galois_ne_zero_lem_646 [Algebra ℚ K] [FiniteDimensional ℚ K] (h_lt_hyp_268 : Finset K) :
    ∃ e : K → ℤ, e 0 = 0 ∧ (∀ x ∈ h_lt_hyp_268, ∀ y ∈ h_lt_hyp_268, x + y ∈ h_lt_hyp_268 → e (x + y) = e x + e y) ∧
      (∀ x ∈ h_lt_hyp_268, x ≠ 0 → e x ≠ 0) := by
  classical
  obtain ⟨ℓ, hℓ⟩ := artin_galois_eq_zero_lem_584 (h_lt_hyp_268.erase 0) (by simp)
  set N : ℕ := ∏ x ∈ h_lt_hyp_268, (ℓ x).den with hN
  have val_fld_4070 : (N : ℚ) ≠ 0 := by
    have : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => (ℓ x).den_pos.ne'
    exact_mod_cast this
  set val_fld_2370 : K →ₗ[ℚ] ℚ := (N : ℚ) • ℓ with h_le_hyp_8414
  have hcast : ∀ x ∈ h_lt_hyp_268, ((⌊val_fld_2370 x⌋ : ℤ) : ℚ) = val_fld_2370 x := fun x hx => by
    obtain ⟨z, hz⟩ := artin_galois_eq_lem_9314 (ℓ x) N (Finset.dvd_prod_of_mem _ hx)
    have : val_fld_2370 x = z := by simp only [h_le_hyp_8414, LinearMap.smul_apply, smul_eq_mul]; exact hz
    rw [this, Int.floor_intCast]
  refine ⟨fun x => ⌊val_fld_2370 x⌋, by simp, ?_, ?_⟩
  · intro x hx y hy hxy
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [hcast _ hxy, hcast _ hx, hcast _ hy, map_add]
  · intro x hx hx0 h
    have h1 := hcast x hx
    simp only [h, Int.cast_zero] at h1
    have h2 : (N : ℚ) * ℓ x = 0 := by
      have : val_fld_2370 x = (N : ℚ) * ℓ x := by simp [h_le_hyp_8414]
      rw [← this, ← h1]
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact val_fld_4070 h3
    · exact hℓ x (Finset.mem_erase.mpr ⟨hx0, hx⟩) h3

theorem coeff_exists_lem_34 [NumberField K] :
    ∃ x0 ∈ integralClosure ℤ K, x0 ≠ 0 ∧ Function.Injective (fun σ : K ≃ₐ[ℚ] K => σ x0) := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  have schemes_curves_eq_lem_3492 : ∀ σ τ : K ≃ₐ[ℚ] K, σ α = τ α → σ = τ := by
    intro σ τ h
    have key := IntermediateField.algHom_ext_of_eq_adjoin (F := ℚ) (E := K) (K := K)
      (S := (⊤ : IntermediateField ℚ K)) (s := {α}) (hS := hα.symm)
      (φ₁ := (σ : K →ₐ[ℚ] K).comp (⊤ : IntermediateField ℚ K).val)
      (φ₂ := (τ : K →ₐ[ℚ] K).comp (⊤ : IntermediateField ℚ K).val)
      (h := fun x hx => by rw [Set.mem_singleton_iff] at hx; subst hx; simpa using h)
    ext x
    have := AlgHom.congr_fun key ⟨x, IntermediateField.mem_top⟩
    simpa using this
  have halg : IsAlgebraic ℤ α := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (Algebra.IsAlgebraic.isAlgebraic α)
  obtain ⟨y, hy0, hyI⟩ := halg.exists_integral_multiple
  by_cases hα0 : α = 0
  · exact ⟨1, one_mem _, one_ne_zero, fun σ τ _ => schemes_curves_eq_lem_3492 σ τ (by simp [hα0])⟩
  · refine ⟨y • α, (mem_integralClosure_iff ℤ K).mpr hyI, smul_ne_zero hy0 hα0, fun σ τ h => schemes_curves_eq_lem_3492 σ τ ?_⟩
    simp only [map_zsmul] at h
    exact smul_right_injective K hy0 h

section NF
variable [NumberField K] [IsGalois ℚ K] [DecidableEq K]

theorem artin_galois_ne_zero_lem_86 (h_lt_hyp_268 : Finset K) (hint : ∀ ν ∈ h_lt_hyp_268, ν ∈ integralClosure ℤ K) :
    ∃ CoreArithmeticNs646 : ℤ, CoreArithmeticNs646 ≠ 0 ∧ ∀ ν ∈ h_lt_hyp_268, (CoreArithmeticNs646 : K) * (abelianHeightsDef_396 h_lt_hyp_268 ν)⁻¹ ∈ integralClosure ℤ K := by
  classical
  have h_mem_hyp_960 : ∀ ν ∈ h_lt_hyp_268, abelianHeightsDef_396 h_lt_hyp_268 ν ∈ integralClosure ℤ K := fun ν hν =>
    prod_mem fun μ hμ => sub_mem (hint ν hν) (hint μ (Finset.mem_of_mem_erase hμ))
  set P := ∏ ν ∈ h_lt_hyp_268, abelianHeightsDef_396 h_lt_hyp_268 ν with h_step_hyp_50862
  have h_mem_hyp_3946 : P ∈ integralClosure ℤ K := prod_mem h_mem_hyp_960
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun ν _ => prod_ne_zero_lem_44
  have hnI : IsIntegral ℤ (Algebra.norm ℚ P) := Algebra.isIntegral_norm ℚ ((mem_integralClosure_iff ℤ K).mp h_mem_hyp_3946)
  obtain ⟨CoreArithmeticNs646, hD0⟩ := IsIntegrallyClosed.isIntegral_iff.mp hnI
  have e : (CoreArithmeticNs646 : K) = P * ∏ σ ∈ Finset.univ.erase (1 : K ≃ₐ[ℚ] K), σ P := by
    have h1 := Algebra.norm_eq_prod_automorphisms ℚ P
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ 1), ← hD0] at h1
    simpa using h1
  refine ⟨CoreArithmeticNs646, ?_, fun ν hν => ?_⟩
  · intro h
    rw [h] at hD0
    exact hP0 (by simpa using hD0.symm)
  · have coreArithmeticDef_660 : P = abelianHeightsDef_396 h_lt_hyp_268 ν * ∏ μ ∈ h_lt_hyp_268.erase ν, abelianHeightsDef_396 h_lt_hyp_268 μ := (Finset.mul_prod_erase _ _ hν).symm
    have coeff_ne_zero_of_val_lem : abelianHeightsDef_396 h_lt_hyp_268 ν ≠ 0 := prod_ne_zero_lem_44
    rw [e]
    have : P * (∏ σ ∈ Finset.univ.erase (1 : K ≃ₐ[ℚ] K), σ P) * (abelianHeightsDef_396 h_lt_hyp_268 ν)⁻¹ =
        (∏ μ ∈ h_lt_hyp_268.erase ν, abelianHeightsDef_396 h_lt_hyp_268 μ) * (∏ σ ∈ Finset.univ.erase (1 : K ≃ₐ[ℚ] K), σ P) := by
      nth_rewrite 1 [coreArithmeticDef_660]; field_simp
    rw [this]
    exact mul_mem (prod_mem fun μ hμ => h_mem_hyp_960 μ (Finset.mem_of_mem_erase hμ))
      (prod_mem fun σ _ => artin_galois_mem_lem_128 σ h_mem_hyp_3946)

end NF

section CoreArithmeticNs3170
variable (p : ℕ) (s : K)
def CoreArithmeticNs3170 (z : K) : Prop :=
  z ≠ 0 ∧ (∃ r ∈ CoreArithmeticNs3162 (K := K) p, z = 1 + s * r) ∧ ∃ r ∈ CoreArithmeticNs3162 (K := K) p, z⁻¹ = 1 + s * r
variable {p s}
theorem poly_coeff_lt_lem (hp : p.Prime) : CoreArithmeticNs3170 p s (1 : K) :=
  ⟨one_ne_zero, ⟨0, prime_mem_lem_32 hp (zero_mem _), by simp⟩, ⟨0, prime_mem_lem_32 hp (zero_mem _), by simp⟩⟩
theorem artin_galois_eventually_lem_132 (hp : p.Prime) (hs : s ∈ CoreArithmeticNs3162 (K := K) p) {z w : K} (hz : CoreArithmeticNs3170 p s z) (hw : CoreArithmeticNs3170 p s w) :
    CoreArithmeticNs3170 p s (z * w) := by
  obtain ⟨h_step_hyp_21172, ⟨a, ha, matrix_linear_eq_lem_13958⟩, ⟨a', ha', ea'⟩⟩ := hz
  obtain ⟨hw0, ⟨b, hb, artin_galois_le_lem_2990⟩, ⟨b', hb', eb'⟩⟩ := hw
  refine ⟨mul_ne_zero h_step_hyp_21172 hw0, ⟨a + b + s * a * b, ?_, ?_⟩, ⟨a' + b' + s * a' * b', ?_, ?_⟩⟩
  · exact artin_galois_mem_of_prime_lem_44 hp (artin_galois_mem_of_prime_lem_44 hp ha hb) (artin_galois_mem_of_prime_lem hp (artin_galois_mem_of_prime_lem hp hs ha) hb)
  · rw [matrix_linear_eq_lem_13958, artin_galois_le_lem_2990]; ring
  · exact artin_galois_mem_of_prime_lem_44 hp (artin_galois_mem_of_prime_lem_44 hp ha' hb') (artin_galois_mem_of_prime_lem hp (artin_galois_mem_of_prime_lem hp hs ha') hb')
  · rw [mul_inv, ea', eb']; ring
theorem artin_galois_prop_lem_1800 {z : K} (hz : CoreArithmeticNs3170 p s z) : CoreArithmeticNs3170 p s z⁻¹ := by
  obtain ⟨h_step_hyp_21172, h1, h2⟩ := hz
  exact ⟨inv_ne_zero h_step_hyp_21172, h2, by rw [inv_inv]; exact h1⟩
theorem norm_ne_of_exp_lem (hp : p.Prime) (hs : s ∈ CoreArithmeticNs3162 (K := K) p) {z : K} (hz : CoreArithmeticNs3170 p s z) (k : ℕ) :
    CoreArithmeticNs3170 p s (z ^ k) := by
  induction k with
  | zero => simpa using poly_coeff_lt_lem hp
  | succ k ih => rw [pow_succ]; exact artin_galois_eventually_lem_132 hp hs ih hz
theorem artin_galois_prop_of_prime_lem_34 (hp : p.Prime) (hs : s ∈ CoreArithmeticNs3162 (K := K) p) {z : K} (hz : CoreArithmeticNs3170 p s z) (k : ℤ) :
    CoreArithmeticNs3170 p s (z ^ k) := by
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · simpa using norm_ne_of_exp_lem hp hs hz m
  · rw [zpow_neg, zpow_natCast]; exact artin_galois_prop_lem_1800 (norm_ne_of_exp_lem hp hs hz m)
theorem polynomial_rings_prop_lem_1200 (hp : p.Prime) (hs : s ∈ CoreArithmeticNs3162 (K := K) p) {ι : Type} (t : Finset ι) (f : ι → K)
    (h : ∀ i ∈ t, CoreArithmeticNs3170 p s (f i)) : CoreArithmeticNs3170 p s (∏ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using poly_coeff_lt_lem hp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi]
    exact artin_galois_eventually_lem_132 hp hs (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end CoreArithmeticNs3170
end

section Char
open Polynomial
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [DecidableEq K]

theorem ideal_norm_ideal_le_of_fin_place_lem {p : ℕ} (hp : p.Prime) (h_lt_hyp_268 : Finset K) (h0 : (0 : K) ∈ h_lt_hyp_268)
    (hint : ∀ ν ∈ h_lt_hyp_268, ν ∈ integralClosure ℤ K)
    (hstab : ∀ σ : K ≃ₐ[ℚ] K, ∀ ν, ν ∈ h_lt_hyp_268 ↔ σ ν ∈ h_lt_hyp_268) :
    ∃ c : K → K, c 0 = 1 ∧ (∀ ν ∈ h_lt_hyp_268, c ν ≠ 0) ∧ (∀ σ : K ≃ₐ[ℚ] K, ∀ ν ∈ h_lt_hyp_268, σ (c ν) = c (σ ν)) ∧
      (∀ a ∈ h_lt_hyp_268, ∀ b ∈ h_lt_hyp_268, a + b ∈ h_lt_hyp_268 → c (a + b) = c a * c b) ∧
      (∀ ν ∈ h_lt_hyp_268, ν ≠ 0 → ∀ k : ℕ, 0 < k → c ν ^ k ≠ 1) ∧
      (∀ ν ∈ h_lt_hyp_268, (c ν - 1) * (abelianHeightsDef_396 h_lt_hyp_268 ν)⁻¹ ∈ CoreArithmeticNs3162 (K := K) p ∧ ((c ν)⁻¹ - 1) * (abelianHeightsDef_396 h_lt_hyp_268 ν)⁻¹ ∈ CoreArithmeticNs3162 (K := K) p) := by
  classical
  obtain ⟨e, he0, matrix_linear_le_lem_250, coeff_ne_zero_of_val_lem⟩ := artin_galois_ne_zero_lem_646 h_lt_hyp_268
  obtain ⟨x0, h_step_hyp_60590, h_coeff_ne_zero_hyp_2, hinj⟩ := coeff_exists_lem_34 (K := K)
  obtain ⟨CoreArithmeticNs646, h_lt_hyp_876, hD0⟩ := artin_galois_ne_zero_lem_86 h_lt_hyp_268 hint
  have hW : 0 < NumberField.Units.torsionOrder K := NumberField.Units.torsionOrder_pos (K := K)
  have hT : ∀ ν ∈ h_lt_hyp_268.erase 0, ∃ T : Finset K, ∀ s : K, (∀ σ : K ≃ₐ[ℚ] K, 1 + s * σ x0 ≠ 0) →
      ∏ σ : K ≃ₐ[ℚ] K, (1 + s * σ x0) ^ ((NumberField.Units.torsionOrder K : ℤ) * e (σ⁻¹ ν)) = 1 → s ∈ T := by
    intro ν hν
    obtain ⟨h_lt_hyp_468, h_step_hyp_48172⟩ := Finset.mem_erase.mp hν
    exact prod_ne_zero_of_inj_lem (fun σ : K ≃ₐ[ℚ] K => σ x0) hinj (fun σ => (map_ne_zero σ).mpr h_coeff_ne_zero_hyp_2)
      (fun σ => (NumberField.Units.torsionOrder K : ℤ) * e (σ⁻¹ ν)) 1
      (mul_ne_zero (by exact_mod_cast hW.ne') (by simpa using coeff_ne_zero_of_val_lem ν h_step_hyp_48172 h_lt_hyp_468))
  choose! T h_step_hyp_3886 using hT
  have h_nat_deg_eq_hyp_32 : (p : K) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h_step_hyp_27160 : Function.Injective (fun j : ℕ => (p : K) * ((CoreArithmeticNs646 * (j : ℤ) : ℤ) : K)) := by
    intro j j' h
    have h1 : ((CoreArithmeticNs646 * (j : ℤ) : ℤ) : K) = ((CoreArithmeticNs646 * (j' : ℤ) : ℤ) : K) := mul_left_cancel₀ h_nat_deg_eq_hyp_32 h
    have h2 : CoreArithmeticNs646 * (j : ℤ) = CoreArithmeticNs646 * (j' : ℤ) := Int.cast_injective h1
    exact_mod_cast mul_left_cancel₀ h_lt_hyp_876 h2
  obtain ⟨_, ⟨j, rfl⟩, h_val_hyp_168⟩ :=
    Set.Infinite.exists_notMem_finset (Set.infinite_range_of_injective h_step_hyp_27160) ((h_lt_hyp_268.erase 0).biUnion T)
  set m : ℤ := CoreArithmeticNs646 * (j : ℤ) with hm
  set s : K := (p : K) * (m : K) with hs
  have h_step_hyp_52930 : ∀ σ : K ≃ₐ[ℚ] K, (1 + s * σ x0) ≠ 0 ∧ (1 + s * σ x0)⁻¹ ∈ CoreArithmeticNs3162 (K := K) p :=
    fun σ => artin_galois_ne_zero_of_prime_lem_6 hp m (artin_galois_mem_lem_128 σ h_step_hyp_60590)
  have h_lt_hyp_96 : s ∈ CoreArithmeticNs3162 (K := K) p :=
    prime_mem_lem_32 hp (mul_mem (Subalgebra.natCast_mem _ p) (Subalgebra.intCast_mem _ m))
  have h_step_hyp_58940 : ∀ σ : K ≃ₐ[ℚ] K, CoreArithmeticNs3170 p s (1 + s * σ x0) := by
    intro σ
    obtain ⟨h1, h2⟩ := h_step_hyp_52930 σ
    refine ⟨h1, ⟨σ x0, prime_mem_lem_32 hp (artin_galois_mem_lem_128 σ h_step_hyp_60590), rfl⟩,
      ⟨-(σ x0) * (1 + s * σ x0)⁻¹, artin_galois_mem_of_prime_lem hp (artin_galois_mem_lem_1326 (prime_mem_lem_32 hp (artin_galois_mem_lem_128 σ h_step_hyp_60590))) h2, ?_⟩⟩
    field_simp; ring
  let c : K → K := fun ν => ∏ σ : K ≃ₐ[ℚ] K, (1 + s * σ x0) ^ e (σ⁻¹ ν)
  have h_step_hyp_25974 : ∀ ν, CoreArithmeticNs3170 p s (c ν) := fun ν =>
    polynomial_rings_prop_lem_1200 hp h_lt_hyp_96 _ _ fun σ _ => artin_galois_prop_of_prime_lem_34 hp h_lt_hyp_96 (h_step_hyp_58940 σ) _
  refine ⟨c, ?_, fun ν _ => (h_step_hyp_25974 ν).1, ?_, ?_, ?_, ?_⟩
  · simp [c, he0]
  · intro τ ν hν
    simp only [c, map_prod, map_zpow₀]
    have h1 : ∀ σ : K ≃ₐ[ℚ] K, τ (1 + s * σ x0) = 1 + s * (τ * σ) x0 := by
      intro σ; simp [hs, AlgEquiv.mul_apply]
    have hinv : ∀ σ : K ≃ₐ[ℚ] K, (τ * σ)⁻¹ (τ ν) = σ⁻¹ ν := by
      intro σ
      rw [mul_inv_rev, AlgEquiv.mul_apply, ← AlgEquiv.mul_apply τ⁻¹ τ, inv_mul_cancel, AlgEquiv.one_apply]
    simp only [h1]
    exact Fintype.prod_equiv (Equiv.mulLeft τ) _ _ (fun σ => by rw [Equiv.coe_mulLeft, hinv])
  · intro a ha b hb hab
    simp only [c, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun σ _ => ?_
    rw [map_add, matrix_linear_le_lem_250 _ ((hstab σ⁻¹ a).mp ha) _ ((hstab σ⁻¹ b).mp hb)
      (by rw [← map_add]; exact (hstab σ⁻¹ _).mp hab), zpow_add₀ (h_step_hyp_52930 σ).1]
  · intro ν hν h_lt_hyp_468 k hk deriv_coeff_nat_deg_le_lem_6
    have val_fld_3716 : c ν ^ NumberField.Units.torsionOrder K = 1 := artin_galois_eq_lem_2388 hk deriv_coeff_nat_deg_le_lem_6
    have hν' : ν ∈ h_lt_hyp_268.erase 0 := Finset.mem_erase.mpr ⟨h_lt_hyp_468, hν⟩
    have mvpoly_poly_tot_deg_le_lem_206 : ∏ σ : K ≃ₐ[ℚ] K, (1 + s * σ x0) ^ ((NumberField.Units.torsionOrder K : ℤ) * e (σ⁻¹ ν)) = 1 := by
      have e1 : ∏ σ : K ≃ₐ[ℚ] K, (1 + s * σ x0) ^ ((NumberField.Units.torsionOrder K : ℤ) * e (σ⁻¹ ν)) =
          c ν ^ NumberField.Units.torsionOrder K := by
        simp only [c, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun σ _ => ?_
        rw [mul_comm (NumberField.Units.torsionOrder K : ℤ), zpow_mul, zpow_natCast]
      rw [e1, val_fld_3716]
    exact h_val_hyp_168 (Finset.mem_biUnion.mpr ⟨ν, hν', h_step_hyp_3886 ν hν' s (fun σ => (h_step_hyp_52930 σ).1) mvpoly_poly_tot_deg_le_lem_206⟩)
  · intro ν hν
    obtain ⟨_, ⟨r, hr, coreArithmeticDef_1504⟩, ⟨r', hr', h_step_hyp_34046⟩⟩ := h_step_hyp_25974 ν
    have hD : (CoreArithmeticNs646 : K) * (abelianHeightsDef_396 h_lt_hyp_268 ν)⁻¹ ∈ CoreArithmeticNs3162 (K := K) p := prime_mem_lem_32 hp (hD0 ν hν)
    have key : ∀ r ∈ CoreArithmeticNs3162 (K := K) p, (s * r) * (abelianHeightsDef_396 h_lt_hyp_268 ν)⁻¹ ∈ CoreArithmeticNs3162 (K := K) p := by
      intro r hr
      have : (s * r) * (abelianHeightsDef_396 h_lt_hyp_268 ν)⁻¹ = ((p : K) * (j : K)) * r * ((CoreArithmeticNs646 : K) * (abelianHeightsDef_396 h_lt_hyp_268 ν)⁻¹) := by
        rw [hs, hm]; push_cast; ring
      rw [this]
      exact artin_galois_mem_of_prime_lem hp (artin_galois_mem_of_prime_lem hp (prime_mem_lem_32 hp (mul_mem (Subalgebra.natCast_mem _ p)
        (Subalgebra.natCast_mem _ j))) hr) hD
    constructor
    · rw [coreArithmeticDef_1504, add_sub_cancel_left]; exact key r hr
    · rw [h_step_hyp_34046, add_sub_cancel_left]; exact key r' hr'

end Char

section Mat
open Polynomial Matrix
variable {K : Type} [Field K] [DecidableEq K] {n : ℕ}

theorem core_arithmetic_prop_of_ideal_coprime_lem (b : K) (M : Matrix (Fin n) (Fin n) K) (v : Fin n → K) : (b • M) *ᵥ v = b • (M *ᵥ v) := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem artin_galois_eq_of_matrix_lem_8 (A : Matrix (Fin n) (Fin n) K) (P : K[X]) (v : Fin n → K) (κ : K)
    (h : A *ᵥ v = κ • v) : aeval A P *ᵥ v = P.eval κ • v := by
  have hk : ∀ k : ℕ, (A ^ k) *ᵥ v = κ ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Matrix.add_mulVec, hp, hq, eval_add, add_smul]
  | monomial k a =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, eval_monomial]
    rw [core_arithmetic_prop_of_ideal_coprime_lem, hk, smul_smul]

def MatrixLinearNs1324 (h_lt_hyp_268 : Finset K) (ν : K) : K[X] := C (abelianHeightsDef_396 h_lt_hyp_268 ν)⁻¹ * CoreArithmeticNs226 h_lt_hyp_268 ν

theorem artin_galois_eq_lem_5044 {h_lt_hyp_268 : Finset K} {ν ν' : K} (hν' : ν' ∈ h_lt_hyp_268) :
    (MatrixLinearNs1324 h_lt_hyp_268 ν).eval ν' = if ν' = ν then 1 else 0 := by
  unfold MatrixLinearNs1324
  split_ifs with h
  · subst h; rw [eval_mul, eval_C, artin_galois_eq_zero_lem_984]; exact inv_mul_cancel₀ prod_ne_zero_lem_44
  · rw [eval_mul, artin_galois_eq_zero_lem_486 hν' h, mul_zero]

variable (A : Matrix (Fin n) (Fin n) K) (Ω h_lt_hyp_268 : Finset K)
  (IsConvexMeasureExistsPred82 : ∀ P : K[X], (∀ ν ∈ Ω, P.eval ν = 0) → aeval A P = 0) (hsub : Ω ⊆ h_lt_hyp_268)
include IsConvexMeasureExistsPred82 hsub

theorem sum_mem_lem_1556 : ∑ ν ∈ h_lt_hyp_268, aeval A (MatrixLinearNs1324 h_lt_hyp_268 ν) = 1 := by
  have h := IsConvexMeasureExistsPred82 (∑ ν ∈ h_lt_hyp_268, MatrixLinearNs1324 h_lt_hyp_268 ν - 1) (fun ν' hν' => by
    rw [eval_sub, eval_finset_sum, eval_one, Finset.sum_congr rfl (fun ν _ => artin_galois_eq_lem_5044 (hsub hν')),
      Finset.sum_ite_eq h_lt_hyp_268 ν' (fun _ => (1 : K)), if_pos (hsub hν'), sub_self])
  rw [map_sub, map_sum, map_one, sub_eq_zero] at h
  exact h

theorem witt_eq_lem_74 (P : K[X]) {ν : K} (hν : ν ∈ h_lt_hyp_268) :
    aeval A P * aeval A (MatrixLinearNs1324 h_lt_hyp_268 ν) = P.eval ν • aeval A (MatrixLinearNs1324 h_lt_hyp_268 ν) := by
  have h := IsConvexMeasureExistsPred82 ((P - C (P.eval ν)) * MatrixLinearNs1324 h_lt_hyp_268 ν) (fun ν' hν' => by
    rw [eval_mul, artin_galois_eq_lem_5044 (hsub hν')]
    split_ifs with h
    · subst h; simp
    · simp)
  rw [map_mul, map_sub, aeval_C, sub_mul, sub_eq_zero, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul] at h
  exact h

theorem matrix_sum_mem_lem (x : Fin n → K) : x = ∑ ν ∈ h_lt_hyp_268, aeval A (MatrixLinearNs1324 h_lt_hyp_268 ν) *ᵥ x := by
  rw [← Matrix.sum_mulVec, sum_mem_lem_1556 A Ω h_lt_hyp_268 IsConvexMeasureExistsPred82 hsub, Matrix.one_mulVec]

theorem artin_galois_eq_lem_7818 (P : K[X]) {ν : K} (hν : ν ∈ h_lt_hyp_268) (x : Fin n → K) :
    aeval A P *ᵥ (aeval A (MatrixLinearNs1324 h_lt_hyp_268 ν) *ᵥ x) = P.eval ν • (aeval A (MatrixLinearNs1324 h_lt_hyp_268 ν) *ᵥ x) := by
  rw [Matrix.mulVec_mulVec, witt_eq_lem_74 A Ω h_lt_hyp_268 IsConvexMeasureExistsPred82 hsub P hν, core_arithmetic_prop_of_ideal_coprime_lem]

theorem artin_galois_eq_lem_3862 {ν : K} (hν : ν ∈ h_lt_hyp_268) (x : Fin n → K) :
    A *ᵥ (aeval A (MatrixLinearNs1324 h_lt_hyp_268 ν) *ᵥ x) = ν • (aeval A (MatrixLinearNs1324 h_lt_hyp_268 ν) *ᵥ x) := by
  have := artin_galois_eq_lem_7818 A Ω h_lt_hyp_268 IsConvexMeasureExistsPred82 hsub X hν x
  simpa using this

theorem artin_galois_eq_zero_lem_454 {w : Fin n → K} {κ : K} (hw : A *ᵥ w = κ • w) (hκ : κ ∉ Ω) : w = 0 := by
  have h := IsConvexMeasureExistsPred82 (∏ ν ∈ Ω, (X - C ν)) (fun ν hν => by
    rw [eval_prod]; exact Finset.prod_eq_zero hν (by simp))
  have h2 := artin_galois_eq_of_matrix_lem_8 A (∏ ν ∈ Ω, (X - C ν)) w κ hw
  rw [h, Matrix.zero_mulVec, eval_prod] at h2
  have coeff_ne_zero_of_val_lem : ∏ ν ∈ Ω, eval κ (X - C ν) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro ν hν; simp only [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr (fun e => hκ (e ▸ hν))
  exact (smul_eq_zero.mp h2.symm).resolve_left coeff_ne_zero_of_val_lem

theorem artin_galois_eq_lem_7662 (c : K → K) (hmul : ∀ a ∈ h_lt_hyp_268, ∀ b ∈ h_lt_hyp_268, a + b ∈ Ω → c (a + b) = c a * c b)
    (matrix_linear_le_of_matrix_lem_2 : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K))
    (diff_deriv_eq_lem_12 : ∀ x y, A *ᵥ matrix_linear_le_of_matrix_lem_2 x y = matrix_linear_le_of_matrix_lem_2 (A *ᵥ x) y + matrix_linear_le_of_matrix_lem_2 x (A *ᵥ y)) (x y : Fin n → K) :
    aeval A (artin_galois_eq_lem_492 h_lt_hyp_268 c) *ᵥ matrix_linear_le_of_matrix_lem_2 x y = matrix_linear_le_of_matrix_lem_2 (aeval A (artin_galois_eq_lem_492 h_lt_hyp_268 c) *ᵥ x) (aeval A (artin_galois_eq_lem_492 h_lt_hyp_268 c) *ᵥ y) := by
  set θ := aeval A (artin_galois_eq_lem_492 h_lt_hyp_268 c)
  set π := fun ν => aeval A (MatrixLinearNs1324 h_lt_hyp_268 ν)
  have hx := matrix_sum_mem_lem A Ω h_lt_hyp_268 IsConvexMeasureExistsPred82 hsub x
  have hy := matrix_sum_mem_lem A Ω h_lt_hyp_268 IsConvexMeasureExistsPred82 hsub y
  have hθπ : ∀ ν ∈ h_lt_hyp_268, ∀ z, θ *ᵥ (π ν *ᵥ z) = c ν • (π ν *ᵥ z) := by
    intro ν hν z; rw [artin_galois_eq_lem_7818 A Ω h_lt_hyp_268 IsConvexMeasureExistsPred82 hsub _ hν, artin_galois_eq_lem_6580 c hν]
  have term : ∀ a ∈ h_lt_hyp_268, ∀ b ∈ h_lt_hyp_268, θ *ᵥ matrix_linear_le_of_matrix_lem_2 (π a *ᵥ x) (π b *ᵥ y) = (c a * c b) • matrix_linear_le_of_matrix_lem_2 (π a *ᵥ x) (π b *ᵥ y) := by
    intro a ha b hb
    have hw : A *ᵥ matrix_linear_le_of_matrix_lem_2 (π a *ᵥ x) (π b *ᵥ y) = (a + b) • matrix_linear_le_of_matrix_lem_2 (π a *ᵥ x) (π b *ᵥ y) := by
      rw [diff_deriv_eq_lem_12, artin_galois_eq_lem_3862 A Ω h_lt_hyp_268 IsConvexMeasureExistsPred82 hsub ha, artin_galois_eq_lem_3862 A Ω h_lt_hyp_268 IsConvexMeasureExistsPred82 hsub hb, map_smul, LinearMap.smul_apply,
        map_smul, add_smul]
    by_cases hab : a + b ∈ Ω
    · rw [artin_galois_eq_of_matrix_lem_8 A _ _ _ hw, artin_galois_eq_lem_6580 c (hsub hab), hmul a ha b hb hab]
    · rw [artin_galois_eq_zero_lem_454 A Ω h_lt_hyp_268 IsConvexMeasureExistsPred82 hsub hw hab]; simp
  have matrix_linear_eq_lem_10708 : ∀ f g : K → Fin n → K, matrix_linear_le_of_matrix_lem_2 (∑ a ∈ h_lt_hyp_268, f a) (∑ b ∈ h_lt_hyp_268, g b) = ∑ a ∈ h_lt_hyp_268, ∑ b ∈ h_lt_hyp_268, matrix_linear_le_of_matrix_lem_2 (f a) (g b) := by
    intro f g
    rw [show matrix_linear_le_of_matrix_lem_2 (∑ a ∈ h_lt_hyp_268, f a) = ∑ a ∈ h_lt_hyp_268, matrix_linear_le_of_matrix_lem_2 (f a) from map_sum matrix_linear_le_of_matrix_lem_2 f h_lt_hyp_268, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun a _ => map_sum (matrix_linear_le_of_matrix_lem_2 (f a)) g h_lt_hyp_268
  have e1 : θ *ᵥ matrix_linear_le_of_matrix_lem_2 x y = ∑ a ∈ h_lt_hyp_268, ∑ b ∈ h_lt_hyp_268, (c a * c b) • matrix_linear_le_of_matrix_lem_2 (π a *ᵥ x) (π b *ᵥ y) := by
    conv_lhs => rw [hx, hy]
    rw [matrix_linear_eq_lem_10708, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun b hb => term a ha b hb
  have e2 : matrix_linear_le_of_matrix_lem_2 (θ *ᵥ x) (θ *ᵥ y) = ∑ a ∈ h_lt_hyp_268, ∑ b ∈ h_lt_hyp_268, (c a * c b) • matrix_linear_le_of_matrix_lem_2 (π a *ᵥ x) (π b *ᵥ y) := by
    conv_lhs => rw [hx, hy]
    rw [Matrix.mulVec_sum, Matrix.mulVec_sum, matrix_linear_eq_lem_10708]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    rw [hθπ a ha, hθπ b hb, map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm]
  rw [e1, e2]

theorem artin_galois_eq_lem_1726 (c : K → K) (hc : ∀ ν ∈ h_lt_hyp_268, c ν ≠ 0) :
    aeval A (artin_galois_eq_lem_492 h_lt_hyp_268 c) * aeval A (artin_galois_eq_lem_492 h_lt_hyp_268 (fun ν => (c ν)⁻¹)) = 1 := by
  have h := IsConvexMeasureExistsPred82 (artin_galois_eq_lem_492 h_lt_hyp_268 c * artin_galois_eq_lem_492 h_lt_hyp_268 (fun ν => (c ν)⁻¹) - 1) (fun ν hν => by
    rw [eval_sub, eval_mul, artin_galois_eq_lem_6580 c (hsub hν), artin_galois_eq_lem_6580 _ (hsub hν), eval_one,
      mul_inv_cancel₀ (hc ν (hsub hν)), sub_self])
  rwa [map_sub, map_mul, map_one, sub_eq_zero] at h

theorem combinatorics_graph_iff_lem_428 (c : K → K) (h0 : (0 : K) ∈ h_lt_hyp_268) (hc0 : c 0 = 1)
    (witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ ν ∈ h_lt_hyp_268, ν ≠ 0 → ∀ k : ℕ, 0 < k → c ν ^ k ≠ 1) (k : ℕ) (hk : 0 < k) (a : Fin n → K) :
    aeval A (artin_galois_eq_lem_492 h_lt_hyp_268 c) ^ k *ᵥ a = a ↔ A *ᵥ a = 0 := by
  constructor
  · intro h
    have hπ : ∀ μ ∈ h_lt_hyp_268, μ ≠ 0 → aeval A (MatrixLinearNs1324 h_lt_hyp_268 μ) *ᵥ a = 0 := by
      intro μ hμ hμ0
      have e1 : aeval A (MatrixLinearNs1324 h_lt_hyp_268 μ) * aeval A (artin_galois_eq_lem_492 h_lt_hyp_268 c) ^ k = (c μ) ^ k • aeval A (MatrixLinearNs1324 h_lt_hyp_268 μ) := by
        rw [← map_pow, ← map_mul, mul_comm, map_mul, witt_eq_lem_74 A Ω h_lt_hyp_268 IsConvexMeasureExistsPred82 hsub _ hμ, eval_pow, artin_galois_eq_lem_6580 c hμ]
      have e2 := congrArg (fun M => M *ᵥ a) e1
      simp only [← Matrix.mulVec_mulVec, h, core_arithmetic_prop_of_ideal_coprime_lem] at e2
      have matrix_linear_eq_lem_9940 : ((c μ) ^ k - 1) • (aeval A (MatrixLinearNs1324 h_lt_hyp_268 μ) *ᵥ a) = 0 := by rw [sub_smul, one_smul, ← e2, sub_self]
      exact (smul_eq_zero.mp matrix_linear_eq_lem_9940).resolve_left (sub_ne_zero.mpr (witt_subspace_prop_of_mvpoly_poly_lem_138 μ hμ hμ0 k hk))
    have ha : a = aeval A (MatrixLinearNs1324 h_lt_hyp_268 0) *ᵥ a := by
      conv_lhs => rw [matrix_sum_mem_lem A Ω h_lt_hyp_268 IsConvexMeasureExistsPred82 hsub a]
      rw [Finset.sum_eq_single (0 : K)]
      · intro μ hμ hμ0; exact hπ μ hμ hμ0
      · intro h; exact absurd h0 h
    rw [ha, artin_galois_eq_lem_3862 A Ω h_lt_hyp_268 IsConvexMeasureExistsPred82 hsub h0, zero_smul]
  · intro h
    have h1 : aeval A (artin_galois_eq_lem_492 h_lt_hyp_268 c) *ᵥ a = a := by
      rw [artin_galois_eq_of_matrix_lem_8 A _ a 0 (by rw [h, zero_smul]), artin_galois_eq_lem_6580 c h0, hc0, one_smul]
    clear hk
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h1, ih]

end Mat

section Core
open Polynomial Matrix
variable {n : ℕ}

theorem matrix_eq_lem_754 {K : Type} [Field K] [Algebra ℚ K] (A : Matrix (Fin n) (Fin n) ℚ) :
    (Algebra.ofId ℚ K).mapMatrix A = A.map (algebraMap ℚ K) := by
  ext i j; simp

theorem artin_galois_eq_of_matrix_lem_82 {K : Type} [Field K] [Algebra ℚ K] (A : Matrix (Fin n) (Fin n) ℚ) (q : ℚ[X]) :
    aeval (A.map (algebraMap ℚ K)) (q.map (algebraMap ℚ K)) = (aeval A q).map (algebraMap ℚ K) := by
  rw [aeval_map_algebraMap, ← matrix_eq_lem_754, Polynomial.aeval_algHom_apply, matrix_eq_lem_754]

theorem artin_galois_eq_zero_of_matrix_separable_lem {K : Type} [Field K] [Algebra ℚ K] [DecidableEq K] (A : Matrix (Fin n) (Fin n) ℚ)
    (hsep : (minpoly ℚ A).Separable) (h_step_hyp_47738 : Splits ((minpoly ℚ A).map (algebraMap ℚ K))) :
    ∀ P : K[X], (∀ ν ∈ ((minpoly ℚ A).map (algebraMap ℚ K)).roots.toFinset, P.eval ν = 0) →
      aeval (A.map (algebraMap ℚ K)) P = 0 := by
  set artinGaloisDef_710 := (minpoly ℚ A).map (algebraMap ℚ K) with hfK
  have h_step_hyp_18768 : artinGaloisDef_710.Monic := (minpoly.monic (Algebra.IsIntegral.isIntegral A)).map _
  have hnd : artinGaloisDef_710.roots.Nodup := nodup_roots hsep.map
  have mvpoly_poly_tot_deg_le_lem_206 : artinGaloisDef_710 = (artinGaloisDef_710.roots.map fun a => X - C a).prod := h_step_hyp_47738.eq_prod_roots_of_monic h_step_hyp_18768
  have core_arithmetic_eq_zero_lem_46 : aeval (A.map (algebraMap ℚ K)) artinGaloisDef_710 = 0 := by
    rw [hfK, artin_galois_eq_of_matrix_lem_82, minpoly.aeval, Matrix.map_zero _ (map_zero _)]
  intro P hP
  by_cases hP0 : P = 0
  · simp [hP0]
  have hdvd : artinGaloisDef_710 ∣ P := by
    rw [mvpoly_poly_tot_deg_le_lem_206]
    refine (Multiset.prod_X_sub_C_dvd_iff_le_roots hP0 _).mpr ?_
    rw [Multiset.le_iff_subset hnd]
    intro ν hν
    exact (mem_roots hP0).mpr (hP ν (Multiset.mem_toFinset.mpr hν))
  obtain ⟨Q, hQ⟩ := hdvd
  rw [hQ, map_mul, core_arithmetic_eq_zero_lem_46, zero_mul]

theorem artin_galois_iff_lem_394 {K : Type} [Field K] [Algebra ℚ K] (f : ℚ[X]) (hf : f ≠ 0) (σ : K ≃ₐ[ℚ] K) (ν : K) :
    ν ∈ (f.map (algebraMap ℚ K)).roots ↔ σ ν ∈ (f.map (algebraMap ℚ K)).roots := by
  rw [mem_roots_map hf, mem_roots_map hf, ← aeval_def, ← aeval_def, Polynomial.aeval_algHom_apply]
  exact ⟨fun h => by rw [h, map_zero], fun h => σ.injective (by rw [h, map_zero])⟩

theorem artin_galois_mem_of_matrix_lem_8 {K : Type} [Field K] [Algebra ℚ K] (B : Matrix (Fin n) (Fin n) ℤ) (ν : K)
    (hν : ν ∈ ((minpoly ℚ (B.map (Int.cast : ℤ → ℚ))).map (algebraMap ℚ K)).roots) :
    ν ∈ integralClosure ℤ K := by
  set A := B.map (Int.cast : ℤ → ℚ)
  have core_arithmetic_eq_zero_lem_46 : minpoly ℚ A ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral A)
  have hch : aeval A (B.charpoly) = 0 := by
    have h1 := Polynomial.aeval_algHom_apply (Algebra.ofId ℤ ℚ).mapMatrix B B.charpoly
    rw [Matrix.aeval_self_charpoly, map_zero] at h1
    have h2 : (Algebra.ofId ℤ ℚ).mapMatrix B = A := by ext i j; simp [A]
    rwa [h2] at h1
  have hdvd : minpoly ℚ A ∣ B.charpoly.map (algebraMap ℤ ℚ) := by
    apply minpoly.dvd; rw [aeval_map_algebraMap]; exact hch
  rw [mem_roots_map core_arithmetic_eq_zero_lem_46, ← aeval_def] at hν
  obtain ⟨Q, hQ⟩ := hdvd
  have h3 : aeval ν (B.charpoly.map (algebraMap ℤ ℚ)) = 0 := by rw [hQ, map_mul, hν, zero_mul]
  rw [aeval_map_algebraMap] at h3
  exact (mem_integralClosure_iff ℤ K).mpr ⟨B.charpoly, Matrix.charpoly_monic B, by rw [← aeval_def]; exact h3⟩

variable (L : MatrixMatrixSumStruct n)

theorem matrix_sum_eq_lem_132 (K : Type) [Field K] [Algebra ℚ K] (x : Fin n → ℚ) :
    (ad L ℚ x).map (algebraMap ℚ K) = ad L K (fun i => algebraMap ℚ K (x i)) := by
  ext a b; simp [core_arithmetic_eq_lem_188, Matrix.map_apply, map_sum, map_mul]

theorem matrix_mem_lem_42 (t : Fin n → ℤ) : ad L ℚ (fun i => (t i : ℚ)) = (ad L ℤ t).map (Int.cast : ℤ → ℚ) := by
  ext a b; simp [core_arithmetic_eq_lem_188, Matrix.map_apply]

theorem artin_galois_mem_lem_824 {p : ℕ} {q : ℚ} (h : ¬ p ∣ q.den) : q ∈ CoreArithmeticNs3162 (K := ℚ) p := by
  refine ⟨q.den, h, ?_⟩
  have : (q.den : ℚ) * q = (q.num : ℚ) := by rw [mul_comm]; exact Rat.mul_den_eq_num q
  rw [this]; exact Subalgebra.intCast_mem _ _

theorem matrix_linear_prop_of_matrix_lem (p : ℕ) (hp : p.Prime) (t : Fin n → ℤ)
    (polynomial_rings_eq_of_mvpoly_poly_lem_1140 : Squarefree (minpoly ℚ (ad L ℚ (fun i => (t i : ℚ))))) :
    ∃ g g' : ℚ[X], aeval (ad L ℚ (fun i => (t i : ℚ))) g * aeval (ad L ℚ (fun i => (t i : ℚ))) g' = 1 ∧
      g.eval 0 = 1 ∧ g'.eval 0 = 1 ∧ (∀ k, ¬ p ∣ (g.coeff k).den) ∧ (∀ k, ¬ p ∣ (g'.coeff k).den) ∧
      (∀ x v : Fin n → ℚ, aeval (ad L ℚ (fun i => (t i : ℚ))) g *ᵥ (ad L ℚ x *ᵥ v) =
        ad L ℚ (aeval (ad L ℚ (fun i => (t i : ℚ))) g *ᵥ x) *ᵥ (aeval (ad L ℚ (fun i => (t i : ℚ))) g *ᵥ v)) ∧
      (∀ x v : Fin n → ℚ, aeval (ad L ℚ (fun i => (t i : ℚ))) g' *ᵥ (ad L ℚ x *ᵥ v) =
        ad L ℚ (aeval (ad L ℚ (fun i => (t i : ℚ))) g' *ᵥ x) *ᵥ (aeval (ad L ℚ (fun i => (t i : ℚ))) g' *ᵥ v)) ∧
      (∀ m : ℕ, 0 < m → ∀ a, aeval (ad L ℚ (fun i => (t i : ℚ))) g ^ m *ᵥ a = a ↔
        ad L ℚ (fun i => (t i : ℚ)) *ᵥ a = 0) := by
  classical
  set A := ad L ℚ (fun i => (t i : ℚ)) with hA
  set f := minpoly ℚ A with h_step_hyp_24744
  have hsep : f.Separable := by
    first
    | exact PerfectField.separable_iff_squarefree.mpr polynomial_rings_eq_of_mvpoly_poly_lem_1140
    | exact separable_iff_squarefree.mpr polynomial_rings_eq_of_mvpoly_poly_lem_1140
    | exact Polynomial.separable_iff_squarefree.mpr polynomial_rings_eq_of_mvpoly_poly_lem_1140
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral A)
  let K := f.SplittingField
  haveI : NumberField K := ⟨⟩
  haveI : IsGalois ℚ K := IsGalois.of_separable_splitting_field hsep
  set Ω : Finset K := (f.map (algebraMap ℚ K)).roots.toFinset with h_step_hyp_61992
  set h_lt_hyp_268 : Finset K := insert 0 Ω with h_ne_zero_hyp_572
  have hsub : Ω ⊆ h_lt_hyp_268 := Finset.subset_insert _ _
  have h0 : (0 : K) ∈ h_lt_hyp_268 := Finset.mem_insert_self _ _
  have hstab : ∀ σ : K ≃ₐ[ℚ] K, ∀ ν, ν ∈ h_lt_hyp_268 ↔ σ ν ∈ h_lt_hyp_268 := by
    intro σ ν
    simp only [h_ne_zero_hyp_572, h_step_hyp_61992, Finset.mem_insert, Multiset.mem_toFinset]
    rw [← artin_galois_iff_lem_394 f core_arithmetic_eq_zero_lem_46 σ ν, map_eq_zero_iff σ σ.injective]
  have hint : ∀ ν ∈ h_lt_hyp_268, ν ∈ integralClosure ℤ K := by
    intro ν hν
    rcases Finset.mem_insert.mp hν with h | h
    · rw [h]; exact zero_mem _
    · have hAB : A = (ad L ℤ t).map (Int.cast : ℤ → ℚ) := by rw [hA]; exact matrix_mem_lem_42 L t
      have h' : ν ∈ ((minpoly ℚ ((ad L ℤ t).map (Int.cast : ℤ → ℚ))).map (algebraMap ℚ K)).roots := by
        rw [← hAB]; simpa [h_step_hyp_61992, h_step_hyp_24744] using h
      exact artin_galois_mem_of_matrix_lem_8 (ad L ℤ t) ν h'
  obtain ⟨c, hc0, h_ne_zero_hyp_144, h_step_hyp_13646, h_eq_hyp_7226, h_step_hyp_8906, hcR⟩ := ideal_norm_ideal_le_of_fin_place_lem hp h_lt_hyp_268 h0 hint hstab
  have log_height_finrank_le_lem_62 : ∀ c' : K → K, (∀ σ : K ≃ₐ[ℚ] K, ∀ ν ∈ h_lt_hyp_268, σ (c' ν) = c' (σ ν)) →
      ∃ q : ℚ[X], q.map (algebraMap ℚ K) = artin_galois_eq_lem_492 h_lt_hyp_268 c' := by
    intro c' hc'
    have hfix : ∀ σ : K ≃ₐ[ℚ] K, (artin_galois_eq_lem_492 h_lt_hyp_268 c').map (σ.toRingEquiv : K →+* K) = artin_galois_eq_lem_492 h_lt_hyp_268 c' :=
      fun σ => artin_galois_eq_lem_2890 σ.toRingEquiv (hstab σ) c' (hc' σ)
    have hl : artin_galois_eq_lem_492 h_lt_hyp_268 c' ∈ lifts (algebraMap ℚ K) := by
      rw [lifts_iff_coeff_lifts]; intro k
      have hk : (artin_galois_eq_lem_492 h_lt_hyp_268 c').coeff k ∈ (⊥ : IntermediateField ℚ K) := (IsGalois.mem_bot_iff_fixed _).mpr fun σ => by
        have := congrArg (fun P => P.coeff k) (hfix σ); simpa [coeff_map] using this
      exact IntermediateField.mem_bot.mp hk
    exact (mem_lifts _).mp hl
  have h_step_hyp_47438 : ∀ σ : K ≃ₐ[ℚ] K, ∀ ν ∈ h_lt_hyp_268, σ ((fun ν => (c ν)⁻¹) ν) = (fun ν => (c ν)⁻¹) (σ ν) := by
    intro σ ν hν; simp only [map_inv₀, h_step_hyp_13646 σ ν hν]
  obtain ⟨matrixDetDef_12, h_step_hyp_18892⟩ := log_height_finrank_le_lem_62 c h_step_hyp_13646
  obtain ⟨h_step_hyp_28714, h_le_hyp_2140⟩ := log_height_finrank_le_lem_62 _ h_step_hyp_47438
  have h_step_hyp_40776 : ∀ c' : K → K, (∀ ν ∈ h_lt_hyp_268, (c' ν - 1) * (abelianHeightsDef_396 h_lt_hyp_268 ν)⁻¹ ∈ CoreArithmeticNs3162 (K := K) p) →
      ∀ q : ℚ[X], q.map (algebraMap ℚ K) = artin_galois_eq_lem_492 h_lt_hyp_268 c' → ∀ k, ¬ p ∣ (q.coeff k).den := by
    intro c' hc' q hq k
    apply artin_galois_dvd_of_prime_lem_2 (K := K) hp
    have : algebraMap ℚ K (q.coeff k) = (artin_galois_eq_lem_492 h_lt_hyp_268 c').coeff k := by rw [← hq, coeff_map]
    rw [this]
    simp only [artin_galois_eq_lem_492, coeff_add, coeff_one, finset_sum_coeff, coeff_C_mul]
    refine artin_galois_mem_of_prime_lem_44 hp ?_ (sum_mem_of_prime_lem_38 hp _ _ fun ν hν => artin_galois_mem_of_prime_lem hp (hc' ν hν) (prime_mem_lem_32 hp ?_))
    · split_ifs
      · exact prime_mem_lem_32 hp (one_mem _)
      · exact prime_mem_lem_32 hp (zero_mem _)
    · have hl := poly_mem_lem_40 (h_lt_hyp_268 := h_lt_hyp_268) hint ν
      rw [lifts_iff_coeff_lifts] at hl
      obtain ⟨z, hz⟩ := hl k
      rw [← hz]; exact z.2
  have IsConvexMeasureExistsPred82 := artin_galois_eq_zero_of_matrix_separable_lem (K := K) A hsep (SplittingField.splits f)
  set h_eq_hyp_9692 := A.map (algebraMap ℚ K) with h_step_hyp_19434
  have hAK : h_eq_hyp_9692 = ad L K (fun i => (t i : K)) := by
    rw [h_step_hyp_19434, hA, matrix_sum_eq_lem_132]; congr 1 <;> (try funext i) <;> (try simp)
  let matrix_linear_le_of_matrix_lem_2 : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K) :=
    LinearMap.mk₂ K (fun x y => ad L K x *ᵥ y)
      (fun x x' y => by simp only [matrix_linear_eq_lem_7480, Matrix.add_mulVec])
      (fun a x y => by simp only [matrix_linear_eq_zero_lem_1314]; exact core_arithmetic_prop_of_ideal_coprime_lem a _ y)
      (fun x y y' => Matrix.mulVec_add _ _ _)
      (fun a x y => Matrix.mulVec_smul _ _ _)
  have h_step_hyp_47926 : ∀ x y, matrix_linear_le_of_matrix_lem_2 x y = ad L K x *ᵥ y := fun x y => rfl
  have diff_deriv_eq_lem_12 : ∀ x y, h_eq_hyp_9692 *ᵥ matrix_linear_le_of_matrix_lem_2 x y = matrix_linear_le_of_matrix_lem_2 (h_eq_hyp_9692 *ᵥ x) y + matrix_linear_le_of_matrix_lem_2 x (h_eq_hyp_9692 *ᵥ y) := by
    intro x y
    simp only [h_step_hyp_47926]
    rw [hAK, artin_galois_eq_lem_1978, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sub_add_cancel]
  have hmul : ∀ a ∈ h_lt_hyp_268, ∀ b ∈ h_lt_hyp_268, a + b ∈ Ω → c (a + b) = c a * c b :=
    fun a ha b hb hab => h_eq_hyp_7226 a ha b hb (hsub hab)
  have hmul' : ∀ a ∈ h_lt_hyp_268, ∀ b ∈ h_lt_hyp_268, a + b ∈ Ω → (c (a + b))⁻¹ = (c a)⁻¹ * (c b)⁻¹ :=
    fun a ha b hb hab => by rw [h_eq_hyp_7226 a ha b hb (hsub hab), mul_inv]
  have h_inj_hyp_140 : Function.Injective (fun v : Fin n → ℚ => fun i => algebraMap ℚ K (v i)) :=
    fun v w h => funext fun i => (algebraMap ℚ K).injective (congrFun h i)
  have h_cont_hyp_126 : ∀ (M : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ),
      (fun i => algebraMap ℚ K ((M *ᵥ v) i)) = M.map (algebraMap ℚ K) *ᵥ (fun i => algebraMap ℚ K (v i)) :=
    fun M v => funext fun i => RingHom.map_mulVec _ M v i
  have h_step_hyp_9248 : (aeval A matrixDetDef_12).map (algebraMap ℚ K) = aeval h_eq_hyp_9692 (artin_galois_eq_lem_492 h_lt_hyp_268 c) := by
    rw [← h_step_hyp_18892, h_step_hyp_19434, artin_galois_eq_of_matrix_lem_82]
  have h_deg_le_hyp_2 : (aeval A h_step_hyp_28714).map (algebraMap ℚ K) = aeval h_eq_hyp_9692 (artin_galois_eq_lem_492 h_lt_hyp_268 (fun ν => (c ν)⁻¹)) := by
    rw [← h_le_hyp_2140, h_step_hyp_19434, artin_galois_eq_of_matrix_lem_82]
  have h_step_hyp_53898 : ∀ (q : ℚ[X]) (c' : K → K), q.map (algebraMap ℚ K) = artin_galois_eq_lem_492 h_lt_hyp_268 c' →
      (∀ a ∈ h_lt_hyp_268, ∀ b ∈ h_lt_hyp_268, a + b ∈ Ω → c' (a + b) = c' a * c' b) →
      ∀ x v : Fin n → ℚ, aeval A q *ᵥ (ad L ℚ x *ᵥ v) = ad L ℚ (aeval A q *ᵥ x) *ᵥ (aeval A q *ᵥ v) := by
    intro q c' hq hm x v
    apply h_inj_hyp_140
    have h_step_hyp_29984 : (aeval A q).map (algebraMap ℚ K) = aeval h_eq_hyp_9692 (artin_galois_eq_lem_492 h_lt_hyp_268 c') := by rw [← hq, h_step_hyp_19434, artin_galois_eq_of_matrix_lem_82]
    simp only [h_cont_hyp_126, matrix_sum_eq_lem_132, h_step_hyp_29984]
    have := artin_galois_eq_lem_7662 h_eq_hyp_9692 Ω h_lt_hyp_268 IsConvexMeasureExistsPred82 hsub c' hm matrix_linear_le_of_matrix_lem_2 diff_deriv_eq_lem_12 (fun i => algebraMap ℚ K (x i)) (fun i => algebraMap ℚ K (v i))
    simp only [h_step_hyp_47926] at this
    rw [this]
  have h_step_hyp_13654 : ∀ (q : ℚ[X]) (c' : K → K), q.map (algebraMap ℚ K) = artin_galois_eq_lem_492 h_lt_hyp_268 c' → c' 0 = 1 → q.eval 0 = 1 := by
    intro q c' hq h1
    apply (algebraMap ℚ K).injective
    rw [map_one, ← Polynomial.coeff_zero_eq_eval_zero, ← coeff_map, hq, Polynomial.coeff_zero_eq_eval_zero,
      artin_galois_eq_lem_6580 c' h0, h1]
  refine ⟨matrixDetDef_12, h_step_hyp_28714, ?_, h_step_hyp_13654 matrixDetDef_12 c h_step_hyp_18892 hc0, h_step_hyp_13654 h_step_hyp_28714 _ h_le_hyp_2140 (by simp [hc0]),
    h_step_hyp_40776 c (fun ν hν => (hcR ν hν).1) matrixDetDef_12 h_step_hyp_18892, h_step_hyp_40776 _ (fun ν hν => (hcR ν hν).2) h_step_hyp_28714 h_le_hyp_2140,
    h_step_hyp_53898 matrixDetDef_12 c h_step_hyp_18892 hmul, h_step_hyp_53898 h_step_hyp_28714 _ h_le_hyp_2140 hmul', ?_⟩
  · apply Matrix.map_injective (algebraMap ℚ K).injective
    beta_reduce
    rw [Matrix.map_mul, h_step_hyp_9248, h_deg_le_hyp_2, artin_galois_eq_lem_1726 h_eq_hyp_9692 Ω h_lt_hyp_268 IsConvexMeasureExistsPred82 hsub c h_ne_zero_hyp_144, Matrix.map_one _ (map_zero _) (map_one _)]
  · intro m hm a
    rw [← h_inj_hyp_140.eq_iff, ← h_inj_hyp_140.eq_iff (b := 0)]
    simp only [h_cont_hyp_126, Matrix.map_pow, h_step_hyp_9248]
    have := combinatorics_graph_iff_lem_428 h_eq_hyp_9692 Ω h_lt_hyp_268 IsConvexMeasureExistsPred82 hsub c h0 hc0 h_step_hyp_8906 m hm (fun i => algebraMap ℚ K (a i))
    rw [this]
    simp [h_step_hyp_19434] <;> exact Iff.rfl

end Core

section Dom
open Matrix Polynomial
variable {n : ℕ} (L : MatrixMatrixSumStruct n)

theorem artin_galois_eq_zero_lem_468 (R : Type) [CommRing R] : ad L R 0 = 0 := by simp [ad]

theorem matrix_linear_eq_lem_3200 (R : Type) [CommRing R] (l : Fin n) : ad L R (Pi.single l 1) = CoreArithmeticNs782 L R l := by
  rw [sum_eq_lem_794]; simp [Pi.single_apply]

theorem matrix_eq_lem_2996 (a b : Fin n → ℝ) : a ⬝ᵥ (matrix_linear_mem_lem_2370 L ℝ *ᵥ b) = (ad L ℝ a * ad L ℝ b).trace := by
  rw [sum_eq_lem_794, sum_eq_lem_794, Finset.sum_mul_sum, Matrix.trace_sum]
  simp only [dotProduct, Matrix.mulVec, matrix_eq_lem_1446, Finset.mul_sum, Matrix.trace_sum, smul_mul_smul_comm,
    Matrix.trace_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem artin_galois_eq_of_matrix_lem_10 (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (Mᵀ * matrix_linear_mem_lem_2370 L ℝ * M) i j = (ad L ℝ (fun k => M k i) * ad L ℝ (fun k => M k j)).trace := by
  rw [← matrix_eq_lem_2996]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

local notation "rR" => (algebraMap ℚ ℝ)

theorem matrix_eq_lem_2210 (M N : Matrix (Fin n) (Fin n) ℚ) : (M * N).map rR = M.map rR * N.map rR :=
  Matrix.map_mul

theorem artin_galois_eq_of_matrix_lem_40 (θ : Matrix (Fin n) (Fin n) ℚ) (h_lin_indep_hyp_32 : ∀ x, θ * ad L ℚ x = ad L ℚ (θ *ᵥ x) * θ)
    (x : Fin n → ℝ) : θ.map rR * ad L ℝ x = ad L ℝ (θ.map rR *ᵥ x) * θ.map rR := by
  set h_eq_hyp_9518 := θ.map rR
  have hb : ∀ i, h_eq_hyp_9518 * CoreArithmeticNs782 L ℝ i = ad L ℝ (fun k => h_eq_hyp_9518 k i) * h_eq_hyp_9518 := by
    intro i
    have h := congrArg (fun M => M.map rR) (h_lin_indep_hyp_32 (Pi.single i 1))
    simp only [matrix_eq_lem_2210, matrix_sum_eq_lem_132] at h
    have e1 : (fun j => rR ((Pi.single i (1 : ℚ) : Fin n → ℚ) j)) = Pi.single i 1 := by
      funext j; by_cases hj : j = i <;> simp [Pi.single_apply, hj]
    have e2 : (fun j => rR ((θ *ᵥ Pi.single i 1) j)) = fun k => h_eq_hyp_9518 k i := by
      funext k; simp [h_eq_hyp_9518, Matrix.mulVec_single_one]
    rw [e1, e2, matrix_linear_eq_lem_3200] at h
    exact h
  have h_le_hyp_8698 : h_eq_hyp_9518 *ᵥ x = ∑ i, x i • (fun k => h_eq_hyp_9518 k i) := by
    ext k; simp [Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply]
  rw [sum_eq_lem_794 L ℝ x, h_le_hyp_8698, sum_mem_lem_2116, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [matrix_linear_eq_zero_lem_1314, mul_smul_comm, smul_mul_assoc, hb]

theorem abs_eq_lem_8 (θ β X : Matrix (Fin n) (Fin n) ℝ) (h1 : θ * β = 1) (h2 : β * θ = 1) (k : ℕ) :
    (θ * X * β) ^ k = θ * X ^ k * β := by
  induction k with
  | zero => simp [h1]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc θ * X ^ k * β * (θ * X * β) = θ * X ^ k * (β * θ) * X * β := by simp only [Matrix.mul_assoc]
      _ = θ * (X ^ k * X) * β := by rw [h2, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem artin_galois_mem_of_matrix_lem_10 (θ β : Matrix (Fin n) (Fin n) ℚ) (h_step_hyp_13344 : θ * β = 1) (h_eq_hyp_3984 : β * θ = 1)
    (h_lin_indep_hyp_32 : ∀ x, θ * ad L ℚ x = ad L ℚ (θ *ᵥ x) * θ) (J : Fin n → ℝ) (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L) :
    θ.map rR *ᵥ J ∈ matrix_linear_nonempty_lem_12 L := by
  set h_eq_hyp_9518 := θ.map rR with h_card_le_hyp_206
  set h_step_hyp_18740 := β.map rR with h_prod_mem_hyp_30
  have h1 : h_eq_hyp_9518 * h_step_hyp_18740 = 1 := by rw [h_card_le_hyp_206, h_prod_mem_hyp_30, ← matrix_eq_lem_2210, h_step_hyp_13344, Matrix.map_one _ (map_zero _) (map_one _)]
  have h2 : h_step_hyp_18740 * h_eq_hyp_9518 = 1 := by rw [h_card_le_hyp_206, h_prod_mem_hyp_30, ← matrix_eq_lem_2210, h_eq_hyp_3984, Matrix.map_one _ (map_zero _) (map_one _)]
  have hconj : ∀ x : Fin n → ℝ, ad L ℝ (h_eq_hyp_9518 *ᵥ x) = h_eq_hyp_9518 * ad L ℝ x * h_step_hyp_18740 := by
    intro x
    calc ad L ℝ (h_eq_hyp_9518 *ᵥ x) = ad L ℝ (h_eq_hyp_9518 *ᵥ x) * (h_eq_hyp_9518 * h_step_hyp_18740) := by rw [h1, Matrix.mul_one]
      _ = h_eq_hyp_9518 * ad L ℝ x * h_step_hyp_18740 := by rw [← Matrix.mul_assoc, ← artin_galois_eq_of_matrix_lem_40      L θ h_lin_indep_hyp_32 x]
  have hK : h_eq_hyp_9518ᵀ * matrix_linear_mem_lem_2370 L ℝ * h_eq_hyp_9518 = matrix_linear_mem_lem_2370 L ℝ := by
    ext i j
    rw [artin_galois_eq_of_matrix_lem_10, matrix_eq_lem_1446]
    have e : ∀ l, (fun k => h_eq_hyp_9518 k l) = h_eq_hyp_9518 *ᵥ Pi.single l 1 := by
      intro l; ext k; simp [Matrix.mulVec_single_one]
    rw [e i, e j, hconj, hconj, matrix_linear_eq_lem_3200, matrix_linear_eq_lem_3200]
    have : h_eq_hyp_9518 * CoreArithmeticNs782 L ℝ i * h_step_hyp_18740 * (h_eq_hyp_9518 * CoreArithmeticNs782 L ℝ j * h_step_hyp_18740) = h_eq_hyp_9518 * (CoreArithmeticNs782 L ℝ i * CoreArithmeticNs782 L ℝ j * h_step_hyp_18740) := by
      calc h_eq_hyp_9518 * CoreArithmeticNs782 L ℝ i * h_step_hyp_18740 * (h_eq_hyp_9518 * CoreArithmeticNs782 L ℝ j * h_step_hyp_18740) = h_eq_hyp_9518 * CoreArithmeticNs782 L ℝ i * (h_step_hyp_18740 * h_eq_hyp_9518) * CoreArithmeticNs782 L ℝ j * h_step_hyp_18740 := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [h2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]
  have h_le_hyp_2330 : matrix_linear_mem_lem_2370 L ℝ * h_eq_hyp_9518 = h_step_hyp_18740ᵀ * matrix_linear_mem_lem_2370 L ℝ := by
    calc matrix_linear_mem_lem_2370 L ℝ * h_eq_hyp_9518 = (h_eq_hyp_9518 * h_step_hyp_18740)ᵀ * (matrix_linear_mem_lem_2370 L ℝ * h_eq_hyp_9518) := by rw [h1, Matrix.transpose_one, Matrix.one_mul]
      _ = h_step_hyp_18740ᵀ * (h_eq_hyp_9518ᵀ * matrix_linear_mem_lem_2370 L ℝ * h_eq_hyp_9518) := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = h_step_hyp_18740ᵀ * matrix_linear_mem_lem_2370 L ℝ := by rw [hK]
  obtain ⟨hc, hpd⟩ := matrix_eq_zero_lem_168
  refine ⟨?_, ?_⟩
  · rw [hconj, abs_eq_lem_8 _ _ _ h1 h2, hc, Matrix.mul_neg, Matrix.neg_mul]
  · rw [hconj, abs_eq_lem_8 _ _ _ h1 h2]
    have e : -(matrix_linear_mem_lem_2370 L ℝ * (1 + (2 : ℝ) • (h_eq_hyp_9518 * ad L ℝ J ^ 2 * h_step_hyp_18740))) =
        h_step_hyp_18740ᴴ * (-(matrix_linear_mem_lem_2370 L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))) * h_step_hyp_18740 := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      have : (1 : Matrix (Fin n) (Fin n) ℝ) + (2 : ℝ) • (h_eq_hyp_9518 * ad L ℝ J ^ 2 * h_step_hyp_18740) =
          h_eq_hyp_9518 * (1 + (2 : ℝ) • ad L ℝ J ^ 2) * h_step_hyp_18740 := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, h1, Matrix.mul_smul, Matrix.smul_mul]
      rw [this, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h_le_hyp_2330]
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    rw [e]
    refine hpd.conjTranspose_mul_mul_same ?_
    intro v w hvw
    have := congrArg (fun u => h_eq_hyp_9518 *ᵥ u) hvw
    simpa [Matrix.mulVec_mulVec, h1] using this

theorem artin_galois_mem_of_cont_lem (y₀ y : Fin n → ℝ) (hy : y ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L y₀) (F : (Fin n → ℝ) → (Fin n → ℝ)) (hF : Continuous F)
    (h_mem_hyp_2430 : ∀ J ∈ matrix_linear_nonempty_lem_12 L, F J ∈ matrix_linear_nonempty_lem_12 L) (hfix : F y = y) : ∀ y' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L y₀, F y' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L y₀ := by
  intro y' hy'
  have hd : matrix_linear_prop_of_mvpoly_poly_lem_2 L y₀ = connectedComponentIn (matrix_linear_nonempty_lem_12 L) y := connectedComponentIn_eq hy
  rw [hd] at hy' ⊢
  have hyp : y ∈ matrix_linear_nonempty_lem_12 L := connectedComponentIn_subset _ _ hy
  have hpre : IsPreconnected (F '' connectedComponentIn (matrix_linear_nonempty_lem_12 L) y) :=
    isPreconnected_connectedComponentIn.image F hF.continuousOn
  have hsub : F '' connectedComponentIn (matrix_linear_nonempty_lem_12 L) y ⊆ matrix_linear_nonempty_lem_12 L := by
    rintro _ ⟨z, hz, rfl⟩; exact h_mem_hyp_2430 z (connectedComponentIn_subset _ _ hz)
  have hmem : y ∈ F '' connectedComponentIn (matrix_linear_nonempty_lem_12 L) y := ⟨y, mem_connectedComponentIn hyp, hfix⟩
  exact hpre.subset_connectedComponentIn hmem hsub ⟨y', hy', rfl⟩

theorem artin_galois_eq_lem_1138 (y : Fin n → ℝ) (hy : y ∈ matrix_linear_nonempty_lem_12 L) (t : Fin n → ℤ)
    (ht : ad L ℝ y *ᵥ (fun i => (t i : ℝ)) = 0) : Squarefree (minpoly ℚ (ad L ℚ (fun i => (t i : ℚ)))) := by
  set A := ad L ℚ (fun i => (t i : ℚ))
  set G := -(matrix_linear_mem_lem_2370 L ℝ * (1 + (2 : ℝ) • ad L ℝ y ^ 2))
  have hG : G.PosDef := hy.2
  set MatrixLinearNs1842 := A.map rR with h_step_hyp_11562
  have h_step_hyp_55868 : MatrixLinearNs1842 = ad L ℝ (fun i => (t i : ℝ)) := by rw [h_step_hyp_11562, matrix_sum_eq_lem_132]; congr 1 <;> (try funext i) <;> (try simp)
  have hcomm : MatrixLinearNs1842 * ad L ℝ y = ad L ℝ y * MatrixLinearNs1842 := by
    have h := artin_galois_eq_lem_1978 L ℝ y (fun i => (t i : ℝ))
    rw [ht, artin_galois_eq_zero_lem_468] at h
    rw [h_step_hyp_55868]; exact (sub_eq_zero.mp h.symm).symm
  have h_step_hyp_19052 : MatrixLinearNs1842ᵀ * G = -(G * MatrixLinearNs1842) := by
    have hk := matrix_eq_lem_1636 L ℝ (fun i => (t i : ℝ))
    rw [← h_step_hyp_55868] at hk
    have norm_le_lem_26 : MatrixLinearNs1842 * (1 + (2 : ℝ) • ad L ℝ y ^ 2) = (1 + (2 : ℝ) • ad L ℝ y ^ 2) * MatrixLinearNs1842 := by
      have hc : Commute MatrixLinearNs1842 (ad L ℝ y) := hcomm
      exact (Commute.one_right MatrixLinearNs1842).add_right ((hc.pow_right 2).smul_right 2)
    simp only [G, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    rw [← Matrix.mul_assoc, hk, Matrix.neg_mul, Matrix.mul_assoc, norm_le_lem_26, Matrix.mul_assoc]
    exact neg_neg _
  apply artin_galois_prop_of_matrix_lem
  intro r v core_arithmetic_eq_lem_15176
  have h_step_hyp_28708 : (aeval A r).map rR = aeval MatrixLinearNs1842 r := by
    rw [h_step_hyp_11562, ← artin_galois_eq_of_matrix_lem_82 (K := ℝ), aeval_map_algebraMap]
  have hinj : Function.Injective (fun w : Fin n → ℚ => fun i => rR (w i)) :=
    fun w w' h => funext fun i => (algebraMap ℚ ℝ).injective (congrFun h i)
  apply hinj
  have h_cont_hyp_126 : ∀ (M : Matrix (Fin n) (Fin n) ℚ) (w : Fin n → ℚ),
      (fun i => rR ((M *ᵥ w) i)) = M.map rR *ᵥ (fun i => rR (w i)) :=
    fun M w => funext fun i => RingHom.map_mulVec _ M w i
  have hv' := congrArg (fun w : Fin n → ℚ => fun i => rR (w i)) core_arithmetic_eq_lem_15176
  simp only [h_cont_hyp_126, h_step_hyp_28708, map_zero] at hv'
  have := artin_galois_eq_zero_of_matrix_lem G MatrixLinearNs1842 hG h_step_hyp_19052 r _ (by ext i; simpa [Matrix.mulVec_mulVec] using congrFun hv' i)
  simp only [h_cont_hyp_126, h_step_hyp_28708]
  ext i; simpa using congrFun this i

end Dom

end PureShimura.CoreArithmeticNs1968.ArtinGaloisNormNs4

namespace PureShimura.CoreArithmeticNs1968
open Matrix Polynomial

theorem artin_galois_eq_lem_5586 : IsPrimeCoprimeIffPred := by
  intro D p hp y hy t h_step_hyp_52890
  classical
  set A := ad D.L ℚ (submoduleDef_248 t) with hA
  have h_le_hyp_8720 : A = ad D.L ℚ (fun i => (t i : ℚ)) := rfl
  have h_mem_hyp_1656 : y ∈ matrix_linear_nonempty_lem_12 D.L := connectedComponentIn_subset _ _ hy
  have h_norm_le_hyp_128 : (fun i => (algebraMap ℚ ℝ) (submoduleDef_248 t i)) = fun i => (t i : ℝ) := by funext i; simp [submoduleDef_248]
  have ht : ad D.L ℝ y *ᵥ (fun i => (t i : ℝ)) = 0 := by
    have h := h_step_hyp_52890
    simp only [MatrixLinearNs806.CoreArithmeticNs3214] at h
    have e : matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t) = fun i => (t i : ℝ) := by funext i; simp [matrix_linear_prop_of_prime_lem_26, submoduleDef_248]
    rwa [e] at h
  have polynomial_rings_eq_of_mvpoly_poly_lem_1140 := ArtinGaloisNormNs4.artin_galois_eq_lem_1138 D.L y h_mem_hyp_1656 t ht
  obtain ⟨g, g', h_step_hyp_13344, hg0, h_eq_hyp_5572, matrix_linear_mem_lem_2216, h_step_hyp_12582, h_lin_indep_hyp_32, h_step_hyp_30676, hfix⟩ := ArtinGaloisNormNs4.matrix_linear_prop_of_matrix_lem D.L p hp t polynomial_rings_eq_of_mvpoly_poly_lem_1140
  have h_eq_hyp_3984 : aeval A g' * aeval A g = 1 := mul_eq_one_comm.mp h_step_hyp_13344
  have h_step_hyp_1538 : ∀ q : ℚ[X], (∀ k, ¬ p ∣ (q.coeff k).den) → ∀ i j, ¬ p ∣ ((aeval A q) i j).den := by
    intro q hq i j
    have hmem : (aeval A q) i j ∈ ArtinGaloisNormNs4.CoreArithmeticNs3162 (K := ℚ) p := by
      rw [aeval_eq_sum_range, Matrix.sum_apply]
      refine ArtinGaloisNormNs4.sum_mem_of_prime_lem_38 hp _ _ fun k _ => ?_
      rw [Matrix.smul_apply, smul_eq_mul]
      refine ArtinGaloisNormNs4.artin_galois_mem_of_prime_lem hp (ArtinGaloisNormNs4.artin_galois_mem_lem_824 (hq k)) (ArtinGaloisNormNs4.prime_mem_lem_32 hp ?_)
      have e : A ^ k = ((ad D.L ℤ t) ^ k).map (Int.cast : ℤ → ℚ) := by
        rw [h_le_hyp_8720, ArtinGaloisNormNs4.matrix_mem_lem_42]; exact (map_pow (Int.castRingHom ℚ).mapMatrix _ k).symm
      rw [e, Matrix.map_apply]; exact Subalgebra.intCast_mem _ _
    first
    | exact ArtinGaloisNormNs4.artin_galois_dvd_of_prime_lem_2 hp _ hmem
    | exact ArtinGaloisNormNs4.artin_galois_dvd_of_prime_lem_2 hp _ (by simpa only [Algebra.algebraMap_self, RingHom.id_apply] using hmem)
  have core_arithmetic_eq_of_prime_lem_4 : ∀ q : ℚ, ¬ p ∣ q.den → Nat.Coprime q.den p := fun q h =>
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr h)
  have h_step_hyp_16860 : ∀ (q : ℚ) (N : ℕ), q.den ∣ N → ((N : ℚ) * q).den = 1 := by
    intro q N h; obtain ⟨z, hz⟩ := ArtinGaloisNormNs4.artin_galois_eq_lem_9314 q N h; rw [hz]; simp
  set θ := aeval A g with hθ
  set β := aeval A g' with hβ
  set N : ℕ := ∏ i, ∏ j, ((θ i j).den * (β i j).den) with hN
  have h_le_hyp_10174 : ∀ i j, (θ i j).den ∣ N := fun i j =>
    (dvd_mul_right _ _).trans ((Finset.dvd_prod_of_mem (fun j => (θ i j).den * (β i j).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ j, ((θ i j).den * (β i j).den)) (Finset.mem_univ i)))
  have h_step_hyp_50158 : ∀ i j, (β i j).den ∣ N := fun i j =>
    (dvd_mul_left _ _).trans ((Finset.dvd_prod_of_mem (fun j => (θ i j).den * (β i j).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ j, ((θ i j).den * (β i j).den)) (Finset.mem_univ i)))
  have h_step_hyp_37212 : ∀ (M : Matrix (Fin D.n) (Fin D.n) ℚ),
      (∀ x v : Fin D.n → ℚ, M *ᵥ (ad D.L ℚ x *ᵥ v) = ad D.L ℚ (M *ᵥ x) *ᵥ (M *ᵥ v)) →
      ∀ x, M * ad D.L ℚ x = ad D.L ℚ (M *ᵥ x) * M := by
    intro M hM x; ext a b
    have h := hM x (Pi.single b 1)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h
    have := congrFun h a
    simpa [Matrix.mulVec_single_one] using this
  have hcast : ∀ M : Matrix (Fin D.n) (Fin D.n) ℚ, M.map (Rat.cast : ℚ → ℝ) = M.map (algebraMap ℚ ℝ) := by
    intro M; ext i j; simp
  have h_step_hyp_49166 : A.map (algebraMap ℚ ℝ) *ᵥ y = 0 := by
    rw [hA, ArtinGaloisNormNs4.matrix_sum_eq_lem_132, ArtinGaloisNormNs4.matrix_linear_eq_zero_lem_782, h_norm_le_hyp_128, ht, neg_zero]
  have h_step_hyp_61812 : ∀ q : ℚ[X], q.eval 0 = 1 → (aeval A q).map (algebraMap ℚ ℝ) *ᵥ y = y := by
    intro q hq
    rw [← ArtinGaloisNormNs4.artin_galois_eq_of_matrix_lem_82, ArtinGaloisNormNs4.artin_galois_eq_of_matrix_lem_8 _ _ y 0 (by rw [h_step_hyp_49166, zero_smul]), Polynomial.eval_map,
      Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero, hq, map_one, one_smul]
  have hcont : ∀ M : Matrix (Fin D.n) (Fin D.n) ℝ, Continuous (fun v : Fin D.n → ℝ => M *ᵥ v) :=
    fun M => (Matrix.mulVecLin M).continuous_of_finiteDimensional
  have h_step_hyp_46282 : ∀ (M M' : Matrix (Fin D.n) (Fin D.n) ℚ) (q : ℚ[X]), M = aeval A q → q.eval 0 = 1 → M * M' = 1 → M' * M = 1 →
      (∀ x v : Fin D.n → ℚ, M *ᵥ (ad D.L ℚ x *ᵥ v) = ad D.L ℚ (M *ᵥ x) *ᵥ (M *ᵥ v)) → D.Hom D M := by
    intro M M' q hMq hq h1 h2 hM
    refine ⟨h_step_hyp_37212 M hM, fun y' hy' => ?_⟩
    rw [hcast]
    exact ArtinGaloisNormNs4.artin_galois_mem_of_cont_lem D.L D.y₀ y hy (fun v => M.map (algebraMap ℚ ℝ) *ᵥ v) (hcont _)
      (fun J matrix_eq_zero_lem_168 => ArtinGaloisNormNs4.artin_galois_mem_of_matrix_lem_10 D.L M M' h1 h2 (h_step_hyp_37212 M hM) J matrix_eq_zero_lem_168) (by rw [hMq]; exact h_step_hyp_61812 q hq) y' hy'
  refine ⟨θ, N, ?_, ⟨?_, h_step_hyp_46282 θ β g rfl hg0 h_step_hyp_13344 h_eq_hyp_3984 h_lin_indep_hyp_32, β, h_step_hyp_46282 β θ g' rfl h_eq_hyp_5572 h_eq_hyp_3984 h_step_hyp_13344 h_step_hyp_30676, h_eq_hyp_3984, h_step_hyp_13344,
    fun i j => ⟨h_step_hyp_16860 _ _ (h_le_hyp_10174 i j), h_step_hyp_16860 _ _ (h_step_hyp_50158 j i)⟩⟩, Polynomial.aeval_mem_adjoin_singleton ℚ A, hfix⟩
  · exact Nat.Coprime.prod_left fun i _ => Nat.Coprime.prod_left fun j _ =>
      Nat.coprime_mul_iff_left.mpr ⟨core_arithmetic_eq_of_prime_lem_4 _ (h_step_hyp_1538 g matrix_linear_mem_lem_2216 i j), core_arithmetic_eq_of_prime_lem_4 _ (h_step_hyp_1538 g' h_step_hyp_12582 i j)⟩
  · exact Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => Nat.mul_pos (θ i j).den_pos (β i j).den_pos

end PureShimura.CoreArithmeticNs1968
