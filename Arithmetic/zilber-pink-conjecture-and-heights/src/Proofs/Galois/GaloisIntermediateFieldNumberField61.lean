import Mathlib
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation92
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
namespace aux_sym_6671.aux_sym_5162.GaloisIntermediateFieldNs14

section
open Matrix

variable {n : ℕ} (L : MatrixSumStruct n)

abbrev aux_sym_1951 (R : Type) [CommRing R] (i : Fin n) : Matrix (Fin n) (Fin n) R := (L.c i).map (Int.cast : ℤ → R)

theorem sum_eq_lem_273 (R : Type) [CommRing R] (x : Fin n → R) : ad L R x = ∑ i, x i • aux_sym_1951 L R i := rfl

theorem aux_eq_lem_170 (R : Type) [CommRing R] (x : Fin n → R) (a b : Fin n) :
    ad L R x a b = ∑ i, x i * (L.c i a b : R) := by
  simp [ad, Matrix.sum_apply]

theorem aux_sym_5935 (R : Type) [CommRing R] (x z : Fin n → R) : ad L R (x + z) = ad L R x + ad L R z := by
  simp [ad, add_smul, Finset.sum_add_distrib]

theorem aux_sym_8511 (R : Type) [CommRing R] (a : R) (x : Fin n → R) : ad L R (a • x) = a • ad L R x := by
  simp [ad, Finset.smul_sum, smul_smul]

theorem sum_eq_of_finset_lem_161 (R : Type) [CommRing R] {ι : Type} (s : Finset ι) (f : ι → Fin n → R) :
    ad L R (∑ k ∈ s, f k) = ∑ k ∈ s, ad L R (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ad]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, aux_sym_5935, ih]

theorem sum_eq_lem_548 (R : Type) [CommRing R] (i j : Fin n) :
    aux_sym_1951 L R i * aux_sym_1951 L R j - aux_sym_1951 L R j * aux_sym_1951 L R i = ∑ k, (L.c i k j : R) • aux_sym_1951 L R k := by
  have h := congrArg (Int.castRingHom R).mapMatrix (L.jac i j)
  simp only [map_sub, map_mul, map_sum, map_zsmul, RingHom.mapMatrix_apply] at h
  simpa [aux_sym_1951, Int.cast_smul_eq_zsmul] using h

theorem sum_eq_lem_944 (R : Type) [CommRing R] (x z : Fin n → R) :
    ad L R x *ᵥ z = ∑ i, ∑ j, (x i * z j) • (fun k => (L.c i k j : R)) := by
  ext k
  simp only [Matrix.mulVec, dotProduct, aux_eq_lem_170, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem aux_eq_lem_4534 (R : Type) [CommRing R] (i j : Fin n) :
    ad L R (fun k => (L.c i k j : R)) = aux_sym_1951 L R i * aux_sym_1951 L R j - aux_sym_1951 L R j * aux_sym_1951 L R i := by
  rw [sum_eq_lem_548]; rfl

theorem aux_eq_lem_3282 (R : Type) [CommRing R] (x z : Fin n → R) :
    ad L R (ad L R x *ᵥ z) = ad L R x * ad L R z - ad L R z * ad L R x := by
  rw [sum_eq_lem_944, sum_eq_of_finset_lem_161]
  simp only [sum_eq_of_finset_lem_161, aux_sym_8511, aux_eq_lem_4534]
  rw [sum_eq_lem_273, sum_eq_lem_273, Finset.sum_mul_sum, Finset.sum_mul_sum]
  have h2 : ∑ i, ∑ j, (z i • aux_sym_1951 L R i) * (x j • aux_sym_1951 L R j) = ∑ i, ∑ j, (z j • aux_sym_1951 L R j) * (x i • aux_sym_1951 L R i) :=
    Finset.sum_comm
  rw [h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_sub, mul_comm (z j) (x i)]

theorem aux_lem_15332 (R : Type) [CommRing R] (x z : Fin n → R) : ad L R x *ᵥ z = -(ad L R z *ᵥ x) := by
  ext k
  simp only [Matrix.mulVec, dotProduct, aux_eq_lem_170, Pi.neg_apply, Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [L.alt i j k]; push_cast; ring

theorem trace_eq_lem_47 (R : Type) [CommRing R] (a b : Fin n) : aux_sym_9261 L R a b = (aux_sym_1951 L R a * aux_sym_1951 L R b).trace := by
  simp only [aux_sym_9261, Matrix.of_apply, aux_sym_1951, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply]
  push_cast; rfl

theorem aux_eq_lem_8861 (R : Type) [CommRing R] (x : Fin n → R) :
    (ad L R x)ᵀ * aux_sym_9261 L R = -(aux_sym_9261 L R * ad L R x) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply, trace_eq_lem_47, aux_eq_lem_170]
  have e1 : ∑ k, (∑ i, x i * (L.c i k a : R)) * (aux_sym_1951 L R k * aux_sym_1951 L R b).trace =
      ∑ i, x i * ((aux_sym_1951 L R i * aux_sym_1951 L R a - aux_sym_1951 L R a * aux_sym_1951 L R i) * aux_sym_1951 L R b).trace := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_eq_lem_548, Finset.sum_mul, Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]; ring
  have e2 : ∑ k, (aux_sym_1951 L R a * aux_sym_1951 L R k).trace * (∑ i, x i * (L.c i k b : R)) =
      ∑ i, x i * (aux_sym_1951 L R a * (aux_sym_1951 L R i * aux_sym_1951 L R b - aux_sym_1951 L R b * aux_sym_1951 L R i)).trace := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_eq_lem_548, Finset.mul_sum, Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul]; ring
  rw [e1, e2, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : (aux_sym_1951 L R a * (aux_sym_1951 L R b * aux_sym_1951 L R i)).trace = (aux_sym_1951 L R i * (aux_sym_1951 L R a * aux_sym_1951 L R b)).trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have : ((aux_sym_1951 L R i * aux_sym_1951 L R a - aux_sym_1951 L R a * aux_sym_1951 L R i) * aux_sym_1951 L R b).trace +
      (aux_sym_1951 L R a * (aux_sym_1951 L R i * aux_sym_1951 L R b - aux_sym_1951 L R b * aux_sym_1951 L R i)).trace = 0 := by
    have aux_sym_7858 : (aux_sym_1951 L R i * aux_sym_1951 L R a * aux_sym_1951 L R b).trace = (aux_sym_1951 L R i * (aux_sym_1951 L R a * aux_sym_1951 L R b)).trace := by
      rw [Matrix.mul_assoc]
    have aux_sym_755 : (aux_sym_1951 L R a * aux_sym_1951 L R i * aux_sym_1951 L R b).trace = (aux_sym_1951 L R a * (aux_sym_1951 L R i * aux_sym_1951 L R b)).trace := by
      rw [Matrix.mul_assoc]
    rw [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub, aux_sym_7858, aux_sym_755, hc]; ring
  linear_combination x i * this

end

section
open Matrix Polynomial

variable {n : ℕ}

theorem eq_of_matrix_lem_352 (G A : Matrix (Fin n) (Fin n) ℝ) (h : Aᵀ * G = -(G * A)) (k : ℕ) :
    (A ^ k)ᵀ * G = G * (-A) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.transpose_mul, Matrix.mul_assoc, ih, ← Matrix.mul_assoc, h, pow_succ']
    simp [Matrix.mul_assoc]

theorem aeval_eq_of_poly_matrix_lem_5 (G A : Matrix (Fin n) (Fin n) ℝ) (h : Aᵀ * G = -(G * A)) (r : ℚ[X]) :
    (aeval A r)ᵀ * G = G * aeval (-A) r := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Matrix.transpose_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.transpose_smul, smul_mul_assoc, eq_of_matrix_lem_352 G A h, mul_smul_comm]

theorem eq_of_matrix_lem_857 (G M : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    (M *ᵥ z) ⬝ᵥ (G *ᵥ (M *ᵥ z)) = z ⬝ᵥ ((Mᵀ * G * M) *ᵥ z) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec z, Matrix.vecMul_transpose]

theorem aeval_eq_zero_of_poly_matrix_lem (G A : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (h : Aᵀ * G = -(G * A)) (r : ℚ[X])
    (v : Fin n → ℝ) (aux_sym_6589 : (aeval A r) *ᵥ ((aeval A r) *ᵥ v) = 0) : aeval A r *ᵥ v = 0 := by
  set N := aeval A r
  set N' := aeval (-A) r
  have h' : (-A)ᵀ * G = -(G * (-A)) := by
    rw [Matrix.transpose_neg, Matrix.neg_mul, h, Matrix.mul_neg]
  have hN : Nᵀ * G = G * N' := aeval_eq_of_poly_matrix_lem_5 G A h r
  have hN' : N'ᵀ * G = G * N := by
    have := aeval_eq_of_poly_matrix_lem_5 G (-A) h' r; rwa [neg_neg] at this
  have hcomm : N * N' = N' * N := by
    have e : N' = aeval A (r.comp (-X)) := by simp [N', aeval_comp]
    rw [e]; simp only [N, ← map_mul, mul_comm]
  have hQ : ∀ w, (N *ᵥ w) ⬝ᵥ (G *ᵥ (N *ᵥ w)) = (N' *ᵥ w) ⬝ᵥ (G *ᵥ (N' *ᵥ w)) := by
    intro w
    rw [eq_of_matrix_lem_857, eq_of_matrix_lem_857, hN, hN', Matrix.mul_assoc, Matrix.mul_assoc, hcomm]
  have pos : ∀ w : Fin n → ℝ, w ⬝ᵥ (G *ᵥ w) = 0 → w = 0 := by
    intro w hw
    by_contra aux_sym_8036
    have := hG.dotProduct_mulVec_pos aux_sym_8036
    simp only [star_trivial] at this
    linarith
  have h1 : N' *ᵥ (N *ᵥ v) = 0 := by
    apply pos
    rw [← hQ, aux_sym_6589]; simp
  apply pos
  rw [eq_of_matrix_lem_857, hN, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1]
  simp

theorem of_poly_matrix_lem_2 (A : Matrix (Fin n) (Fin n) ℚ)
    (aux_sym_5181 : ∀ (r : ℚ[X]) (v : Fin n → ℚ), aeval A r *ᵥ (aeval A r *ᵥ v) = 0 → aeval A r *ᵥ v = 0) :
    Squarefree (minpoly ℚ A) := by
  have hint : IsIntegral ℚ A := Algebra.IsIntegral.isIntegral A
  have aux_sym_706 : minpoly ℚ A ≠ 0 := minpoly.ne_zero hint
  intro r hr
  obtain ⟨h, hh⟩ := hr
  have hM : aeval A (r * h) = 0 := by
    ext i j
    have aux_sym_6589 : aeval A r *ᵥ (aeval A r *ᵥ (aeval A h *ᵥ Pi.single j 1)) = 0 := by
      have e : aeval A r * aeval A r * aeval A h = aeval A (minpoly ℚ A) := by
        rw [hh]; simp only [map_mul]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, e, minpoly.aeval, Matrix.zero_mulVec]
    have := congrFun (aux_sym_5181 r _ aux_sym_6589) i
    rw [Matrix.mulVec_mulVec, ← map_mul] at this
    simpa [Matrix.mulVec_single] using this
  have hd : minpoly ℚ A ∣ r * h := minpoly.dvd ℚ A hM
  rw [hh] at hd aux_sym_706
  have h_step_3492 : r * h ≠ 0 := by
    intro e; apply aux_sym_706; rw [mul_assoc, e, mul_zero]
  have := Polynomial.natDegree_le_of_dvd hd h_step_3492
  have hr0 : r ≠ 0 := by rintro rfl; simp at aux_sym_706
  have aux_sym_8602 : h ≠ 0 := by rintro rfl; simp at aux_sym_706
  rw [mul_assoc, Polynomial.natDegree_mul hr0 (mul_ne_zero hr0 aux_sym_8602), Polynomial.natDegree_mul hr0 aux_sym_8602] at this
  have aux_sym_8921 : r.natDegree = 0 := by omega
  rw [Polynomial.natDegree_eq_zero] at aux_sym_8921
  obtain ⟨c, rfl⟩ := aux_sym_8921
  have hc : c ≠ 0 := by rintro rfl; simp at hr0
  exact (Polynomial.isUnit_C.mpr (IsUnit.mk0 c hc))

end

section
open Polynomial

section aux_sym_8586
variable {K : Type} [Field K] (p : ℕ)

def aux_sym_8586 : Set K := {z | ∃ b : ℕ, ¬ p ∣ b ∧ (b : K) * z ∈ integralClosure ℤ K}

variable {p}

theorem mem_of_prime_lem_59 (hp : p.Prime) {z : K} (hz : z ∈ integralClosure ℤ K) : z ∈ aux_sym_8586 (K := K) p :=
  ⟨1, hp.not_dvd_one, by simpa using hz⟩

theorem mem_of_prime_lem_54 (hp : p.Prime) {z w : K} (hz : z ∈ aux_sym_8586 (K := K) p) (hw : w ∈ aux_sym_8586 (K := K) p) :
    z + w ∈ aux_sym_8586 (K := K) p := by
  obtain ⟨b, hb, hbz⟩ := hz
  obtain ⟨c, hc, h_step_19795⟩ := hw
  refine ⟨b * c, fun h => (hp.dvd_mul.mp h).elim hb hc, ?_⟩
  have : ((b * c : ℕ) : K) * (z + w) = (c : K) * ((b : K) * z) + (b : K) * ((c : K) * w) := by
    push_cast; ring
  rw [this]
  exact add_mem (mul_mem (Subalgebra.natCast_mem _ c) hbz) (mul_mem (Subalgebra.natCast_mem _ b) h_step_19795)

theorem mem_of_prime_lem (hp : p.Prime) {z w : K} (hz : z ∈ aux_sym_8586 (K := K) p) (hw : w ∈ aux_sym_8586 (K := K) p) :
    z * w ∈ aux_sym_8586 (K := K) p := by
  obtain ⟨b, hb, hbz⟩ := hz
  obtain ⟨c, hc, h_step_19795⟩ := hw
  refine ⟨b * c, fun h => (hp.dvd_mul.mp h).elim hb hc, ?_⟩
  have : ((b * c : ℕ) : K) * (z * w) = ((b : K) * z) * ((c : K) * w) := by push_cast; ring
  rw [this]; exact mul_mem hbz h_step_19795

theorem aux_mem_lem_2628 {z : K} (hz : z ∈ aux_sym_8586 (K := K) p) : -z ∈ aux_sym_8586 (K := K) p := by
  obtain ⟨b, hb, hbz⟩ := hz
  exact ⟨b, hb, by rw [mul_neg]; exact neg_mem hbz⟩

theorem mem_of_prime_lem_39 (hp : p.Prime) {z w : K} (hz : z ∈ aux_sym_8586 (K := K) p) (hw : w ∈ aux_sym_8586 (K := K) p) :
    z - w ∈ aux_sym_8586 (K := K) p := by
  rw [sub_eq_add_neg]; exact mem_of_prime_lem_54 hp hz (aux_mem_lem_2628 hw)

theorem sum_mem_of_prime_finset_lem (hp : p.Prime) {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ aux_sym_8586 (K := K) p) :
    ∑ i ∈ s, f i ∈ aux_sym_8586 (K := K) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mem_of_prime_lem_59 hp (zero_mem _)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact mem_of_prime_lem_54 hp (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem of_alg_hom_prime_lem_2 [CharZero K] (hp : p.Prime) (q : ℚ) (hq : algebraMap ℚ K q ∈ aux_sym_8586 (K := K) p) : ¬ p ∣ q.den := by
  obtain ⟨b, hb, hbq⟩ := hq
  have aux_sym_989 : b ≠ 0 := by rintro rfl; exact hb (dvd_zero p)
  have h1 : IsIntegral ℤ ((b : ℚ) * q) := by
    have : algebraMap ℚ K ((b : ℚ) * q) = (b : K) * algebraMap ℚ K q := by simp
    have h2 : IsIntegral ℤ (algebraMap ℚ K ((b : ℚ) * q)) := by
      rw [this]; exact (mem_integralClosure_iff ℤ K).mp hbq
    exact (isIntegral_algHom_iff ((Algebra.ofId ℚ K).restrictScalars ℤ) (algebraMap ℚ K).injective).mp h2
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp h1
  have hq : q = (t : ℚ) / (b : ℚ) := by
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast aux_sym_989
    rw [eq_div_iff hb']; simp at ht; rw [ht]; ring
  intro hpd
  have hd : ((q.den : ℤ)) ∣ (b : ℤ) := by
    have e : (t : ℚ) / (b : ℚ) = Rat.divInt t (b : ℤ) := by rw [Rat.divInt_eq_div]; push_cast; rfl
    rw [hq, e]
    exact Rat.den_dvd t b
  exact hb (Int.natCast_dvd_natCast.mp ((Int.natCast_dvd_natCast.mpr hpd).trans hd))

end aux_sym_8586

section Norm
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : ℕ}

theorem mem_of_alg_hom_lem_5 (σ : K ≃ₐ[ℚ] K) {a : K} (ha : a ∈ integralClosure ℤ K) :
    σ a ∈ integralClosure ℤ K := by
  rw [mem_integralClosure_iff] at *
  exact ha.map ((σ : K →ₐ[ℚ] K).restrictScalars ℤ)

theorem ne_zero_of_prime_lem_3 (hp : p.Prime) (m : ℤ) {a : K} (ha : a ∈ integralClosure ℤ K) :
    (1 + ((p : K) * m) * a) ≠ 0 ∧ (1 + ((p : K) * m) * a)⁻¹ ∈ aux_sym_8586 (K := K) p := by
  classical
  set s : K := (p : K) * m with hs
  set u : K := 1 + s * a with hu
  have h_step_52889 : s ∈ integralClosure ℤ K := mul_mem (Subalgebra.natCast_mem _ p) (Subalgebra.intCast_mem _ m)
  have h_step_25668 : u ∈ integralClosure ℤ K := add_mem (one_mem _) (mul_mem h_step_52889 ha)
  have hσ : ∀ σ : K ≃ₐ[ℚ] K, σ u = 1 + s * σ a := by intro σ; simp [hu, hs, map_add, map_mul]
  have aux_sym_8200 : ∀ T : Finset (K ≃ₐ[ℚ] K), ∃ y ∈ integralClosure ℤ K, ∏ σ ∈ T, σ u = 1 + s * y := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨0, zero_mem _, by simp⟩
    | insert τ T hτ ih =>
      obtain ⟨y, hy, e⟩ := ih
      refine ⟨τ a + y + s * τ a * y, add_mem (add_mem (mem_of_alg_hom_lem_5 τ ha) hy)
        (mul_mem (mul_mem h_step_52889 (mem_of_alg_hom_lem_5 τ ha)) hy), ?_⟩
      rw [Finset.prod_insert hτ, e, hσ]; ring
  obtain ⟨y, hy, hN⟩ := aux_sym_8200 Finset.univ
  have hnorm : algebraMap ℚ K (Algebra.norm ℚ u) = 1 + s * y :=
    (Algebra.norm_eq_prod_automorphisms ℚ u).trans hN
  set q := Algebra.norm ℚ u with h_step_4024
  have h_step_48447 : (p : K) ≠ 0 := by exact_mod_cast hp.ne_zero
  have aux_sym_1386 : IsIntegral ℤ ((q - 1) / p) := by
    have e : algebraMap ℚ K ((q - 1) / p) = (m : K) * y := by
      rw [map_div₀, map_sub, hnorm, map_one, map_natCast, hs]
      field_simp; ring
    have h2 : IsIntegral ℤ (algebraMap ℚ K ((q - 1) / p)) := by
      rw [e]; exact (mem_integralClosure_iff ℤ K).mp (mul_mem (Subalgebra.intCast_mem _ m) hy)
    exact (isIntegral_algHom_iff ((Algebra.ofId ℚ K).restrictScalars ℤ) (algebraMap ℚ K).injective).mp h2
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp aux_sym_1386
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
  have aux_sym_2439 : q ≠ 0 := by
    intro h0; rw [hqt] at h0; apply hnd
    have : z = 0 := by exact_mod_cast h0
    rw [this]; exact dvd_zero _
  have hu0 : u ≠ 0 := by
    intro h0
    have : algebraMap ℚ K q = 0 := by
      rw [h_step_4024, Algebra.norm_eq_prod_automorphisms]
      exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp [h0])
    exact aux_sym_2439 ((map_eq_zero_iff _ (algebraMap ℚ K).injective).mp this)
  refine ⟨hu0, z.natAbs, fun h => hnd (Int.natCast_dvd.mpr h), ?_⟩
  have h_step_38320 : algebraMap ℚ K q = u * ∏ σ ∈ Finset.univ.erase (1 : K ≃ₐ[ℚ] K), σ u := by
    rw [h_step_4024, Algebra.norm_eq_prod_automorphisms, ← Finset.mul_prod_erase _ _ (Finset.mem_univ 1)]; rfl
  have hI : ∏ σ ∈ Finset.univ.erase (1 : K ≃ₐ[ℚ] K), σ u ∈ integralClosure ℤ K :=
    prod_mem fun σ _ => mem_of_alg_hom_lem_5 σ h_step_25668
  have h_step_43403 : algebraMap ℚ K q = (z : K) := by rw [hqt]; simp
  have e1 : ((z.natAbs : ℕ) : K) = ((|z| : ℤ) : K) := by rw [← Int.natCast_natAbs]; simp
  rcases abs_choice z with h | h <;> rw [e1, h]
  · rw [← h_step_43403, h_step_38320, mul_comm u, mul_assoc, mul_inv_cancel₀ hu0, mul_one]; exact hI
  · push_cast; rw [← h_step_43403, h_step_38320, neg_mul, mul_comm u, mul_assoc, mul_inv_cancel₀ hu0, mul_one]; exact neg_mem hI

theorem number_field_eq_lem_2 {z : K} {m : ℕ} (hm : 0 < m) (hz : z ^ m = 1) :
    z ^ NumberField.Units.torsionOrder K = 1 := by
  have hi : IsIntegral ℤ z := IsIntegral.of_pow hm (by rw [hz]; exact isIntegral_one)
  let w : NumberField.RingOfIntegers K := ⟨z, hi⟩
  have hw : w ^ m = 1 := by
    apply NumberField.RingOfIntegers.ext
    rw [NumberField.RingOfIntegers.coe_eq_algebraMap, NumberField.RingOfIntegers.coe_eq_algebraMap, map_pow,
      map_one, ← NumberField.RingOfIntegers.coe_eq_algebraMap]
    exact hz
  let v : (NumberField.RingOfIntegers K)ˣ := Units.ofPowEqOne w m hw hm.ne'
  have aux_sym_6589 : v ∈ NumberField.Units.torsion K := by
    rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    exact ⟨m, hm, Units.pow_ofPowEqOne _ _⟩
  have h1 := NumberField.Units.pow_torsionOrder_eq_one (K := K) aux_sym_6589
  have h2 : w ^ NumberField.Units.torsionOrder K = 1 := by
    have := congrArg Units.val h1
    rwa [Units.val_pow_eq_pow_val, Units.val_ofPowEqOne, Units.val_one] at this
  have h3 := congrArg (algebraMap (NumberField.RingOfIntegers K) K) h2
  rw [map_pow, map_one, ← NumberField.RingOfIntegers.coe_eq_algebraMap] at h3
  exact h3

end Norm

section aux_sym_9391
variable {K : Type} [Field K]

theorem finset_prod_ne_zero_lem {G : Type} [Fintype G] [DecidableEq G] (a : G → K) (ha : Function.Injective a)
    (ha0 : ∀ σ, a σ ≠ 0) (k : G → ℤ) (h_step_6593 : G) (hk : k h_step_6593 ≠ 0) :
    ∃ T : Finset K, ∀ s : K, (∀ σ, 1 + s * a σ ≠ 0) → ∏ σ, (1 + s * a σ) ^ (k σ) = 1 → s ∈ T := by
  classical
  set aux_sym_8204 : K[X] := ∏ σ, (1 + X * C (a σ)) ^ (k σ).toNat
  set Pm : K[X] := ∏ σ, (1 + X * C (a σ)) ^ (-k σ).toNat
  set aux_sym_6612 : K := -(a h_step_6593)⁻¹
  have hr0 : 1 + aux_sym_6612 * a h_step_6593 = 0 := by simp [aux_sym_6612, ha0 h_step_6593]
  have h_step_12431 : ∀ σ, σ ≠ h_step_6593 → 1 + aux_sym_6612 * a σ ≠ 0 := by
    intro σ hσ h
    apply hσ; apply ha
    have : a σ = a h_step_6593 := by
      have h0 := ha0 h_step_6593
      simp only [aux_sym_6612, neg_mul] at h
      field_simp at h
      linear_combination -h
    exact this
  have aux_sym_8036 : aux_sym_8204 - Pm ≠ 0 := by
    intro h
    have e := congrArg (eval aux_sym_6612) h
    simp only [eval_sub, eval_zero, sub_eq_zero, aux_sym_8204, Pm, eval_prod, eval_pow, eval_add, eval_one, eval_mul,
      eval_X, eval_C] at e
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have aux_sym_7014 : ∏ σ, (1 + aux_sym_6612 * a σ) ^ (-k σ).toNat = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ h_step_6593) (by rw [hr0]; exact zero_pow (by omega))
      have aux_sym_619 : ∏ σ, (1 + aux_sym_6612 * a σ) ^ (k σ).toNat ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]; intro σ _
        by_cases hσ : σ = h_step_6593
        · subst hσ; rw [show (k σ).toNat = 0 by omega]; simp
        · exact pow_ne_zero _ (h_step_12431 σ hσ)
      exact aux_sym_619 (e.trans aux_sym_7014)
    · have aux_sym_7014 : ∏ σ, (1 + aux_sym_6612 * a σ) ^ (k σ).toNat = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ h_step_6593) (by rw [hr0]; exact zero_pow (by omega))
      have aux_sym_619 : ∏ σ, (1 + aux_sym_6612 * a σ) ^ (-k σ).toNat ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]; intro σ _
        by_cases hσ : σ = h_step_6593
        · subst hσ; rw [show (-k σ).toNat = 0 by omega]; simp
        · exact pow_ne_zero _ (h_step_12431 σ hσ)
      exact aux_sym_619 (e.symm.trans aux_sym_7014)
  refine ⟨(aux_sym_8204 - Pm).roots.toFinset, fun s hs h1 => ?_⟩
  rw [Multiset.mem_toFinset, mem_roots aux_sym_8036, IsRoot, eval_sub, sub_eq_zero]
  have hz : ∀ σ, (1 + s * a σ) ^ (k σ) = (1 + s * a σ) ^ (k σ).toNat * ((1 + s * a σ) ^ (-k σ).toNat)⁻¹ := by
    intro σ
    conv_lhs => rw [← Int.toNat_sub_toNat_neg (k σ)]
    rw [zpow_sub₀ (hs σ), zpow_natCast, zpow_natCast, div_eq_mul_inv]
  rw [Finset.prod_congr rfl (fun σ _ => hz σ), Finset.prod_mul_distrib, Finset.prod_inv_distrib] at h1
  have hm0 : ∏ σ, (1 + s * a σ) ^ (-k σ).toNat ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun σ _ => pow_ne_zero _ (hs σ)
  rw [mul_inv_eq_one₀ hm0] at h1
  simp only [aux_sym_8204, Pm, eval_prod, eval_pow, eval_add, eval_one, eval_mul, eval_X, eval_C]
  exact h1

end aux_sym_9391
end

section
open Polynomial

section intermediateFieldMvpolyAlgHomDef_9
variable {K : Type} [Field K] [DecidableEq K]

def aux_sym_4818 (h_step_6805 : Finset K) (ν : K) : K := ∏ μ ∈ h_step_6805.erase ν, (ν - μ)
def aux_sym_360 (h_step_6805 : Finset K) (ν : K) : K[X] := ∏ μ ∈ h_step_6805.erase ν, (X - C μ)
def aux_decl_478 (h_step_6805 : Finset K) (c : K → K) : K[X] := 1 + ∑ ν ∈ h_step_6805, C ((c ν - 1) * (aux_sym_4818 h_step_6805 ν)⁻¹) * aux_sym_360 h_step_6805 ν

variable {h_step_6805 : Finset K}

theorem aux_ne_zero_lem_765 {ν : K} : aux_sym_4818 h_step_6805 ν ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun μ hμ => sub_ne_zero.mpr (Finset.ne_of_mem_erase hμ).symm

theorem eval_prod_eq_lem (ν ν' : K) : (aux_sym_360 h_step_6805 ν).eval ν' = ∏ μ ∈ h_step_6805.erase ν, (ν' - μ) := by
  simp [aux_sym_360, eval_prod]

theorem eval_eq_lem_130 (ν : K) : (aux_sym_360 h_step_6805 ν).eval ν = aux_sym_4818 h_step_6805 ν := by rw [eval_prod_eq_lem]; rfl

theorem aux_sym_5741 {ν ν' : K} (hν' : ν' ∈ h_step_6805) (h : ν' ≠ ν) : (aux_sym_360 h_step_6805 ν).eval ν' = 0 := by
  rw [eval_prod_eq_lem]; exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, hν'⟩) (sub_self _)

theorem aux_sym_6994 (c : K → K) {ν' : K} (hν' : ν' ∈ h_step_6805) : (aux_decl_478 h_step_6805 c).eval ν' = c ν' := by
  simp only [aux_decl_478, eval_add, eval_one, eval_finset_sum, eval_mul, eval_C]
  rw [Finset.sum_eq_single ν']
  · rw [eval_eq_lem_130]; have := aux_ne_zero_lem_765 (h_step_6805 := h_step_6805) (ν := ν'); field_simp; ring
  · intro ν _ aux_sym_8036; rw [aux_sym_5741 hν' (Ne.symm aux_sym_8036), mul_zero]
  · intro h; exact absurd hν' h

theorem ring_hom_eq_lem_64 (σ : K ≃+* K) (h_step_54887 : ∀ ν, ν ∈ h_step_6805 ↔ σ ν ∈ h_step_6805) (ν : K) :
    (aux_sym_360 h_step_6805 ν).map (σ : K →+* K) = aux_sym_360 h_step_6805 (σ ν) := by
  simp only [aux_sym_360, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
  refine Finset.prod_nbij' (fun μ => σ μ) (fun μ => σ.symm μ) ?_ ?_ ?_ ?_ ?_
  · intro μ hμ
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hμ
    exact Finset.mem_erase.mpr ⟨fun e => h1 (σ.injective e), (h_step_54887 μ).mp h2⟩
  · intro μ hμ
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hμ
    refine Finset.mem_erase.mpr ⟨fun e => h1 (by rw [← e]; simp), ?_⟩
    rw [h_step_54887]; simpa using h2
  · intro μ _; simp
  · intro μ _; simp
  · intro μ _; rfl

theorem eq_of_ring_hom_lem_96 (σ : K ≃+* K) (h_step_54887 : ∀ ν, ν ∈ h_step_6805 ↔ σ ν ∈ h_step_6805) (ν : K) : σ (aux_sym_4818 h_step_6805 ν) = aux_sym_4818 h_step_6805 (σ ν) := by
  simp only [aux_sym_4818, map_prod, map_sub]
  refine Finset.prod_nbij' (fun μ => σ μ) (fun μ => σ.symm μ) ?_ ?_ ?_ ?_ ?_
  · intro μ hμ
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hμ
    exact Finset.mem_erase.mpr ⟨fun e => h1 (σ.injective e), (h_step_54887 μ).mp h2⟩
  · intro μ hμ
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hμ
    refine Finset.mem_erase.mpr ⟨fun e => h1 (by rw [← e]; simp), ?_⟩
    rw [h_step_54887]; simpa using h2
  · intro μ _; simp
  · intro μ _; simp
  · intro μ _; rfl

theorem ring_hom_eq_lem_39 (σ : K ≃+* K) (h_step_54887 : ∀ ν, ν ∈ h_step_6805 ↔ σ ν ∈ h_step_6805) (c : K → K)
    (hc : ∀ ν ∈ h_step_6805, σ (c ν) = c (σ ν)) : (aux_decl_478 h_step_6805 c).map (σ : K →+* K) = aux_decl_478 h_step_6805 c := by
  simp only [aux_decl_478, Polynomial.map_add, Polynomial.map_one, Polynomial.map_sum, Polynomial.map_mul, map_C]
  congr 1
  refine Finset.sum_nbij' (fun ν => σ ν) (fun ν => σ.symm ν) ?_ ?_ ?_ ?_ ?_
  · intro ν hν; exact (h_step_54887 ν).mp hν
  · intro ν hν; rw [h_step_54887]; simpa using hν
  · intro ν _; simp
  · intro ν _; simp
  · intro ν hν
    rw [ring_hom_eq_lem_64 σ h_step_54887]
    congr 2
    simp only [RingEquiv.coe_toRingHom, map_mul, map_sub, map_one, map_inv₀, hc ν hν, eq_of_ring_hom_lem_96 σ h_step_54887]

theorem poly_alg_hom_mem_lem_5 (h_step_54887 : ∀ μ ∈ h_step_6805, μ ∈ integralClosure ℤ K) (ν : K) :
    aux_sym_360 h_step_6805 ν ∈ Polynomial.lifts (algebraMap (integralClosure ℤ K) K) := by
  refine Subsemiring.prod_mem _ fun μ hμ => ?_
  exact Polynomial.mem_lifts _ |>.mpr ⟨X - C ⟨μ, h_step_54887 μ (Finset.mem_of_mem_erase hμ)⟩, by simp⟩

end intermediateFieldMvpolyAlgHomDef_9
end

section
open Polynomial
variable {K : Type} [Field K]

theorem aux_lem_20159 [Algebra ℚ K] [FiniteDimensional ℚ K] (S : Finset K) (hS : (0 : K) ∉ S) :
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
  have aux_sym_8200 : ∏ x ∈ S, P x ≠ 0 := Finset.prod_ne_zero_iff.mpr hP
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ((∏ x ∈ S, P x).roots.toFinset)
  refine ⟨∑ i : Fin (Module.finrank ℚ K), t ^ (i : ℕ) • b.coord i, fun x hx h0 => ht ?_⟩
  have aux_sym_398 : (∑ i : Fin (Module.finrank ℚ K), t ^ (i : ℕ) • b.coord i) x = (P x).eval t := by
    simp only [P, LinearMap.sum_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
      smul_eq_mul, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [Multiset.mem_toFinset, mem_roots aux_sym_8200, IsRoot, eval_prod]
  exact Finset.prod_eq_zero hx (by rw [← aux_sym_398]; exact h0)

theorem aux_eq_lem_14697 (q : ℚ) (N : ℕ) (h : q.den ∣ N) : ∃ z : ℤ, (N : ℚ) * q = z := by
  obtain ⟨k, rfl⟩ := h
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  refine ⟨k * q.num, ?_⟩
  push_cast
  calc (q.den : ℚ) * k * q = k * (q.den * (q.num / q.den)) := by rw [Rat.num_div_den]; ring
    _ = k * q.num := by field_simp

theorem ne_zero_of_finset_lem_23 [Algebra ℚ K] [FiniteDimensional ℚ K] (h_step_6805 : Finset K) :
    ∃ e : K → ℤ, e 0 = 0 ∧ (∀ x ∈ h_step_6805, ∀ y ∈ h_step_6805, x + y ∈ h_step_6805 → e (x + y) = e x + e y) ∧
      (∀ x ∈ h_step_6805, x ≠ 0 → e x ≠ 0) := by
  classical
  obtain ⟨ℓ, hℓ⟩ := aux_lem_20159 (h_step_6805.erase 0) (by simp)
  set N : ℕ := ∏ x ∈ h_step_6805, (ℓ x).den with hN
  have aux_sym_6804 : (N : ℚ) ≠ 0 := by
    have : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => (ℓ x).den_pos.ne'
    exact_mod_cast this
  set aux_sym_3989 : K →ₗ[ℚ] ℚ := (N : ℚ) • ℓ with h_step_30142
  have hcast : ∀ x ∈ h_step_6805, ((⌊aux_sym_3989 x⌋ : ℤ) : ℚ) = aux_sym_3989 x := fun x hx => by
    obtain ⟨z, hz⟩ := aux_eq_lem_14697 (ℓ x) N (Finset.dvd_prod_of_mem _ hx)
    have : aux_sym_3989 x = z := by simp only [h_step_30142, LinearMap.smul_apply, smul_eq_mul]; exact hz
    rw [this, Int.floor_intCast]
  refine ⟨fun x => ⌊aux_sym_3989 x⌋, by simp, ?_, ?_⟩
  · intro x hx y hy hxy
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [hcast _ hxy, hcast _ hx, hcast _ hy, map_add]
  · intro x hx hx0 h
    have h1 := hcast x hx
    simp only [h, Int.cast_zero] at h1
    have h2 : (N : ℚ) * ℓ x = 0 := by
      have : aux_sym_3989 x = (N : ℚ) * ℓ x := by simp [h_step_30142]
      rw [← this, ← h1]
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact aux_sym_6804 h3
    · exact hℓ x (Finset.mem_erase.mpr ⟨hx0, hx⟩) h3

theorem aux_lem_10096 [NumberField K] :
    ∃ x0 ∈ integralClosure ℤ K, x0 ≠ 0 ∧ Function.Injective (fun σ : K ≃ₐ[ℚ] K => σ x0) := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  have aux_sym_9549 : ∀ σ τ : K ≃ₐ[ℚ] K, σ α = τ α → σ = τ := by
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
  · exact ⟨1, one_mem _, one_ne_zero, fun σ τ _ => aux_sym_9549 σ τ (by simp [hα0])⟩
  · refine ⟨y • α, (mem_integralClosure_iff ℤ K).mpr hyI, smul_ne_zero hy0 hα0, fun σ τ h => aux_sym_9549 σ τ ?_⟩
    simp only [map_zsmul] at h
    exact smul_right_injective K hy0 h

section NF
variable [NumberField K] [IsGalois ℚ K] [DecidableEq K]

theorem ne_zero_of_finset_lem_4 (h_step_6805 : Finset K) (hint : ∀ ν ∈ h_step_6805, ν ∈ integralClosure ℤ K) :
    ∃ aux_sym_1531 : ℤ, aux_sym_1531 ≠ 0 ∧ ∀ ν ∈ h_step_6805, (aux_sym_1531 : K) * (aux_sym_4818 h_step_6805 ν)⁻¹ ∈ integralClosure ℤ K := by
  classical
  have h_step_11834 : ∀ ν ∈ h_step_6805, aux_sym_4818 h_step_6805 ν ∈ integralClosure ℤ K := fun ν hν =>
    prod_mem fun μ hμ => sub_mem (hint ν hν) (hint μ (Finset.mem_of_mem_erase hμ))
  set P := ∏ ν ∈ h_step_6805, aux_sym_4818 h_step_6805 ν with h_step_45036
  have h_step_50880 : P ∈ integralClosure ℤ K := prod_mem h_step_11834
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun ν _ => aux_ne_zero_lem_765
  have hnI : IsIntegral ℤ (Algebra.norm ℚ P) := Algebra.isIntegral_norm ℚ ((mem_integralClosure_iff ℤ K).mp h_step_50880)
  obtain ⟨aux_sym_1531, hD0⟩ := IsIntegrallyClosed.isIntegral_iff.mp hnI
  have e : (aux_sym_1531 : K) = P * ∏ σ ∈ Finset.univ.erase (1 : K ≃ₐ[ℚ] K), σ P := by
    have h1 := Algebra.norm_eq_prod_automorphisms ℚ P
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ 1), ← hD0] at h1
    simpa using h1
  refine ⟨aux_sym_1531, ?_, fun ν hν => ?_⟩
  · intro h
    rw [h] at hD0
    exact hP0 (by simpa using hD0.symm)
  · have aux_sym_2418 : P = aux_sym_4818 h_step_6805 ν * ∏ μ ∈ h_step_6805.erase ν, aux_sym_4818 h_step_6805 μ := (Finset.mul_prod_erase _ _ hν).symm
    have aux_sym_8036 : aux_sym_4818 h_step_6805 ν ≠ 0 := aux_ne_zero_lem_765
    rw [e]
    have : P * (∏ σ ∈ Finset.univ.erase (1 : K ≃ₐ[ℚ] K), σ P) * (aux_sym_4818 h_step_6805 ν)⁻¹ =
        (∏ μ ∈ h_step_6805.erase ν, aux_sym_4818 h_step_6805 μ) * (∏ σ ∈ Finset.univ.erase (1 : K ≃ₐ[ℚ] K), σ P) := by
      nth_rewrite 1 [aux_sym_2418]; field_simp
    rw [this]
    exact mul_mem (prod_mem fun μ hμ => h_step_11834 μ (Finset.mem_of_mem_erase hμ))
      (prod_mem fun σ _ => mem_of_alg_hom_lem_5 σ h_step_50880)

end NF

section aux_sym_8606
variable (p : ℕ) (s : K)
def aux_sym_8606 (z : K) : Prop :=
  z ≠ 0 ∧ (∃ r ∈ aux_sym_8586 (K := K) p, z = 1 + s * r) ∧ ∃ r ∈ aux_sym_8586 (K := K) p, z⁻¹ = 1 + s * r
variable {p s}
theorem aux_lem_24824 (hp : p.Prime) : aux_sym_8606 p s (1 : K) :=
  ⟨one_ne_zero, ⟨0, mem_of_prime_lem_59 hp (zero_mem _), by simp⟩, ⟨0, mem_of_prime_lem_59 hp (zero_mem _), by simp⟩⟩
theorem aux_lem_25030 (hp : p.Prime) (hs : s ∈ aux_sym_8586 (K := K) p) {z w : K} (hz : aux_sym_8606 p s z) (hw : aux_sym_8606 p s w) :
    aux_sym_8606 p s (z * w) := by
  obtain ⟨h_step_18726, ⟨a, ha, aux_sym_10896⟩, ⟨a', ha', ea'⟩⟩ := hz
  obtain ⟨hw0, ⟨b, hb, aux_sym_8738⟩, ⟨b', hb', eb'⟩⟩ := hw
  refine ⟨mul_ne_zero h_step_18726 hw0, ⟨a + b + s * a * b, ?_, ?_⟩, ⟨a' + b' + s * a' * b', ?_, ?_⟩⟩
  · exact mem_of_prime_lem_54 hp (mem_of_prime_lem_54 hp ha hb) (mem_of_prime_lem hp (mem_of_prime_lem hp hs ha) hb)
  · rw [aux_sym_10896, aux_sym_8738]; ring
  · exact mem_of_prime_lem_54 hp (mem_of_prime_lem_54 hp ha' hb') (mem_of_prime_lem hp (mem_of_prime_lem hp hs ha') hb')
  · rw [mul_inv, ea', eb']; ring
theorem aux_lem_19176 {z : K} (hz : aux_sym_8606 p s z) : aux_sym_8606 p s z⁻¹ := by
  obtain ⟨h_step_18726, h1, h2⟩ := hz
  exact ⟨inv_ne_zero h_step_18726, h2, by rw [inv_inv]; exact h1⟩
theorem aux_lem_26104 (hp : p.Prime) (hs : s ∈ aux_sym_8586 (K := K) p) {z : K} (hz : aux_sym_8606 p s z) (k : ℕ) :
    aux_sym_8606 p s (z ^ k) := by
  induction k with
  | zero => simpa using aux_lem_24824 hp
  | succ k ih => rw [pow_succ]; exact aux_lem_25030 hp hs ih hz
theorem of_prime_lem_63 (hp : p.Prime) (hs : s ∈ aux_sym_8586 (K := K) p) {z : K} (hz : aux_sym_8606 p s z) (k : ℤ) :
    aux_sym_8606 p s (z ^ k) := by
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · simpa using aux_lem_26104 hp hs hz m
  · rw [zpow_neg, zpow_natCast]; exact aux_lem_19176 (aux_lem_26104 hp hs hz m)
theorem prod_lem_71 (hp : p.Prime) (hs : s ∈ aux_sym_8586 (K := K) p) {ι : Type} (t : Finset ι) (f : ι → K)
    (h : ∀ i ∈ t, aux_sym_8606 p s (f i)) : aux_sym_8606 p s (∏ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using aux_lem_24824 hp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi]
    exact aux_lem_25030 hp hs (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end aux_sym_8606
end

section Char
open Polynomial
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [DecidableEq K]

theorem aux_lem_1453 {p : ℕ} (hp : p.Prime) (h_step_6805 : Finset K) (h0 : (0 : K) ∈ h_step_6805)
    (hint : ∀ ν ∈ h_step_6805, ν ∈ integralClosure ℤ K)
    (hstab : ∀ σ : K ≃ₐ[ℚ] K, ∀ ν, ν ∈ h_step_6805 ↔ σ ν ∈ h_step_6805) :
    ∃ c : K → K, c 0 = 1 ∧ (∀ ν ∈ h_step_6805, c ν ≠ 0) ∧ (∀ σ : K ≃ₐ[ℚ] K, ∀ ν ∈ h_step_6805, σ (c ν) = c (σ ν)) ∧
      (∀ a ∈ h_step_6805, ∀ b ∈ h_step_6805, a + b ∈ h_step_6805 → c (a + b) = c a * c b) ∧
      (∀ ν ∈ h_step_6805, ν ≠ 0 → ∀ k : ℕ, 0 < k → c ν ^ k ≠ 1) ∧
      (∀ ν ∈ h_step_6805, (c ν - 1) * (aux_sym_4818 h_step_6805 ν)⁻¹ ∈ aux_sym_8586 (K := K) p ∧ ((c ν)⁻¹ - 1) * (aux_sym_4818 h_step_6805 ν)⁻¹ ∈ aux_sym_8586 (K := K) p) := by
  classical
  obtain ⟨e, he0, aux_sym_1264, aux_sym_8036⟩ := ne_zero_of_finset_lem_23 h_step_6805
  obtain ⟨x0, h_step_53637, h_step_3291, hinj⟩ := aux_lem_10096 (K := K)
  obtain ⟨aux_sym_1531, h_step_22084, hD0⟩ := ne_zero_of_finset_lem_4 h_step_6805 hint
  have hW : 0 < NumberField.Units.torsionOrder K := NumberField.Units.torsionOrder_pos (K := K)
  have hT : ∀ ν ∈ h_step_6805.erase 0, ∃ T : Finset K, ∀ s : K, (∀ σ : K ≃ₐ[ℚ] K, 1 + s * σ x0 ≠ 0) →
      ∏ σ : K ≃ₐ[ℚ] K, (1 + s * σ x0) ^ ((NumberField.Units.torsionOrder K : ℤ) * e (σ⁻¹ ν)) = 1 → s ∈ T := by
    intro ν hν
    obtain ⟨h_step_12390, h_step_42624⟩ := Finset.mem_erase.mp hν
    exact finset_prod_ne_zero_lem (fun σ : K ≃ₐ[ℚ] K => σ x0) hinj (fun σ => (map_ne_zero σ).mpr h_step_3291)
      (fun σ => (NumberField.Units.torsionOrder K : ℤ) * e (σ⁻¹ ν)) 1
      (mul_ne_zero (by exact_mod_cast hW.ne') (by simpa using aux_sym_8036 ν h_step_42624 h_step_12390))
  choose! T h_step_3421 using hT
  have h_step_48447 : (p : K) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h_step_24018 : Function.Injective (fun j : ℕ => (p : K) * ((aux_sym_1531 * (j : ℤ) : ℤ) : K)) := by
    intro j j' h
    have h1 : ((aux_sym_1531 * (j : ℤ) : ℤ) : K) = ((aux_sym_1531 * (j' : ℤ) : ℤ) : K) := mul_left_cancel₀ h_step_48447 h
    have h2 : aux_sym_1531 * (j : ℤ) = aux_sym_1531 * (j' : ℤ) := Int.cast_injective h1
    exact_mod_cast mul_left_cancel₀ h_step_22084 h2
  obtain ⟨_, ⟨j, rfl⟩, h_step_27973⟩ :=
    Set.Infinite.exists_notMem_finset (Set.infinite_range_of_injective h_step_24018) ((h_step_6805.erase 0).biUnion T)
  set m : ℤ := aux_sym_1531 * (j : ℤ) with hm
  set s : K := (p : K) * (m : K) with hs
  have h_step_46868 : ∀ σ : K ≃ₐ[ℚ] K, (1 + s * σ x0) ≠ 0 ∧ (1 + s * σ x0)⁻¹ ∈ aux_sym_8586 (K := K) p :=
    fun σ => ne_zero_of_prime_lem_3 hp m (mem_of_alg_hom_lem_5 σ h_step_53637)
  have h_step_2664 : s ∈ aux_sym_8586 (K := K) p :=
    mem_of_prime_lem_59 hp (mul_mem (Subalgebra.natCast_mem _ p) (Subalgebra.intCast_mem _ m))
  have h_step_52168 : ∀ σ : K ≃ₐ[ℚ] K, aux_sym_8606 p s (1 + s * σ x0) := by
    intro σ
    obtain ⟨h1, h2⟩ := h_step_46868 σ
    refine ⟨h1, ⟨σ x0, mem_of_prime_lem_59 hp (mem_of_alg_hom_lem_5 σ h_step_53637), rfl⟩,
      ⟨-(σ x0) * (1 + s * σ x0)⁻¹, mem_of_prime_lem hp (aux_mem_lem_2628 (mem_of_prime_lem_59 hp (mem_of_alg_hom_lem_5 σ h_step_53637))) h2, ?_⟩⟩
    field_simp; ring
  let c : K → K := fun ν => ∏ σ : K ≃ₐ[ℚ] K, (1 + s * σ x0) ^ e (σ⁻¹ ν)
  have h_step_22966 : ∀ ν, aux_sym_8606 p s (c ν) := fun ν =>
    prod_lem_71 hp h_step_2664 _ _ fun σ _ => of_prime_lem_63 hp h_step_2664 (h_step_52168 σ) _
  refine ⟨c, ?_, fun ν _ => (h_step_22966 ν).1, ?_, ?_, ?_, ?_⟩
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
    rw [map_add, aux_sym_1264 _ ((hstab σ⁻¹ a).mp ha) _ ((hstab σ⁻¹ b).mp hb)
      (by rw [← map_add]; exact (hstab σ⁻¹ _).mp hab), zpow_add₀ (h_step_46868 σ).1]
  · intro ν hν h_step_12390 k hk aux_sym_5406
    have aux_sym_6200 : c ν ^ NumberField.Units.torsionOrder K = 1 := number_field_eq_lem_2 hk aux_sym_5406
    have hν' : ν ∈ h_step_6805.erase 0 := Finset.mem_erase.mpr ⟨h_step_12390, hν⟩
    have aux_sym_8200 : ∏ σ : K ≃ₐ[ℚ] K, (1 + s * σ x0) ^ ((NumberField.Units.torsionOrder K : ℤ) * e (σ⁻¹ ν)) = 1 := by
      have e1 : ∏ σ : K ≃ₐ[ℚ] K, (1 + s * σ x0) ^ ((NumberField.Units.torsionOrder K : ℤ) * e (σ⁻¹ ν)) =
          c ν ^ NumberField.Units.torsionOrder K := by
        simp only [c, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun σ _ => ?_
        rw [mul_comm (NumberField.Units.torsionOrder K : ℤ), zpow_mul, zpow_natCast]
      rw [e1, aux_sym_6200]
    exact h_step_27973 (Finset.mem_biUnion.mpr ⟨ν, hν', h_step_3421 ν hν' s (fun σ => (h_step_46868 σ).1) aux_sym_8200⟩)
  · intro ν hν
    obtain ⟨_, ⟨r, hr, aux_sym_5656⟩, ⟨r', hr', h_step_30003⟩⟩ := h_step_22966 ν
    have hD : (aux_sym_1531 : K) * (aux_sym_4818 h_step_6805 ν)⁻¹ ∈ aux_sym_8586 (K := K) p := mem_of_prime_lem_59 hp (hD0 ν hν)
    have key : ∀ r ∈ aux_sym_8586 (K := K) p, (s * r) * (aux_sym_4818 h_step_6805 ν)⁻¹ ∈ aux_sym_8586 (K := K) p := by
      intro r hr
      have : (s * r) * (aux_sym_4818 h_step_6805 ν)⁻¹ = ((p : K) * (j : K)) * r * ((aux_sym_1531 : K) * (aux_sym_4818 h_step_6805 ν)⁻¹) := by
        rw [hs, hm]; push_cast; ring
      rw [this]
      exact mem_of_prime_lem hp (mem_of_prime_lem hp (mem_of_prime_lem_59 hp (mul_mem (Subalgebra.natCast_mem _ p)
        (Subalgebra.natCast_mem _ j))) hr) hD
    constructor
    · rw [aux_sym_5656, add_sub_cancel_left]; exact key r hr
    · rw [h_step_30003, add_sub_cancel_left]; exact key r' hr'

end Char

section Mat
open Polynomial Matrix
variable {K : Type} [Field K] [DecidableEq K] {n : ℕ}

theorem aux_lem_25517 (b : K) (M : Matrix (Fin n) (Fin n) K) (v : Fin n → K) : (b • M) *ᵥ v = b • (M *ᵥ v) := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem aeval_eval_eq_of_poly_lem_2 (A : Matrix (Fin n) (Fin n) K) (P : K[X]) (v : Fin n → K) (κ : K)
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
    rw [aux_lem_25517, hk, smul_smul]

def aux_sym_5128 (h_step_6805 : Finset K) (ν : K) : K[X] := C (aux_sym_4818 h_step_6805 ν)⁻¹ * aux_sym_360 h_step_6805 ν

theorem eval_eq_of_finset_lem_4 {h_step_6805 : Finset K} {ν ν' : K} (hν' : ν' ∈ h_step_6805) :
    (aux_sym_5128 h_step_6805 ν).eval ν' = if ν' = ν then 1 else 0 := by
  unfold aux_sym_5128
  split_ifs with h
  · subst h; rw [eval_mul, eval_C, eval_eq_lem_130]; exact inv_mul_cancel₀ aux_ne_zero_lem_765
  · rw [eval_mul, aux_sym_5741 hν' h, mul_zero]

variable (A : Matrix (Fin n) (Fin n) K) (Ω h_step_6805 : Finset K)
  (aux_sym_5944 : ∀ P : K[X], (∀ ν ∈ Ω, P.eval ν = 0) → aeval A P = 0) (hsub : Ω ⊆ h_step_6805)
include aux_sym_5944 hsub

theorem aeval_sum_eq_lem_11 : ∑ ν ∈ h_step_6805, aeval A (aux_sym_5128 h_step_6805 ν) = 1 := by
  have h := aux_sym_5944 (∑ ν ∈ h_step_6805, aux_sym_5128 h_step_6805 ν - 1) (fun ν' hν' => by
    rw [eval_sub, eval_finset_sum, eval_one, Finset.sum_congr rfl (fun ν _ => eval_eq_of_finset_lem_4 (hsub hν')),
      Finset.sum_ite_eq h_step_6805 ν' (fun _ => (1 : K)), if_pos (hsub hν'), sub_self])
  rw [map_sub, map_sum, map_one, sub_eq_zero] at h
  exact h

theorem eval_eq_lem_38 (P : K[X]) {ν : K} (hν : ν ∈ h_step_6805) :
    aeval A P * aeval A (aux_sym_5128 h_step_6805 ν) = P.eval ν • aeval A (aux_sym_5128 h_step_6805 ν) := by
  have h := aux_sym_5944 ((P - C (P.eval ν)) * aux_sym_5128 h_step_6805 ν) (fun ν' hν' => by
    rw [eval_mul, eval_eq_of_finset_lem_4 (hsub hν')]
    split_ifs with h
    · subst h; simp
    · simp)
  rw [map_mul, map_sub, aeval_C, sub_mul, sub_eq_zero, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul] at h
  exact h

theorem aeval_sum_eq_lem_2 (x : Fin n → K) : x = ∑ ν ∈ h_step_6805, aeval A (aux_sym_5128 h_step_6805 ν) *ᵥ x := by
  rw [← Matrix.sum_mulVec, aeval_sum_eq_lem_11 A Ω h_step_6805 aux_sym_5944 hsub, Matrix.one_mulVec]

theorem aux_sym_8304 (P : K[X]) {ν : K} (hν : ν ∈ h_step_6805) (x : Fin n → K) :
    aeval A P *ᵥ (aeval A (aux_sym_5128 h_step_6805 ν) *ᵥ x) = P.eval ν • (aeval A (aux_sym_5128 h_step_6805 ν) *ᵥ x) := by
  rw [Matrix.mulVec_mulVec, eval_eq_lem_38 A Ω h_step_6805 aux_sym_5944 hsub P hν, aux_lem_25517]

theorem aeval_eq_lem_63 {ν : K} (hν : ν ∈ h_step_6805) (x : Fin n → K) :
    A *ᵥ (aeval A (aux_sym_5128 h_step_6805 ν) *ᵥ x) = ν • (aeval A (aux_sym_5128 h_step_6805 ν) *ᵥ x) := by
  have := aux_sym_8304 A Ω h_step_6805 aux_sym_5944 hsub X hν x
  simpa using this

theorem aux_eq_zero_lem_1055 {w : Fin n → K} {κ : K} (hw : A *ᵥ w = κ • w) (hκ : κ ∉ Ω) : w = 0 := by
  have h := aux_sym_5944 (∏ ν ∈ Ω, (X - C ν)) (fun ν hν => by
    rw [eval_prod]; exact Finset.prod_eq_zero hν (by simp))
  have h2 := aeval_eval_eq_of_poly_lem_2 A (∏ ν ∈ Ω, (X - C ν)) w κ hw
  rw [h, Matrix.zero_mulVec, eval_prod] at h2
  have aux_sym_8036 : ∏ ν ∈ Ω, eval κ (X - C ν) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro ν hν; simp only [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr (fun e => hκ (e ▸ hν))
  exact (smul_eq_zero.mp h2.symm).resolve_left aux_sym_8036

theorem aeval_eq_of_linear_map_lem (c : K → K) (hmul : ∀ a ∈ h_step_6805, ∀ b ∈ h_step_6805, a + b ∈ Ω → c (a + b) = c a * c b)
    (aux_sym_1028 : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K))
    (aux_sym_2511 : ∀ x y, A *ᵥ aux_sym_1028 x y = aux_sym_1028 (A *ᵥ x) y + aux_sym_1028 x (A *ᵥ y)) (x y : Fin n → K) :
    aeval A (aux_decl_478 h_step_6805 c) *ᵥ aux_sym_1028 x y = aux_sym_1028 (aeval A (aux_decl_478 h_step_6805 c) *ᵥ x) (aeval A (aux_decl_478 h_step_6805 c) *ᵥ y) := by
  set θ := aeval A (aux_decl_478 h_step_6805 c)
  set π := fun ν => aeval A (aux_sym_5128 h_step_6805 ν)
  have hx := aeval_sum_eq_lem_2 A Ω h_step_6805 aux_sym_5944 hsub x
  have hy := aeval_sum_eq_lem_2 A Ω h_step_6805 aux_sym_5944 hsub y
  have hθπ : ∀ ν ∈ h_step_6805, ∀ z, θ *ᵥ (π ν *ᵥ z) = c ν • (π ν *ᵥ z) := by
    intro ν hν z; rw [aux_sym_8304 A Ω h_step_6805 aux_sym_5944 hsub _ hν, aux_sym_6994 c hν]
  have term : ∀ a ∈ h_step_6805, ∀ b ∈ h_step_6805, θ *ᵥ aux_sym_1028 (π a *ᵥ x) (π b *ᵥ y) = (c a * c b) • aux_sym_1028 (π a *ᵥ x) (π b *ᵥ y) := by
    intro a ha b hb
    have hw : A *ᵥ aux_sym_1028 (π a *ᵥ x) (π b *ᵥ y) = (a + b) • aux_sym_1028 (π a *ᵥ x) (π b *ᵥ y) := by
      rw [aux_sym_2511, aeval_eq_lem_63 A Ω h_step_6805 aux_sym_5944 hsub ha, aeval_eq_lem_63 A Ω h_step_6805 aux_sym_5944 hsub hb, map_smul, LinearMap.smul_apply,
        map_smul, add_smul]
    by_cases hab : a + b ∈ Ω
    · rw [aeval_eval_eq_of_poly_lem_2 A _ _ _ hw, aux_sym_6994 c (hsub hab), hmul a ha b hb hab]
    · rw [aux_eq_zero_lem_1055 A Ω h_step_6805 aux_sym_5944 hsub hw hab]; simp
  have aux_sym_8406 : ∀ f g : K → Fin n → K, aux_sym_1028 (∑ a ∈ h_step_6805, f a) (∑ b ∈ h_step_6805, g b) = ∑ a ∈ h_step_6805, ∑ b ∈ h_step_6805, aux_sym_1028 (f a) (g b) := by
    intro f g
    rw [show aux_sym_1028 (∑ a ∈ h_step_6805, f a) = ∑ a ∈ h_step_6805, aux_sym_1028 (f a) from map_sum aux_sym_1028 f h_step_6805, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun a _ => map_sum (aux_sym_1028 (f a)) g h_step_6805
  have e1 : θ *ᵥ aux_sym_1028 x y = ∑ a ∈ h_step_6805, ∑ b ∈ h_step_6805, (c a * c b) • aux_sym_1028 (π a *ᵥ x) (π b *ᵥ y) := by
    conv_lhs => rw [hx, hy]
    rw [aux_sym_8406, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun b hb => term a ha b hb
  have e2 : aux_sym_1028 (θ *ᵥ x) (θ *ᵥ y) = ∑ a ∈ h_step_6805, ∑ b ∈ h_step_6805, (c a * c b) • aux_sym_1028 (π a *ᵥ x) (π b *ᵥ y) := by
    conv_lhs => rw [hx, hy]
    rw [Matrix.mulVec_sum, Matrix.mulVec_sum, aux_sym_8406]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    rw [hθπ a ha, hθπ b hb, map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm]
  rw [e1, e2]

theorem aeval_eq_lem_21 (c : K → K) (hc : ∀ ν ∈ h_step_6805, c ν ≠ 0) :
    aeval A (aux_decl_478 h_step_6805 c) * aeval A (aux_decl_478 h_step_6805 (fun ν => (c ν)⁻¹)) = 1 := by
  have h := aux_sym_5944 (aux_decl_478 h_step_6805 c * aux_decl_478 h_step_6805 (fun ν => (c ν)⁻¹) - 1) (fun ν hν => by
    rw [eval_sub, eval_mul, aux_sym_6994 c (hsub hν), aux_sym_6994 _ (hsub hν), eval_one,
      mul_inv_cancel₀ (hc ν (hsub hν)), sub_self])
  rwa [map_sub, map_mul, map_one, sub_eq_zero] at h

theorem aux_iff_lem_1801 (c : K → K) (h0 : (0 : K) ∈ h_step_6805) (hc0 : c 0 = 1)
    (aux_sym_5102 : ∀ ν ∈ h_step_6805, ν ≠ 0 → ∀ k : ℕ, 0 < k → c ν ^ k ≠ 1) (k : ℕ) (hk : 0 < k) (a : Fin n → K) :
    aeval A (aux_decl_478 h_step_6805 c) ^ k *ᵥ a = a ↔ A *ᵥ a = 0 := by
  constructor
  · intro h
    have hπ : ∀ μ ∈ h_step_6805, μ ≠ 0 → aeval A (aux_sym_5128 h_step_6805 μ) *ᵥ a = 0 := by
      intro μ hμ hμ0
      have e1 : aeval A (aux_sym_5128 h_step_6805 μ) * aeval A (aux_decl_478 h_step_6805 c) ^ k = (c μ) ^ k • aeval A (aux_sym_5128 h_step_6805 μ) := by
        rw [← map_pow, ← map_mul, mul_comm, map_mul, eval_eq_lem_38 A Ω h_step_6805 aux_sym_5944 hsub _ hμ, eval_pow, aux_sym_6994 c hμ]
      have e2 := congrArg (fun M => M *ᵥ a) e1
      simp only [← Matrix.mulVec_mulVec, h, aux_lem_25517] at e2
      have aux_sym_7858 : ((c μ) ^ k - 1) • (aeval A (aux_sym_5128 h_step_6805 μ) *ᵥ a) = 0 := by rw [sub_smul, one_smul, ← e2, sub_self]
      exact (smul_eq_zero.mp aux_sym_7858).resolve_left (sub_ne_zero.mpr (aux_sym_5102 μ hμ hμ0 k hk))
    have ha : a = aeval A (aux_sym_5128 h_step_6805 0) *ᵥ a := by
      conv_lhs => rw [aeval_sum_eq_lem_2 A Ω h_step_6805 aux_sym_5944 hsub a]
      rw [Finset.sum_eq_single (0 : K)]
      · intro μ hμ hμ0; exact hπ μ hμ hμ0
      · intro h; exact absurd h0 h
    rw [ha, aeval_eq_lem_63 A Ω h_step_6805 aux_sym_5944 hsub h0, zero_smul]
  · intro h
    have h1 : aeval A (aux_decl_478 h_step_6805 c) *ᵥ a = a := by
      rw [aeval_eval_eq_of_poly_lem_2 A _ a 0 (by rw [h, zero_smul]), aux_sym_6994 c h0, hc0, one_smul]
    clear hk
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h1, ih]

end Mat

section Core
open Polynomial Matrix
variable {n : ℕ}

theorem alg_hom_eq_of_matrix_lem_10 {K : Type} [Field K] [Algebra ℚ K] (A : Matrix (Fin n) (Fin n) ℚ) :
    (Algebra.ofId ℚ K).mapMatrix A = A.map (algebraMap ℚ K) := by
  ext i j; simp

theorem alg_hom_aeval_eq_of_poly_lem_19 {K : Type} [Field K] [Algebra ℚ K] (A : Matrix (Fin n) (Fin n) ℚ) (q : ℚ[X]) :
    aeval (A.map (algebraMap ℚ K)) (q.map (algebraMap ℚ K)) = (aeval A q).map (algebraMap ℚ K) := by
  rw [aeval_map_algebraMap, ← alg_hom_eq_of_matrix_lem_10, Polynomial.aeval_algHom_apply, alg_hom_eq_of_matrix_lem_10]

theorem poly_alg_hom_eq_zero_of_matrix_lem {K : Type} [Field K] [Algebra ℚ K] [DecidableEq K] (A : Matrix (Fin n) (Fin n) ℚ)
    (hsep : (minpoly ℚ A).Separable) (h_step_42239 : Splits ((minpoly ℚ A).map (algebraMap ℚ K))) :
    ∀ P : K[X], (∀ ν ∈ ((minpoly ℚ A).map (algebraMap ℚ K)).roots.toFinset, P.eval ν = 0) →
      aeval (A.map (algebraMap ℚ K)) P = 0 := by
  set aux_sym_4889 := (minpoly ℚ A).map (algebraMap ℚ K) with hfK
  have h_step_16576 : aux_sym_4889.Monic := (minpoly.monic (Algebra.IsIntegral.isIntegral A)).map _
  have hnd : aux_sym_4889.roots.Nodup := nodup_roots hsep.map
  have aux_sym_8200 : aux_sym_4889 = (aux_sym_4889.roots.map fun a => X - C a).prod := h_step_42239.eq_prod_roots_of_monic h_step_16576
  have aux_sym_706 : aeval (A.map (algebraMap ℚ K)) aux_sym_4889 = 0 := by
    rw [hfK, alg_hom_aeval_eq_of_poly_lem_19, minpoly.aeval, Matrix.map_zero _ (map_zero _)]
  intro P hP
  by_cases hP0 : P = 0
  · simp [hP0]
  have hdvd : aux_sym_4889 ∣ P := by
    rw [aux_sym_8200]
    refine (Multiset.prod_X_sub_C_dvd_iff_le_roots hP0 _).mpr ?_
    rw [Multiset.le_iff_subset hnd]
    intro ν hν
    exact (mem_roots hP0).mpr (hP ν (Multiset.mem_toFinset.mpr hν))
  obtain ⟨Q, hQ⟩ := hdvd
  rw [hQ, map_mul, aux_sym_706, zero_mul]

theorem alg_hom_iff_of_poly_lem {K : Type} [Field K] [Algebra ℚ K] (f : ℚ[X]) (hf : f ≠ 0) (σ : K ≃ₐ[ℚ] K) (ν : K) :
    ν ∈ (f.map (algebraMap ℚ K)).roots ↔ σ ν ∈ (f.map (algebraMap ℚ K)).roots := by
  rw [mem_roots_map hf, mem_roots_map hf, ← aeval_def, ← aeval_def, Polynomial.aeval_algHom_apply]
  exact ⟨fun h => by rw [h, map_zero], fun h => σ.injective (by rw [h, map_zero])⟩

theorem mem_of_matrix_alg_hom_lem_2 {K : Type} [Field K] [Algebra ℚ K] (B : Matrix (Fin n) (Fin n) ℤ) (ν : K)
    (hν : ν ∈ ((minpoly ℚ (B.map (Int.cast : ℤ → ℚ))).map (algebraMap ℚ K)).roots) :
    ν ∈ integralClosure ℤ K := by
  set A := B.map (Int.cast : ℤ → ℚ)
  have aux_sym_706 : minpoly ℚ A ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral A)
  have hch : aeval A (B.charpoly) = 0 := by
    have h1 := Polynomial.aeval_algHom_apply (Algebra.ofId ℤ ℚ).mapMatrix B B.charpoly
    rw [Matrix.aeval_self_charpoly, map_zero] at h1
    have h2 : (Algebra.ofId ℤ ℚ).mapMatrix B = A := by ext i j; simp [A]
    rwa [h2] at h1
  have hdvd : minpoly ℚ A ∣ B.charpoly.map (algebraMap ℤ ℚ) := by
    apply minpoly.dvd; rw [aeval_map_algebraMap]; exact hch
  rw [mem_roots_map aux_sym_706, ← aeval_def] at hν
  obtain ⟨Q, hQ⟩ := hdvd
  have h3 : aeval ν (B.charpoly.map (algebraMap ℤ ℚ)) = 0 := by rw [hQ, map_mul, hν, zero_mul]
  rw [aeval_map_algebraMap] at h3
  exact (mem_integralClosure_iff ℤ K).mpr ⟨B.charpoly, Matrix.charpoly_monic B, by rw [← aeval_def]; exact h3⟩

variable (L : MatrixSumStruct n)

theorem aux_eq_lem_10227 (K : Type) [Field K] [Algebra ℚ K] (x : Fin n → ℚ) :
    (ad L ℚ x).map (algebraMap ℚ K) = ad L K (fun i => algebraMap ℚ K (x i)) := by
  ext a b; simp [aux_eq_lem_170, Matrix.map_apply, map_sum, map_mul]

theorem aux_eq_lem_3642 (t : Fin n → ℤ) : ad L ℚ (fun i => (t i : ℚ)) = (ad L ℤ t).map (Int.cast : ℤ → ℚ) := by
  ext a b; simp [aux_eq_lem_170, Matrix.map_apply]

theorem aux_mem_lem_1630 {p : ℕ} {q : ℚ} (h : ¬ p ∣ q.den) : q ∈ aux_sym_8586 (K := ℚ) p := by
  refine ⟨q.den, h, ?_⟩
  have : (q.den : ℚ) * q = (q.num : ℚ) := by rw [mul_comm]; exact Rat.mul_den_eq_num q
  rw [this]; exact Subalgebra.intCast_mem _ _

theorem aux_sym_216 (p : ℕ) (hp : p.Prime) (t : Fin n → ℤ)
    (aux_sym_9274 : Squarefree (minpoly ℚ (ad L ℚ (fun i => (t i : ℚ))))) :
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
  set f := minpoly ℚ A with h_step_21895
  have hsep : f.Separable := by
    first
    | exact PerfectField.separable_iff_squarefree.mpr aux_sym_9274
    | exact separable_iff_squarefree.mpr aux_sym_9274
    | exact Polynomial.separable_iff_squarefree.mpr aux_sym_9274
  have aux_sym_706 : f ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral A)
  let K := f.SplittingField
  haveI : NumberField K := ⟨⟩
  haveI : IsGalois ℚ K := IsGalois.of_separable_splitting_field hsep
  set Ω : Finset K := (f.map (algebraMap ℚ K)).roots.toFinset with h_step_54887
  set h_step_6805 : Finset K := insert 0 Ω with h_step_16064
  have hsub : Ω ⊆ h_step_6805 := Finset.subset_insert _ _
  have h0 : (0 : K) ∈ h_step_6805 := Finset.mem_insert_self _ _
  have hstab : ∀ σ : K ≃ₐ[ℚ] K, ∀ ν, ν ∈ h_step_6805 ↔ σ ν ∈ h_step_6805 := by
    intro σ ν
    simp only [h_step_16064, h_step_54887, Finset.mem_insert, Multiset.mem_toFinset]
    rw [← alg_hom_iff_of_poly_lem f aux_sym_706 σ ν, map_eq_zero_iff σ σ.injective]
  have hint : ∀ ν ∈ h_step_6805, ν ∈ integralClosure ℤ K := by
    intro ν hν
    rcases Finset.mem_insert.mp hν with h | h
    · rw [h]; exact zero_mem _
    · have hAB : A = (ad L ℤ t).map (Int.cast : ℤ → ℚ) := by rw [hA]; exact aux_eq_lem_3642 L t
      have h' : ν ∈ ((minpoly ℚ ((ad L ℤ t).map (Int.cast : ℤ → ℚ))).map (algebraMap ℚ K)).roots := by
        rw [← hAB]; simpa [h_step_54887, h_step_21895] using h
      exact mem_of_matrix_alg_hom_lem_2 (ad L ℤ t) ν h'
  obtain ⟨c, hc0, h_step_4310, h_step_12045, h_step_41487, h_step_7836, hcR⟩ := aux_lem_1453 hp h_step_6805 h0 hint hstab
  have aux_sym_8683 : ∀ c' : K → K, (∀ σ : K ≃ₐ[ℚ] K, ∀ ν ∈ h_step_6805, σ (c' ν) = c' (σ ν)) →
      ∃ q : ℚ[X], q.map (algebraMap ℚ K) = aux_decl_478 h_step_6805 c' := by
    intro c' hc'
    have hfix : ∀ σ : K ≃ₐ[ℚ] K, (aux_decl_478 h_step_6805 c').map (σ.toRingEquiv : K →+* K) = aux_decl_478 h_step_6805 c' :=
      fun σ => ring_hom_eq_lem_39 σ.toRingEquiv (hstab σ) c' (hc' σ)
    have hl : aux_decl_478 h_step_6805 c' ∈ lifts (algebraMap ℚ K) := by
      rw [lifts_iff_coeff_lifts]; intro k
      have hk : (aux_decl_478 h_step_6805 c').coeff k ∈ (⊥ : IntermediateField ℚ K) := (IsGalois.mem_bot_iff_fixed _).mpr fun σ => by
        have := congrArg (fun P => P.coeff k) (hfix σ); simpa [coeff_map] using this
      exact IntermediateField.mem_bot.mp hk
    exact (mem_lifts _).mp hl
  have h_step_41934 : ∀ σ : K ≃ₐ[ℚ] K, ∀ ν ∈ h_step_6805, σ ((fun ν => (c ν)⁻¹) ν) = (fun ν => (c ν)⁻¹) (σ ν) := by
    intro σ ν hν; simp only [map_inv₀, h_step_12045 σ ν hν]
  obtain ⟨aux_sym_883, h_step_16691⟩ := aux_sym_8683 c h_step_12045
  obtain ⟨h_step_25369, h_step_7855⟩ := aux_sym_8683 _ h_step_41934
  have h_step_36023 : ∀ c' : K → K, (∀ ν ∈ h_step_6805, (c' ν - 1) * (aux_sym_4818 h_step_6805 ν)⁻¹ ∈ aux_sym_8586 (K := K) p) →
      ∀ q : ℚ[X], q.map (algebraMap ℚ K) = aux_decl_478 h_step_6805 c' → ∀ k, ¬ p ∣ (q.coeff k).den := by
    intro c' hc' q hq k
    apply of_alg_hom_prime_lem_2 (K := K) hp
    have : algebraMap ℚ K (q.coeff k) = (aux_decl_478 h_step_6805 c').coeff k := by rw [← hq, coeff_map]
    rw [this]
    simp only [aux_decl_478, coeff_add, coeff_one, finset_sum_coeff, coeff_C_mul]
    refine mem_of_prime_lem_54 hp ?_ (sum_mem_of_prime_finset_lem hp _ _ fun ν hν => mem_of_prime_lem hp (hc' ν hν) (mem_of_prime_lem_59 hp ?_))
    · split_ifs
      · exact mem_of_prime_lem_59 hp (one_mem _)
      · exact mem_of_prime_lem_59 hp (zero_mem _)
    · have hl := poly_alg_hom_mem_lem_5 (h_step_6805 := h_step_6805) hint ν
      rw [lifts_iff_coeff_lifts] at hl
      obtain ⟨z, hz⟩ := hl k
      rw [← hz]; exact z.2
  have aux_sym_5944 := poly_alg_hom_eq_zero_of_matrix_lem (K := K) A hsep (SplittingField.splits f)
  set h_step_55345 := A.map (algebraMap ℚ K) with h_step_17197
  have hAK : h_step_55345 = ad L K (fun i => (t i : K)) := by
    rw [h_step_17197, hA, aux_eq_lem_10227]; congr 1 <;> (try funext i) <;> (try simp)
  let aux_sym_1028 : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K) :=
    LinearMap.mk₂ K (fun x y => ad L K x *ᵥ y)
      (fun x x' y => by simp only [aux_sym_5935, Matrix.add_mulVec])
      (fun a x y => by simp only [aux_sym_8511]; exact aux_lem_25517 a _ y)
      (fun x y y' => Matrix.mulVec_add _ _ _)
      (fun a x y => Matrix.mulVec_smul _ _ _)
  have h_step_42392 : ∀ x y, aux_sym_1028 x y = ad L K x *ᵥ y := fun x y => rfl
  have aux_sym_2511 : ∀ x y, h_step_55345 *ᵥ aux_sym_1028 x y = aux_sym_1028 (h_step_55345 *ᵥ x) y + aux_sym_1028 x (h_step_55345 *ᵥ y) := by
    intro x y
    simp only [h_step_42392]
    rw [hAK, aux_eq_lem_3282, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sub_add_cancel]
  have hmul : ∀ a ∈ h_step_6805, ∀ b ∈ h_step_6805, a + b ∈ Ω → c (a + b) = c a * c b :=
    fun a ha b hb hab => h_step_41487 a ha b hb (hsub hab)
  have hmul' : ∀ a ∈ h_step_6805, ∀ b ∈ h_step_6805, a + b ∈ Ω → (c (a + b))⁻¹ = (c a)⁻¹ * (c b)⁻¹ :=
    fun a ha b hb hab => by rw [h_step_41487 a ha b hb (hsub hab), mul_inv]
  have h_step_23809 : Function.Injective (fun v : Fin n → ℚ => fun i => algebraMap ℚ K (v i)) :=
    fun v w h => funext fun i => (algebraMap ℚ K).injective (congrFun h i)
  have h_step_27897 : ∀ (M : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ),
      (fun i => algebraMap ℚ K ((M *ᵥ v) i)) = M.map (algebraMap ℚ K) *ᵥ (fun i => algebraMap ℚ K (v i)) :=
    fun M v => funext fun i => RingHom.map_mulVec _ M v i
  have h_step_8129 : (aeval A aux_sym_883).map (algebraMap ℚ K) = aeval h_step_55345 (aux_decl_478 h_step_6805 c) := by
    rw [← h_step_16691, h_step_17197, alg_hom_aeval_eq_of_poly_lem_19]
  have h_step_23312 : (aeval A h_step_25369).map (algebraMap ℚ K) = aeval h_step_55345 (aux_decl_478 h_step_6805 (fun ν => (c ν)⁻¹)) := by
    rw [← h_step_7855, h_step_17197, alg_hom_aeval_eq_of_poly_lem_19]
  have h_step_47708 : ∀ (q : ℚ[X]) (c' : K → K), q.map (algebraMap ℚ K) = aux_decl_478 h_step_6805 c' →
      (∀ a ∈ h_step_6805, ∀ b ∈ h_step_6805, a + b ∈ Ω → c' (a + b) = c' a * c' b) →
      ∀ x v : Fin n → ℚ, aeval A q *ᵥ (ad L ℚ x *ᵥ v) = ad L ℚ (aeval A q *ᵥ x) *ᵥ (aeval A q *ᵥ v) := by
    intro q c' hq hm x v
    apply h_step_23809
    have h_step_26473 : (aeval A q).map (algebraMap ℚ K) = aeval h_step_55345 (aux_decl_478 h_step_6805 c') := by rw [← hq, h_step_17197, alg_hom_aeval_eq_of_poly_lem_19]
    simp only [h_step_27897, aux_eq_lem_10227, h_step_26473]
    have := aeval_eq_of_linear_map_lem h_step_55345 Ω h_step_6805 aux_sym_5944 hsub c' hm aux_sym_1028 aux_sym_2511 (fun i => algebraMap ℚ K (x i)) (fun i => algebraMap ℚ K (v i))
    simp only [h_step_42392] at this
    rw [this]
  have h_step_12049 : ∀ (q : ℚ[X]) (c' : K → K), q.map (algebraMap ℚ K) = aux_decl_478 h_step_6805 c' → c' 0 = 1 → q.eval 0 = 1 := by
    intro q c' hq h1
    apply (algebraMap ℚ K).injective
    rw [map_one, ← Polynomial.coeff_zero_eq_eval_zero, ← coeff_map, hq, Polynomial.coeff_zero_eq_eval_zero,
      aux_sym_6994 c' h0, h1]
  refine ⟨aux_sym_883, h_step_25369, ?_, h_step_12049 aux_sym_883 c h_step_16691 hc0, h_step_12049 h_step_25369 _ h_step_7855 (by simp [hc0]),
    h_step_36023 c (fun ν hν => (hcR ν hν).1) aux_sym_883 h_step_16691, h_step_36023 _ (fun ν hν => (hcR ν hν).2) h_step_25369 h_step_7855,
    h_step_47708 aux_sym_883 c h_step_16691 hmul, h_step_47708 h_step_25369 _ h_step_7855 hmul', ?_⟩
  · apply Matrix.map_injective (algebraMap ℚ K).injective
    beta_reduce
    rw [Matrix.map_mul, h_step_8129, h_step_23312, aeval_eq_lem_21 h_step_55345 Ω h_step_6805 aux_sym_5944 hsub c h_step_4310, Matrix.map_one _ (map_zero _) (map_one _)]
  · intro m hm a
    rw [← h_step_23809.eq_iff, ← h_step_23809.eq_iff (b := 0)]
    simp only [h_step_27897, Matrix.map_pow, h_step_8129]
    have := aux_iff_lem_1801 h_step_55345 Ω h_step_6805 aux_sym_5944 hsub c h0 hc0 h_step_7836 m hm (fun i => algebraMap ℚ K (a i))
    rw [this]
    simp [h_step_17197] <;> exact Iff.rfl

end Core

section Dom
open Matrix Polynomial
variable {n : ℕ} (L : MatrixSumStruct n)

theorem aux_eq_zero_lem_1079 (R : Type) [CommRing R] : ad L R 0 = 0 := by simp [ad]

theorem aux_eq_lem_3913 (R : Type) [CommRing R] (l : Fin n) : ad L R (Pi.single l 1) = aux_sym_1951 L R l := by
  rw [sum_eq_lem_273]; simp [Pi.single_apply]

theorem trace_eq_lem_89 (a b : Fin n → ℝ) : a ⬝ᵥ (aux_sym_9261 L ℝ *ᵥ b) = (ad L ℝ a * ad L ℝ b).trace := by
  rw [sum_eq_lem_273, sum_eq_lem_273, Finset.sum_mul_sum, Matrix.trace_sum]
  simp only [dotProduct, Matrix.mulVec, trace_eq_lem_47, Finset.mul_sum, Matrix.trace_sum, smul_mul_smul_comm,
    Matrix.trace_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem trace_eq_of_matrix_lem_4 (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (Mᵀ * aux_sym_9261 L ℝ * M) i j = (ad L ℝ (fun k => M k i) * ad L ℝ (fun k => M k j)).trace := by
  rw [← trace_eq_lem_89]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

local notation "rR" => (algebraMap ℚ ℝ)

theorem eq_of_matrix_lem_671 (M N : Matrix (Fin n) (Fin n) ℚ) : (M * N).map rR = M.map rR * N.map rR :=
  Matrix.map_mul

theorem eq_of_matrix_lem_292 (θ : Matrix (Fin n) (Fin n) ℚ) (h_step_8297 : ∀ x, θ * ad L ℚ x = ad L ℚ (θ *ᵥ x) * θ)
    (x : Fin n → ℝ) : θ.map rR * ad L ℝ x = ad L ℝ (θ.map rR *ᵥ x) * θ.map rR := by
  set h_step_54315 := θ.map rR
  have hb : ∀ i, h_step_54315 * aux_sym_1951 L ℝ i = ad L ℝ (fun k => h_step_54315 k i) * h_step_54315 := by
    intro i
    have h := congrArg (fun M => M.map rR) (h_step_8297 (Pi.single i 1))
    simp only [eq_of_matrix_lem_671, aux_eq_lem_10227] at h
    have e1 : (fun j => rR ((Pi.single i (1 : ℚ) : Fin n → ℚ) j)) = Pi.single i 1 := by
      funext j; by_cases hj : j = i <;> simp [Pi.single_apply, hj]
    have e2 : (fun j => rR ((θ *ᵥ Pi.single i 1) j)) = fun k => h_step_54315 k i := by
      funext k; simp [h_step_54315, Matrix.mulVec_single_one]
    rw [e1, e2, aux_eq_lem_3913] at h
    exact h
  have h_step_31109 : h_step_54315 *ᵥ x = ∑ i, x i • (fun k => h_step_54315 k i) := by
    ext k; simp [Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply]
  rw [sum_eq_lem_273 L ℝ x, h_step_31109, sum_eq_of_finset_lem_161, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [aux_sym_8511, mul_smul_comm, smul_mul_assoc, hb]

theorem aux_eq_lem_87 (θ β X : Matrix (Fin n) (Fin n) ℝ) (h1 : θ * β = 1) (h2 : β * θ = 1) (k : ℕ) :
    (θ * X * β) ^ k = θ * X ^ k * β := by
  induction k with
  | zero => simp [h1]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc θ * X ^ k * β * (θ * X * β) = θ * X ^ k * (β * θ) * X * β := by simp only [Matrix.mul_assoc]
      _ = θ * (X ^ k * X) * β := by rw [h2, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem mem_of_matrix_lem_40 (θ β : Matrix (Fin n) (Fin n) ℚ) (h_step_11769 : θ * β = 1) (h_step_22557 : β * θ = 1)
    (h_step_8297 : ∀ x, θ * ad L ℚ x = ad L ℚ (θ *ᵥ x) * θ) (J : Fin n → ℝ) (aux_sym_5952 : J ∈ aux_sym_8060 L) :
    θ.map rR *ᵥ J ∈ aux_sym_8060 L := by
  set h_step_54315 := θ.map rR with h_step_25794
  set h_step_16554 := β.map rR with h_step_37646
  have h1 : h_step_54315 * h_step_16554 = 1 := by rw [h_step_25794, h_step_37646, ← eq_of_matrix_lem_671, h_step_11769, Matrix.map_one _ (map_zero _) (map_one _)]
  have h2 : h_step_16554 * h_step_54315 = 1 := by rw [h_step_25794, h_step_37646, ← eq_of_matrix_lem_671, h_step_22557, Matrix.map_one _ (map_zero _) (map_one _)]
  have hconj : ∀ x : Fin n → ℝ, ad L ℝ (h_step_54315 *ᵥ x) = h_step_54315 * ad L ℝ x * h_step_16554 := by
    intro x
    calc ad L ℝ (h_step_54315 *ᵥ x) = ad L ℝ (h_step_54315 *ᵥ x) * (h_step_54315 * h_step_16554) := by rw [h1, Matrix.mul_one]
      _ = h_step_54315 * ad L ℝ x * h_step_16554 := by rw [← Matrix.mul_assoc, ← eq_of_matrix_lem_292      L θ h_step_8297 x]
  have hK : h_step_54315ᵀ * aux_sym_9261 L ℝ * h_step_54315 = aux_sym_9261 L ℝ := by
    ext i j
    rw [trace_eq_of_matrix_lem_4, trace_eq_lem_47]
    have e : ∀ l, (fun k => h_step_54315 k l) = h_step_54315 *ᵥ Pi.single l 1 := by
      intro l; ext k; simp [Matrix.mulVec_single_one]
    rw [e i, e j, hconj, hconj, aux_eq_lem_3913, aux_eq_lem_3913]
    have : h_step_54315 * aux_sym_1951 L ℝ i * h_step_16554 * (h_step_54315 * aux_sym_1951 L ℝ j * h_step_16554) = h_step_54315 * (aux_sym_1951 L ℝ i * aux_sym_1951 L ℝ j * h_step_16554) := by
      calc h_step_54315 * aux_sym_1951 L ℝ i * h_step_16554 * (h_step_54315 * aux_sym_1951 L ℝ j * h_step_16554) = h_step_54315 * aux_sym_1951 L ℝ i * (h_step_16554 * h_step_54315) * aux_sym_1951 L ℝ j * h_step_16554 := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [h2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]
  have h_step_8588 : aux_sym_9261 L ℝ * h_step_54315 = h_step_16554ᵀ * aux_sym_9261 L ℝ := by
    calc aux_sym_9261 L ℝ * h_step_54315 = (h_step_54315 * h_step_16554)ᵀ * (aux_sym_9261 L ℝ * h_step_54315) := by rw [h1, Matrix.transpose_one, Matrix.one_mul]
      _ = h_step_16554ᵀ * (h_step_54315ᵀ * aux_sym_9261 L ℝ * h_step_54315) := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = h_step_16554ᵀ * aux_sym_9261 L ℝ := by rw [hK]
  obtain ⟨hc, hpd⟩ := aux_sym_5952
  refine ⟨?_, ?_⟩
  · rw [hconj, aux_eq_lem_87 _ _ _ h1 h2, hc, Matrix.mul_neg, Matrix.neg_mul]
  · rw [hconj, aux_eq_lem_87 _ _ _ h1 h2]
    have e : -(aux_sym_9261 L ℝ * (1 + (2 : ℝ) • (h_step_54315 * ad L ℝ J ^ 2 * h_step_16554))) =
        h_step_16554ᴴ * (-(aux_sym_9261 L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))) * h_step_16554 := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      have : (1 : Matrix (Fin n) (Fin n) ℝ) + (2 : ℝ) • (h_step_54315 * ad L ℝ J ^ 2 * h_step_16554) =
          h_step_54315 * (1 + (2 : ℝ) • ad L ℝ J ^ 2) * h_step_16554 := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, h1, Matrix.mul_smul, Matrix.smul_mul]
      rw [this, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h_step_8588]
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    rw [e]
    refine hpd.conjTranspose_mul_mul_same ?_
    intro v w hvw
    have := congrArg (fun u => h_step_54315 *ᵥ u) hvw
    simpa [Matrix.mulVec_mulVec, h1] using this

theorem aux_mem_lem_231 (y₀ y : Fin n → ℝ) (hy : y ∈ aux_sym_94 L y₀) (F : (Fin n → ℝ) → (Fin n → ℝ)) (hF : Continuous F)
    (h_step_31441 : ∀ J ∈ aux_sym_8060 L, F J ∈ aux_sym_8060 L) (hfix : F y = y) : ∀ y' ∈ aux_sym_94 L y₀, F y' ∈ aux_sym_94 L y₀ := by
  intro y' hy'
  have hd : aux_sym_94 L y₀ = connectedComponentIn (aux_sym_8060 L) y := connectedComponentIn_eq hy
  rw [hd] at hy' ⊢
  have hyp : y ∈ aux_sym_8060 L := connectedComponentIn_subset _ _ hy
  have hpre : IsPreconnected (F '' connectedComponentIn (aux_sym_8060 L) y) :=
    isPreconnected_connectedComponentIn.image F hF.continuousOn
  have hsub : F '' connectedComponentIn (aux_sym_8060 L) y ⊆ aux_sym_8060 L := by
    rintro _ ⟨z, hz, rfl⟩; exact h_step_31441 z (connectedComponentIn_subset _ _ hz)
  have hmem : y ∈ F '' connectedComponentIn (aux_sym_8060 L) y := ⟨y, mem_connectedComponentIn hyp, hfix⟩
  exact hpre.subset_connectedComponentIn hmem hsub ⟨y', hy', rfl⟩

theorem aux_lem_3778 (y : Fin n → ℝ) (hy : y ∈ aux_sym_8060 L) (t : Fin n → ℤ)
    (ht : ad L ℝ y *ᵥ (fun i => (t i : ℝ)) = 0) : Squarefree (minpoly ℚ (ad L ℚ (fun i => (t i : ℚ)))) := by
  set A := ad L ℚ (fun i => (t i : ℚ))
  set G := -(aux_sym_9261 L ℝ * (1 + (2 : ℝ) • ad L ℝ y ^ 2))
  have hG : G.PosDef := hy.2
  set aux_sym_7288 := A.map rR with h_step_10155
  have h_step_49486 : aux_sym_7288 = ad L ℝ (fun i => (t i : ℝ)) := by rw [h_step_10155, aux_eq_lem_10227]; congr 1 <;> (try funext i) <;> (try simp)
  have hcomm : aux_sym_7288 * ad L ℝ y = ad L ℝ y * aux_sym_7288 := by
    have h := aux_eq_lem_3282 L ℝ y (fun i => (t i : ℝ))
    rw [ht, aux_eq_zero_lem_1079] at h
    rw [h_step_49486]; exact (sub_eq_zero.mp h.symm).symm
  have h_step_16857 : aux_sym_7288ᵀ * G = -(G * aux_sym_7288) := by
    have hk := aux_eq_lem_8861 L ℝ (fun i => (t i : ℝ))
    rw [← h_step_49486] at hk
    have aux_sym_514 : aux_sym_7288 * (1 + (2 : ℝ) • ad L ℝ y ^ 2) = (1 + (2 : ℝ) • ad L ℝ y ^ 2) * aux_sym_7288 := by
      have hc : Commute aux_sym_7288 (ad L ℝ y) := hcomm
      exact (Commute.one_right aux_sym_7288).add_right ((hc.pow_right 2).smul_right 2)
    simp only [G, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    rw [← Matrix.mul_assoc, hk, Matrix.neg_mul, Matrix.mul_assoc, aux_sym_514, Matrix.mul_assoc]
    exact neg_neg _
  apply of_poly_matrix_lem_2
  intro r v aux_sym_6589
  have h_step_25362 : (aeval A r).map rR = aeval aux_sym_7288 r := by
    rw [h_step_10155, ← alg_hom_aeval_eq_of_poly_lem_19 (K := ℝ), aeval_map_algebraMap]
  have hinj : Function.Injective (fun w : Fin n → ℚ => fun i => rR (w i)) :=
    fun w w' h => funext fun i => (algebraMap ℚ ℝ).injective (congrFun h i)
  apply hinj
  have h_step_27897 : ∀ (M : Matrix (Fin n) (Fin n) ℚ) (w : Fin n → ℚ),
      (fun i => rR ((M *ᵥ w) i)) = M.map rR *ᵥ (fun i => rR (w i)) :=
    fun M w => funext fun i => RingHom.map_mulVec _ M w i
  have hv' := congrArg (fun w : Fin n → ℚ => fun i => rR (w i)) aux_sym_6589
  simp only [h_step_27897, h_step_25362, map_zero] at hv'
  have := aeval_eq_zero_of_poly_matrix_lem G aux_sym_7288 hG h_step_16857 r _ (by ext i; simpa [Matrix.mulVec_mulVec] using congrFun hv' i)
  simp only [h_step_27897, h_step_25362]
  ext i; simpa using congrFun this i

end Dom

end aux_sym_6671.aux_sym_5162.GaloisIntermediateFieldNs14

namespace aux_sym_6671.aux_sym_5162
open Matrix Polynomial

theorem aux_lem_17880 : primeCoprimeDef_6 := by
  intro D p hp y hy t h_step_46829
  classical
  set A := ad D.L ℚ (aux_sym_7755 t) with hA
  have h_step_31185 : A = ad D.L ℚ (fun i => (t i : ℚ)) := rfl
  have h_step_20605 : y ∈ aux_sym_8060 D.L := connectedComponentIn_subset _ _ hy
  have h_step_41314 : (fun i => (algebraMap ℚ ℝ) (aux_sym_7755 t i)) = fun i => (t i : ℝ) := by funext i; simp [aux_sym_7755]
  have ht : ad D.L ℝ y *ᵥ (fun i => (t i : ℝ)) = 0 := by
    have h := h_step_46829
    simp only [aux_sym_2902.aux_sym_8701] at h
    have e : aux_sym_8218 (aux_sym_7755 t) = fun i => (t i : ℝ) := by funext i; simp [aux_sym_8218, aux_sym_7755]
    rwa [e] at h
  have aux_sym_9274 := GaloisIntermediateFieldNs14.aux_lem_3778 D.L y h_step_20605 t ht
  obtain ⟨g, g', h_step_11769, hg0, h_step_32055, aux_sym_8786, h_step_11110, h_step_8297, h_step_27085, hfix⟩ := GaloisIntermediateFieldNs14.aux_sym_216 D.L p hp t aux_sym_9274
  have h_step_22557 : aeval A g' * aeval A g = 1 := mul_eq_one_comm.mp h_step_11769
  have h_step_1308 : ∀ q : ℚ[X], (∀ k, ¬ p ∣ (q.coeff k).den) → ∀ i j, ¬ p ∣ ((aeval A q) i j).den := by
    intro q hq i j
    have hmem : (aeval A q) i j ∈ GaloisIntermediateFieldNs14.aux_sym_8586 (K := ℚ) p := by
      rw [aeval_eq_sum_range, Matrix.sum_apply]
      refine GaloisIntermediateFieldNs14.sum_mem_of_prime_finset_lem hp _ _ fun k _ => ?_
      rw [Matrix.smul_apply, smul_eq_mul]
      refine GaloisIntermediateFieldNs14.mem_of_prime_lem hp (GaloisIntermediateFieldNs14.aux_mem_lem_1630 (hq k)) (GaloisIntermediateFieldNs14.mem_of_prime_lem_59 hp ?_)
      have e : A ^ k = ((ad D.L ℤ t) ^ k).map (Int.cast : ℤ → ℚ) := by
        rw [h_step_31185, GaloisIntermediateFieldNs14.aux_eq_lem_3642]; exact (map_pow (Int.castRingHom ℚ).mapMatrix _ k).symm
      rw [e, Matrix.map_apply]; exact Subalgebra.intCast_mem _ _
    first
    | exact GaloisIntermediateFieldNs14.of_alg_hom_prime_lem_2 hp _ hmem
    | exact GaloisIntermediateFieldNs14.of_alg_hom_prime_lem_2 hp _ (by simpa only [Algebra.algebraMap_self, RingHom.id_apply] using hmem)
  have aux_sym_1175 : ∀ q : ℚ, ¬ p ∣ q.den → Nat.Coprime q.den p := fun q h =>
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr h)
  have h_step_14859 : ∀ (q : ℚ) (N : ℕ), q.den ∣ N → ((N : ℚ) * q).den = 1 := by
    intro q N h; obtain ⟨z, hz⟩ := GaloisIntermediateFieldNs14.aux_eq_lem_14697 q N h; rw [hz]; simp
  set θ := aeval A g with hθ
  set β := aeval A g' with hβ
  set N : ℕ := ∏ i, ∏ j, ((θ i j).den * (β i j).den) with hN
  have h_step_36284 : ∀ i j, (θ i j).den ∣ N := fun i j =>
    (dvd_mul_right _ _).trans ((Finset.dvd_prod_of_mem (fun j => (θ i j).den * (β i j).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ j, ((θ i j).den * (β i j).den)) (Finset.mem_univ i)))
  have h_step_44397 : ∀ i j, (β i j).den ∣ N := fun i j =>
    (dvd_mul_left _ _).trans ((Finset.dvd_prod_of_mem (fun j => (θ i j).den * (β i j).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ j, ((θ i j).den * (β i j).den)) (Finset.mem_univ i)))
  have h_step_32858 : ∀ (M : Matrix (Fin D.n) (Fin D.n) ℚ),
      (∀ x v : Fin D.n → ℚ, M *ᵥ (ad D.L ℚ x *ᵥ v) = ad D.L ℚ (M *ᵥ x) *ᵥ (M *ᵥ v)) →
      ∀ x, M * ad D.L ℚ x = ad D.L ℚ (M *ᵥ x) * M := by
    intro M hM x; ext a b
    have h := hM x (Pi.single b 1)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h
    have := congrFun h a
    simpa [Matrix.mulVec_single_one] using this
  have hcast : ∀ M : Matrix (Fin D.n) (Fin D.n) ℚ, M.map (Rat.cast : ℚ → ℝ) = M.map (algebraMap ℚ ℝ) := by
    intro M; ext i j; simp
  have h_step_43492 : A.map (algebraMap ℚ ℝ) *ᵥ y = 0 := by
    rw [hA, GaloisIntermediateFieldNs14.aux_eq_lem_10227, GaloisIntermediateFieldNs14.aux_lem_15332, h_step_41314, ht, neg_zero]
  have h_step_54704 : ∀ q : ℚ[X], q.eval 0 = 1 → (aeval A q).map (algebraMap ℚ ℝ) *ᵥ y = y := by
    intro q hq
    rw [← GaloisIntermediateFieldNs14.alg_hom_aeval_eq_of_poly_lem_19, GaloisIntermediateFieldNs14.aeval_eval_eq_of_poly_lem_2 _ _ y 0 (by rw [h_step_43492, zero_smul]), Polynomial.eval_map,
      Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero, hq, map_one, one_smul]
  have hcont : ∀ M : Matrix (Fin D.n) (Fin D.n) ℝ, Continuous (fun v : Fin D.n → ℝ => M *ᵥ v) :=
    fun M => (Matrix.mulVecLin M).continuous_of_finiteDimensional
  have h_step_40869 : ∀ (M M' : Matrix (Fin D.n) (Fin D.n) ℚ) (q : ℚ[X]), M = aeval A q → q.eval 0 = 1 → M * M' = 1 → M' * M = 1 →
      (∀ x v : Fin D.n → ℚ, M *ᵥ (ad D.L ℚ x *ᵥ v) = ad D.L ℚ (M *ᵥ x) *ᵥ (M *ᵥ v)) → D.Hom D M := by
    intro M M' q hMq hq h1 h2 hM
    refine ⟨h_step_32858 M hM, fun y' hy' => ?_⟩
    rw [hcast]
    exact GaloisIntermediateFieldNs14.aux_mem_lem_231 D.L D.y₀ y hy (fun v => M.map (algebraMap ℚ ℝ) *ᵥ v) (hcont _)
      (fun J aux_sym_5952 => GaloisIntermediateFieldNs14.mem_of_matrix_lem_40 D.L M M' h1 h2 (h_step_32858 M hM) J aux_sym_5952) (by rw [hMq]; exact h_step_54704 q hq) y' hy'
  refine ⟨θ, N, ?_, ⟨?_, h_step_40869 θ β g rfl hg0 h_step_11769 h_step_22557 h_step_8297, β, h_step_40869 β θ g' rfl h_step_32055 h_step_22557 h_step_11769 h_step_27085, h_step_22557, h_step_11769,
    fun i j => ⟨h_step_14859 _ _ (h_step_36284 i j), h_step_14859 _ _ (h_step_44397 j i)⟩⟩, Polynomial.aeval_mem_adjoin_singleton ℚ A, hfix⟩
  · exact Nat.Coprime.prod_left fun i _ => Nat.Coprime.prod_left fun j _ =>
      Nat.coprime_mul_iff_left.mpr ⟨aux_sym_1175 _ (h_step_1308 g aux_sym_8786 i j), aux_sym_1175 _ (h_step_1308 g' h_step_11110 i j)⟩
  · exact Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => Nat.mul_pos (θ i j).den_pos (β i j).den_pos

end aux_sym_6671.aux_sym_5162
