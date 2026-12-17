import Mathlib
import Proofs.Derivation.DerivationMvpolyMatrixDefs4

set_option autoImplicit false
noncomputable section

namespace aux_sym_6671.aux_sym_7961
open Matrix

section h_step_4633
variable {M : Type} [AddCommGroup M]

theorem aux_eq_zero_lem_344 (sep : ∀ x : M, (∀ k : ℕ, ∃ y : M, x = ((3 : ℤ) ^ k) • y) → x = 0)
    (P : M → Prop) (h : ∀ x, P x → ∃ x', x = (3 : ℤ) • x' ∧ P x') : ∀ x, P x → x = 0 := by
  intro x hx
  apply sep
  intro k
  induction k generalizing x with
  | zero => exact ⟨x, by simp⟩
  | succ k ih =>
    obtain ⟨x', rfl, hx'⟩ := h x hx
    obtain ⟨y, rfl⟩ := ih x' hx'
    exact ⟨y, by rw [smul_smul, ← pow_succ']⟩

variable (T : Module.End ℤ M) (hT : ∀ x, ∃ y, T x = x + (3 : ℤ) • y)
include hT

theorem aux_eq_lem_12984 (i : ℕ) : ∀ x, ∃ y, (T ^ i) x = x + (3 : ℤ) • y := by
  induction i with
  | zero => intro x; exact ⟨0, by simp⟩
  | succ i ih =>
    intro x
    obtain ⟨y, hy⟩ := hT x
    obtain ⟨z, hz⟩ := ih x
    refine ⟨z + (T ^ i) y, ?_⟩
    rw [pow_succ, Module.End.mul_apply, hy, map_add, map_zsmul, hz]
    module
omit hT

def finsetSumDef_100 (m : ℕ) : Module.End ℤ M := ∑ i ∈ Finset.range m, T ^ i

theorem aux_eq_lem_13445 (m : ℕ) (x : M) : finsetSumDef_100 T m (T x - x) = (T ^ m) x - x := by
  induction m with
  | zero => simp [finsetSumDef_100]
  | succ m ih =>
    rw [finsetSumDef_100, Finset.sum_range_succ, LinearMap.add_apply, ← finsetSumDef_100, ih, map_sub, pow_succ,
      Module.End.mul_apply]
    abel
include hT

theorem aux_eq_zero_lem_652 (aux_sym_6746 : ∀ x : M, (3 : ℤ) • x = 0 → x = 0)
    (sep : ∀ x : M, (∀ k : ℕ, ∃ y : M, x = ((3 : ℤ) ^ k) • y) → x = 0)
    (m : ℕ) (hm : ¬ 3 ∣ m) : ∀ x, finsetSumDef_100 T m x = 0 → x = 0 := by
  apply aux_eq_zero_lem_344 sep
  intro x hx
  choose y hy using aux_eq_lem_12984 T hT
  have e : finsetSumDef_100 T m x = (m : ℤ) • x + (3 : ℤ) • ∑ i ∈ Finset.range m, y i x := by
    rw [finsetSumDef_100, LinearMap.sum_apply]
    simp only [hy, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, Finset.smul_sum,
      natCast_zsmul]
  rw [hx] at e
  have aux_sym_1175 : Nat.Coprime 3 m := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hm
  have g : Int.gcd (m : ℤ) 3 = 1 := by
    have := Int.gcd_natCast_natCast m 3
    rw [Nat.Coprime.gcd_eq_one aux_sym_1175.symm] at this
    exact_mod_cast this
  have aux_sym_4609 := Int.gcd_eq_gcd_ab (m : ℤ) 3
  rw [g] at aux_sym_4609
  set z := ∑ i ∈ Finset.range m, y i x
  have hx' : x = (3 : ℤ) • (Int.gcdB (m : ℤ) 3 • x - Int.gcdA (m : ℤ) 3 • z) := by
    have h2 : (m : ℤ) • x = -((3 : ℤ) • z) := by rw [eq_neg_iff_add_eq_zero]; exact e.symm
    calc x = ((m : ℤ) * Int.gcdA (m : ℤ) 3 + 3 * Int.gcdB (m : ℤ) 3 : ℤ) • x := by rw [← aux_sym_4609]; simp
      _ = Int.gcdA (m : ℤ) 3 • ((m : ℤ) • x) + (3 * Int.gcdB (m : ℤ) 3) • x := by
        rw [add_smul, mul_comm (m : ℤ), mul_smul]
      _ = _ := by rw [h2]; module
  refine ⟨_, hx', ?_⟩
  apply aux_sym_6746
  rw [← map_zsmul, ← hx', hx]

theorem aux_eq_zero_lem_1648 (aux_sym_6746 : ∀ x : M, (3 : ℤ) • x = 0 → x = 0)
    (sep : ∀ x : M, (∀ k : ℕ, ∃ y : M, x = ((3 : ℤ) ^ k) • y) → x = 0) :
    ∀ x, finsetSumDef_100 T 3 x = 0 → x = 0 := by
  apply aux_eq_zero_lem_344 sep
  intro x hx
  obtain ⟨y, hy⟩ := hT x
  obtain ⟨w, hw⟩ := hT y
  have e : finsetSumDef_100 T 3 x = (3 : ℤ) • (x + (3 : ℤ) • y + (3 : ℤ) • w) := by
    simp only [finsetSumDef_100, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, LinearMap.add_apply,
      pow_zero, pow_one, pow_two, Module.End.mul_apply, Module.End.one_apply]
    rw [hy, map_add, map_zsmul, hy, hw]
    module
  rw [hx] at e
  have h0 := aux_sym_6746 _ e.symm
  refine ⟨-(y + w), ?_, ?_⟩
  · rw [← sub_eq_zero]; rw [← h0]; module
  · apply aux_sym_6746
    rw [← map_zsmul]
    have : (3 : ℤ) • -(y + w) = x := by rw [← sub_eq_zero, ← neg_eq_zero, ← h0]; module
    rw [this, hx]
omit hT

theorem aux_eq_lem_8883 (aux_sym_6746 : ∀ x : M, (3 : ℤ) • x = 0 → x = 0)
    (sep : ∀ x : M, (∀ k : ℕ, ∃ y : M, x = ((3 : ℤ) ^ k) • y) → x = 0)
    (j : ℕ) (hj : 0 < j) (T : Module.End ℤ M) (hT : ∀ x, ∃ y, T x = x + (3 : ℤ) • y)
    (x : M) (hx : (T ^ j) x = x) : T x = x := by
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hj.ne' 3 (by norm_num)
  clear hj
  induction e generalizing T with
  | zero =>
    rw [pow_zero, one_mul] at hx
    have := aux_eq_zero_lem_652 T hT aux_sym_6746 sep m hm (T x - x) (by rw [aux_eq_lem_13445, hx, sub_self])
    exact sub_eq_zero.mp this
  | succ e ih =>
    have h3 : ((T ^ 3) ^ (3 ^ e * m)) x = x := by
      rw [← pow_mul]; convert hx using 3; ring
    have aux_sym_9278 := ih (T ^ 3) (aux_eq_lem_12984 T hT 3) h3
    have := aux_eq_zero_lem_1648 T hT aux_sym_6746 sep (T x - x) (by rw [aux_eq_lem_13445, aux_sym_9278, sub_self])
    exact sub_eq_zero.mp this

end h_step_4633

section h_step_52359
open MvPolynomial
variable {n : ℕ}

def aux_sym_8588 (R : Type) [CommRing R] (g : Matrix (Fin n) (Fin n) ℤ) :
    MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R :=
  aeval fun i => ∑ j, C ((g i j : ℤ) : R) * X j

theorem eq_of_mvpoly_matrix_lem_19 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (g : Matrix (Fin n) (Fin n) ℤ)
    (p : MvPolynomial (Fin n) R) : map f (aux_sym_8588 R g p) = aux_sym_8588 S g (map f p) := by
  have : (map f).comp (aux_sym_8588 R g).toRingHom = (aux_sym_8588 S g).toRingHom.comp (map f) := by
    apply ringHom_ext
    · intro r; simp [aux_sym_8588]
    · intro i; simp [aux_sym_8588, map_sum]
  exact RingHom.congr_fun this p

theorem eq_of_mvpoly_matrix_lem {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (g : Matrix (Fin n) (Fin n) ℤ)
    (k : ℕ) (p : MvPolynomial (Fin n) R) : map f ((aux_sym_8588 R g)^[k] p) = (aux_sym_8588 S g)^[k] (map f p) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, eq_of_mvpoly_matrix_lem_19]

theorem aux_sym_2489 {R : Type} [CommRing R] (g : Matrix (Fin n) (Fin n) ℤ) (a : R) :
    aux_sym_8588 R g (C a) = C a := by simp [aux_sym_8588]

theorem eq_of_mvpoly_matrix_lem_7 (γ : Matrix (Fin n) (Fin n) ℤ) (h3 : ∀ i j, (3 : ℤ) ∣ (γ - 1) i j) (j : ℕ) (hj : 0 < j)
    (p : MvPolynomial (Fin n) ℤ) (hp : (aux_sym_8588 ℤ γ)^[j] p = p) : aux_sym_8588 ℤ γ p = p := by
  choose c hc using h3
  have e : ∀ i k, γ i k = (if i = k then 1 else 0) + 3 * c i k := by
    intro i k; have := hc i k; rw [Matrix.sub_apply, Matrix.one_apply] at this; linarith
  have hX : ∀ i, aux_sym_8588 ℤ γ (X i) = X i + (3 : ℤ) • ∑ k, C (c i k) * X k := by
    intro i
    simp only [aux_sym_8588, aeval_X, e, Int.cast_id, map_add, map_mul, add_mul, Finset.sum_add_distrib,
      apply_ite C, map_one, map_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, zsmul_eq_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_assoc]
  have hT : ∀ p : MvPolynomial (Fin n) ℤ, ∃ q, aux_sym_8588 ℤ γ p = p + (3 : ℤ) • q := by
    intro p
    refine MvPolynomial.induction_on (motive := fun p => ∃ q, aux_sym_8588 ℤ γ p = p + (3 : ℤ) • q) p ?_ ?_ ?_
    · intro a; exact ⟨0, by simp [aux_sym_2489]⟩
    · intro p q hp hq
      obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq
      exact ⟨a + b, by rw [map_add, ha, hb]; module⟩
    · intro p i hp
      obtain ⟨a, ha⟩ := hp
      refine ⟨a * X i + p * ∑ k, C (c i k) * X k + (3 : ℤ) • (a * ∑ k, C (c i k) * X k), ?_⟩
      rw [map_mul, ha, hX]
      simp only [zsmul_eq_mul]
      push_cast
      ring
  have aux_sym_6746 : ∀ x : MvPolynomial (Fin n) ℤ, (3 : ℤ) • x = 0 → x = 0 := by
    intro x hx; ext m
    have h := congrArg (fun p => p.coeff m) hx
    simp only [coeff_smul, smul_eq_mul, MvPolynomial.coeff_zero] at h
    rw [MvPolynomial.coeff_zero]
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have sep : ∀ x : MvPolynomial (Fin n) ℤ, (∀ k : ℕ, ∃ y, x = ((3 : ℤ) ^ k) • y) → x = 0 := by
    intro x hx; ext m
    rw [MvPolynomial.coeff_zero]
    by_contra aux_sym_8036
    have key : ∀ k : ℕ, (3 : ℤ) ^ k ∣ x.coeff m := fun k => by
      obtain ⟨y, hy⟩ := hx k
      exact ⟨y.coeff m, by rw [hy, coeff_smul, smul_eq_mul]⟩
    have h1 := Int.natAbs_dvd_natAbs.mpr (key (x.coeff m).natAbs)
    rw [Int.natAbs_pow] at h1
    have h2 := Nat.le_of_dvd (Int.natAbs_pos.mpr aux_sym_8036) h1
    have h4 : (x.coeff m).natAbs < 3 ^ (x.coeff m).natAbs := Nat.lt_pow_self (by norm_num)
    exact absurd h2 (not_le.mpr (by simpa using h4))
  have := aux_eq_lem_8883 aux_sym_6746 sep j hj (aux_sym_8588 ℤ γ).toLinearMap
    (fun x => by obtain ⟨q, hq⟩ := hT x; exact ⟨q, by simpa using hq⟩) p
    (by rw [Module.End.pow_apply]; simpa using hp)
  simpa using this

theorem mvpoly_lt_lem_4 (p : MvPolynomial (Fin n) ℚ) : ∃ N : ℕ, 0 < N ∧ ∃ q : MvPolynomial (Fin n) ℤ,
    map (Int.castRingHom ℚ) q = C (N : ℚ) * p := by
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    exact ⟨a.den, a.den_pos, monomial u a.num, by
      rw [map_monomial, C_mul_monomial, eq_intCast, mul_comm, Rat.mul_den_eq_num]⟩
  | add p q hp hq =>
    obtain ⟨aux_sym_10678, h1, aux_sym_1323, e1⟩ := hp
    obtain ⟨N2, h2, aux_sym_1492, e2⟩ := hq
    refine ⟨aux_sym_10678 * N2, Nat.mul_pos h1 h2, C (N2 : ℤ) * aux_sym_1323 + C (aux_sym_10678 : ℤ) * aux_sym_1492, ?_⟩
    rw [map_add, map_mul, map_mul, e1, e2]
    simp only [map_C, map_mul, map_natCast, Nat.cast_mul]
    ring

theorem eq_of_mvpoly_matrix_lem_16 (γ : Matrix (Fin n) (Fin n) ℤ) (h3 : ∀ i j, (3 : ℤ) ∣ (γ - 1) i j) (j : ℕ) (hj : 0 < j)
    (p : MvPolynomial (Fin n) ℚ) (hp : (aux_sym_8588 ℚ γ)^[j] p = p) : aux_sym_8588 ℚ γ p = p := by
  obtain ⟨N, hN, q, hq⟩ := mvpoly_lt_lem_4 p
  have hC : ∀ k (r : MvPolynomial (Fin n) ℚ),
      (aux_sym_8588 ℚ γ)^[k] (C (N : ℚ) * r) = C (N : ℚ) * (aux_sym_8588 ℚ γ)^[k] r := by
    intro k; induction k with
    | zero => intro r; rfl
    | succ k ih =>
      intro r
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, map_mul, aux_sym_2489, ih]
  have hq' : (aux_sym_8588 ℤ γ)^[j] q = q := by
    apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [eq_of_mvpoly_matrix_lem, hq, hC, hp]
  have e2 := congrArg (map (Int.castRingHom ℚ)) (eq_of_mvpoly_matrix_lem_7 γ h3 j hj q hq')
  rw [eq_of_mvpoly_matrix_lem_19, hq, map_mul, aux_sym_2489] at e2
  exact mul_left_cancel₀ (by simp [hN.ne'] : (C (N : ℚ) : MvPolynomial (Fin n) ℚ) ≠ 0) e2

noncomputable def mvpolyComplexCoeffDef_5 (aux_sym_7933 : Module.Dual ℚ ℂ) (P : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℚ :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange aux_sym_7933 (map_zero aux_sym_7933) P.coeff)

theorem coeff_eq_of_mvpoly_complex_lem (aux_sym_7933 : Module.Dual ℚ ℂ) (P : MvPolynomial (Fin n) ℂ) (m : Fin n →₀ ℕ) :
    (mvpolyComplexCoeffDef_5 aux_sym_7933 P).coeff m = aux_sym_7933 (P.coeff m) := rfl

theorem eq_of_mvpoly_complex_lem_11 (aux_sym_7933 : Module.Dual ℚ ℂ) (P Q : MvPolynomial (Fin n) ℂ) :
    mvpolyComplexCoeffDef_5 aux_sym_7933 (P + Q) = mvpolyComplexCoeffDef_5 aux_sym_7933 P + mvpolyComplexCoeffDef_5 aux_sym_7933 Q := by
  ext m; rw [coeff_eq_of_mvpoly_complex_lem, MvPolynomial.coeff_add, MvPolynomial.coeff_add, coeff_eq_of_mvpoly_complex_lem, coeff_eq_of_mvpoly_complex_lem, map_add]

theorem aux_sym_865 (aux_sym_7933 : Module.Dual ℚ ℂ) (γ : Matrix (Fin n) (Fin n) ℤ) (P : MvPolynomial (Fin n) ℂ) :
    mvpolyComplexCoeffDef_5 aux_sym_7933 (aux_sym_8588 ℂ γ P) = aux_sym_8588 ℚ γ (mvpolyComplexCoeffDef_5 aux_sym_7933 P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    have key : ∀ (R : Type) [CommRing R] (b : R), aux_sym_8588 R γ (monomial u b) =
        C b * map (Int.castRingHom R) (aux_sym_8588 ℤ γ (monomial u 1)) := by
      intro R _ b
      rw [eq_of_mvpoly_matrix_lem_19, map_monomial, map_one, ← aux_sym_2489 γ b, ← map_mul, C_mul_monomial, mul_one]
    have hm : mvpolyComplexCoeffDef_5 aux_sym_7933 (monomial u a) = monomial u (aux_sym_7933 a) := by
      ext m; rw [coeff_eq_of_mvpoly_complex_lem, coeff_monomial, coeff_monomial]; split_ifs <;> simp
    rw [hm, key ℂ, key ℚ]
    ext m
    rw [coeff_eq_of_mvpoly_complex_lem, coeff_C_mul, coeff_C_mul, coeff_map, coeff_map]
    simp only [eq_intCast]
    rw [mul_comm, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, mul_comm]
  | add p q hp hq => rw [map_add, eq_of_mvpoly_complex_lem_11, eq_of_mvpoly_complex_lem_11, hp, hq, map_add]

theorem complex_eq_of_mvpoly_matrix_lem_3 (γ : Matrix (Fin n) (Fin n) ℤ) (h3 : ∀ i j, (3 : ℤ) ∣ (γ - 1) i j) (j : ℕ) (hj : 0 < j)
    (P : MvPolynomial (Fin n) ℂ) (hP : (aux_sym_8588 ℂ γ)^[j] P = P) : aux_sym_8588 ℂ γ P = P := by
  have hi : ∀ (aux_sym_7933 : Module.Dual ℚ ℂ) (k : ℕ) (P : MvPolynomial (Fin n) ℂ),
      mvpolyComplexCoeffDef_5 aux_sym_7933 ((aux_sym_8588 ℂ γ)^[k] P) = (aux_sym_8588 ℚ γ)^[k] (mvpolyComplexCoeffDef_5 aux_sym_7933 P) := by
    intro aux_sym_7933 k; induction k with
    | zero => intro P; rfl
    | succ k ih => intro P; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, aux_sym_865]
  ext m
  rw [← sub_eq_zero]
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro aux_sym_7933
  have h1 := eq_of_mvpoly_matrix_lem_16 γ h3 j hj (mvpolyComplexCoeffDef_5 aux_sym_7933 P) (by rw [← hi, hP])
  rw [← aux_sym_865] at h1
  have h2 := congrArg (fun p => p.coeff m) h1
  simp only [coeff_eq_of_mvpoly_complex_lem] at h2
  rw [map_sub, h2, sub_self]

end h_step_52359

section h_step_28671
open MvPolynomial
variable {n : ℕ}

def mvpolyMatrixAlgHomDef_3 {a b : ℕ} (g : Matrix (Fin a) (Fin b) ℂ) :
    MvPolynomial (Fin a) ℂ →ₐ[ℂ] MvPolynomial (Fin b) ℂ :=
  aeval fun i => ∑ j, C (g i j) * X j

theorem complex_eq_of_mvpoly_matrix_lem_2 {a b : ℕ} (g : Matrix (Fin a) (Fin b) ℂ) (Q : MvPolynomial (Fin a) ℤ) :
    aux_sym_6682 (Int.castRingHom ℂ) g Q = mvpolyMatrixAlgHomDef_3 g (map (Int.castRingHom ℂ) Q) := by
  unfold aux_sym_6682
  rw [mvpolyMatrixAlgHomDef_3, aeval_def, eval₂_map, algebraMap_eq]
  congr 1

theorem eq_of_mvpoly_matrix_lem_26 {a b c : ℕ} (g : Matrix (Fin a) (Fin b) ℂ) (h : Matrix (Fin b) (Fin c) ℂ)
    (p : MvPolynomial (Fin a) ℂ) : mvpolyMatrixAlgHomDef_3 (g * h) p = mvpolyMatrixAlgHomDef_3 h (mvpolyMatrixAlgHomDef_3 g p) := by
  have : mvpolyMatrixAlgHomDef_3 (g * h) = (mvpolyMatrixAlgHomDef_3 h).comp (mvpolyMatrixAlgHomDef_3 g) := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [mvpolyMatrixAlgHomDef_3, aeval_X, AlgHom.comp_apply, map_sum, map_mul, aeval_C, algebraMap_eq,
      Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [this, AlgHom.comp_apply]

theorem matrix_complex_eq_of_mvpoly_lem_2 {a : ℕ} (p : MvPolynomial (Fin a) ℂ) : mvpolyMatrixAlgHomDef_3 (1 : Matrix (Fin a) (Fin a) ℂ) p = p := by
  have : mvpolyMatrixAlgHomDef_3 (1 : Matrix (Fin a) (Fin a) ℂ) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext; intro i
    simp [mvpolyMatrixAlgHomDef_3, Matrix.one_apply]
  rw [this, AlgHom.id_apply]

theorem eq_of_mvpoly_matrix_lem_20 {a : ℕ} (A : Matrix (Fin a) (Fin a) ℂ) (j : ℕ) (p : MvPolynomial (Fin a) ℂ) :
    (mvpolyMatrixAlgHomDef_3 A)^[j] p = mvpolyMatrixAlgHomDef_3 (A ^ j) p := by
  induction j with
  | zero => rw [pow_zero, matrix_complex_eq_of_mvpoly_lem_2]; rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, pow_succ, eq_of_mvpoly_matrix_lem_26]

theorem eq_of_mvpoly_matrix_lem_14 {a : ℕ} (M : Matrix (Fin a) (Fin a) ℂ) (hM : IsUnit M) {p p' : MvPolynomial (Fin a) ℂ}
    (h : mvpolyMatrixAlgHomDef_3 M p = mvpolyMatrixAlgHomDef_3 M p') : p = p' := by
  have e : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  have := congrArg (mvpolyMatrixAlgHomDef_3 M⁻¹) h
  rwa [← eq_of_mvpoly_matrix_lem_26, ← eq_of_mvpoly_matrix_lem_26, e, matrix_complex_eq_of_mvpoly_lem_2, matrix_complex_eq_of_mvpoly_lem_2] at this

theorem matrix_complex_eq_lem_8 {N m : ℕ} {E : Matrix (Fin N) (Fin m) ℂ} (h : E.rank = N) :
    ∃ F : Matrix (Fin m) (Fin N) ℂ, E * F = 1 := by
  have hs : LinearMap.range E.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank, h, Module.finrank_fin_fun]
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective E.mulVecLin hs
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one, Matrix.toLin'_apply', hg]

theorem complex_eq_lem_675 {m : ℕ} (L : MatrixSumStruct m) (v : aux_sym_3583 m ℤ) :
    ad L ℂ (fun k => (v k : ℂ)) = (ad L ℤ v).map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp only [aux_sym_6671.ad, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum,
    Int.cast_mul, Int.cast_id]

def linearMapComplexFinsetDef_2 {m : ℕ} (L : MatrixSumStruct m) : aux_sym_3583 m ℂ →ₗ[ℂ] aux_sym_5046 m ℂ where
  toFun := ad L ℂ
  map_add' x y := by simp [aux_sym_6671.ad, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [aux_sym_6671.ad, Finset.smul_sum, smul_smul]

theorem complex_eq_of_matrix_lem_79 {m : ℕ} (L : MatrixSumStruct m) (γ : Matrix (Fin m) (Fin m) ℤ)
    (h : ∀ x, γ * ad L ℤ x = ad L ℤ (γ *ᵥ x) * γ) (x : aux_sym_3583 m ℂ) :
    γ.map (Int.cast : ℤ → ℂ) * ad L ℂ x = ad L ℂ (γ.map (Int.cast : ℤ → ℂ) *ᵥ x) * γ.map (Int.cast : ℤ → ℂ) := by
  set A := γ.map (Int.cast : ℤ → ℂ)
  have key : (LinearMap.mulLeft ℂ A).comp (linearMapComplexFinsetDef_2 L) =
      (LinearMap.mulRight ℂ A).comp ((linearMapComplexFinsetDef_2 L).comp A.mulVecLin) := by
    apply (Pi.basisFun ℂ (Fin m)).ext
    intro i
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      Matrix.mulVecLin_apply, Pi.basisFun_apply]
    have e1 : (Pi.single i (1 : ℂ) : aux_sym_3583 m ℂ) = fun k => ((Pi.single i (1 : ℤ) : aux_sym_3583 m ℤ) k : ℂ) := by
      funext k; by_cases hk : k = i <;> simp [Pi.single_apply, hk]
    have e2 : A *ᵥ (fun k => ((Pi.single i (1 : ℤ) : aux_sym_3583 m ℤ) k : ℂ)) =
        fun k => ((γ *ᵥ (Pi.single i (1 : ℤ))) k : ℂ) := by
      funext k; simp [A, Matrix.mulVec, dotProduct]
    show A * ad L ℂ _ = ad L ℂ (A *ᵥ _) * A
    rw [e1, e2, complex_eq_lem_675, complex_eq_lem_675]
    have aux_sym_7858 : ∀ M N : Matrix (Fin m) (Fin m) ℤ, (M * N).map (Int.cast : ℤ → ℂ) = M.map Int.cast * N.map Int.cast :=
      fun M N => Matrix.map_mul (f := Int.castRingHom ℂ)
    show γ.map (Int.cast : ℤ → ℂ) * _ = _ * γ.map (Int.cast : ℤ → ℂ)
    rw [← aux_sym_7858, ← aux_sym_7858, h]
  exact LinearMap.congr_fun key x

end h_step_28671

section h_step_33398
open MvPolynomial
open AuxNs6498 (AuxNs38 Frame)

theorem aux_eq_lem_3626 (D : AuxStruct54) (g h : aux_sym_5527 D.n) : aux_sym_10665.aux_sym_364 D (g * h) = aux_sym_10665.aux_sym_364 D g * aux_sym_10665.aux_sym_364 D h := by
  ext i j; simp [aux_sym_10665.aux_sym_364, Matrix.mul_apply]

theorem aux_eq_lem_2367 (D : AuxStruct54) : aux_sym_10665.aux_sym_364 D 1 = 1 := by
  ext i j; by_cases h : i = j <;> simp [aux_sym_10665.aux_sym_364, Matrix.one_apply, h]

theorem aux_eq_lem_5103 (D : AuxStruct54) (γ : aux_sym_5527 D.n) (y : aux_sym_3583 D.n ℝ) : aux_sym_135 (aux_sym_47 γ y) = aux_sym_10665.aux_sym_364 D γ *ᵥ aux_sym_135 y := by
  funext i; simp [aux_sym_135, aux_sym_47, aux_sym_10665.aux_sym_364, Matrix.mulVec, dotProduct]

theorem complex_eq_of_mvpoly_matrix_lem {D : AuxStruct54} {s : AuxNs38} {l : ℕ} {H : aux_sym_7836.AuxNs4060 s.N l} {𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)}
    {E₀ : Matrix (Fin s.N) (Fin D.n) ℂ} (hL : s.L = H.L) (hInv : AuxNs262 H 𝒬) (h_step_34781 : Frame s D.y₀ E₀)
    {Q : MvPolynomial (Fin s.N) ℤ} (hQ : Q ∈ 𝒬) (γ : aux_sym_5527 D.n) (hA : auxDef_4889 D.L D.y₀ γ) (h3 : aux_sym_2711 3 γ.1 1) :
    mvpolyMatrixAlgHomDef_3 (aux_sym_10665.aux_sym_364 D γ) (mvpolyMatrixAlgHomDef_3 E₀ (map (Int.castRingHom ℂ) Q)) = mvpolyMatrixAlgHomDef_3 E₀ (map (Int.castRingHom ℂ) Q) := by
  obtain ⟨hrk, h_step_8297, aux_sym_5181, -⟩ := h_step_34781
  obtain ⟨⟨c, hc⟩, ⟨S, hS⟩, -⟩ := hInv
  obtain ⟨F, hEF⟩ := matrix_complex_eq_lem_8 hrk
  set q := map (Int.castRingHom ℂ) Q
  set A := aux_sym_10665.aux_sym_364 D γ with h_step_53407
  set A' := aux_sym_10665.aux_sym_364 D γ⁻¹
  have h_step_10589 : A * A' = 1 := by rw [← aux_eq_lem_3626, mul_inv_cancel, aux_eq_lem_2367]
  have aux_sym_1012 : ∀ x, A * ad D.L ℂ x = ad D.L ℂ (A *ᵥ x) * A := complex_eq_of_matrix_lem_79 D.L γ.1 hA.1
  have h_step_51251 : ∀ y, E₀ *ᵥ (F *ᵥ y) = y := fun y => by
    rw [Matrix.mulVec_mulVec, hEF, Matrix.one_mulVec]
  have h_step_2759 : ∀ x, E₀ *ᵥ x = 0 → E₀ *ᵥ (A *ᵥ x) = 0 := by
    intro x hx
    rw [aux_sym_5181] at hx ⊢
    intro y' hy'
    have hm : y' ∈ aux_sym_47 γ '' aux_sym_94 D.L D.y₀ := by rw [hA.2]; exact hy'
    obtain ⟨y'', h_step_23510, rfl⟩ := hm
    have e : ad D.L ℂ (aux_sym_135 (aux_sym_47 γ y'')) * A = A * ad D.L ℂ (aux_sym_135 y'') := by
      rw [aux_eq_lem_5103]; exact (aux_sym_1012 _).symm
    show ad D.L ℂ (aux_sym_135 (aux_sym_47 γ y'')) *ᵥ (A *ᵥ x) = 0
    rw [Matrix.mulVec_mulVec, e, ← Matrix.mulVec_mulVec]
    have := hx y'' h_step_23510
    show A *ᵥ (ad D.L ℂ (aux_sym_135 y'') *ᵥ x) = 0
    rw [show ad D.L ℂ (aux_sym_135 y'') *ᵥ x = 0 from this, Matrix.mulVec_zero]
  set G := E₀ * A * F with hG
  have hGE : G * E₀ = E₀ * A := by
    apply Matrix.toLin'.injective; apply LinearMap.ext; intro x
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
    have h0 : E₀ *ᵥ (F *ᵥ (E₀ *ᵥ x) - x) = 0 := by rw [Matrix.mulVec_sub, h_step_51251, sub_self]
    have h1 := h_step_2759 _ h0
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, sub_eq_zero] at h1
    rw [hG]; simp only [← Matrix.mulVec_mulVec]; exact h1
  have aux_sym_5406 : ∀ i : ℕ, G ^ i * E₀ = E₀ * A ^ i := by
    intro i; induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, Matrix.mul_assoc, hGE, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]
  have h_step_27658 : ∀ y, G * ad s.L ℂ y = ad s.L ℂ (G *ᵥ y) * G := by
    intro y
    have hy := h_step_51251 y
    have aux_sym_6589 : E₀ *ᵥ (A *ᵥ (F *ᵥ y)) = G *ᵥ y := by
      rw [Matrix.mulVec_mulVec, ← hGE, ← Matrix.mulVec_mulVec, hy]
    have e : (G * ad s.L ℂ y) * E₀ = (ad s.L ℂ (G *ᵥ y) * G) * E₀ := by
      calc (G * ad s.L ℂ y) * E₀ = G * (ad s.L ℂ (E₀ *ᵥ (F *ᵥ y)) * E₀) := by rw [hy, Matrix.mul_assoc]
        _ = G * E₀ * ad D.L ℂ (F *ᵥ y) := by rw [← h_step_8297, ← Matrix.mul_assoc]
        _ = E₀ * (ad D.L ℂ (A *ᵥ (F *ᵥ y)) * A) := by rw [hGE, Matrix.mul_assoc, aux_sym_1012]
        _ = ad s.L ℂ (E₀ *ᵥ (A *ᵥ (F *ᵥ y))) * (E₀ * A) := by
          rw [← Matrix.mul_assoc, h_step_8297, Matrix.mul_assoc]
        _ = (ad s.L ℂ (G *ᵥ y) * G) * E₀ := by rw [aux_sym_6589, ← hGE]; exact (Matrix.mul_assoc _ _ _).symm
    have := congrArg (fun M => M * F) e
    simp only [Matrix.mul_assoc, hEF, Matrix.mul_one] at this
    exact this
  have h_step_38913 : IsUnit G := by
    have h1 : G * (E₀ * A' * F) = 1 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hGE, Matrix.mul_assoc E₀ A A', h_step_10589, Matrix.mul_one, hEF]
    exact (Matrix.isUnit_iff_isUnit_det G).mpr (Matrix.isUnit_det_of_right_inverse h1)
  have h_step_45301 : ∀ i : ℕ, Lie.AuxNs120 H.L (G ^ i) := by
    intro i
    refine ⟨h_step_38913.pow i, ?_⟩
    rw [← hL]
    induction i with
    | zero => intro x; simp
    | succ i ih =>
      intro x
      rw [pow_succ, Matrix.mul_assoc, h_step_27658, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, Matrix.mulVec_mulVec]
  have h_step_1921 : aux_sym_5566.AuxNs149 c (⊤ : Subring ℂ) :=
    ⟨(c.factorial : ℂ)⁻¹, trivial, inv_mul_cancel₀ (by exact_mod_cast c.factorial_ne_zero)⟩
  have h_step_973 : ∀ k ∈ aux_sym_5566.G H ⊤ (⊤ : Subring ℂ), mvpolyMatrixAlgHomDef_3 k q = q := by
    intro k hk
    have := (((hc ℂ h_step_1921 k).1).mp hk).2 Q hQ
    rwa [complex_eq_of_mvpoly_matrix_lem_2] at this
  choose δ h_step_21803 k h_step_515 h_step_8113 using fun i : ℕ => hS (G ^ i) (h_step_45301 i)
  have h_step_16059 : ∀ a b : ℕ, a < b → mvpolyMatrixAlgHomDef_3 (G ^ a) q = mvpolyMatrixAlgHomDef_3 (G ^ b) q → ∃ j, 0 < j ∧ mvpolyMatrixAlgHomDef_3 (G ^ j) q = q := by
    intro a b hlt e
    refine ⟨b - a, by omega, ?_⟩
    have hb : G ^ b = G ^ (b - a) * G ^ a := by rw [← pow_add, Nat.sub_add_cancel hlt.le]
    rw [hb, eq_of_mvpoly_matrix_lem_26] at e
    exact (eq_of_mvpoly_matrix_lem_14 _ (h_step_38913.pow a) e).symm
  obtain ⟨a, b, aux_sym_8036, hf⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => (⟨δ i, h_step_21803 i⟩ : S))
  have hδ : δ a = δ b := congrArg Subtype.val hf
  have h_step_20980 : mvpolyMatrixAlgHomDef_3 (G ^ a) q = mvpolyMatrixAlgHomDef_3 (G ^ b) q := by
    rw [h_step_8113 a, h_step_8113 b, eq_of_mvpoly_matrix_lem_26, eq_of_mvpoly_matrix_lem_26, h_step_973 _ (h_step_515 a), h_step_973 _ (h_step_515 b), hδ]
  obtain ⟨j, hj, h_step_33973⟩ : ∃ j, 0 < j ∧ mvpolyMatrixAlgHomDef_3 (G ^ j) q = q := by
    rcases lt_or_gt_of_ne aux_sym_8036 with h | h
    · exact h_step_16059 a b h h_step_20980
    · exact h_step_16059 b a h h_step_20980.symm
  have h_step_54981 : ∀ i j, (3 : ℤ) ∣ (γ.1 - 1) i j := fun i j => by exact_mod_cast h3 i j
  have hsub : aux_sym_8588 ℂ γ.1 = mvpolyMatrixAlgHomDef_3 A := rfl
  have aux_sym_6565 : (aux_sym_8588 ℂ γ.1)^[j] (mvpolyMatrixAlgHomDef_3 E₀ q) = mvpolyMatrixAlgHomDef_3 E₀ q := by
    rw [hsub, eq_of_mvpoly_matrix_lem_20, ← eq_of_mvpoly_matrix_lem_26, ← aux_sym_5406, eq_of_mvpoly_matrix_lem_26, h_step_33973]
  have := complex_eq_of_mvpoly_matrix_lem_3 γ.1 h_step_54981 j hj _ aux_sym_6565
  rwa [hsub] at this

theorem aux_lem_14546 : auxDef_4023 := by
  intro D s l H ν 𝒬 E₀ h_step_54327 hBf γ hγ Q hQ
  rw [complex_eq_of_mvpoly_matrix_lem_2, complex_eq_of_mvpoly_matrix_lem_2, eq_of_mvpoly_matrix_lem_26]
  set P := mvpolyMatrixAlgHomDef_3 E₀ (map (Int.castRingHom ℂ) Q)
  let aux_sym_4831 : Subgroup (aux_sym_5527 D.n) :=
    { carrier := {g | mvpolyMatrixAlgHomDef_3 (aux_sym_10665.aux_sym_364 D g) P = P}
      mul_mem' := fun {g h} hg hh => by
        have hg' : mvpolyMatrixAlgHomDef_3 (aux_sym_10665.aux_sym_364 D g) P = P := hg
        have hh' : mvpolyMatrixAlgHomDef_3 (aux_sym_10665.aux_sym_364 D h) P = P := hh
        show mvpolyMatrixAlgHomDef_3 (aux_sym_10665.aux_sym_364 D (g * h)) P = P
        rw [aux_eq_lem_3626, eq_of_mvpoly_matrix_lem_26, hg', hh']
      one_mem' := by
        show mvpolyMatrixAlgHomDef_3 (aux_sym_10665.aux_sym_364 D 1) P = P
        rw [aux_eq_lem_2367, matrix_complex_eq_of_mvpoly_lem_2]
      inv_mem' := fun {g} hg => by
        have hg' : mvpolyMatrixAlgHomDef_3 (aux_sym_10665.aux_sym_364 D g) P = P := hg
        show mvpolyMatrixAlgHomDef_3 (aux_sym_10665.aux_sym_364 D g⁻¹) P = P
        calc mvpolyMatrixAlgHomDef_3 (aux_sym_10665.aux_sym_364 D g⁻¹) P = mvpolyMatrixAlgHomDef_3 (aux_sym_10665.aux_sym_364 D g⁻¹) (mvpolyMatrixAlgHomDef_3 (aux_sym_10665.aux_sym_364 D g) P) := by rw [hg']
          _ = P := by rw [← eq_of_mvpoly_matrix_lem_26, ← aux_eq_lem_3626, mul_inv_cancel, aux_eq_lem_2367, matrix_complex_eq_of_mvpoly_lem_2]                                         }
  have hle : D.aux_sym_5807 3 ≤ aux_sym_4831 := by
    show Subgroup.closure _ ≤ aux_sym_4831
    rw [Subgroup.closure_le]
    rintro g ⟨hA, h3⟩
    exact complex_eq_of_mvpoly_matrix_lem h_step_54327.aux_sym_8325.1 h_step_54327.inv hBf.2.1 hQ g hA h3
  exact hle hγ

end h_step_33398

end aux_sym_6671.aux_sym_7961
