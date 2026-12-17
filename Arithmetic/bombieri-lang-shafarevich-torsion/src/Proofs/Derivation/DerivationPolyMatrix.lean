import Mathlib
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly52

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.M.AuxNs4799

open Matrix

section Val

variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ))

def AuxStruct4 : Subring K where
  carrier := {x | 0 ≤ v x}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, AddValuation.map_mul] at *
    exact add_nonneg ha hb
  one_mem' := by simp
  add_mem' {a b} ha hb := le_trans (le_min ha hb) (v.map_add a b)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa [Set.mem_ofPred_eq, AddValuation.map_neg] using ha

def I : Ideal (AuxStruct4 v) where
  carrier := {x | 1 ≤ v (x : K)}
  add_mem' {a b} ha hb := le_trans (le_min ha hb) (v.map_add _ _)
  zero_mem' := by simp
  smul_mem' c x hx := by
    show 1 ≤ v ((c : K) * x)
    rw [AddValuation.map_mul]
    calc (1 : WithTop ℤ) = 0 + 1 := by simp
      _ ≤ v c + v x := add_le_add c.2 hx

noncomputable def aux_sym_27 (x : K) : AuxStruct4 v ⧸ I v :=
  if h : 0 ≤ v x then Ideal.Quotient.mk _ ⟨x, h⟩ else 0

variable {v}

theorem aux_lem_19898 {x : K} (h : 0 ≤ v x) : aux_sym_27 v x = Ideal.Quotient.mk _ ⟨x, h⟩ := dif_pos h

theorem aux_lem_32405 {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) : 0 ≤ v (x + y) :=
  le_trans (le_min hx hy) (v.map_add x y)

theorem aux_lem_509 {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) : 0 ≤ v (x * y) := by
  rw [AddValuation.map_mul]; exact add_nonneg hx hy

theorem aux_le_lem_969 {x : K} (hx : 0 ≤ v x) : 0 ≤ v (-x) := by rwa [AddValuation.map_neg]

theorem aux_sym_3771 {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) :
    aux_sym_27 v (x + y) = aux_sym_27 v x + aux_sym_27 v y := by
  rw [aux_lem_19898 hx, aux_lem_19898 hy, aux_lem_19898 (aux_lem_32405 hx hy), ← map_add]; rfl

theorem aux_sym_6601 {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) :
    aux_sym_27 v (x * y) = aux_sym_27 v x * aux_sym_27 v y := by
  rw [aux_lem_19898 hx, aux_lem_19898 hy, aux_lem_19898 (aux_lem_509 hx hy), ← map_mul]; rfl

theorem aux_eq_lem_4339 {x : K} (hx : 0 ≤ v x) : aux_sym_27 v (-x) = -aux_sym_27 v x := by
  rw [aux_lem_19898 hx, aux_lem_19898 (aux_le_lem_969 hx), ← map_neg]; rfl

theorem aux_lem_22769 : aux_sym_27 v (1 : K) = 1 := by
  rw [aux_lem_19898 (by simp), ← map_one (Ideal.Quotient.mk (I v))]; rfl

theorem aux_iff_lem_795 {x : K} (hx : 0 ≤ v x) : aux_sym_27 v x = 0 ↔ 1 ≤ v x := by
  rw [aux_lem_19898 hx, Ideal.Quotient.eq_zero_iff_mem]; rfl

theorem aux_eq_zero_lem_1369 {x : K} (hx : 1 ≤ v x) : aux_sym_27 v x = 0 :=
  (aux_iff_lem_795 (le_trans zero_le_one hx)).2 hx

theorem aux_eq_lem_2338 {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) (h : 1 ≤ v (x - y)) :
    aux_sym_27 v x = aux_sym_27 v y := by
  have : aux_sym_27 v (x - y) = 0 := aux_eq_zero_lem_1369 h
  rw [sub_eq_add_neg, aux_sym_3771 hx (aux_le_lem_969 hy), aux_eq_lem_4339 hy] at this
  exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact this)

def matrixDef_189 (A : Matrix (Fin 3) (Fin 3) K) : Prop := ∀ i j, 0 ≤ v (A i j)

theorem eq_of_matrix_lem_331 {A B : Matrix (Fin 3) (Fin 3) K} (hA : matrixDef_189 (v := v) A) (hB : matrixDef_189 (v := v) B) :
    (A * B).map (aux_sym_27 v) = A.map (aux_sym_27 v) * B.map (aux_sym_27 v) := by
  ext i j
  simp only [map_apply, mul_apply, Fin.sum_univ_three]
  have h0 := aux_lem_509 (hA i 0) (hB 0 j)
  have h1 := aux_lem_509 (hA i 1) (hB 1 j)
  have h2 := aux_lem_509 (hA i 2) (hB 2 j)
  rw [aux_sym_3771 (aux_lem_32405 h0 h1) h2, aux_sym_3771 h0 h1, aux_sym_6601 (hA i 0) (hB 0 j),
    aux_sym_6601 (hA i 1) (hB 1 j), aux_sym_6601 (hA i 2) (hB 2 j)]

theorem of_matrix_lem_13 {A B : Matrix (Fin 3) (Fin 3) K} (hA : matrixDef_189 (v := v) A) (hB : matrixDef_189 (v := v) B) :
    matrixDef_189 (v := v) (A * B) := by
  intro i j
  simp only [mul_apply, Fin.sum_univ_three]
  exact aux_lem_32405 (aux_lem_32405 (aux_lem_509 (hA i 0) (hB 0 j)) (aux_lem_509 (hA i 1) (hB 1 j)))
    (aux_lem_509 (hA i 2) (hB 2 j))

end Val

theorem eq_zero_of_matrix_lem_26 {R : Type*} [CommRing R] (A B Z : Matrix (Fin 3) (Fin 3) R)
    (c : R) (hc : IsUnit c) (hA : A ^ 3 = 0) (hB : B ^ 3 = 0)
    (h : c • Z = A * Z - Z * B) : Z = 0 := by
  obtain ⟨u, rfl⟩ := hc
  open Polynomial in
  set p : R[X] := X + C (u : R)
  set q : R[X] := C (↑u⁻¹ : R) - C (↑u⁻¹ : R) ^ 2 * X + C (↑u⁻¹ : R) ^ 3 * X ^ 2
  have hp : aeval B p = B + (u : R) • 1 := by
    simp [p, Algebra.algebraMap_eq_smul_one]
  have h1 : A * Z = Z * aeval B p := by
    rw [hp, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, h]; abel
  have h3 : A ^ 3 * Z = Z * aeval B (p ^ 3) := by
    rw [map_pow, pow_succ, pow_succ, pow_one, pow_succ, pow_succ, pow_one]
    simp only [Matrix.mul_assoc, h1]
    rw [← Matrix.mul_assoc A Z, h1, Matrix.mul_assoc, ← Matrix.mul_assoc A Z, h1, Matrix.mul_assoc]
  have huv : C (u : R) * C (↑u⁻¹ : R) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have hpq : p * q = 1 + C (↑u⁻¹ : R) ^ 3 * X ^ 3 := by
    simp only [p, q]
    linear_combination (1 - X * C (↑u⁻¹ : R) + X ^ 2 * C (↑u⁻¹ : R) ^ 2) * huv
  have aux_sym_3753 : aeval B ((p * q) ^ 3) = 1 := by
    rw [hpq]; simp only [map_pow, map_add, map_mul, map_one, aeval_X, hB, mul_zero, add_zero, one_pow]
  calc Z = Z * aeval B ((p * q) ^ 3) := by rw [aux_sym_3753, Matrix.mul_one]
    _ = (A ^ 3 * Z) * aeval B (q ^ 3) := by
      rw [h3, mul_pow, map_mul, Matrix.mul_assoc]
    _ = 0 := by rw [hA, Matrix.zero_mul, Matrix.zero_mul]

end aux_sym_8266.M.AuxNs4799

namespace aux_sym_8266.M.AuxNs4799

open Matrix

section aux_sym_1806

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {v : AddValuation K (WithTop ℤ)}

theorem eq_of_matrix_lem_178 {A B : Matrix (Fin 3) (Fin 3) K} (hA : matrixDef_189 (v := v) A) (hB : matrixDef_189 (v := v) B) :
    (A + B).map (aux_sym_27 v) = A.map (aux_sym_27 v) + B.map (aux_sym_27 v) := by
  ext i j; simp only [map_apply, Matrix.add_apply]; exact aux_sym_3771 (hA i j) (hB i j)

theorem eq_of_matrix_lem_256 {A B : Matrix (Fin 3) (Fin 3) K} (hA : matrixDef_189 (v := v) A) (hB : matrixDef_189 (v := v) B) :
    (A - B).map (aux_sym_27 v) = A.map (aux_sym_27 v) - B.map (aux_sym_27 v) := by
  ext i j; simp only [map_apply, Matrix.sub_apply]
  rw [sub_eq_add_neg, aux_sym_3771 (hA i j) (aux_le_lem_969 (hB i j)), aux_eq_lem_4339 (hB i j), ← sub_eq_add_neg]

theorem eq_of_matrix_lem_56 {c : K} (hc : 0 ≤ v c) {A : Matrix (Fin 3) (Fin 3) K} (hA : matrixDef_189 (v := v) A) :
    (c • A).map (aux_sym_27 v) = aux_sym_27 v c • A.map (aux_sym_27 v) := by
  ext i j; simp only [map_apply, Matrix.smul_apply, smul_eq_mul]; exact aux_sym_6601 hc (hA i j)

theorem of_matrix_lem_95 {A B : Matrix (Fin 3) (Fin 3) K} (hA : matrixDef_189 (v := v) A) (hB : matrixDef_189 (v := v) B) :
    matrixDef_189 (v := v) (A + B) := fun i j => aux_lem_32405 (hA i j) (hB i j)

theorem of_matrix_lem_216 {A B : Matrix (Fin 3) (Fin 3) K} (hA : matrixDef_189 (v := v) A) (hB : matrixDef_189 (v := v) B) :
    matrixDef_189 (v := v) (A - B) := fun i j => by
  simp only [Matrix.sub_apply, sub_eq_add_neg]; exact aux_lem_32405 (hA i j) (aux_le_lem_969 (hB i j))

theorem of_matrix_lem_180 {c : K} (hc : 0 ≤ v c) {A : Matrix (Fin 3) (Fin 3) K} (hA : matrixDef_189 (v := v) A) :
    matrixDef_189 (v := v) (c • A) := fun i j => aux_lem_509 hc (hA i j)

variable (θ : Derivation R K K)

theorem eq_of_matrix_lem_382 (A B : Matrix (Fin 3) (Fin 3) K) :
    (A * B).map θ = A.map θ * B + A * B.map θ := by
  ext i j
  simp only [map_apply, mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz, smul_eq_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

variable {π : K}

theorem aux_ne_zero_lem_19 (aux_sym_681 : v π = 1) : π ≠ 0 := by
  rintro rfl; simp at aux_sym_681

theorem aux_lem_12151 (hπ : θ π = π) (aux_sym_681 : v π = 1) (hO : ∀ g, 0 ≤ v g → 1 ≤ v (θ g)) {y : K}
    (hy : y ≠ 0) : 0 ≤ v (θ y / y) := by
  have aux_sym_5293 := aux_ne_zero_lem_19 aux_sym_681
  have key : ∀ m : ℕ, ∀ y : K, v y = ((m : ℤ) : WithTop ℤ) → 0 ≤ v (θ y / y) := by
    intro m
    induction m with
    | zero =>
      intro y hy
      rw [AddValuation.map_div, hy]
      simp only [Nat.cast_zero, WithTop.coe_zero, sub_zero]
      exact le_trans zero_le_one (hO y (by rw [hy]; simp))
    | succ m ih =>
      intro y hy
      have hy0 : y ≠ 0 := by
        rintro rfl; rw [AddValuation.map_zero] at hy; exact WithTop.top_ne_coe hy
      have h1 : v (y / π) = ((m : ℤ) : WithTop ℤ) := by
        rw [AddValuation.map_div, hy, aux_sym_681, ← WithTop.coe_one, ← WithTop.LinearOrderedAddCommGroup.coe_sub]
        congr 1; push_cast; ring
      have h2 := ih (y / π) h1
      have : θ y / y = θ (y / π) / (y / π) + 1 := by
        rw [Derivation.leibniz_div, hπ]
        simp only [smul_eq_mul]
        field_simp
        ring
      rw [this]
      exact aux_lem_32405 h2 (by simp)
  have aux_sym_8036 : v y ≠ ⊤ := fun h => hy ((AddValuation.top_iff v).1 h)
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 aux_sym_8036
  rcases le_or_gt 0 n with h | h
  · exact key n.toNat y (by rw [← hn]; congr 1; omega)
  · have hi : v y⁻¹ = (((-n).toNat : ℤ) : WithTop ℤ) := by
      rw [AddValuation.map_inv, ← hn, ← WithTop.LinearOrderedAddCommGroup.coe_neg]
      congr 1; omega
    have := key _ _ hi
    have e : θ y⁻¹ / y⁻¹ = -(θ y / y) := by
      rw [Derivation.leibniz_inv]; simp only [smul_eq_mul]; field_simp
    rwa [e, AddValuation.map_neg] at this

theorem of_matrix_lem_296 (hπ : θ π = π) (aux_sym_681 : v π = 1) (hO : ∀ g, 0 ≤ v g → 1 ≤ v (θ g))
    (hn : ∀ n : ℕ, n ≠ 0 → v (n : K) = 0)
    (A B Y : Matrix (Fin 3) (Fin 3) K) (hA : matrixDef_189 (v := v) A) (hB : matrixDef_189 (v := v) B)
    (aux_sym_5044 : (A.map (aux_sym_27 v)) ^ 3 = 0) (aux_sym_8842 : (B.map (aux_sym_27 v)) ^ 3 = 0)
    (hY : Y.map θ = A * Y - Y * B) : matrixDef_189 (v := v) Y := by
  have aux_sym_5293 := aux_ne_zero_lem_19 aux_sym_681
  have h_step_38985 : ∀ k : ℕ, v (π ^ k) = ((k : ℤ) : WithTop ℤ) := by
    intro k; rw [AddValuation.map_pow, aux_sym_681]; simp
  have step : ∀ k : ℕ, matrixDef_189 (v := v) (π ^ (k + 1) • Y) → matrixDef_189 (v := v) (π ^ k • Y) := by
    intro k aux_sym_5944
    set Z := π ^ (k + 1) • Y with h_step_28647
    have hc : v ((k + 1 : ℕ) : K) = 0 := hn _ (by omega)
    have hc' : v ((k + 1 : ℕ) : K)⁻¹ = 0 := by rw [AddValuation.map_inv, hc]; simp
    have h_step_7981 : A * Z - Z * B = π ^ (k + 1) • Y.map θ := by
      rw [hY, h_step_28647, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    have h_step_14402 : Z.map θ = ((k + 1 : ℕ) : K) • Z + (A * Z - Z * B) := by
      rw [h_step_7981]
      ext i j
      simp only [h_step_28647, map_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Derivation.leibniz,
        Derivation.leibniz_pow, hπ]
      simp only [smul_eq_mul, nsmul_eq_mul]
      push_cast
      ring
    have hc0 : (0 : WithTop ℤ) ≤ v ((k + 1 : ℕ) : K) := hc.symm.le
    have h_step_23599 : ((Z.map θ).map (aux_sym_27 v)) = 0 := by
      ext i j; exact aux_eq_zero_lem_1369 (hO _ (aux_sym_5944 i j))
    rw [h_step_14402, eq_of_matrix_lem_178 (of_matrix_lem_180 hc0 aux_sym_5944) (of_matrix_lem_216 (of_matrix_lem_13 hA aux_sym_5944) (of_matrix_lem_13 aux_sym_5944 hB)),
      eq_of_matrix_lem_256 (of_matrix_lem_13 hA aux_sym_5944) (of_matrix_lem_13 aux_sym_5944 hB), eq_of_matrix_lem_331 hA aux_sym_5944, eq_of_matrix_lem_331 aux_sym_5944 hB,
      eq_of_matrix_lem_56 hc0 aux_sym_5944] at h_step_23599
    have hu : IsUnit (aux_sym_27 v ((k + 1 : ℕ) : K)) := by
      refine IsUnit.of_mul_eq_one (aux_sym_27 v ((k + 1 : ℕ) : K)⁻¹) ?_
      rw [← aux_sym_6601 hc0 hc'.symm.le, mul_inv_cancel₀ (by intro h; rw [h, AddValuation.map_zero] at hc; exact absurd hc WithTop.top_ne_zero),
        aux_lem_22769]
    have h0 := eq_zero_of_matrix_lem_26 (A.map (aux_sym_27 v)) (B.map (aux_sym_27 v)) (Z.map (aux_sym_27 v))
      (-aux_sym_27 v ((k + 1 : ℕ) : K)) hu.neg aux_sym_5044 aux_sym_8842 (by rw [neg_smul]; exact (neg_eq_of_add_eq_zero_left h_step_23599).symm ▸ by abel)
    intro i j
    have h1 : 1 ≤ v (Z i j) := by
      have := congrFun (congrFun h0 i) j
      simp only [map_apply, Matrix.zero_apply] at this
      exact (aux_iff_lem_795 (aux_sym_5944 i j)).1 this
    have h2 : Z i j = π * (π ^ k • Y) i j := by simp [h_step_28647, pow_succ]; ring
    rw [h2, AddValuation.map_mul, aux_sym_681] at h1
    have : (1 : WithTop ℤ) + 0 ≤ 1 + v ((π ^ k • Y) i j) := by simpa using h1
    exact (WithTop.add_le_add_iff_left WithTop.one_ne_top).1 this
  have desc : ∀ j k : ℕ, matrixDef_189 (v := v) (π ^ (k + j) • Y) → matrixDef_189 (v := v) (π ^ k • Y) := by
    intro j
    induction j with
    | zero => intro k h; simpa using h
    | succ j ih => intro k h; exact ih k (step (k + j) (by rwa [← add_assoc] at h))
  have aux_sym_6188 : ∀ i j, ∀ᶠ k in Filter.atTop, 0 ≤ v ((π ^ k • Y) i j) := by
    intro i j
    by_cases hy : Y i j = 0
    · exact Filter.Eventually.of_forall fun k => by simp [hy]
    · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 fun h => hy ((AddValuation.top_iff v).1 h)
      refine Filter.eventually_atTop.2 ⟨n.natAbs, fun k hk => ?_⟩
      rw [Matrix.smul_apply, smul_eq_mul, AddValuation.map_mul, h_step_38985, ← hn, ← WithTop.coe_add]
      exact WithTop.coe_nonneg.2 (by omega)
  have ev : ∀ᶠ k in Filter.atTop, matrixDef_189 (v := v) (π ^ k • Y) := by
    simp only [matrixDef_189]
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; exact aux_sym_6188 i
  obtain ⟨k, hk⟩ := ev.exists
  have := desc k 0 (by simpa using hk)
  simpa using this

end aux_sym_1806

end aux_sym_8266.M.AuxNs4799

namespace aux_sym_8266.M.AuxNs4799

open Matrix

section Conj

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] (v : AddValuation K (WithTop ℤ))
  (θ : Derivation R K K)

noncomputable def aux_sym_9676 (x : K) : Fin 3 → K := if v x < 0 then ![x, 1, x⁻¹] else ![1, 1, 1]

noncomputable def matrixDef_297 (x : K) : Matrix (Fin 3) (Fin 3) K :=
  θ x • (diagonal (aux_sym_9676 v x) * aux_sym_10372 x * diagonal (fun i => (aux_sym_9676 v x i)⁻¹)) +
    diagonal (fun i => θ (aux_sym_9676 v x i) / aux_sym_9676 v x i)

variable {v}

theorem aux_lem_16675 {x : K} (hx : x ≠ 0) (i : Fin 3) : aux_sym_9676 v x i ≠ 0 := by
  unfold aux_sym_9676; split_ifs <;> fin_cases i <;> simp [hx]

theorem aux_lem_9823 (g' g : Fin 3 → K) (hg' : ∀ i, g' i ≠ 0) (hg : ∀ i, g i ≠ 0)
    (Ψ B' B : Matrix (Fin 3) (Fin 3) K) (c' c : K)
    (hΨ : Ψ.map θ = c' • (B' * Ψ) - c • (Ψ * B)) :
    (diagonal g' * Ψ * diagonal (fun i => (g i)⁻¹)).map θ =
      (c' • (diagonal g' * B' * diagonal (fun i => (g' i)⁻¹)) +
          diagonal (fun i => θ (g' i) / g' i)) * (diagonal g' * Ψ * diagonal (fun i => (g i)⁻¹)) -
        (diagonal g' * Ψ * diagonal (fun i => (g i)⁻¹)) *
          (c • (diagonal g * B * diagonal (fun i => (g i)⁻¹)) +
            diagonal (fun i => θ (g i) / g i)) := by
  have e : ∀ i j, θ (Ψ i j) = c' * ∑ k, B' i k * Ψ k j - c * ∑ k, Ψ i k * B k j := by
    intro i j
    have := congrFun (congrFun hΨ i) j
    simpa [Matrix.mul_apply] using this
  have h_step_32055 := hg' 0
  have h_step_19386 := hg' 1
  have h_step_35632 := hg' 2
  have hg0 := hg 0
  have hg1 := hg 1
  have hg2 := hg 2
  ext i j
  simp only [map_apply, diagonal_mul, mul_diagonal, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three, diagonal_apply,
    Derivation.leibniz, Derivation.leibniz_inv, e]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, e, Derivation.leibniz_inv] <;> field_simp <;> ring

end Conj

end aux_sym_8266.M.AuxNs4799

namespace aux_sym_8266.M.AuxNs4799

open Matrix

section aux_sym_3900

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {v : AddValuation K (WithTop ℤ)}
  (θ : Derivation R K K) {π : K}

theorem aux_sym_2057 : aux_sym_27 v (0 : K) = 0 := aux_eq_zero_lem_1369 (by simp)

theorem aux_eq_lem_7314 : aux_sym_27 v (2 : K) = 2 := by
  rw [show (2 : K) = 1 + 1 by norm_num, aux_sym_3771 (by simp) (by simp), aux_lem_22769]; norm_num

theorem aux_eq_zero_lem_1948 (hπ : θ π = π) (aux_sym_681 : v π = 1) (hO : ∀ g, 0 ≤ v g → 1 ≤ v (θ g))
    (h2 : v (2 : K) = 0) {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    matrixDef_189 (v := v) (matrixDef_297 v θ x) ∧ ((matrixDef_297 v θ x).map (aux_sym_27 v)) ^ 3 = 0 := by
  have h_step_7377 : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  have h2' : (0 : WithTop ℤ) ≤ v (2 : K) := h2.symm.le
  have h_step_41701 : (2 : K) ≠ 0 := by
    intro h; rw [h, AddValuation.map_zero] at h2; exact WithTop.top_ne_zero h2
  have aux_sym_3241 : 0 ≤ v (2 : K)⁻¹ := by rw [AddValuation.map_inv, h2]; simp
  have hsub : θ (x - 1) = θ x := by simp
  have lx := aux_lem_12151 θ hπ aux_sym_681 hO hx0
  have h_step_44855 := aux_lem_12151 θ hπ aux_sym_681 hO h_step_7377
  by_cases hx : v x < 0
  · set lm := θ x / x with hlm
    set mu := θ x / (x - 1) with h_step_53620
    have hN : matrixDef_297 v θ x = !![lm, mu, 0; -(lm * 2⁻¹), 0, mu * 2⁻¹; 0, -lm, -lm] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [matrixDef_297, aux_sym_9676, hx, aux_sym_10372, matrixDef_123, aux_sym_8266.a, Matrix.mul_apply, Fin.sum_univ_three,
          Derivation.leibniz_inv, hlm, h_step_53620] <;> field_simp <;> ring
    have h_step_24082 : 0 ≤ v lm := lx
    have h_step_20609 : 0 ≤ v mu := by rw [h_step_53620, ← hsub]; exact h_step_44855
    have hinv : 1 ≤ v (x - 1)⁻¹ := by
      rw [AddValuation.map_inv, v.map_sub_eq_of_lt_left (by rw [v.map_one]; exact hx)]
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hx)
      rw [← hn] at hx ⊢
      rw [← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_one, WithTop.coe_le_coe]
      have : n < 0 := by exact_mod_cast hx
      omega
    have hdiff : 1 ≤ v (lm - mu) := by
      have e : lm - mu = -(lm * (x - 1)⁻¹) := by
        rw [hlm, h_step_53620]; field_simp; ring
      rw [e, AddValuation.map_neg, AddValuation.map_mul]
      calc (1 : WithTop ℤ) = 0 + 1 := by simp
        _ ≤ _ := add_le_add h_step_24082 hinv
    set h := aux_sym_27 v (lm * 2⁻¹) with hh
    have hl : aux_sym_27 v lm = 2 * h := by
      rw [hh, show lm = 2 * (lm * 2⁻¹) by field_simp, aux_sym_6601 h2' (aux_lem_509 h_step_24082 aux_sym_3241), aux_eq_lem_7314]
      congr 1
      rw [show 2 * (lm * 2⁻¹) * 2⁻¹ = lm * 2⁻¹ by field_simp]
    have h_step_24793 : aux_sym_27 v lm = aux_sym_27 v mu := aux_eq_lem_2338 h_step_24082 h_step_20609 hdiff
    have hm : aux_sym_27 v mu = 2 * h := h_step_24793 ▸ hl
    have h_step_20972 : aux_sym_27 v (mu * 2⁻¹) = h := by
      rw [aux_sym_6601 h_step_20609 aux_sym_3241, hh, aux_sym_6601 h_step_24082 aux_sym_3241, h_step_24793]
    have e1 : aux_sym_27 v (-(lm * 2⁻¹)) = -h := aux_eq_lem_4339 (aux_lem_509 h_step_24082 aux_sym_3241)
    have e2 : aux_sym_27 v (-lm) = -(2 * h) := by rw [aux_eq_lem_4339 h_step_24082, hl]
    have hR : (matrixDef_297 v θ x).map (aux_sym_27 v) = !![2 * h, 2 * h, 0; -h, 0, h; 0, -(2 * h), -(2 * h)] := by
      rw [hN]; ext i j
      fin_cases i <;> fin_cases j <;> simp [hl, hm, h_step_20972, e1, e2, aux_sym_2057]
    refine ⟨?_, ?_⟩
    · intro i j
      rw [hN]
      fin_cases i <;> fin_cases j <;>
        first | exact h_step_24082 | exact h_step_20609 | exact aux_le_lem_969 (aux_lem_509 h_step_24082 aux_sym_3241) | exact aux_lem_509 h_step_20609 aux_sym_3241 | exact aux_le_lem_969 h_step_24082 | simp
    · rw [hR]; ext i j
      fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  · set nu := θ x * aux_sym_8266.a x with h_step_13830
    have hN : matrixDef_297 v θ x = !![0, 2 * nu, 0; -(θ x * 2⁻¹), 0, nu; 0, -θ x, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [matrixDef_297, aux_sym_9676, hx, aux_sym_10372, matrixDef_123, Matrix.mul_apply, Fin.sum_univ_three, h_step_13830] <;>
        first | ring1 | simp [h_step_41701]
    have h_step_31109 : 1 ≤ v (θ x) := hO x (not_lt.1 hx)
    have h_step_16326 : 0 ≤ v (θ x) := le_trans zero_le_one h_step_31109
    have h_step_53406 : 0 ≤ v nu := by
      have e : nu = 2⁻¹ * (θ (x - 1) / (x - 1) - θ x / x) := by
        rw [hsub, h_step_13830]; unfold aux_sym_8266.a; field_simp; ring
      rw [e, sub_eq_add_neg]
      exact aux_lem_509 aux_sym_3241 (aux_lem_32405 h_step_44855 (aux_le_lem_969 lx))
    have e1 : aux_sym_27 v (-(θ x * 2⁻¹)) = 0 := by
      refine aux_eq_zero_lem_1369 ?_
      rw [AddValuation.map_neg, AddValuation.map_mul]
      calc (1 : WithTop ℤ) = 1 + 0 := by simp
        _ ≤ _ := add_le_add h_step_31109 aux_sym_3241
    have e2 : aux_sym_27 v (-θ x) = 0 := aux_eq_zero_lem_1369 (by rwa [AddValuation.map_neg])
    have aux_sym_7858 : aux_sym_27 v (2 * nu) = 2 * aux_sym_27 v nu := by rw [aux_sym_6601 h2' h_step_53406, aux_eq_lem_7314]
    have hR : (matrixDef_297 v θ x).map (aux_sym_27 v) = !![0, 2 * aux_sym_27 v nu, 0; 0, 0, aux_sym_27 v nu; 0, 0, 0] := by
      rw [hN]; ext i j
      fin_cases i <;> fin_cases j <;> simp [e1, e2, aux_sym_7858, aux_sym_2057]
    refine ⟨?_, ?_⟩
    · intro i j
      rw [hN]
      fin_cases i <;> fin_cases j <;>
        first | exact h_step_53406 | exact aux_lem_509 h2' h_step_53406 | exact aux_le_lem_969 h_step_16326 | exact aux_le_lem_969 (aux_lem_509 h_step_16326 aux_sym_3241) | simp
    · rw [hR]; ext i j
      fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]

end aux_sym_3900

end aux_sym_8266.M.AuxNs4799

namespace aux_sym_8266.M.AuxNs4799

open Matrix

section Loc

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {v : AddValuation K (WithTop ℤ)}
  (θ : Derivation R K K) {π : K}

theorem le_of_matrix_lem_37 (hπ : θ π = π) (aux_sym_681 : v π = 1) (hO : ∀ g, 0 ≤ v g → 1 ≤ v (θ g))
    (hn : ∀ n : ℕ, n ≠ 0 → v (n : K) = 0) {l l' : K} (h_step_17229 : l ≠ 0) (aux_sym_2961 : l ≠ 1)
    (h_step_19156 : l' ≠ 0) (h_step_41000 : l' ≠ 1) (Ψ : Matrix (Fin 3) (Fin 3) K)
    (hΨ : Ψ.map θ = θ l' • (aux_sym_10372 l' * Ψ) - θ l • (Ψ * aux_sym_10372 l)) :
    0 ≤ v (aux_sym_9676 v l' 0 * Ψ 0 2 * (aux_sym_9676 v l 2)⁻¹) := by
  have h2 : v (2 : K) = 0 := by simpa using hn 2 (by norm_num)
  obtain ⟨hA, aux_sym_5044⟩ := aux_eq_zero_lem_1948 θ hπ aux_sym_681 hO h2 h_step_19156 h_step_41000
  obtain ⟨hB, aux_sym_8842⟩ := aux_eq_zero_lem_1948 θ hπ aux_sym_681 hO h2 h_step_17229 aux_sym_2961
  have heq := aux_lem_9823 θ (aux_sym_9676 v l') (aux_sym_9676 v l) (aux_lem_16675 h_step_19156) (aux_lem_16675 h_step_17229) Ψ (aux_sym_10372 l') (aux_sym_10372 l)
    (θ l') (θ l) hΨ
  have hY := of_matrix_lem_296 θ hπ aux_sym_681 hO hn _ _ _ hA hB aux_sym_5044 aux_sym_8842
    (show _ = matrixDef_297 v θ l' * _ - _ * matrixDef_297 v θ l from heq) 0 2
  simpa [diagonal_mul, mul_diagonal] using hY

end Loc

end aux_sym_8266.M.AuxNs4799
