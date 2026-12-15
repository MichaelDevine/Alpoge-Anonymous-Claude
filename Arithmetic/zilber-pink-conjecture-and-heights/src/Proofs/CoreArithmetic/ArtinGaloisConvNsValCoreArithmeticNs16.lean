import Mathlib
import Proofs.ArtinGalois.MRingMatrix336

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.M.ArtinGaloisConvNs

open Matrix

section Val

variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ))

def CoreArithmeticNs16 : Subring K where
  carrier := {x | 0 ≤ v x}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, AddValuation.map_mul] at *
    exact add_nonneg ha hb
  one_mem' := by simp
  add_mem' {a b} ha hb := le_trans (le_min ha hb) (v.map_add a b)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa [Set.mem_ofPred_eq, AddValuation.map_neg] using ha

def I : Ideal (CoreArithmeticNs16 v) where
  carrier := {x | 1 ≤ v (x : K)}
  add_mem' {a b} ha hb := le_trans (le_min ha hb) (v.map_add _ _)
  zero_mem' := by simp
  smul_mem' c x hx := by
    show 1 ≤ v ((c : K) * x)
    rw [AddValuation.map_mul]
    calc (1 : WithTop ℤ) = 0 + 1 := by simp
      _ ≤ v c + v x := add_le_add c.2 hx

noncomputable def zmodZmodDef (x : K) : CoreArithmeticNs16 v ⧸ I v :=
  if h : 0 ≤ v x then Ideal.Quotient.mk _ ⟨x, h⟩ else 0

variable {v}

theorem ideal_le_lem_80 {x : K} (h : 0 ≤ v x) : zmodZmodDef v x = Ideal.Quotient.mk _ ⟨x, h⟩ := dif_pos h

theorem core_arithmetic_le_lem_6626 {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) : 0 ≤ v (x + y) :=
  le_trans (le_min hx hy) (v.map_add x y)

theorem core_arithmetic_le_lem_102 {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) : 0 ≤ v (x * y) := by
  rw [AddValuation.map_mul]; exact add_nonneg hx hy

theorem core_arithmetic_le_lem_700 {x : K} (hx : 0 ≤ v x) : 0 ≤ v (-x) := by rwa [AddValuation.map_neg]

theorem zmod_le_lem_42 {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) :
    zmodZmodDef v (x + y) = zmodZmodDef v x + zmodZmodDef v y := by
  rw [ideal_le_lem_80 hx, ideal_le_lem_80 hy, ideal_le_lem_80 (core_arithmetic_le_lem_6626 hx hy), ← map_add]; rfl

theorem zmod_le_lem_74 {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) :
    zmodZmodDef v (x * y) = zmodZmodDef v x * zmodZmodDef v y := by
  rw [ideal_le_lem_80 hx, ideal_le_lem_80 hy, ideal_le_lem_80 (core_arithmetic_le_lem_102 hx hy), ← map_mul]; rfl

theorem core_arithmetic_eq_lem_6620 {x : K} (hx : 0 ≤ v x) : zmodZmodDef v (-x) = -zmodZmodDef v x := by
  rw [ideal_le_lem_80 hx, ideal_le_lem_80 (core_arithmetic_le_lem_700 hx), ← map_neg]; rfl

theorem ideal_iff_lem_106 : zmodZmodDef v (1 : K) = 1 := by
  rw [ideal_le_lem_80 (by simp), ← map_one (Ideal.Quotient.mk (I v))]; rfl

theorem ideal_iff_lem_46 {x : K} (hx : 0 ≤ v x) : zmodZmodDef v x = 0 ↔ 1 ≤ v x := by
  rw [ideal_le_lem_80 hx, Ideal.Quotient.eq_zero_iff_mem]; rfl

theorem core_arithmetic_eq_zero_lem_664 {x : K} (hx : 1 ≤ v x) : zmodZmodDef v x = 0 :=
  (ideal_iff_lem_46 (le_trans zero_le_one hx)).2 hx

theorem core_arithmetic_eq_lem_3422 {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) (h : 1 ≤ v (x - y)) :
    zmodZmodDef v x = zmodZmodDef v y := by
  have : zmodZmodDef v (x - y) = 0 := core_arithmetic_eq_zero_lem_664 h
  rw [sub_eq_add_neg, zmod_le_lem_42 hx (core_arithmetic_le_lem_700 hy), core_arithmetic_eq_lem_6620 hy] at this
  exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact this)

def IsMatrixMatrixLePred8 (A : Matrix (Fin 3) (Fin 3) K) : Prop := ∀ i j, 0 ≤ v (A i j)

theorem core_arithmetic_eq_of_matrix_lem_340 {A B : Matrix (Fin 3) (Fin 3) K} (hA : IsMatrixMatrixLePred8 (v := v) A) (hB : IsMatrixMatrixLePred8 (v := v) B) :
    (A * B).map (zmodZmodDef v) = A.map (zmodZmodDef v) * B.map (zmodZmodDef v) := by
  ext i j
  simp only [map_apply, mul_apply, Fin.sum_univ_three]
  have h0 := core_arithmetic_le_lem_102 (hA i 0) (hB 0 j)
  have h1 := core_arithmetic_le_lem_102 (hA i 1) (hB 1 j)
  have h2 := core_arithmetic_le_lem_102 (hA i 2) (hB 2 j)
  rw [zmod_le_lem_42 (core_arithmetic_le_lem_6626 h0 h1) h2, zmod_le_lem_42 h0 h1, zmod_le_lem_74 (hA i 0) (hB 0 j),
    zmod_le_lem_74 (hA i 1) (hB 1 j), zmod_le_lem_74 (hA i 2) (hB 2 j)]

theorem core_arithmetic_prop_of_matrix_lem_10 {A B : Matrix (Fin 3) (Fin 3) K} (hA : IsMatrixMatrixLePred8 (v := v) A) (hB : IsMatrixMatrixLePred8 (v := v) B) :
    IsMatrixMatrixLePred8 (v := v) (A * B) := by
  intro i j
  simp only [mul_apply, Fin.sum_univ_three]
  exact core_arithmetic_le_lem_6626 (core_arithmetic_le_lem_6626 (core_arithmetic_le_lem_102 (hA i 0) (hB 0 j)) (core_arithmetic_le_lem_102 (hA i 1) (hB 1 j)))
    (core_arithmetic_le_lem_102 (hA i 2) (hB 2 j))

end Val

theorem core_arithmetic_eq_zero_of_matrix_lem_6 {R : Type*} [CommRing R] (A B Z : Matrix (Fin 3) (Fin 3) R)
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
  have matrix_linear_le_lem_796 : aeval B ((p * q) ^ 3) = 1 := by
    rw [hpq]; simp only [map_pow, map_add, map_mul, map_one, aeval_X, hB, mul_zero, add_zero, one_pow]
  calc Z = Z * aeval B ((p * q) ^ 3) := by rw [matrix_linear_le_lem_796, Matrix.mul_one]
    _ = (A ^ 3 * Z) * aeval B (q ^ 3) := by
      rw [h3, mul_pow, map_mul, Matrix.mul_assoc]
    _ = 0 := by rw [hA, Matrix.zero_mul, Matrix.zero_mul]

end AbelianHeightsNs446.M.ArtinGaloisConvNs

namespace AbelianHeightsNs446.M.ArtinGaloisConvNs

open Matrix

section PolynomialRingsNs448

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {v : AddValuation K (WithTop ℤ)}

theorem core_arithmetic_eq_of_matrix_lem_174 {A B : Matrix (Fin 3) (Fin 3) K} (hA : IsMatrixMatrixLePred8 (v := v) A) (hB : IsMatrixMatrixLePred8 (v := v) B) :
    (A + B).map (zmodZmodDef v) = A.map (zmodZmodDef v) + B.map (zmodZmodDef v) := by
  ext i j; simp only [map_apply, Matrix.add_apply]; exact zmod_le_lem_42 (hA i j) (hB i j)

theorem core_arithmetic_eq_of_matrix_lem_242 {A B : Matrix (Fin 3) (Fin 3) K} (hA : IsMatrixMatrixLePred8 (v := v) A) (hB : IsMatrixMatrixLePred8 (v := v) B) :
    (A - B).map (zmodZmodDef v) = A.map (zmodZmodDef v) - B.map (zmodZmodDef v) := by
  ext i j; simp only [map_apply, Matrix.sub_apply]
  rw [sub_eq_add_neg, zmod_le_lem_42 (hA i j) (core_arithmetic_le_lem_700 (hB i j)), core_arithmetic_eq_lem_6620 (hB i j), ← sub_eq_add_neg]

theorem core_arithmetic_eq_of_matrix_lem_52 {c : K} (hc : 0 ≤ v c) {A : Matrix (Fin 3) (Fin 3) K} (hA : IsMatrixMatrixLePred8 (v := v) A) :
    (c • A).map (zmodZmodDef v) = zmodZmodDef v c • A.map (zmodZmodDef v) := by
  ext i j; simp only [map_apply, Matrix.smul_apply, smul_eq_mul]; exact zmod_le_lem_74 hc (hA i j)

theorem core_arithmetic_prop_of_matrix_lem_28 {A B : Matrix (Fin 3) (Fin 3) K} (hA : IsMatrixMatrixLePred8 (v := v) A) (hB : IsMatrixMatrixLePred8 (v := v) B) :
    IsMatrixMatrixLePred8 (v := v) (A + B) := fun i j => core_arithmetic_le_lem_6626 (hA i j) (hB i j)

theorem core_arithmetic_prop_of_matrix_lem_72 {A B : Matrix (Fin 3) (Fin 3) K} (hA : IsMatrixMatrixLePred8 (v := v) A) (hB : IsMatrixMatrixLePred8 (v := v) B) :
    IsMatrixMatrixLePred8 (v := v) (A - B) := fun i j => by
  simp only [Matrix.sub_apply, sub_eq_add_neg]; exact core_arithmetic_le_lem_6626 (hA i j) (core_arithmetic_le_lem_700 (hB i j))

theorem core_arithmetic_prop_of_matrix_lem_68 {c : K} (hc : 0 ≤ v c) {A : Matrix (Fin 3) (Fin 3) K} (hA : IsMatrixMatrixLePred8 (v := v) A) :
    IsMatrixMatrixLePred8 (v := v) (c • A) := fun i j => core_arithmetic_le_lem_102 hc (hA i j)

variable (θ : Derivation R K K)

theorem core_arithmetic_eq_of_matrix_lem_386 (A B : Matrix (Fin 3) (Fin 3) K) :
    (A * B).map θ = A.map θ * B + A * B.map θ := by
  ext i j
  simp only [map_apply, mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz, smul_eq_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

variable {π : K}

theorem core_arithmetic_ne_zero_lem_10 (prop_fld_54 : v π = 1) : π ≠ 0 := by
  rintro rfl; simp at prop_fld_54

theorem deriv_log_eq_lem_2 (hπ : θ π = π) (prop_fld_54 : v π = 1) (hO : ∀ g, 0 ≤ v g → 1 ≤ v (θ g)) {y : K}
    (hy : y ≠ 0) : 0 ≤ v (θ y / y) := by
  have nat_deg_lt_fld_2 := core_arithmetic_ne_zero_lem_10 prop_fld_54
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
        rw [AddValuation.map_div, hy, prop_fld_54, ← WithTop.coe_one, ← WithTop.LinearOrderedAddCommGroup.coe_sub]
        congr 1; push_cast; ring
      have h2 := ih (y / π) h1
      have : θ y / y = θ (y / π) / (y / π) + 1 := by
        rw [Derivation.leibniz_div, hπ]
        simp only [smul_eq_mul]
        field_simp
        ring
      rw [this]
      exact core_arithmetic_le_lem_6626 h2 (by simp)
  have coeff_ne_zero_of_val_lem : v y ≠ ⊤ := fun h => hy ((AddValuation.top_iff v).1 h)
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 coeff_ne_zero_of_val_lem
  rcases le_or_gt 0 n with h | h
  · exact key n.toNat y (by rw [← hn]; congr 1; omega)
  · have hi : v y⁻¹ = (((-n).toNat : ℤ) : WithTop ℤ) := by
      rw [AddValuation.map_inv, ← hn, ← WithTop.LinearOrderedAddCommGroup.coe_neg]
      congr 1; omega
    have := key _ _ hi
    have e : θ y⁻¹ / y⁻¹ = -(θ y / y) := by
      rw [Derivation.leibniz_inv]; simp only [smul_eq_mul]; field_simp
    rwa [e, AddValuation.map_neg] at this

theorem core_arithmetic_prop_of_matrix_lem_98 (hπ : θ π = π) (prop_fld_54 : v π = 1) (hO : ∀ g, 0 ≤ v g → 1 ≤ v (θ g))
    (hn : ∀ n : ℕ, n ≠ 0 → v (n : K) = 0)
    (A B Y : Matrix (Fin 3) (Fin 3) K) (hA : IsMatrixMatrixLePred8 (v := v) A) (hB : IsMatrixMatrixLePred8 (v := v) B)
    (val_fld_2980 : (A.map (zmodZmodDef v)) ^ 3 = 0) (val_fld_5392 : (B.map (zmodZmodDef v)) ^ 3 = 0)
    (hY : Y.map θ = A * Y - Y * B) : IsMatrixMatrixLePred8 (v := v) Y := by
  have nat_deg_lt_fld_2 := core_arithmetic_ne_zero_lem_10 prop_fld_54
  have h_step_hyp_44130 : ∀ k : ℕ, v (π ^ k) = ((k : ℤ) : WithTop ℤ) := by
    intro k; rw [AddValuation.map_pow, prop_fld_54]; simp
  have step : ∀ k : ℕ, IsMatrixMatrixLePred8 (v := v) (π ^ (k + 1) • Y) → IsMatrixMatrixLePred8 (v := v) (π ^ k • Y) := by
    intro k IsConvexMeasureExistsPred82
    set Z := π ^ (k + 1) • Y with h_step_hyp_32496
    have hc : v ((k + 1 : ℕ) : K) = 0 := hn _ (by omega)
    have hc' : v ((k + 1 : ℕ) : K)⁻¹ = 0 := by rw [AddValuation.map_inv, hc]; simp
    have h_card_le_hyp_46 : A * Z - Z * B = π ^ (k + 1) • Y.map θ := by
      rw [hY, h_step_hyp_32496, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    have h_step_hyp_16348 : Z.map θ = ((k + 1 : ℕ) : K) • Z + (A * Z - Z * B) := by
      rw [h_card_le_hyp_46]
      ext i j
      simp only [h_step_hyp_32496, map_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Derivation.leibniz,
        Derivation.leibniz_pow, hπ]
      simp only [smul_eq_mul, nsmul_eq_mul]
      push_cast
      ring
    have hc0 : (0 : WithTop ℤ) ≤ v ((k + 1 : ℕ) : K) := hc.symm.le
    have h_step_hyp_26672 : ((Z.map θ).map (zmodZmodDef v)) = 0 := by
      ext i j; exact core_arithmetic_eq_zero_lem_664 (hO _ (IsConvexMeasureExistsPred82 i j))
    rw [h_step_hyp_16348, core_arithmetic_eq_of_matrix_lem_174 (core_arithmetic_prop_of_matrix_lem_68 hc0 IsConvexMeasureExistsPred82) (core_arithmetic_prop_of_matrix_lem_72 (core_arithmetic_prop_of_matrix_lem_10 hA IsConvexMeasureExistsPred82) (core_arithmetic_prop_of_matrix_lem_10 IsConvexMeasureExistsPred82 hB)),
      core_arithmetic_eq_of_matrix_lem_242 (core_arithmetic_prop_of_matrix_lem_10 hA IsConvexMeasureExistsPred82) (core_arithmetic_prop_of_matrix_lem_10 IsConvexMeasureExistsPred82 hB), core_arithmetic_eq_of_matrix_lem_340 hA IsConvexMeasureExistsPred82, core_arithmetic_eq_of_matrix_lem_340 IsConvexMeasureExistsPred82 hB,
      core_arithmetic_eq_of_matrix_lem_52 hc0 IsConvexMeasureExistsPred82] at h_step_hyp_26672
    have hu : IsUnit (zmodZmodDef v ((k + 1 : ℕ) : K)) := by
      refine IsUnit.of_mul_eq_one (zmodZmodDef v ((k + 1 : ℕ) : K)⁻¹) ?_
      rw [← zmod_le_lem_74 hc0 hc'.symm.le, mul_inv_cancel₀ (by intro h; rw [h, AddValuation.map_zero] at hc; exact absurd hc WithTop.top_ne_zero),
        ideal_iff_lem_106]
    have h0 := core_arithmetic_eq_zero_of_matrix_lem_6 (A.map (zmodZmodDef v)) (B.map (zmodZmodDef v)) (Z.map (zmodZmodDef v))
      (-zmodZmodDef v ((k + 1 : ℕ) : K)) hu.neg val_fld_2980 val_fld_5392 (by rw [neg_smul]; exact (neg_eq_of_add_eq_zero_left h_step_hyp_26672).symm ▸ by abel)
    intro i j
    have h1 : 1 ≤ v (Z i j) := by
      have := congrFun (congrFun h0 i) j
      simp only [map_apply, Matrix.zero_apply] at this
      exact (ideal_iff_lem_46 (IsConvexMeasureExistsPred82 i j)).1 this
    have h2 : Z i j = π * (π ^ k • Y) i j := by simp [h_step_hyp_32496, pow_succ]; ring
    rw [h2, AddValuation.map_mul, prop_fld_54] at h1
    have : (1 : WithTop ℤ) + 0 ≤ 1 + v ((π ^ k • Y) i j) := by simpa using h1
    exact (WithTop.add_le_add_iff_left WithTop.one_ne_top).1 this
  have desc : ∀ j k : ℕ, IsMatrixMatrixLePred8 (v := v) (π ^ (k + j) • Y) → IsMatrixMatrixLePred8 (v := v) (π ^ k • Y) := by
    intro j
    induction j with
    | zero => intro k h; simpa using h
    | succ j ih => intro k h; exact ih k (step (k + j) (by rwa [← add_assoc] at h))
  have artinGaloisDef_934 : ∀ i j, ∀ᶠ k in Filter.atTop, 0 ≤ v ((π ^ k • Y) i j) := by
    intro i j
    by_cases hy : Y i j = 0
    · exact Filter.Eventually.of_forall fun k => by simp [hy]
    · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 fun h => hy ((AddValuation.top_iff v).1 h)
      refine Filter.eventually_atTop.2 ⟨n.natAbs, fun k hk => ?_⟩
      rw [Matrix.smul_apply, smul_eq_mul, AddValuation.map_mul, h_step_hyp_44130, ← hn, ← WithTop.coe_add]
      exact WithTop.coe_nonneg.2 (by omega)
  have ev : ∀ᶠ k in Filter.atTop, IsMatrixMatrixLePred8 (v := v) (π ^ k • Y) := by
    simp only [IsMatrixMatrixLePred8]
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; exact artinGaloisDef_934 i
  obtain ⟨k, hk⟩ := ev.exists
  have := desc k 0 (by simpa using hk)
  simpa using this

end PolynomialRingsNs448

end AbelianHeightsNs446.M.ArtinGaloisConvNs

namespace AbelianHeightsNs446.M.ArtinGaloisConvNs

open Matrix

section Conj

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] (v : AddValuation K (WithTop ℤ))
  (θ : Derivation R K K)

noncomputable def artinGaloisDef_1432 (x : K) : Fin 3 → K := if v x < 0 then ![x, 1, x⁻¹] else ![1, 1, 1]

noncomputable def matrixDef_780 (x : K) : Matrix (Fin 3) (Fin 3) K :=
  θ x • (diagonal (artinGaloisDef_1432 v x) * matrixDef_876 x * diagonal (fun i => (artinGaloisDef_1432 v x i)⁻¹)) +
    diagonal (fun i => θ (artinGaloisDef_1432 v x i) / artinGaloisDef_1432 v x i)

variable {v}

theorem artin_galois_ne_lem_78 {x : K} (hx : x ≠ 0) (i : Fin 3) : artinGaloisDef_1432 v x i ≠ 0 := by
  unfold artinGaloisDef_1432; split_ifs <;> fin_cases i <;> simp [hx]

theorem submodule_matrix_det_exists_lem (g' g : Fin 3 → K) (hg' : ∀ i, g' i ≠ 0) (hg : ∀ i, g i ≠ 0)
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
  have h_eq_hyp_5572 := hg' 0
  have h_eq_hyp_3412 := hg' 1
  have h_eq_hyp_6190 := hg' 2
  have hg0 := hg 0
  have hg1 := hg 1
  have hg2 := hg 2
  ext i j
  simp only [map_apply, diagonal_mul, mul_diagonal, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three, diagonal_apply,
    Derivation.leibniz, Derivation.leibniz_inv, e]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, e, Derivation.leibniz_inv] <;> field_simp <;> ring

end Conj

end AbelianHeightsNs446.M.ArtinGaloisConvNs

namespace AbelianHeightsNs446.M.ArtinGaloisConvNs

open Matrix

section PolynomialRingsNs856

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {v : AddValuation K (WithTop ℤ)}
  (θ : Derivation R K K) {π : K}

theorem core_arithmetic_eq_zero_lem_196 : zmodZmodDef v (0 : K) = 0 := core_arithmetic_eq_zero_lem_664 (by simp)

theorem core_arithmetic_ne_zero_lem_350 : zmodZmodDef v (2 : K) = 2 := by
  rw [show (2 : K) = 1 + 1 by norm_num, zmod_le_lem_42 (by simp) (by simp), ideal_iff_lem_106]; norm_num

theorem core_arithmetic_prop_lem_3508 (hπ : θ π = π) (prop_fld_54 : v π = 1) (hO : ∀ g, 0 ≤ v g → 1 ≤ v (θ g))
    (h2 : v (2 : K) = 0) {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    IsMatrixMatrixLePred8 (v := v) (matrixDef_780 v θ x) ∧ ((matrixDef_780 v θ x).map (zmodZmodDef v)) ^ 3 = 0 := by
  have h_step_hyp_8388 : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  have h2' : (0 : WithTop ℤ) ≤ v (2 : K) := h2.symm.le
  have h_le_hyp_11598 : (2 : K) ≠ 0 := by
    intro h; rw [h, AddValuation.map_zero] at h2; exact WithTop.top_ne_zero h2
  have norm_le_lem_352 : 0 ≤ v (2 : K)⁻¹ := by rw [AddValuation.map_inv, h2]; simp
  have hsub : θ (x - 1) = θ x := by simp
  have lx := deriv_log_eq_lem_2 θ hπ prop_fld_54 hO hx0
  have h_eq_hyp_7798 := deriv_log_eq_lem_2 θ hπ prop_fld_54 hO h_step_hyp_8388
  by_cases hx : v x < 0
  · set lm := θ x / x with hlm
    set mu := θ x / (x - 1) with h_eq_hyp_9392
    have hN : matrixDef_780 v θ x = !![lm, mu, 0; -(lm * 2⁻¹), 0, mu * 2⁻¹; 0, -lm, -lm] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [matrixDef_780, artinGaloisDef_1432, hx, matrixDef_876, matrixDef_336, AbelianHeightsNs446.a, Matrix.mul_apply, Fin.sum_univ_three,
          Derivation.leibniz_inv, hlm, h_eq_hyp_9392] <;> field_simp <;> ring
    have h_le_hyp_6712 : 0 ≤ v lm := lx
    have h_le_hyp_5730 : 0 ≤ v mu := by rw [h_eq_hyp_9392, ← hsub]; exact h_eq_hyp_7798
    have hinv : 1 ≤ v (x - 1)⁻¹ := by
      rw [AddValuation.map_inv, v.map_sub_eq_of_lt_left (by rw [v.map_one]; exact hx)]
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hx)
      rw [← hn] at hx ⊢
      rw [← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_one, WithTop.coe_le_coe]
      have : n < 0 := by exact_mod_cast hx
      omega
    have hdiff : 1 ≤ v (lm - mu) := by
      have e : lm - mu = -(lm * (x - 1)⁻¹) := by
        rw [hlm, h_eq_hyp_9392]; field_simp; ring
      rw [e, AddValuation.map_neg, AddValuation.map_mul]
      calc (1 : WithTop ℤ) = 0 + 1 := by simp
        _ ≤ _ := add_le_add h_le_hyp_6712 hinv
    set h := zmodZmodDef v (lm * 2⁻¹) with hh
    have hl : zmodZmodDef v lm = 2 * h := by
      rw [hh, show lm = 2 * (lm * 2⁻¹) by field_simp, zmod_le_lem_74 h2' (core_arithmetic_le_lem_102 h_le_hyp_6712 norm_le_lem_352), core_arithmetic_ne_zero_lem_350]
      congr 1
      rw [show 2 * (lm * 2⁻¹) * 2⁻¹ = lm * 2⁻¹ by field_simp]
    have h_step_hyp_28044 : zmodZmodDef v lm = zmodZmodDef v mu := core_arithmetic_eq_lem_3422 h_le_hyp_6712 h_le_hyp_5730 hdiff
    have hm : zmodZmodDef v mu = 2 * h := h_step_hyp_28044 ▸ hl
    have h_le_hyp_5840 : zmodZmodDef v (mu * 2⁻¹) = h := by
      rw [zmod_le_lem_74 h_le_hyp_5730 norm_le_lem_352, hh, zmod_le_lem_74 h_le_hyp_6712 norm_le_lem_352, h_step_hyp_28044]
    have e1 : zmodZmodDef v (-(lm * 2⁻¹)) = -h := core_arithmetic_eq_lem_6620 (core_arithmetic_le_lem_102 h_le_hyp_6712 norm_le_lem_352)
    have e2 : zmodZmodDef v (-lm) = -(2 * h) := by rw [core_arithmetic_eq_lem_6620 h_le_hyp_6712, hl]
    have hR : (matrixDef_780 v θ x).map (zmodZmodDef v) = !![2 * h, 2 * h, 0; -h, 0, h; 0, -(2 * h), -(2 * h)] := by
      rw [hN]; ext i j
      fin_cases i <;> fin_cases j <;> simp [hl, hm, h_le_hyp_5840, e1, e2, core_arithmetic_eq_zero_lem_196]
    refine ⟨?_, ?_⟩
    · intro i j
      rw [hN]
      fin_cases i <;> fin_cases j <;>
        first | exact h_le_hyp_6712 | exact h_le_hyp_5730 | exact core_arithmetic_le_lem_700 (core_arithmetic_le_lem_102 h_le_hyp_6712 norm_le_lem_352) | exact core_arithmetic_le_lem_102 h_le_hyp_5730 norm_le_lem_352 | exact core_arithmetic_le_lem_700 h_le_hyp_6712 | simp
    · rw [hR]; ext i j
      fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  · set nu := θ x * AbelianHeightsNs446.a x with h_eq_hyp_2426
    have hN : matrixDef_780 v θ x = !![0, 2 * nu, 0; -(θ x * 2⁻¹), 0, nu; 0, -θ x, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [matrixDef_780, artinGaloisDef_1432, hx, matrixDef_876, matrixDef_336, Matrix.mul_apply, Fin.sum_univ_three, h_eq_hyp_2426] <;>
        first | ring1 | simp [h_le_hyp_11598]
    have h_le_hyp_8698 : 1 ≤ v (θ x) := hO x (not_lt.1 hx)
    have h_le_hyp_4482 : 0 ≤ v (θ x) := le_trans zero_le_one h_le_hyp_8698
    have h_le_hyp_14736 : 0 ≤ v nu := by
      have e : nu = 2⁻¹ * (θ (x - 1) / (x - 1) - θ x / x) := by
        rw [hsub, h_eq_hyp_2426]; unfold AbelianHeightsNs446.a; field_simp; ring
      rw [e, sub_eq_add_neg]
      exact core_arithmetic_le_lem_102 norm_le_lem_352 (core_arithmetic_le_lem_6626 h_eq_hyp_7798 (core_arithmetic_le_lem_700 lx))
    have e1 : zmodZmodDef v (-(θ x * 2⁻¹)) = 0 := by
      refine core_arithmetic_eq_zero_lem_664 ?_
      rw [AddValuation.map_neg, AddValuation.map_mul]
      calc (1 : WithTop ℤ) = 1 + 0 := by simp
        _ ≤ _ := add_le_add h_le_hyp_8698 norm_le_lem_352
    have e2 : zmodZmodDef v (-θ x) = 0 := core_arithmetic_eq_zero_lem_664 (by rwa [AddValuation.map_neg])
    have matrix_linear_eq_lem_9940 : zmodZmodDef v (2 * nu) = 2 * zmodZmodDef v nu := by rw [zmod_le_lem_74 h2' h_le_hyp_14736, core_arithmetic_ne_zero_lem_350]
    have hR : (matrixDef_780 v θ x).map (zmodZmodDef v) = !![0, 2 * zmodZmodDef v nu, 0; 0, 0, zmodZmodDef v nu; 0, 0, 0] := by
      rw [hN]; ext i j
      fin_cases i <;> fin_cases j <;> simp [e1, e2, matrix_linear_eq_lem_9940, core_arithmetic_eq_zero_lem_196]
    refine ⟨?_, ?_⟩
    · intro i j
      rw [hN]
      fin_cases i <;> fin_cases j <;>
        first | exact h_le_hyp_14736 | exact core_arithmetic_le_lem_102 h2' h_le_hyp_14736 | exact core_arithmetic_le_lem_700 h_le_hyp_4482 | exact core_arithmetic_le_lem_700 (core_arithmetic_le_lem_102 h_le_hyp_4482 norm_le_lem_352) | simp
    · rw [hR]; ext i j
      fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]

end PolynomialRingsNs856

end AbelianHeightsNs446.M.ArtinGaloisConvNs

namespace AbelianHeightsNs446.M.ArtinGaloisConvNs

open Matrix

section Loc

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {v : AddValuation K (WithTop ℤ)}
  (θ : Derivation R K K) {π : K}

theorem core_arithmetic_le_of_matrix_lem_20 (hπ : θ π = π) (prop_fld_54 : v π = 1) (hO : ∀ g, 0 ≤ v g → 1 ≤ v (θ g))
    (hn : ∀ n : ℕ, n ≠ 0 → v (n : K) = 0) {l l' : K} (h_ne_zero_hyp_608 : l ≠ 0) (val_fld_1682 : l ≠ 1)
    (h_ne_zero_hyp_656 : l' ≠ 0) (h_ne_hyp_340 : l' ≠ 1) (Ψ : Matrix (Fin 3) (Fin 3) K)
    (hΨ : Ψ.map θ = θ l' • (matrixDef_876 l' * Ψ) - θ l • (Ψ * matrixDef_876 l)) :
    0 ≤ v (artinGaloisDef_1432 v l' 0 * Ψ 0 2 * (artinGaloisDef_1432 v l 2)⁻¹) := by
  have h2 : v (2 : K) = 0 := by simpa using hn 2 (by norm_num)
  obtain ⟨hA, val_fld_2980⟩ := core_arithmetic_prop_lem_3508 θ hπ prop_fld_54 hO h2 h_ne_zero_hyp_656 h_ne_hyp_340
  obtain ⟨hB, val_fld_5392⟩ := core_arithmetic_prop_lem_3508 θ hπ prop_fld_54 hO h2 h_ne_zero_hyp_608 val_fld_1682
  have heq := submodule_matrix_det_exists_lem θ (artinGaloisDef_1432 v l') (artinGaloisDef_1432 v l) (artin_galois_ne_lem_78 h_ne_zero_hyp_656) (artin_galois_ne_lem_78 h_ne_zero_hyp_608) Ψ (matrixDef_876 l') (matrixDef_876 l)
    (θ l') (θ l) hΨ
  have hY := core_arithmetic_prop_of_matrix_lem_98 θ hπ prop_fld_54 hO hn _ _ _ hA hB val_fld_2980 val_fld_5392
    (show _ = matrixDef_780 v θ l' * _ - _ * matrixDef_780 v θ l from heq) 0 2
  simpa [diagonal_mul, mul_diagonal] using hY

end Loc

end AbelianHeightsNs446.M.ArtinGaloisConvNs
