import Mathlib

namespace PolynomialRingsNs
open IntermediateField WithZero
noncomputable section

class MatrixLinearNs232 (k Φ : Type) [Field k] [Field Φ] [Algebra k Φ] : Prop where
  out : ∃ t : Φ, Transcendental k t ∧ FiniteDimensional k⟮t⟯ Φ

@[ext] structure Place (k Φ : Type) [Field k] [Field Φ] [Algebra k Φ] where
  val : Valuation Φ ℤᵐ⁰
  surj : Function.Surjective val
  const : ∀ c : k, c ≠ 0 → val (algebraMap k Φ c) = 1

def deg_ne_lem (k : Type) {Φ : Type} [Field k] [Field Φ] [Algebra k Φ] (u : Φ) : ℕ := Module.finrank k⟮u⟯ Φ

def artinGaloisDef_56 {k E L : Type} [Field k] [Field E] [Field L] [Algebra k E] [Algebra k L] (φ : E →ₐ[k] L) : ℕ :=
  Module.finrank φ.fieldRange L

variable {k Φ : Type} [Field k] [Field Φ] [Algebra k Φ]

namespace Place
variable (v : Place k Φ)

def nat_deg_exists_lem (u : Φ) : ℤ := -log (v.val u)

def ArtinGaloisNs3068 (u : Φ) (n : ℤ) : Prop := v.val u ≤ exp (-n)

def deriv_norm_eventually_lem : Φ := (v.surj (exp (-1))).choose

theorem artin_galois_ne_zero_lem_228 : v.val v.deriv_norm_eventually_lem = exp (-1) := (v.surj (exp (-1))).choose_spec
theorem artin_galois_ne_zero_lem_320 : v.deriv_norm_eventually_lem ≠ 0 := fun h => by
  have := v.artin_galois_ne_zero_lem_228
  rw [h, map_zero] at this
  exact exp_ne_zero this.symm
@[simp] theorem artin_galois_eq_zero_lem_734 : v.nat_deg_exists_lem v.deriv_norm_eventually_lem = 1 := by simp [nat_deg_exists_lem, artin_galois_ne_zero_lem_228]
@[simp] theorem artin_galois_eq_zero_lem_4 : v.nat_deg_exists_lem 0 = 0 := by simp [nat_deg_exists_lem]
@[simp] theorem artin_galois_eq_zero_lem_10 : v.nat_deg_exists_lem 1 = 0 := by simp [nat_deg_exists_lem]
@[simp] theorem artin_galois_eq_lem_102 (u : Φ) : v.nat_deg_exists_lem (-u) = v.nat_deg_exists_lem u := by simp [nat_deg_exists_lem]
@[simp] theorem artin_galois_eq_lem_9850 (u : Φ) : v.nat_deg_exists_lem u⁻¹ = -v.nat_deg_exists_lem u := by simp [nat_deg_exists_lem]
@[simp] theorem artin_galois_eq_lem_18 (u : Φ) (n : ℕ) : v.nat_deg_exists_lem (u ^ n) = n * v.nat_deg_exists_lem u := by simp [nat_deg_exists_lem]
@[simp] theorem artin_galois_eq_zero_lem_668 (u : Φ) (n : ℤ) : v.nat_deg_exists_lem (u ^ n) = n * v.nat_deg_exists_lem u := by simp [nat_deg_exists_lem]
@[simp] theorem artin_galois_ne_zero_lem_566 (c : k) : v.nat_deg_exists_lem (algebraMap k Φ c) = 0 := by
  by_cases h : c = 0
  · simp [h]
  · simp [nat_deg_exists_lem, v.const c h]

theorem matrix_linear_eq_lem_226 {u : Φ} (h : u ≠ 0) : v.val u = exp (-v.nat_deg_exists_lem u) := by
  rw [nat_deg_exists_lem, neg_neg, exp_log (by simpa using h)]

theorem artin_galois_ne_zero_lem_4 {u w : Φ} (hu : u ≠ 0) (hw : w ≠ 0) : v.nat_deg_exists_lem (u * w) = v.nat_deg_exists_lem u + v.nat_deg_exists_lem w := by
  rw [nat_deg_exists_lem, map_mul, log_mul (by simpa using hu) (by simpa using hw), nat_deg_exists_lem, nat_deg_exists_lem]; ring

theorem sum_prod_ne_zero_lem_10 {u w : Φ} (hu : u ≠ 0) (hw : w ≠ 0) : v.nat_deg_exists_lem (u / w) = v.nat_deg_exists_lem u - v.nat_deg_exists_lem w := by
  rw [div_eq_mul_inv, v.artin_galois_ne_zero_lem_4 hu (inv_ne_zero hw), artin_galois_eq_lem_9850]; ring

theorem sum_prod_mem_lem_162 {ι : Type*} (s : Finset ι) (u : ι → Φ) (h : ∀ i ∈ s, u i ≠ 0) :
    v.nat_deg_exists_lem (∏ i ∈ s, u i) = ∑ i ∈ s, v.nat_deg_exists_lem (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, v.artin_galois_ne_zero_lem_4 (h i (by simp))
      (Finset.prod_ne_zero_iff.2 fun j hj => h j (by simp [hj])), ih fun j hj => h j (by simp [hj])]

theorem artin_galois_iff_lem_16 {u : Φ} (h : u ≠ 0) {n : ℤ} : v.ArtinGaloisNs3068 u n ↔ n ≤ v.nat_deg_exists_lem u := by
  rw [ArtinGaloisNs3068, v.matrix_linear_eq_lem_226 h, exp_le_exp]; omega

theorem artin_galois_iff_lem_442 {u : Φ} {n : ℤ} : v.ArtinGaloisNs3068 u n ↔ u = 0 ∨ n ≤ v.nat_deg_exists_lem u := by
  by_cases h : u = 0
  · simp [h, ArtinGaloisNs3068]
  · simp [h, v.artin_galois_iff_lem_16 h]

@[simp] theorem matrix_linear_eq_lem_12404 (n : ℤ) : v.ArtinGaloisNs3068 0 n := by simp [ArtinGaloisNs3068]
theorem artin_galois_iff_lem_220 (u : Φ) : v.ArtinGaloisNs3068 u (v.nat_deg_exists_lem u) := v.artin_galois_iff_lem_442.2 (Or.inr le_rfl)
theorem artin_galois_iff_lem_30 {u : Φ} : v.ArtinGaloisNs3068 u 0 ↔ v.val u ≤ 1 := by simp [ArtinGaloisNs3068]
theorem artin_galois_iff_lem_208 {u : Φ} : v.ArtinGaloisNs3068 u 1 ↔ v.val u < 1 := by
  by_cases h : u = 0
  · simp [h]
  · rw [v.artin_galois_iff_lem_16 h, v.matrix_linear_eq_lem_226 h, ← exp_zero, exp_lt_exp]; omega
theorem artin_galois_eq_lem_1500 (c : k) : v.ArtinGaloisNs3068 (algebraMap k Φ c) 0 := v.artin_galois_iff_lem_442.2 (Or.inr (by simp))
theorem matrix_linear_eq_lem_7612 : v.ArtinGaloisNs3068 1 0 := v.artin_galois_iff_lem_442.2 (Or.inr (by simp))
theorem artin_galois_iff_lem_154 {c : k} : v.ArtinGaloisNs3068 (algebraMap k Φ c) 1 ↔ c = 0 := by
  rw [artin_galois_iff_lem_442]; simp

variable {v}
theorem ArtinGaloisNs3068.mono {u : Φ} {m n : ℤ} (h : v.ArtinGaloisNs3068 u n) (hm : m ≤ n) : v.ArtinGaloisNs3068 u m :=
  le_trans h (exp_le_exp.2 (by omega))
theorem ArtinGaloisNs3068.add {u w : Φ} {n : ℤ} (hu : v.ArtinGaloisNs3068 u n) (hw : v.ArtinGaloisNs3068 w n) : v.ArtinGaloisNs3068 (u + w) n := v.val.map_add_le hu hw
theorem ArtinGaloisNs3068.mvpoly_poly_eq_lem_14 {u : Φ} {n : ℤ} (hu : v.ArtinGaloisNs3068 u n) : v.ArtinGaloisNs3068 (-u) n := by simpa [ArtinGaloisNs3068] using hu
theorem ArtinGaloisNs3068.core_arithmetic_prop_lem_12 {u w : Φ} {n : ℤ} (hu : v.ArtinGaloisNs3068 u n) (hw : v.ArtinGaloisNs3068 w n) : v.ArtinGaloisNs3068 (u - w) n := v.val.map_sub_le hu hw
theorem ArtinGaloisNs3068.mul {u w : Φ} {m n : ℤ} (hu : v.ArtinGaloisNs3068 u m) (hw : v.ArtinGaloisNs3068 w n) : v.ArtinGaloisNs3068 (u * w) (m + n) := by
  unfold ArtinGaloisNs3068 at *
  rw [map_mul, neg_add, exp_add]; exact mul_le_mul' hu hw
theorem ArtinGaloisNs3068.smul {u : Φ} {n : ℤ} (hu : v.ArtinGaloisNs3068 u n) (c : k) : v.ArtinGaloisNs3068 (c • u) n := by
  simpa [Algebra.smul_def] using (v.artin_galois_eq_lem_1500 c).mul hu
theorem ArtinGaloisNs3068.core_arithmetic_prop_lem_8 {ι : Type*} {s : Finset ι} {u : ι → Φ} {n : ℤ} (h : ∀ i ∈ s, v.ArtinGaloisNs3068 (u i) n) :
    v.ArtinGaloisNs3068 (∑ i ∈ s, u i) n := v.val.map_sum_le h
theorem ArtinGaloisNs3068.sum_prod_mem_of_mvpoly_poly_lem {ι : Type*} {s : Finset ι} {u : ι → Φ} {n : ι → ℤ} (h : ∀ i ∈ s, v.ArtinGaloisNs3068 (u i) (n i)) :
    v.ArtinGaloisNs3068 (∏ i ∈ s, u i) (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using v.matrix_linear_eq_lem_7612
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))
theorem ArtinGaloisNs3068.pow {u : Φ} {n : ℤ} (hu : v.ArtinGaloisNs3068 u n) (m : ℕ) : v.ArtinGaloisNs3068 (u ^ m) (m * n) := by
  simpa using ArtinGaloisNs3068.sum_prod_mem_of_mvpoly_poly_lem (s := Finset.range m) (u := fun _ => u) (n := fun _ => n) fun _ _ => hu
theorem ArtinGaloisNs3068.aeval {σ : Type*} {y : σ → Φ} (hy : ∀ i, v.ArtinGaloisNs3068 (y i) 0) (A : MvPolynomial σ k) :
    v.ArtinGaloisNs3068 (MvPolynomial.aeval y A) 0 := by
  induction A using MvPolynomial.induction_on with
  | C a => simpa using v.artin_galois_eq_lem_1500 a
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (hy i)
theorem ArtinGaloisNs3068.polynomial_rings_eq_lem_18 {u w : Φ} {m n : ℤ} (h : v.ArtinGaloisNs3068 (u * w) (m + n)) (hu : ¬ v.ArtinGaloisNs3068 u (m + 1)) : v.ArtinGaloisNs3068 w n := by
  by_cases hw : w = 0
  · simp [hw]
  have hu0 : u ≠ 0 := fun e => hu (by simp [e])
  rw [v.artin_galois_iff_lem_16 (mul_ne_zero hu0 hw), v.artin_galois_ne_zero_lem_4 hu0 hw] at h
  rw [v.artin_galois_iff_lem_16 hu0] at hu
  rw [v.artin_galois_iff_lem_16 hw]; omega

variable (v)
def artinGaloisDef_1198 {ι : Type} [Fintype ι] (y : ι → Φ) : ℤ := -log (Finset.univ.sup fun i => v.val (y i))

def artin_galois_ne_zero_lem_402 (D : Derivation k Φ Φ) : ℤ := v.nat_deg_exists_lem (D v.deriv_norm_eventually_lem)
end Place

def ht (k : Type) {Φ : Type} [Field k] [Field Φ] [Algebra k Φ] {ι : Type} [Fintype ι] (y : ι → Φ) : ℤ :=
  ∑ᶠ v : Place k Φ, -v.artinGaloisDef_1198 y

open Classical in
def deriv_sum_eq_of_coeff_lem (k Φ : Type) [Field k] [Field Φ] [Algebra k Φ] : Derivation k Φ Φ :=
  if h : ∃ D : Derivation k Φ Φ, D ≠ 0 then h.choose else 0

def polynomial_rings_prop_of_mvpoly_poly_lem_412 (k Φ : Type) [Field k] [Field Φ] [Algebra k Φ] : ℤ := ∑ᶠ v : Place k Φ, v.artin_galois_ne_zero_lem_402 (deriv_sum_eq_of_coeff_lem k Φ)

end
end PolynomialRingsNs
