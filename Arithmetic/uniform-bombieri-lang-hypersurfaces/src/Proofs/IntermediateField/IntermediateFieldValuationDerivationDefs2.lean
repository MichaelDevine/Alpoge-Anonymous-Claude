import Mathlib

namespace AuxNs
open IntermediateField WithZero
noncomputable section

class AuxNs699 (k Φ : Type) [Field k] [Field Φ] [Algebra k Φ] : Prop where
  out : ∃ t : Φ, Transcendental k t ∧ FiniteDimensional k⟮t⟯ Φ

@[ext] structure aux_sym_9762 (k Φ : Type) [Field k] [Field Φ] [Algebra k Φ] where
  val : Valuation Φ ℤᵐ⁰
  surj : Function.Surjective val
  const : ∀ c : k, c ≠ 0 → val (algebraMap k Φ c) = 1

def aux_sym_377 (k : Type) {Φ : Type} [Field k] [Field Φ] [Algebra k Φ] (u : Φ) : ℕ := Module.finrank k⟮u⟯ Φ

def aux_sym_332 {k E L : Type} [Field k] [Field E] [Field L] [Algebra k E] [Algebra k L] (φ : E →ₐ[k] L) : ℕ :=
  Module.finrank φ.fieldRange L

variable {k Φ : Type} [Field k] [Field Φ] [Algebra k Φ]

namespace aux_sym_9762
variable (v : aux_sym_9762 k Φ)

def aux_sym_61 (u : Φ) : ℤ := -log (v.val u)

def aux_sym_10637 (u : Φ) (n : ℤ) : Prop := v.val u ≤ exp (-n)

def aux_sym_4795 : Φ := (v.surj (exp (-1))).choose

theorem exp_eq_lem_36 : v.val v.aux_sym_4795 = exp (-1) := (v.surj (exp (-1))).choose_spec
theorem aux_ne_zero_lem_451 : v.aux_sym_4795 ≠ 0 := fun h => by
  have := v.exp_eq_lem_36
  rw [h, map_zero] at this
  exact exp_ne_zero this.symm
@[simp] theorem aux_eq_lem_12366 : v.aux_sym_61 v.aux_sym_4795 = 1 := by simp [aux_sym_61, exp_eq_lem_36]
@[simp] theorem aux_sym_210 : v.aux_sym_61 0 = 0 := by simp [aux_sym_61]
@[simp] theorem aux_lem_603 : v.aux_sym_61 1 = 0 := by simp [aux_sym_61]
@[simp] theorem aux_sym_285 (u : Φ) : v.aux_sym_61 (-u) = v.aux_sym_61 u := by simp [aux_sym_61]
@[simp] theorem aux_eq_lem_15486 (u : Φ) : v.aux_sym_61 u⁻¹ = -v.aux_sym_61 u := by simp [aux_sym_61]
@[simp] theorem aux_lem_108 (u : Φ) (n : ℕ) : v.aux_sym_61 (u ^ n) = n * v.aux_sym_61 u := by simp [aux_sym_61]
@[simp] theorem aux_eq_lem_11419 (u : Φ) (n : ℤ) : v.aux_sym_61 (u ^ n) = n * v.aux_sym_61 u := by simp [aux_sym_61]
@[simp] theorem alg_hom_eq_zero_lem_20 (c : k) : v.aux_sym_61 (algebraMap k Φ c) = 0 := by
  by_cases h : c = 0
  · simp [h]
  · simp [aux_sym_61, v.const c h]

theorem aux_lem_611 {u : Φ} (h : u ≠ 0) : v.val u = exp (-v.aux_sym_61 u) := by
  rw [aux_sym_61, neg_neg, exp_log (by simpa using h)]

theorem aux_lem_136 {u w : Φ} (hu : u ≠ 0) (hw : w ≠ 0) : v.aux_sym_61 (u * w) = v.aux_sym_61 u + v.aux_sym_61 w := by
  rw [aux_sym_61, map_mul, log_mul (by simpa using hu) (by simpa using hw), aux_sym_61, aux_sym_61]; ring

theorem aux_eq_lem_10546 {u w : Φ} (hu : u ≠ 0) (hw : w ≠ 0) : v.aux_sym_61 (u / w) = v.aux_sym_61 u - v.aux_sym_61 w := by
  rw [div_eq_mul_inv, v.aux_lem_136 hu (inv_ne_zero hw), aux_eq_lem_15486]; ring

theorem prod_of_finset_lem_6 {ι : Type*} (s : Finset ι) (u : ι → Φ) (h : ∀ i ∈ s, u i ≠ 0) :
    v.aux_sym_61 (∏ i ∈ s, u i) = ∑ i ∈ s, v.aux_sym_61 (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, v.aux_lem_136 (h i (by simp))
      (Finset.prod_ne_zero_iff.2 fun j hj => h j (by simp [hj])), ih fun j hj => h j (by simp [hj])]

theorem aux_iff_lem_29 {u : Φ} (h : u ≠ 0) {n : ℤ} : v.aux_sym_10637 u n ↔ n ≤ v.aux_sym_61 u := by
  rw [aux_sym_10637, v.aux_lem_611 h, exp_le_exp]; omega

theorem aux_sym_6017 {u : Φ} {n : ℤ} : v.aux_sym_10637 u n ↔ u = 0 ∨ n ≤ v.aux_sym_61 u := by
  by_cases h : u = 0
  · simp [h, aux_sym_10637]
  · simp [h, v.aux_iff_lem_29 h]

@[simp] theorem aux_sym_9741 (n : ℤ) : v.aux_sym_10637 0 n := by simp [aux_sym_10637]
theorem aux_lem_9524 (u : Φ) : v.aux_sym_10637 u (v.aux_sym_61 u) := v.aux_sym_6017.2 (Or.inr le_rfl)
theorem aux_iff_lem_68 {u : Φ} : v.aux_sym_10637 u 0 ↔ v.val u ≤ 1 := by simp [aux_sym_10637]
theorem aux_iff_lem_631 {u : Φ} : v.aux_sym_10637 u 1 ↔ v.val u < 1 := by
  by_cases h : u = 0
  · simp [h]
  · rw [v.aux_iff_lem_29 h, v.aux_lem_611 h, ← exp_zero, exp_lt_exp]; omega
theorem aux_sym_1816 (c : k) : v.aux_sym_10637 (algebraMap k Φ c) 0 := v.aux_sym_6017.2 (Or.inr (by simp))
theorem aux_sym_6020 : v.aux_sym_10637 1 0 := v.aux_sym_6017.2 (Or.inr (by simp))
theorem alg_hom_iff_lem_12 {c : k} : v.aux_sym_10637 (algebraMap k Φ c) 1 ↔ c = 0 := by
  rw [aux_sym_6017]; simp

variable {v}
theorem aux_sym_10637.mono {u : Φ} {m n : ℤ} (h : v.aux_sym_10637 u n) (hm : m ≤ n) : v.aux_sym_10637 u m :=
  le_trans h (exp_le_exp.2 (by omega))
theorem aux_sym_10637.add {u w : Φ} {n : ℤ} (hu : v.aux_sym_10637 u n) (hw : v.aux_sym_10637 w n) : v.aux_sym_10637 (u + w) n := v.val.map_add_le hu hw
theorem aux_sym_10637.aux_sym_191 {u : Φ} {n : ℤ} (hu : v.aux_sym_10637 u n) : v.aux_sym_10637 (-u) n := by simpa [aux_sym_10637] using hu
theorem aux_sym_10637.aux_sym_60 {u w : Φ} {n : ℤ} (hu : v.aux_sym_10637 u n) (hw : v.aux_sym_10637 w n) : v.aux_sym_10637 (u - w) n := v.val.map_sub_le hu hw
theorem aux_sym_10637.mul {u w : Φ} {m n : ℤ} (hu : v.aux_sym_10637 u m) (hw : v.aux_sym_10637 w n) : v.aux_sym_10637 (u * w) (m + n) := by
  unfold aux_sym_10637 at *
  rw [map_mul, neg_add, exp_add]; exact mul_le_mul' hu hw
theorem aux_sym_10637.smul {u : Φ} {n : ℤ} (hu : v.aux_sym_10637 u n) (c : k) : v.aux_sym_10637 (c • u) n := by
  simpa [Algebra.smul_def] using (v.aux_sym_1816 c).mul hu
theorem aux_sym_10637.aux_sym_39 {ι : Type*} {s : Finset ι} {u : ι → Φ} {n : ℤ} (h : ∀ i ∈ s, v.aux_sym_10637 (u i) n) :
    v.aux_sym_10637 (∑ i ∈ s, u i) n := v.val.map_sum_le h
theorem aux_sym_10637.aux_decl_100 {ι : Type*} {s : Finset ι} {u : ι → Φ} {n : ι → ℤ} (h : ∀ i ∈ s, v.aux_sym_10637 (u i) (n i)) :
    v.aux_sym_10637 (∏ i ∈ s, u i) (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using v.aux_sym_6020
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))
theorem aux_sym_10637.pow {u : Φ} {n : ℤ} (hu : v.aux_sym_10637 u n) (m : ℕ) : v.aux_sym_10637 (u ^ m) (m * n) := by
  simpa using aux_sym_10637.aux_decl_100 (s := Finset.range m) (u := fun _ => u) (n := fun _ => n) fun _ _ => hu
theorem aux_sym_10637.aeval {σ : Type*} {y : σ → Φ} (hy : ∀ i, v.aux_sym_10637 (y i) 0) (A : MvPolynomial σ k) :
    v.aux_sym_10637 (MvPolynomial.aeval y A) 0 := by
  induction A using MvPolynomial.induction_on with
  | C a => simpa using v.aux_sym_1816 a
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (hy i)
theorem aux_sym_10637.aux_lem_43 {u w : Φ} {m n : ℤ} (h : v.aux_sym_10637 (u * w) (m + n)) (hu : ¬ v.aux_sym_10637 u (m + 1)) : v.aux_sym_10637 w n := by
  by_cases hw : w = 0
  · simp [hw]
  have hu0 : u ≠ 0 := fun e => hu (by simp [e])
  rw [v.aux_iff_lem_29 (mul_ne_zero hu0 hw), v.aux_lem_136 hu0 hw] at h
  rw [v.aux_iff_lem_29 hu0] at hu
  rw [v.aux_iff_lem_29 hw]; omega

variable (v)
def aux_decl_853 {ι : Type} [Fintype ι] (y : ι → Φ) : ℤ := -log (Finset.univ.sup fun i => v.val (y i))

def derivation_aux (D : Derivation k Φ Φ) : ℤ := v.aux_sym_61 (D v.aux_sym_4795)
end aux_sym_9762

def ht (k : Type) {Φ : Type} [Field k] [Field Φ] [Algebra k Φ] {ι : Type} [Fintype ι] (y : ι → Φ) : ℤ :=
  ∑ᶠ v : aux_sym_9762 k Φ, -v.aux_decl_853 y

open Classical in
def aux_sym_1508 (k Φ : Type) [Field k] [Field Φ] [Algebra k Φ] : Derivation k Φ Φ :=
  if h : ∃ D : Derivation k Φ Φ, D ≠ 0 then h.choose else 0

def aux_sym_4076 (k Φ : Type) [Field k] [Field Φ] [Algebra k Φ] : ℤ := ∑ᶠ v : aux_sym_9762 k Φ, v.derivation_aux (aux_sym_1508 k Φ)

end
end AuxNs
