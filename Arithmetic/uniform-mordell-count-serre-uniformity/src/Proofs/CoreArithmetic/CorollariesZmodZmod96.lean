module
public import Proofs.AbelianHeights.CorollariesCoreArithmeticNs1998

@[expose] public section

namespace Corollaries

open Complex Finset Matrix Real

namespace CoreArithmeticNs1998

def zmodZmodDef_96 (a : ZMod 3) : ℤ := ![0, 1, -1] a

def zmodZmodDef_174 (u : Fin 3 → ZMod 3) : ℤ :=
  if u 0 + u 1 + u 2 = 0 ∧ u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 2 then zmodZmodDef_96 (u 0 - u 1) else 0

def zmodZmodDef_16 (a : ZMod 8) : ℤ := ![0, 1, 0, -1, 0, -1, 0, 1] a

def zmodZmodDef_210 (a : ZMod 8) : ℤ := ![0, 1, 0, -1, 0, 1, 0, -1] a

def zmodZmodDef_148 (c : ZMod 8) : ℤ := ![1, 0, 1, 0, -1, 0, -1, 0] c

def zmodZmodDef_184 (a : ZMod 8) : ZMod 16 := ![0, 1, 4, 9, 0, 9, 4, 1] a

def zmodZmodDef_208 (a b c : ZMod 8) : ℤ :=
  zmodZmodDef_16 a * if c = 0 ∨ c = 4 then zmodZmodDef_148 c else zmodZmodDef_210 a * zmodZmodDef_210 b * zmodZmodDef_148 c

def zmodZmodDef_202 (n : ℕ) (w : Fin 3 → ZMod 8) : ℤ :=
  if 4 * (w 0 + w 1 + w 2) = 0 ∧
      zmodZmodDef_184 (w 0) + zmodZmodDef_184 (w 1) + zmodZmodDef_184 (w 2) = 2 * (n : ZMod 16) then
    if 4 * w 2 = 0 then zmodZmodDef_208 (w 0) (w 1) (w 2)
    else if 4 * w 0 = 0 then zmodZmodDef_208 (w 1) (w 2) (w 0) else zmodZmodDef_208 (w 2) (w 0) (w 1)
  else 0

def zmodDef_44 (n : ℕ) (v : Fin 3 → ℤ) : ℤ :=
  zmodZmodDef_174 (fun i => (v i : ZMod 3)) * zmodZmodDef_202 n (fun i => (v i : ZMod 8))

def core_arithmetic_exists_lem_20 (c : Fin 6) (a : ZMod 8) : ℤ :=
  ![![0, 1, 0, -1, 0, -1, 0, 1], ![0, 1, 0, 1, 0, -1, 0, -1], ![0, 1, 0, -1, 0, 1, 0, -1],
    ![0, 1, 0, 1, 0, 1, 0, 1], ![1, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 1, 0, 0, 0, -1, 0]] c a

def zmodDef_168 : Fin 6 → Fin 6 := ![0, 1, 5, 4, 3, 2]

def wittMatrixDef_8 : Fin 6 → ZMod 8 := ![1, 1, 2, 0, 1, 1]

def artinGaloisDef_1072 (n : ℕ) (j : Fin 6) (i : Fin 3) : Fin 6 :=
  if n = 1 ∨ n = 13 then ![![4, 0, 3], ![4, 3, 0], ![3, 4, 0], ![0, 4, 3], ![0, 3, 4], ![3, 0, 4]] j i
  else ![![5, 1, 2], ![5, 2, 1], ![2, 5, 1], ![1, 5, 2], ![1, 2, 5], ![2, 1, 5]] j i

def coreArithmeticDef_912 (n : ℕ) (j : Fin 6) : ℤ := if (n = 7 ∨ n = 13) ∧ j.val % 2 = 1 then -1 else 1

def coreArithmeticDef_1130 (n : ℕ) : ℤ := if n = 1 ∨ n = 19 then 1 else -1

theorem witt_subspace_prop_lem_898 {α : Type*} (w : Fin 3 → α) : ![w 0, w 1, w 2] = w := by
  ext i; fin_cases i <;> rfl

theorem core_arithmetic_eq_zero_of_zmod_lem_4 (a b c : ZMod 3) :
    zmodZmodDef_174 ![a, b, c] ^ 2 = if a + b + c = 0 ∧ a ^ 2 + b ^ 2 + c ^ 2 = 2 then 1 else 0 := by
  revert a b c; decide +kernel

theorem zmod_eq_zero_lem_86 {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (a b c : ZMod 8) :
    zmodZmodDef_202 n ![a, b, c] ^ 2 = if 4 * (a + b + c) = 0 ∧
      zmodZmodDef_184 a + zmodZmodDef_184 b + zmodZmodDef_184 c = 2 * (n : ZMod 16) then 1 else 0 := by
  revert a b c; rcases hn with rfl | rfl | rfl | rfl <;> decide +kernel

theorem zmod_eq_lem_826 (r : ZMod 16) : zmodZmodDef_184 (r.val : ZMod 8) = r ^ 2 := by
  revert r; decide +kernel

theorem zmod_eq_lem_30 (z : ℤ) : zmodZmodDef_184 (z : ZMod 8) = ((z ^ 2 : ℤ) : ZMod 16) := by
  have h : (((z : ZMod 16).cast : ZMod 8)) = (z : ZMod 8) := ZMod.cast_intCast (by norm_num) z
  rw [ZMod.cast_eq_val] at h
  rw [← h, zmod_eq_lem_826]; push_cast; rfl

theorem sum_prod_eq_of_zmod_lem_2 {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (a b c : ZMod 8) :
    2 * zmodZmodDef_202 n ![a, b, c] = ∑ j, coreArithmeticDef_912 n j * ∏ i, core_arithmetic_exists_lem_20 (artinGaloisDef_1072 n j i) (![a, b, c] i) := by
  revert a b c; rcases hn with rfl | rfl | rfl | rfl <;> decide +kernel

theorem sum_prod_eq_of_zmod_lem {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (a b c : ZMod 8) :
    ∑ j, coreArithmeticDef_912 n j * ∏ i, core_arithmetic_exists_lem_20 (zmodDef_168 (artinGaloisDef_1072 n j i)) (![a, b, c] i) =
      2 * coreArithmeticDef_1130 n * zmodZmodDef_202 n ![a, b, c] := by
  revert a b c; rcases hn with rfl | rfl | rfl | rfl <;> decide +kernel

theorem sum_mem_of_zmod_lem_8 (c : Fin 6) (s x : ZMod 8) (hs : s ^ 2 = 1) (k : ZMod 8) :
    (∑ a ∈ univ.filter (fun a => s * x * a = k + 4), core_arithmetic_exists_lem_20 c a) -
        core_arithmetic_exists_lem_20 (zmodDef_168 c) x * ∑ a ∈ univ.filter (fun a => s * wittMatrixDef_8 c * a = k + 4), core_arithmetic_exists_lem_20 c a =
      (∑ a ∈ univ.filter (fun a => s * x * a = k), core_arithmetic_exists_lem_20 c a) -
        core_arithmetic_exists_lem_20 (zmodDef_168 c) x * ∑ a ∈ univ.filter (fun a => s * wittMatrixDef_8 c * a = k), core_arithmetic_exists_lem_20 c a := by
  revert c s x k; decide +kernel

theorem sum_zmod_eq_zero_lem_6 (t a b c : ZMod 3) (ht : t ≠ 0) (k : ZMod 3) :
    (∑ u ∈ univ.filter (fun u : ZMod 3 × ZMod 3 × ZMod 3 => t * (a * u.1 + b * u.2.1 + c * u.2.2) = k),
        zmodZmodDef_174 ![u.1, u.2.1, u.2.2]) - zmodZmodDef_174 ![a, b, c] *
        ∑ u ∈ univ.filter (fun u : ZMod 3 × ZMod 3 × ZMod 3 => t * (2 * u.1 + 1 * u.2.1 + 0 * u.2.2) = k),
          zmodZmodDef_174 ![u.1, u.2.1, u.2.2] =
      (∑ u ∈ univ.filter (fun u : ZMod 3 × ZMod 3 × ZMod 3 => t * (a * u.1 + b * u.2.1 + c * u.2.2) = 0),
        zmodZmodDef_174 ![u.1, u.2.1, u.2.2]) - zmodZmodDef_174 ![a, b, c] *
        ∑ u ∈ univ.filter (fun u : ZMod 3 × ZMod 3 × ZMod 3 => t * (2 * u.1 + 1 * u.2.1 + 0 * u.2.2) = 0),
          zmodZmodDef_174 ![u.1, u.2.1, u.2.2] := by
  revert t a b c k; decide +kernel

theorem zmod_eq_lem_766 : ∀ a b : Fin 24, ((a : ℕ) : ZMod 3) = ((b : ℕ) : ZMod 3) →
    ((a : ℕ) : ZMod 8) = ((b : ℕ) : ZMod 8) → a = b := by
  decide +kernel

theorem zmod_eq_zero_lem_52 (n : ℕ) (v w : Fin 3 → ℤ) : zmodDef_44 n (v + 24 • w) = zmodDef_44 n v := by
  have h3 : (24 : ZMod 3) = 0 := by decide
  have h_dvd_hyp_98 : (24 : ZMod 8) = 0 := by decide
  simp [zmodDef_44, h3, h_dvd_hyp_98]

theorem sum_dvd_lem_2 {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (v : Fin 3 → ℤ) :
    zmodDef_44 n v ^ 2 = if (6 : ℤ) ∣ ∑ i, v i ∧ v ⬝ᵥ v ≡ 2 * n [ZMOD 48] then 1 else 0 := by
  have matrix_linear_eq_lem_9940 : zmodZmodDef_174 (fun i => (v i : ZMod 3)) ^ 2 = _ := core_arithmetic_eq_zero_of_zmod_lem_4 (v 0) (v 1) (v 2)
  have witt_subspace_eq_lem_2668 : zmodZmodDef_202 n (fun i => (v i : ZMod 8)) ^ 2 = _ := zmod_eq_zero_lem_86 hn (v 0) (v 1) (v 2)
  have core_arithmetic_le_lem_4728 := ZMod.intCast_eq_intCast_iff' (v 0 + v 1 + v 2) 0 3
  have core_arithmetic_le_lem_2850 := ZMod.intCast_eq_intCast_iff' (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) 2 3
  have core_arithmetic_le_lem_3670 := ZMod.intCast_eq_intCast_iff' (4 * (v 0 + v 1 + v 2)) 0 8
  have core_arithmetic_le_lem_3792 := ZMod.intCast_eq_intCast_iff' (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) (2 * n) 16
  push_cast at core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792
  rw [zmodDef_44, mul_pow, matrix_linear_eq_lem_9940, witt_subspace_eq_lem_2668, zmod_eq_lem_30, zmod_eq_lem_30, zmod_eq_lem_30]
  push_cast
  simp only [core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792]
  have hq : v ⬝ᵥ v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by simp [dotProduct, Fin.sum_univ_three, sq]
  rw [hq, Fin.sum_univ_three]
  unfold Int.ModEq
  generalize v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = q
  generalize v 0 + v 1 + v 2 = s
  rcases hn with rfl | rfl | rfl | rfl <;> split_ifs <;> omega

theorem sum_dvd_lem_22 {ι : Type*} [Fintype ι] {m : ℕ} [NeZero m] (f : ι → ℤ) (e : ι → ZMod m) :
    ∑ i, (f i : ℂ) * ZMod.stdAddChar (e i) =
      ∑ k, ((∑ i ∈ univ.filter (fun i => e i = k), f i : ℤ) : ℂ) * ZMod.stdAddChar k := by
  rw [← Finset.sum_fiberwise univ e]
  refine sum_congr rfl fun k _ => ?_
  push_cast
  rw [sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]

theorem sum_zmod_eq_zero_lem_12 (d : ZMod 8 → ℤ) (hd : ∀ k, d (k + 4) = d k) :
    ∑ k, (d k : ℂ) * ZMod.stdAddChar k = 0 := by
  have h4 : (ZMod.stdAddChar (4 : ZMod 8) : ℂ) = -1 := by
    rw [ZMod.stdAddChar_apply, show (4 : ZMod 8) = ((4 : ℤ) : ZMod 8) by norm_num, ZMod.toCircle_intCast,
      show 2 * (π : ℂ) * I * ((4 : ℤ) : ℂ) / ((8 : ℕ) : ℂ) = π * I by push_cast; ring]
    exact Complex.exp_pi_mul_I
  have h := Fintype.sum_equiv (Equiv.addRight (4 : ZMod 8))
    (fun k => (d (k + 4) : ℂ) * ZMod.stdAddChar (k + 4)) (fun k => (d k : ℂ) * ZMod.stdAddChar k)
    (fun _ => by simp only [Equiv.coe_addRight])
  simp only [hd, AddChar.map_add_eq_mul, h4, mul_neg, mul_one, sum_neg_distrib] at h
  linear_combination -h / 2

theorem sum_zmod_eq_zero_lem_8 (d : ZMod 3 → ℤ) (hd : ∀ k, d k = d 0) :
    ∑ k, (d k : ℂ) * ZMod.stdAddChar k = 0 := by
  have h := AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar 3 one_ne_zero)
  simp only [AddChar.mulShift_apply, one_mul] at h
  rw [sum_congr rfl fun k _ => by rw [hd k], ← mul_sum, h, mul_zero]

theorem sum_zmod_eq_lem_4 {ι : Type*} [Fintype ι] (f f' : ι → ℤ) (e e' : ι → ZMod 8) (m : ℤ)
    (h : ∀ k, (∑ i ∈ univ.filter (fun i => e i = k + 4), f i) -
        m * ∑ i ∈ univ.filter (fun i => e' i = k + 4), f' i =
      (∑ i ∈ univ.filter (fun i => e i = k), f i) - m * ∑ i ∈ univ.filter (fun i => e' i = k), f' i) :
    ∑ i, (f i : ℂ) * ZMod.stdAddChar (e i) = m * ∑ i, (f' i : ℂ) * ZMod.stdAddChar (e' i) := by
  rw [← sub_eq_zero, sum_dvd_lem_22 f e, sum_dvd_lem_22 f' e', mul_sum, ← sum_sub_distrib]
  convert sum_zmod_eq_zero_lem_12 (fun k => (∑ i ∈ univ.filter (fun i => e i = k), f i) -
    m * ∑ i ∈ univ.filter (fun i => e' i = k), f' i) h using 2 with k
  push_cast; ring

theorem sum_zmod_eq_lem_34 {ι : Type*} [Fintype ι] (f f' : ι → ℤ) (e e' : ι → ZMod 3) (m : ℤ)
    (h : ∀ k, (∑ i ∈ univ.filter (fun i => e i = k), f i) -
        m * ∑ i ∈ univ.filter (fun i => e' i = k), f' i =
      (∑ i ∈ univ.filter (fun i => e i = 0), f i) - m * ∑ i ∈ univ.filter (fun i => e' i = 0), f' i) :
    ∑ i, (f i : ℂ) * ZMod.stdAddChar (e i) = m * ∑ i, (f' i : ℂ) * ZMod.stdAddChar (e' i) := by
  rw [← sub_eq_zero, sum_dvd_lem_22 f e, sum_dvd_lem_22 f' e', mul_sum, ← sum_sub_distrib]
  convert sum_zmod_eq_zero_lem_8 (fun k => (∑ i ∈ univ.filter (fun i => e i = k), f i) -
    m * ∑ i ∈ univ.filter (fun i => e' i = k), f' i) h using 2 with k
  push_cast; ring

theorem core_arithmetic_prop_of_sum_lem_138 {α M : Type*} [Fintype α] [AddCommMonoid M] (F : (Fin 3 → α) → M) :
    ∑ u, F u = ∑ p : α × α × α, F ![p.1, p.2.1, p.2.2] :=
  Fintype.sum_equiv ⟨fun u => (u 0, u 1, u 2), fun p => ![p.1, p.2.1, p.2.2], fun u => witt_subspace_prop_lem_898 u,
    fun _ => rfl⟩ _ _ fun u => congrArg F (witt_subspace_prop_lem_898 u).symm

noncomputable def sumZmodZmodDef_28 (t : ZMod 3) : ℂ :=
  ∑ u : Fin 3 → ZMod 3, (zmodZmodDef_174 u : ℂ) * ZMod.stdAddChar (t * (![2, 1, 0] ⬝ᵥ u))

theorem zmod_eq_of_sum_lem_4 (t : ZMod 3) (ht : t ≠ 0) (x : Fin 3 → ZMod 3) :
    ∑ u : Fin 3 → ZMod 3, (zmodZmodDef_174 u : ℂ) * ZMod.stdAddChar (t * (x ⬝ᵥ u)) =
      zmodZmodDef_174 x * sumZmodZmodDef_28 t := by
  have key := sum_zmod_eq_lem_34 (fun u : ZMod 3 × ZMod 3 × ZMod 3 => zmodZmodDef_174 ![u.1, u.2.1, u.2.2])
    (fun u => zmodZmodDef_174 ![u.1, u.2.1, u.2.2]) (fun u => t * (x 0 * u.1 + x 1 * u.2.1 + x 2 * u.2.2))
    (fun u => t * (2 * u.1 + 1 * u.2.1 + 0 * u.2.2)) (zmodZmodDef_174 ![x 0, x 1, x 2])
    (sum_zmod_eq_zero_lem_6 t (x 0) (x 1) (x 2) ht)
  rw [witt_subspace_prop_lem_898] at key
  rw [sumZmodZmodDef_28, core_arithmetic_prop_of_sum_lem_138, core_arithmetic_prop_of_sum_lem_138]
  convert key using 4 <;> simp [dotProduct, Fin.sum_univ_three]

noncomputable def sumZmodZmodDef_4 (c : Fin 6) (s : ZMod 8) : ℂ :=
  ∑ a, (core_arithmetic_exists_lem_20 c a : ℂ) * ZMod.stdAddChar (s * wittMatrixDef_8 c * a)

theorem sum_zmod_eq_lem_48 (c : Fin 6) (s : ZMod 8) (hs : s ^ 2 = 1) (x : ZMod 8) :
    ∑ a, (core_arithmetic_exists_lem_20 c a : ℂ) * ZMod.stdAddChar (s * x * a) = core_arithmetic_exists_lem_20 (zmodDef_168 c) x * sumZmodZmodDef_4 c s :=
  sum_zmod_eq_lem_4 (core_arithmetic_exists_lem_20 c) (core_arithmetic_exists_lem_20 c) (fun a => s * x * a) (fun a => s * wittMatrixDef_8 c * a)
    (core_arithmetic_exists_lem_20 (zmodDef_168 c) x) (sum_mem_of_zmod_lem_8 c s x hs)

theorem sum_prod_zmod_eq_lem (s : ZMod 8) (x : Fin 3 → ZMod 8) (f : Fin 3 → ZMod 8 → ℤ) :
    ∑ w : Fin 3 → ZMod 8, (∏ i, (f i (w i) : ℂ)) * ZMod.stdAddChar (s * (x ⬝ᵥ w)) =
      ∏ i, ∑ a, (f i a : ℂ) * ZMod.stdAddChar (s * x i * a) := by
  rw [prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun w _ => ?_
  simp only [dotProduct, Fin.sum_univ_three, Fin.prod_univ_three, mul_add, mul_assoc,
    AddChar.map_add_eq_mul]
  ring

theorem combinatorics_graph_eq_lem_2710 {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (s : ZMod 8) (j : Fin 6) :
    ∏ i, sumZmodZmodDef_4 (artinGaloisDef_1072 n j i) s = ∏ i, sumZmodZmodDef_4 (artinGaloisDef_1072 n 0 i) s := by
  rcases hn with rfl | rfl | rfl | rfl <;> fin_cases j <;>
    simp [artinGaloisDef_1072, Fin.prod_univ_three, mul_comm, mul_left_comm, mul_assoc]

theorem prod_zmod_eq_of_sum_lem {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (s : ZMod 8) (hs : s ^ 2 = 1)
    (x : Fin 3 → ZMod 8) :
    ∑ w : Fin 3 → ZMod 8, (zmodZmodDef_202 n w : ℂ) * ZMod.stdAddChar (s * (x ⬝ᵥ w)) =
      zmodZmodDef_202 n x * (coreArithmeticDef_1130 n * ∏ i, sumZmodZmodDef_4 (artinGaloisDef_1072 n 0 i) s) := by
  have hB : ∀ w : Fin 3 → ZMod 8, (zmodZmodDef_202 n w : ℂ) =
      ∑ j, (coreArithmeticDef_912 n j : ℂ) / 2 * ∏ i, (core_arithmetic_exists_lem_20 (artinGaloisDef_1072 n j i) (w i) : ℂ) := by
    intro w
    have h := sum_prod_eq_of_zmod_lem_2 hn (w 0) (w 1) (w 2)
    rw [witt_subspace_prop_lem_898] at h
    have h' := congrArg (fun z : ℤ => (z : ℂ)) h
    push_cast at h'
    have e : ∑ j, (coreArithmeticDef_912 n j : ℂ) / 2 * ∏ i, (core_arithmetic_exists_lem_20 (artinGaloisDef_1072 n j i) (w i) : ℂ) =
        (∑ j, (coreArithmeticDef_912 n j : ℂ) * ∏ i, (core_arithmetic_exists_lem_20 (artinGaloisDef_1072 n j i) (w i) : ℂ)) / 2 := by
      rw [sum_div]
      exact sum_congr rfl fun j _ => by ring
    rw [e, ← h']
    ring
  have step : ∀ j, ∑ w : Fin 3 → ZMod 8, (∏ i, (core_arithmetic_exists_lem_20 (artinGaloisDef_1072 n j i) (w i) : ℂ)) *
      ZMod.stdAddChar (s * (x ⬝ᵥ w)) =
        (∏ i, (core_arithmetic_exists_lem_20 (zmodDef_168 (artinGaloisDef_1072 n j i)) (x i) : ℂ)) * ∏ i, sumZmodZmodDef_4 (artinGaloisDef_1072 n 0 i) s := by
    intro j
    rw [sum_prod_zmod_eq_lem]
    simp only [sum_zmod_eq_lem_48 _ s hs]
    rw [prod_mul_distrib, combinatorics_graph_eq_lem_2710 hn]
  have h := sum_prod_eq_of_zmod_lem hn (x 0) (x 1) (x 2)
  rw [witt_subspace_prop_lem_898] at h
  have h' := congrArg (fun z : ℤ => (z : ℂ)) h
  push_cast at h'
  calc ∑ w : Fin 3 → ZMod 8, (zmodZmodDef_202 n w : ℂ) * ZMod.stdAddChar (s * (x ⬝ᵥ w))
      = ∑ w : Fin 3 → ZMod 8, ∑ j, (coreArithmeticDef_912 n j : ℂ) / 2 *
          ((∏ i, (core_arithmetic_exists_lem_20 (artinGaloisDef_1072 n j i) (w i) : ℂ)) * ZMod.stdAddChar (s * (x ⬝ᵥ w))) := by
        refine sum_congr rfl fun w _ => ?_
        rw [hB w, sum_mul]
        exact sum_congr rfl fun j _ => by ring
    _ = ∑ j, (coreArithmeticDef_912 n j : ℂ) / 2 * ((∏ i, (core_arithmetic_exists_lem_20 (zmodDef_168 (artinGaloisDef_1072 n j i)) (x i) : ℂ)) *
          ∏ i, sumZmodZmodDef_4 (artinGaloisDef_1072 n 0 i) s) := by
        rw [sum_comm]
        exact sum_congr rfl fun j _ => by rw [← mul_sum, step]
    _ = (∑ j, (coreArithmeticDef_912 n j : ℂ) * ∏ i, (core_arithmetic_exists_lem_20 (zmodDef_168 (artinGaloisDef_1072 n j i)) (x i) : ℂ)) *
          (∏ i, sumZmodZmodDef_4 (artinGaloisDef_1072 n 0 i) s) / 2 := by
        rw [sum_mul, sum_div]
        exact sum_congr rfl fun j _ => by ring
    _ = zmodZmodDef_202 n x * (coreArithmeticDef_1130 n * ∏ i, sumZmodZmodDef_4 (artinGaloisDef_1072 n 0 i) s) := by
        rw [h']
        ring

theorem zmod_eq_lem_1130 (t D : ℤ) :
    Complex.exp (-2 * π * I * t * D / 24) =
      ZMod.stdAddChar ((t * D : ℤ) : ZMod 3) * ZMod.stdAddChar ((-3 * t * D : ℤ) : ZMod 8) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ZMod.toCircle_intCast, ZMod.toCircle_intCast,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

def IsMvpolyPolyValLePred2 (y : Fin 3 → Fin 24) : (Fin 3 → ZMod 3) × (Fin 3 → ZMod 8) :=
  (fun i => ((y i : ℕ) : ZMod 3), fun i => ((y i : ℕ) : ZMod 8))

theorem coprime_bij_card_exists_lem : Function.Bijective IsMvpolyPolyValLePred2 := by
  refine (Fintype.bijective_iff_injective_and_card IsMvpolyPolyValLePred2).2 ⟨fun y y' h => funext fun i => ?_, ?_⟩
  · exact zmod_eq_lem_766 (y i) (y' i) (congrFun (congrArg Prod.fst h) i)
      (congrFun (congrArg Prod.snd h) i)
  · simp [ZMod.card]

theorem core_arithmetic_eq_of_coprime_sum_lem_2 {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (t : ℤ) (ht : IsCoprime t 6) :
    ∃ c : ℂ, ∀ x : Fin 3 → ℤ, ∑ y : Fin 3 → Fin 24, (zmodDef_44 n fun i => ((y i : ℕ) : ℤ) : ℂ) *
      Complex.exp (-2 * π * I * t * (x ⬝ᵥ fun i => ((y i : ℕ) : ℤ) : ℤ) / 24) = c * zmodDef_44 n x := by
  have h3 : (t : ZMod 3) ≠ 0 := fun h => by
    have := ht.isUnit_of_dvd' ((ZMod.intCast_zmod_eq_zero_iff_dvd t 3).1 h) (by norm_num)
    norm_num [Int.isUnit_iff] at this
  have h_dvd_hyp_98 : ((-3 * t : ℤ) : ZMod 8) ^ 2 = 1 := by
    have h2 : ¬ (2 : ℤ) ∣ t := fun h => by
      have := ht.isUnit_of_dvd' h (by norm_num)
      norm_num [Int.isUnit_iff] at this
    have hr : (-3 * t) % 8 = 1 ∨ (-3 * t) % 8 = 3 ∨ (-3 * t) % 8 = 5 ∨ (-3 * t) % 8 = 7 := by omega
    have e := ZMod.intCast_mod (-3 * t) 8
    rw [Nat.cast_ofNat] at e
    rw [← e]
    rcases hr with h | h | h | h <;> rw [h] <;> decide
  refine ⟨sumZmodZmodDef_28 t * (coreArithmeticDef_1130 n * ∏ i, sumZmodZmodDef_4 (artinGaloisDef_1072 n 0 i) ((-3 * t : ℤ) : ZMod 8)),
    fun x => ?_⟩
  have hsplit : ∀ y : Fin 3 → Fin 24, (zmodDef_44 n fun i => ((y i : ℕ) : ℤ) : ℂ) *
      Complex.exp (-2 * π * I * t * (x ⬝ᵥ fun i => ((y i : ℕ) : ℤ) : ℤ) / 24) =
        ((zmodZmodDef_174 (IsMvpolyPolyValLePred2 y).1 : ℂ) *
          ZMod.stdAddChar ((t : ZMod 3) * ((fun i => (x i : ZMod 3)) ⬝ᵥ (IsMvpolyPolyValLePred2 y).1))) *
        ((zmodZmodDef_202 n (IsMvpolyPolyValLePred2 y).2 : ℂ) *
          ZMod.stdAddChar (((-3 * t : ℤ) : ZMod 8) * ((fun i => (x i : ZMod 8)) ⬝ᵥ (IsMvpolyPolyValLePred2 y).2))) := by
    intro y
    rw [zmod_eq_lem_1130]
    simp only [zmodDef_44, IsMvpolyPolyValLePred2, dotProduct, Int.cast_natCast]
    push_cast
    ring
  have hsum := coprime_bij_card_exists_lem.sum_comp (fun p : (Fin 3 → ZMod 3) × (Fin 3 → ZMod 8) =>
    ((zmodZmodDef_174 p.1 : ℂ) * ZMod.stdAddChar ((t : ZMod 3) * ((fun i => (x i : ZMod 3)) ⬝ᵥ p.1))) *
    ((zmodZmodDef_202 n p.2 : ℂ) *
      ZMod.stdAddChar (((-3 * t : ℤ) : ZMod 8) * ((fun i => (x i : ZMod 8)) ⬝ᵥ p.2))))
  rw [sum_congr rfl fun y _ => hsplit y, hsum, Fintype.sum_prod_type]
  dsimp only
  rw [← sum_mul_sum, zmod_eq_of_sum_lem_4 _ h3, prod_zmod_eq_of_sum_lem hn _ h_dvd_hyp_98]
  simp only [zmodDef_44]
  push_cast
  ring

end CoreArithmeticNs1998

open CoreArithmeticNs1998 in
theorem core_arithmetic_eq_lem_18044 : CoreArithmeticNs1998 := fun _ hn =>
  ⟨zmodDef_44 _, sum_dvd_lem_2 hn, zmod_eq_zero_lem_52 _, core_arithmetic_eq_of_coprime_sum_lem_2 hn⟩

end Corollaries
