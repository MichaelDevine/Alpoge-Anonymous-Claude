module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix8

@[expose] public section

namespace AuxNs3019

open Complex Finset Matrix Real

namespace AuxNs3409

def zmodDef_93 (a : ZMod 3) : ℤ := ![0, 1, -1] a

def zmodDef_185 (u : Fin 3 → ZMod 3) : ℤ :=
  if u 0 + u 1 + u 2 = 0 ∧ u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 2 then zmodDef_93 (u 0 - u 1) else 0

def zmodDef_8 (a : ZMod 8) : ℤ := ![0, 1, 0, -1, 0, -1, 0, 1] a

def zmodDef_227 (a : ZMod 8) : ℤ := ![0, 1, 0, -1, 0, 1, 0, -1] a

def zmodDef_151 (c : ZMod 8) : ℤ := ![1, 0, 1, 0, -1, 0, -1, 0] c

def zmodDef_192 (a : ZMod 8) : ZMod 16 := ![0, 1, 4, 9, 0, 9, 4, 1] a

def zmodDef_223 (a b c : ZMod 8) : ℤ :=
  zmodDef_8 a * if c = 0 ∨ c = 4 then zmodDef_151 c else zmodDef_227 a * zmodDef_227 b * zmodDef_151 c

def zmodDef_218 (n : ℕ) (w : Fin 3 → ZMod 8) : ℤ :=
  if 4 * (w 0 + w 1 + w 2) = 0 ∧
      zmodDef_192 (w 0) + zmodDef_192 (w 1) + zmodDef_192 (w 2) = 2 * (n : ZMod 16) then
    if 4 * w 2 = 0 then zmodDef_223 (w 0) (w 1) (w 2)
    else if 4 * w 0 = 0 then zmodDef_223 (w 1) (w 2) (w 0) else zmodDef_223 (w 2) (w 0) (w 1)
  else 0

def zmodDef_40 (n : ℕ) (v : Fin 3 → ℤ) : ℤ :=
  zmodDef_185 (fun i => (v i : ZMod 3)) * zmodDef_218 n (fun i => (v i : ZMod 8))

def aux_decl_217 (c : Fin 6) (a : ZMod 8) : ℤ :=
  ![![0, 1, 0, -1, 0, -1, 0, 1], ![0, 1, 0, 1, 0, -1, 0, -1], ![0, 1, 0, -1, 0, 1, 0, -1],
    ![0, 1, 0, 1, 0, 1, 0, 1], ![1, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 1, 0, 0, 0, -1, 0]] c a

def auxDef_5595 : Fin 6 → Fin 6 := ![0, 1, 5, 4, 3, 2]

def auxDef_2615 : Fin 6 → ZMod 8 := ![1, 1, 2, 0, 1, 1]

def aux_sym_7203 (n : ℕ) (j : Fin 6) (i : Fin 3) : Fin 6 :=
  if n = 1 ∨ n = 13 then ![![4, 0, 3], ![4, 3, 0], ![3, 4, 0], ![0, 4, 3], ![0, 3, 4], ![3, 0, 4]] j i
  else ![![5, 1, 2], ![5, 2, 1], ![2, 5, 1], ![1, 5, 2], ![1, 2, 5], ![2, 1, 5]] j i

def auxDef_4341 (n : ℕ) (j : Fin 6) : ℤ := if (n = 7 ∨ n = 13) ∧ j.val % 2 = 1 then -1 else 1

def auxDef_5426 (n : ℕ) : ℤ := if n = 1 ∨ n = 19 then 1 else -1

theorem aux_sym_9811 {α : Type*} (w : Fin 3 → α) : ![w 0, w 1, w 2] = w := by
  ext i; fin_cases i <;> rfl

theorem eq_zero_of_zmod_lem_36 (a b c : ZMod 3) :
    zmodDef_185 ![a, b, c] ^ 2 = if a + b + c = 0 ∧ a ^ 2 + b ^ 2 + c ^ 2 = 2 then 1 else 0 := by
  revert a b c; decide +kernel

theorem zmod_eq_zero_lem_10 {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (a b c : ZMod 8) :
    zmodDef_218 n ![a, b, c] ^ 2 = if 4 * (a + b + c) = 0 ∧
      zmodDef_192 a + zmodDef_192 b + zmodDef_192 c = 2 * (n : ZMod 16) then 1 else 0 := by
  revert a b c; rcases hn with rfl | rfl | rfl | rfl <;> decide +kernel

theorem zmod_eq_lem_186 (r : ZMod 16) : zmodDef_192 (r.val : ZMod 8) = r ^ 2 := by
  revert r; decide +kernel

theorem zmod_eq_lem_9 (z : ℤ) : zmodDef_192 (z : ZMod 8) = ((z ^ 2 : ℤ) : ZMod 16) := by
  have h : (((z : ZMod 16).cast : ZMod 8)) = (z : ZMod 8) := ZMod.cast_intCast (by norm_num) z
  rw [ZMod.cast_eq_val] at h
  rw [← h, zmod_eq_lem_186]; push_cast; rfl

theorem sum_prod_eq_of_zmod_lem_2 {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (a b c : ZMod 8) :
    2 * zmodDef_218 n ![a, b, c] = ∑ j, auxDef_4341 n j * ∏ i, aux_decl_217 (aux_sym_7203 n j i) (![a, b, c] i) := by
  revert a b c; rcases hn with rfl | rfl | rfl | rfl <;> decide +kernel

theorem sum_prod_of_zmod_lem {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (a b c : ZMod 8) :
    ∑ j, auxDef_4341 n j * ∏ i, aux_decl_217 (auxDef_5595 (aux_sym_7203 n j i)) (![a, b, c] i) =
      2 * auxDef_5426 n * zmodDef_218 n ![a, b, c] := by
  revert a b c; rcases hn with rfl | rfl | rfl | rfl <;> decide +kernel

theorem sum_eq_of_zmod_lem_5 (c : Fin 6) (s x : ZMod 8) (hs : s ^ 2 = 1) (k : ZMod 8) :
    (∑ a ∈ univ.filter (fun a => s * x * a = k + 4), aux_decl_217 c a) -
        aux_decl_217 (auxDef_5595 c) x * ∑ a ∈ univ.filter (fun a => s * auxDef_2615 c * a = k + 4), aux_decl_217 c a =
      (∑ a ∈ univ.filter (fun a => s * x * a = k), aux_decl_217 c a) -
        aux_decl_217 (auxDef_5595 c) x * ∑ a ∈ univ.filter (fun a => s * auxDef_2615 c * a = k), aux_decl_217 c a := by
  revert c s x k; decide +kernel

theorem zmod_sum_eq_zero_lem_3 (t a b c : ZMod 3) (ht : t ≠ 0) (k : ZMod 3) :
    (∑ u ∈ univ.filter (fun u : ZMod 3 × ZMod 3 × ZMod 3 => t * (a * u.1 + b * u.2.1 + c * u.2.2) = k),
        zmodDef_185 ![u.1, u.2.1, u.2.2]) - zmodDef_185 ![a, b, c] *
        ∑ u ∈ univ.filter (fun u : ZMod 3 × ZMod 3 × ZMod 3 => t * (2 * u.1 + 1 * u.2.1 + 0 * u.2.2) = k),
          zmodDef_185 ![u.1, u.2.1, u.2.2] =
      (∑ u ∈ univ.filter (fun u : ZMod 3 × ZMod 3 × ZMod 3 => t * (a * u.1 + b * u.2.1 + c * u.2.2) = 0),
        zmodDef_185 ![u.1, u.2.1, u.2.2]) - zmodDef_185 ![a, b, c] *
        ∑ u ∈ univ.filter (fun u : ZMod 3 × ZMod 3 × ZMod 3 => t * (2 * u.1 + 1 * u.2.1 + 0 * u.2.2) = 0),
          zmodDef_185 ![u.1, u.2.1, u.2.2] := by
  revert t a b c k; decide +kernel

theorem zmod_eq_lem_174 : ∀ a b : Fin 24, ((a : ℕ) : ZMod 3) = ((b : ℕ) : ZMod 3) →
    ((a : ℕ) : ZMod 8) = ((b : ℕ) : ZMod 8) → a = b := by
  decide +kernel

theorem aux_eq_lem_9170 (n : ℕ) (v w : Fin 3 → ℤ) : zmodDef_40 n (v + 24 • w) = zmodDef_40 n v := by
  have h3 : (24 : ZMod 3) = 0 := by decide
  have h_step_21241 : (24 : ZMod 8) = 0 := by decide
  simp [zmodDef_40, h3, h_step_21241]

theorem sum_eq_lem_44 {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (v : Fin 3 → ℤ) :
    zmodDef_40 n v ^ 2 = if (6 : ℤ) ∣ ∑ i, v i ∧ v ⬝ᵥ v ≡ 2 * n [ZMOD 48] then 1 else 0 := by
  have aux_sym_7858 : zmodDef_185 (fun i => (v i : ZMod 3)) ^ 2 = _ := eq_zero_of_zmod_lem_36 (v 0) (v 1) (v 2)
  have aux_sym_8291 : zmodDef_218 n (fun i => (v i : ZMod 8)) ^ 2 = _ := zmod_eq_zero_lem_10 hn (v 0) (v 1) (v 2)
  have aux_sym_7635 := ZMod.intCast_eq_intCast_iff' (v 0 + v 1 + v 2) 0 3
  have aux_sym_4725 := ZMod.intCast_eq_intCast_iff' (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) 2 3
  have aux_sym_5959 := ZMod.intCast_eq_intCast_iff' (4 * (v 0 + v 1 + v 2)) 0 8
  have aux_sym_6145 := ZMod.intCast_eq_intCast_iff' (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) (2 * n) 16
  push_cast at aux_sym_7635 aux_sym_4725 aux_sym_5959 aux_sym_6145
  rw [zmodDef_40, mul_pow, aux_sym_7858, aux_sym_8291, zmod_eq_lem_9, zmod_eq_lem_9, zmod_eq_lem_9]
  push_cast
  simp only [aux_sym_7635, aux_sym_4725, aux_sym_5959, aux_sym_6145]
  have hq : v ⬝ᵥ v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by simp [dotProduct, Fin.sum_univ_three, sq]
  rw [hq, Fin.sum_univ_three]
  unfold Int.ModEq
  generalize v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = q
  generalize v 0 + v 1 + v 2 = s
  rcases hn with rfl | rfl | rfl | rfl <;> split_ifs <;> omega

theorem complex_sum_eq_lem_70 {ι : Type*} [Fintype ι] {m : ℕ} [NeZero m] (f : ι → ℤ) (e : ι → ZMod m) :
    ∑ i, (f i : ℂ) * ZMod.stdAddChar (e i) =
      ∑ k, ((∑ i ∈ univ.filter (fun i => e i = k), f i : ℤ) : ℂ) * ZMod.stdAddChar k := by
  rw [← Finset.sum_fiberwise univ e]
  refine sum_congr rfl fun k _ => ?_
  push_cast
  rw [sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]

theorem zmod_complex_eq_zero_lem_10 (d : ZMod 8 → ℤ) (hd : ∀ k, d (k + 4) = d k) :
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

theorem zmod_complex_eq_zero_lem_9 (d : ZMod 3 → ℤ) (hd : ∀ k, d k = d 0) :
    ∑ k, (d k : ℂ) * ZMod.stdAddChar k = 0 := by
  have h := AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar 3 one_ne_zero)
  simp only [AddChar.mulShift_apply, one_mul] at h
  rw [sum_congr rfl fun k _ => by rw [hd k], ← mul_sum, h, mul_zero]

theorem zmod_complex_eq_lem_4 {ι : Type*} [Fintype ι] (f f' : ι → ℤ) (e e' : ι → ZMod 8) (m : ℤ)
    (h : ∀ k, (∑ i ∈ univ.filter (fun i => e i = k + 4), f i) -
        m * ∑ i ∈ univ.filter (fun i => e' i = k + 4), f' i =
      (∑ i ∈ univ.filter (fun i => e i = k), f i) - m * ∑ i ∈ univ.filter (fun i => e' i = k), f' i) :
    ∑ i, (f i : ℂ) * ZMod.stdAddChar (e i) = m * ∑ i, (f' i : ℂ) * ZMod.stdAddChar (e' i) := by
  rw [← sub_eq_zero, complex_sum_eq_lem_70 f e, complex_sum_eq_lem_70 f' e', mul_sum, ← sum_sub_distrib]
  convert zmod_complex_eq_zero_lem_10 (fun k => (∑ i ∈ univ.filter (fun i => e i = k), f i) -
    m * ∑ i ∈ univ.filter (fun i => e' i = k), f' i) h using 2 with k
  push_cast; ring

theorem zmod_complex_eq_lem_14 {ι : Type*} [Fintype ι] (f f' : ι → ℤ) (e e' : ι → ZMod 3) (m : ℤ)
    (h : ∀ k, (∑ i ∈ univ.filter (fun i => e i = k), f i) -
        m * ∑ i ∈ univ.filter (fun i => e' i = k), f' i =
      (∑ i ∈ univ.filter (fun i => e i = 0), f i) - m * ∑ i ∈ univ.filter (fun i => e' i = 0), f' i) :
    ∑ i, (f i : ℂ) * ZMod.stdAddChar (e i) = m * ∑ i, (f' i : ℂ) * ZMod.stdAddChar (e' i) := by
  rw [← sub_eq_zero, complex_sum_eq_lem_70 f e, complex_sum_eq_lem_70 f' e', mul_sum, ← sum_sub_distrib]
  convert zmod_complex_eq_zero_lem_9 (fun k => (∑ i ∈ univ.filter (fun i => e i = k), f i) -
    m * ∑ i ∈ univ.filter (fun i => e' i = k), f' i) h using 2 with k
  push_cast; ring

theorem sum_eq_lem_874 {α M : Type*} [Fintype α] [AddCommMonoid M] (F : (Fin 3 → α) → M) :
    ∑ u, F u = ∑ p : α × α × α, F ![p.1, p.2.1, p.2.2] :=
  Fintype.sum_equiv ⟨fun u => (u 0, u 1, u 2), fun p => ![p.1, p.2.1, p.2.2], fun u => aux_sym_9811 u,
    fun _ => rfl⟩ _ _ fun u => congrArg F (aux_sym_9811 u).symm

noncomputable def zmodComplexSumDef_7 (t : ZMod 3) : ℂ :=
  ∑ u : Fin 3 → ZMod 3, (zmodDef_185 u : ℂ) * ZMod.stdAddChar (t * (![2, 1, 0] ⬝ᵥ u))

theorem zmod_complex_lem_6 (t : ZMod 3) (ht : t ≠ 0) (x : Fin 3 → ZMod 3) :
    ∑ u : Fin 3 → ZMod 3, (zmodDef_185 u : ℂ) * ZMod.stdAddChar (t * (x ⬝ᵥ u)) =
      zmodDef_185 x * zmodComplexSumDef_7 t := by
  have key := zmod_complex_eq_lem_14 (fun u : ZMod 3 × ZMod 3 × ZMod 3 => zmodDef_185 ![u.1, u.2.1, u.2.2])
    (fun u => zmodDef_185 ![u.1, u.2.1, u.2.2]) (fun u => t * (x 0 * u.1 + x 1 * u.2.1 + x 2 * u.2.2))
    (fun u => t * (2 * u.1 + 1 * u.2.1 + 0 * u.2.2)) (zmodDef_185 ![x 0, x 1, x 2])
    (zmod_sum_eq_zero_lem_3 t (x 0) (x 1) (x 2) ht)
  rw [aux_sym_9811] at key
  rw [zmodComplexSumDef_7, sum_eq_lem_874, sum_eq_lem_874]
  convert key using 4 <;> simp [dotProduct, Fin.sum_univ_three]

noncomputable def zmodComplexSumDef_2 (c : Fin 6) (s : ZMod 8) : ℂ :=
  ∑ a, (aux_decl_217 c a : ℂ) * ZMod.stdAddChar (s * auxDef_2615 c * a)

theorem zmod_complex_eq_lem_19 (c : Fin 6) (s : ZMod 8) (hs : s ^ 2 = 1) (x : ZMod 8) :
    ∑ a, (aux_decl_217 c a : ℂ) * ZMod.stdAddChar (s * x * a) = aux_decl_217 (auxDef_5595 c) x * zmodComplexSumDef_2 c s :=
  zmod_complex_eq_lem_4 (aux_decl_217 c) (aux_decl_217 c) (fun a => s * x * a) (fun a => s * auxDef_2615 c * a)
    (aux_decl_217 (auxDef_5595 c) x) (sum_eq_of_zmod_lem_5 c s x hs)

theorem zmod_complex_lem_3 (s : ZMod 8) (x : Fin 3 → ZMod 8) (f : Fin 3 → ZMod 8 → ℤ) :
    ∑ w : Fin 3 → ZMod 8, (∏ i, (f i (w i) : ℂ)) * ZMod.stdAddChar (s * (x ⬝ᵥ w)) =
      ∏ i, ∑ a, (f i a : ℂ) * ZMod.stdAddChar (s * x i * a) := by
  rw [prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun w _ => ?_
  simp only [dotProduct, Fin.sum_univ_three, Fin.prod_univ_three, mul_add, mul_assoc,
    AddChar.map_add_eq_mul]
  ring

theorem prod_eq_lem_71 {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (s : ZMod 8) (j : Fin 6) :
    ∏ i, zmodComplexSumDef_2 (aux_sym_7203 n j i) s = ∏ i, zmodComplexSumDef_2 (aux_sym_7203 n 0 i) s := by
  rcases hn with rfl | rfl | rfl | rfl <;> fin_cases j <;>
    simp [aux_sym_7203, Fin.prod_univ_three, mul_comm, mul_left_comm, mul_assoc]

theorem zmod_complex_lem_14 {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (s : ZMod 8) (hs : s ^ 2 = 1)
    (x : Fin 3 → ZMod 8) :
    ∑ w : Fin 3 → ZMod 8, (zmodDef_218 n w : ℂ) * ZMod.stdAddChar (s * (x ⬝ᵥ w)) =
      zmodDef_218 n x * (auxDef_5426 n * ∏ i, zmodComplexSumDef_2 (aux_sym_7203 n 0 i) s) := by
  have hB : ∀ w : Fin 3 → ZMod 8, (zmodDef_218 n w : ℂ) =
      ∑ j, (auxDef_4341 n j : ℂ) / 2 * ∏ i, (aux_decl_217 (aux_sym_7203 n j i) (w i) : ℂ) := by
    intro w
    have h := sum_prod_eq_of_zmod_lem_2 hn (w 0) (w 1) (w 2)
    rw [aux_sym_9811] at h
    have h' := congrArg (fun z : ℤ => (z : ℂ)) h
    push_cast at h'
    have e : ∑ j, (auxDef_4341 n j : ℂ) / 2 * ∏ i, (aux_decl_217 (aux_sym_7203 n j i) (w i) : ℂ) =
        (∑ j, (auxDef_4341 n j : ℂ) * ∏ i, (aux_decl_217 (aux_sym_7203 n j i) (w i) : ℂ)) / 2 := by
      rw [sum_div]
      exact sum_congr rfl fun j _ => by ring
    rw [e, ← h']
    ring
  have step : ∀ j, ∑ w : Fin 3 → ZMod 8, (∏ i, (aux_decl_217 (aux_sym_7203 n j i) (w i) : ℂ)) *
      ZMod.stdAddChar (s * (x ⬝ᵥ w)) =
        (∏ i, (aux_decl_217 (auxDef_5595 (aux_sym_7203 n j i)) (x i) : ℂ)) * ∏ i, zmodComplexSumDef_2 (aux_sym_7203 n 0 i) s := by
    intro j
    rw [zmod_complex_lem_3]
    simp only [zmod_complex_eq_lem_19 _ s hs]
    rw [prod_mul_distrib, prod_eq_lem_71 hn]
  have h := sum_prod_of_zmod_lem hn (x 0) (x 1) (x 2)
  rw [aux_sym_9811] at h
  have h' := congrArg (fun z : ℤ => (z : ℂ)) h
  push_cast at h'
  calc ∑ w : Fin 3 → ZMod 8, (zmodDef_218 n w : ℂ) * ZMod.stdAddChar (s * (x ⬝ᵥ w))
      = ∑ w : Fin 3 → ZMod 8, ∑ j, (auxDef_4341 n j : ℂ) / 2 *
          ((∏ i, (aux_decl_217 (aux_sym_7203 n j i) (w i) : ℂ)) * ZMod.stdAddChar (s * (x ⬝ᵥ w))) := by
        refine sum_congr rfl fun w _ => ?_
        rw [hB w, sum_mul]
        exact sum_congr rfl fun j _ => by ring
    _ = ∑ j, (auxDef_4341 n j : ℂ) / 2 * ((∏ i, (aux_decl_217 (auxDef_5595 (aux_sym_7203 n j i)) (x i) : ℂ)) *
          ∏ i, zmodComplexSumDef_2 (aux_sym_7203 n 0 i) s) := by
        rw [sum_comm]
        exact sum_congr rfl fun j _ => by rw [← mul_sum, step]
    _ = (∑ j, (auxDef_4341 n j : ℂ) * ∏ i, (aux_decl_217 (auxDef_5595 (aux_sym_7203 n j i)) (x i) : ℂ)) *
          (∏ i, zmodComplexSumDef_2 (aux_sym_7203 n 0 i) s) / 2 := by
        rw [sum_mul, sum_div]
        exact sum_congr rfl fun j _ => by ring
    _ = zmodDef_218 n x * (auxDef_5426 n * ∏ i, zmodComplexSumDef_2 (aux_sym_7203 n 0 i) s) := by
        rw [h']
        ring

theorem zmod_complex_lem_20 (t D : ℤ) :
    Complex.exp (-2 * π * I * t * D / 24) =
      ZMod.stdAddChar ((t * D : ℤ) : ZMod 3) * ZMod.stdAddChar ((-3 * t * D : ℤ) : ZMod 8) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ZMod.toCircle_intCast, ZMod.toCircle_intCast,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

def auxDef_11271 (y : Fin 3 → Fin 24) : (Fin 3 → ZMod 3) × (Fin 3 → ZMod 8) :=
  (fun i => ((y i : ℕ) : ZMod 3), fun i => ((y i : ℕ) : ZMod 8))

theorem aux_bijective_lem_37 : Function.Bijective auxDef_11271 := by
  refine (Fintype.bijective_iff_injective_and_card auxDef_11271).2 ⟨fun y y' h => funext fun i => ?_, ?_⟩
  · exact zmod_eq_lem_174 (y i) (y' i) (congrFun (congrArg Prod.fst h) i)
      (congrFun (congrArg Prod.snd h) i)
  · simp [ZMod.card]

theorem complex_exp_eq_lem_33 {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (t : ℤ) (ht : IsCoprime t 6) :
    ∃ c : ℂ, ∀ x : Fin 3 → ℤ, ∑ y : Fin 3 → Fin 24, (zmodDef_40 n fun i => ((y i : ℕ) : ℤ) : ℂ) *
      Complex.exp (-2 * π * I * t * (x ⬝ᵥ fun i => ((y i : ℕ) : ℤ) : ℤ) / 24) = c * zmodDef_40 n x := by
  have h3 : (t : ZMod 3) ≠ 0 := fun h => by
    have := ht.isUnit_of_dvd' ((ZMod.intCast_zmod_eq_zero_iff_dvd t 3).1 h) (by norm_num)
    norm_num [Int.isUnit_iff] at this
  have h_step_21241 : ((-3 * t : ℤ) : ZMod 8) ^ 2 = 1 := by
    have h2 : ¬ (2 : ℤ) ∣ t := fun h => by
      have := ht.isUnit_of_dvd' h (by norm_num)
      norm_num [Int.isUnit_iff] at this
    have hr : (-3 * t) % 8 = 1 ∨ (-3 * t) % 8 = 3 ∨ (-3 * t) % 8 = 5 ∨ (-3 * t) % 8 = 7 := by omega
    have e := ZMod.intCast_mod (-3 * t) 8
    rw [Nat.cast_ofNat] at e
    rw [← e]
    rcases hr with h | h | h | h <;> rw [h] <;> decide
  refine ⟨zmodComplexSumDef_7 t * (auxDef_5426 n * ∏ i, zmodComplexSumDef_2 (aux_sym_7203 n 0 i) ((-3 * t : ℤ) : ZMod 8)),
    fun x => ?_⟩
  have hsplit : ∀ y : Fin 3 → Fin 24, (zmodDef_40 n fun i => ((y i : ℕ) : ℤ) : ℂ) *
      Complex.exp (-2 * π * I * t * (x ⬝ᵥ fun i => ((y i : ℕ) : ℤ) : ℤ) / 24) =
        ((zmodDef_185 (auxDef_11271 y).1 : ℂ) *
          ZMod.stdAddChar ((t : ZMod 3) * ((fun i => (x i : ZMod 3)) ⬝ᵥ (auxDef_11271 y).1))) *
        ((zmodDef_218 n (auxDef_11271 y).2 : ℂ) *
          ZMod.stdAddChar (((-3 * t : ℤ) : ZMod 8) * ((fun i => (x i : ZMod 8)) ⬝ᵥ (auxDef_11271 y).2))) := by
    intro y
    rw [zmod_complex_lem_20]
    simp only [zmodDef_40, auxDef_11271, dotProduct, Int.cast_natCast]
    push_cast
    ring
  have hsum := aux_bijective_lem_37.sum_comp (fun p : (Fin 3 → ZMod 3) × (Fin 3 → ZMod 8) =>
    ((zmodDef_185 p.1 : ℂ) * ZMod.stdAddChar ((t : ZMod 3) * ((fun i => (x i : ZMod 3)) ⬝ᵥ p.1))) *
    ((zmodDef_218 n p.2 : ℂ) *
      ZMod.stdAddChar (((-3 * t : ℤ) : ZMod 8) * ((fun i => (x i : ZMod 8)) ⬝ᵥ p.2))))
  rw [sum_congr rfl fun y _ => hsplit y, hsum, Fintype.sum_prod_type]
  dsimp only
  rw [← sum_mul_sum, zmod_complex_lem_6 _ h3, zmod_complex_lem_14 hn _ h_step_21241]
  simp only [zmodDef_40]
  push_cast
  ring

end AuxNs3409

open AuxNs3409 in
theorem aux_lem_23397 : AuxNs3409 := fun _ hn =>
  ⟨zmodDef_40 _, sum_eq_lem_44 hn, aux_eq_lem_9170 _, complex_exp_eq_lem_33 hn⟩

end AuxNs3019
