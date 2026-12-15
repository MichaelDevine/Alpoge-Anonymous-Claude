module
public import Proofs.AbelianHeights.CorollariesCoreArithmeticNs1998

@[expose] public section

noncomputable section

namespace Corollaries

open Matrix
open scoped MatrixGroups

namespace MatrixLinearNs2628

variable {p : ℕ} [Fact p.Prime]

def zmodPrimeDef (p : ℕ) [Fact p.Prime] : AddChar (ZMod p) ℂ :=
  (ZMod.stdAddChar (N := p)).mulShift (48 : ZMod p)⁻¹

theorem zmod_eq_lem_446 (t : ZMod p) : zmodPrimeDef p t = primeZmodZmodDef_2 t := by
  simp [zmodPrimeDef, primeZmodZmodDef_2, AddChar.mulShift_apply]

theorem zmod_ne_zero_lem_4 (u v : ZMod p) : primeZmodZmodDef_2 (u + v) = primeZmodZmodDef_2 u * primeZmodZmodDef_2 v := by
  simp only [← zmod_eq_lem_446, AddChar.map_add_eq_mul]

theorem zmod_ne_zero_lem_144 (hp : 5 ≤ p) : (48 : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ 48 := (ZMod.natCast_eq_zero_iff 48 p).1 (by exact_mod_cast h)
  have hle : p ≤ 48 := Nat.le_of_dvd (by norm_num) hd
  have hpr := (Fact.out : p.Prime)
  interval_cases p <;> simp_all (config := {decide := true})

theorem zmod_ne_zero_lem_84 (hp : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  apply zmod_ne_zero_lem_144 hp
  have : (48 : ZMod p) = 2 * 24 := by norm_num
  rw [this, h, zero_mul]

theorem zmod_ne_lem_50 (hp : 5 ≤ p) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  omega

theorem prime_zmod_eq_lem_4 (hp : 5 ≤ p) : (zmodPrimeDef p).IsPrimitive := by
  intro a ha
  rw [zmodPrimeDef, AddChar.mulShift_mulShift]
  exact ZMod.isPrimitive_stdAddChar p (mul_ne_zero (inv_ne_zero (zmod_ne_zero_lem_144 hp)) ha)

def zmodPrimeDef_2 (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

theorem zmod_eq_lem_768 (a : ZMod p) : zmodPrimeDef_2 p a = (quadraticChar (ZMod p) a : ℂ) := by
  simp [zmodPrimeDef_2, MulChar.ringHomComp_apply]

theorem zmod_ne_lem_8 : (zmodPrimeDef_2 p).IsQuadratic :=
  (quadraticChar_isQuadratic (ZMod p)).comp _

theorem matrix_linear_ne_lem_26 (hp : 5 ≤ p) : zmodPrimeDef_2 p ≠ 1 := by
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' (zmod_ne_lem_50 hp)
  intro h
  have := congrArg (fun χ : MulChar (ZMod p) ℂ => χ a) h
  simp [zmod_eq_lem_768, ha, MulChar.one_apply a.isUnit] at this
  norm_num at this

theorem zmod_ne_zero_lem_46 {a : ZMod p} (ha : a ≠ 0) : zmodPrimeDef_2 p a * zmodPrimeDef_2 p a = 1 := by
  rw [zmod_eq_lem_768, ← Int.cast_mul, ← sq, quadraticChar_sq_one ha, Int.cast_one]

theorem matrix_linear_eq_of_zmod_lem_112 {a : ZMod p} (ha : a ≠ 0) : zmodPrimeDef_2 p a⁻¹ = zmodPrimeDef_2 p a := by
  have h1 : zmodPrimeDef_2 p a * zmodPrimeDef_2 p a⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ ha, map_one]
  calc zmodPrimeDef_2 p a⁻¹ = zmodPrimeDef_2 p a * zmodPrimeDef_2 p a * zmodPrimeDef_2 p a⁻¹ := by
        rw [zmod_ne_zero_lem_46 ha, one_mul]
    _ = zmodPrimeDef_2 p a := by rw [mul_assoc, h1, mul_one]

def matrix_linear_dvd_of_ideal_prime_lem (p : ℕ) [Fact p.Prime] : ℂ := gaussSum (zmodPrimeDef_2 p) (zmodPrimeDef p)

theorem matrix_linear_eq_lem_13544 (hp : 5 ≤ p) : matrix_linear_dvd_of_ideal_prime_lem p ^ 2 = zmodPrimeDef_2 p (-1) * p := by
  have h := gaussSum_sq (matrix_linear_ne_lem_26 hp) zmod_ne_lem_8 (prime_zmod_eq_lem_4 hp)
  rw [ZMod.card] at h
  exact h

theorem matrix_linear_ne_zero_lem_382 (hp : 5 ≤ p) : matrix_linear_dvd_of_ideal_prime_lem p ≠ 0 := by
  intro h
  have h2 := matrix_linear_eq_lem_13544 hp
  rw [h, zero_pow two_ne_zero] at h2
  have hm1 : zmodPrimeDef_2 p (-1) ≠ 0 := by
    intro h0
    have := zmod_ne_zero_lem_46 (p := p) (neg_ne_zero.mpr one_ne_zero)
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact mul_ne_zero hm1 hp0 h2.symm

theorem zmod_eq_zero_of_sum_lem_12 (hp : 5 ≤ p) (β : ZMod p) :
    ∑ z : ZMod p, primeZmodZmodDef_2 (z * β) = if β = 0 then (p : ℂ) else 0 := by
  simp_rw [← zmod_eq_lem_446]
  rw [AddChar.sum_mulShift β (prime_zmod_eq_lem_4 hp), ZMod.card]
  split_ifs <;> simp

theorem zmod_prop_of_sum_lem_4 (hp : 5 ≤ p) (f : ZMod p → ℂ) :
    ∑ z : ZMod p, f (z ^ 2) = ∑ t : ZMod p, (zmodPrimeDef_2 p t + 1) * f t := by
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun z : ZMod p => z ^ 2)]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hc := quadraticChar_card_sqrts (zmod_ne_lem_50 hp) t
  rw [Finset.sum_congr rfl (g := fun _ => f t) (fun z hz => by rw [(Finset.mem_filter.1 hz).2]),
    Finset.sum_const, nsmul_eq_mul, zmod_eq_lem_768]
  congr 1
  have : ((Finset.univ.filter fun z : ZMod p => z ^ 2 = t).card : ℤ) = quadraticChar (ZMod p) t + 1 := by
    rw [← hc, Set.toFinset_ofPred]
  exact_mod_cast this

theorem zmod_eq_of_sum_lem_6 (hp : 5 ≤ p) {α : ZMod p} (hα : α ≠ 0) :
    ∑ z : ZMod p, primeZmodZmodDef_2 (α * z ^ 2) = zmodPrimeDef_2 p α * matrix_linear_dvd_of_ideal_prime_lem p := by
  rw [zmod_prop_of_sum_lem_4 hp (fun t => primeZmodZmodDef_2 (α * t))]
  simp_rw [add_mul, one_mul, Finset.sum_add_distrib]
  have h0 : ∑ t : ZMod p, primeZmodZmodDef_2 (α * t) = 0 := by
    simp_rw [mul_comm α]
    rw [zmod_eq_zero_of_sum_lem_12 hp, ite_eq_right_iff.2 fun h => absurd h hα]
  have h1 : ∑ t : ZMod p, zmodPrimeDef_2 p t * primeZmodZmodDef_2 (α * t) =
      gaussSum (zmodPrimeDef_2 p) ((zmodPrimeDef p).mulShift (Units.mk0 α hα)) := by
    simp [gaussSum, AddChar.mulShift_apply, zmod_eq_lem_446]
  rw [h0, add_zero, h1, gaussSum_mulShift_eq, zmod_ne_lem_8.inv, matrix_linear_dvd_of_ideal_prime_lem]
  rfl

theorem zmod_eq_of_sum_lem_12 (hp : 5 ≤ p) : ∑ z : ZMod p, primeZmodZmodDef_2 (z ^ 2) = matrix_linear_dvd_of_ideal_prime_lem p := by
  simpa using zmod_eq_of_sum_lem_6 hp (α := 1) one_ne_zero

theorem zmod_eq_lem_94 (hp : 5 ≤ p) : star (matrix_linear_dvd_of_ideal_prime_lem p) = zmodPrimeDef_2 p (-1) * matrix_linear_dvd_of_ideal_prime_lem p := by
  rw [← zmod_eq_of_sum_lem_6 hp (neg_ne_zero.mpr one_ne_zero), ← zmod_eq_of_sum_lem_12 hp, star_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← zmod_eq_lem_446, ← zmod_eq_lem_446, neg_one_mul, AddChar.map_neg_eq_conj]
  rfl


theorem mul_apply' (s g : SL(2, ZMod p)) (i j : Fin 2) : (s * g) i j = s i 0 * g 0 j + s i 1 * g 1 j := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem core_arithmetic_eq_lem_76 (g : SL(2, ZMod p)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have := g.2
  rwa [Matrix.det_fin_two] at this

theorem matrix_linear_eq_lem_3988 (hp : 5 ≤ p) : (matrix_linear_dvd_of_ideal_prime_lem p)⁻¹ ^ 2 * p = zmodPrimeDef_2 p (-1) := by
  have hm := zmod_ne_zero_lem_46 (p := p) (neg_ne_zero.mpr one_ne_zero)
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [inv_pow, matrix_linear_eq_lem_13544 hp, mul_inv, mul_assoc, inv_mul_cancel₀ hp0, mul_one]
  calc (zmodPrimeDef_2 p (-1))⁻¹ = (zmodPrimeDef_2 p (-1))⁻¹ * (zmodPrimeDef_2 p (-1) * zmodPrimeDef_2 p (-1)) := by
        rw [hm, mul_one]
    _ = zmodPrimeDef_2 p (-1) := by
        rw [← mul_assoc, inv_mul_cancel₀ (left_ne_zero_of_mul_eq_one hm), one_mul]

def matrixZmodZmodDef_10 (g : SL(2, ZMod p)) : Matrix (ZMod p) (ZMod p) ℂ := Matrix.of fun x y =>
  if g 1 0 = 0 then
    (if y = g 0 0 * x then zmodPrimeDef_2 p (g 0 0) * primeZmodZmodDef_2 (g 0 0 * g 0 1 * x ^ 2) else 0)
  else (matrix_linear_dvd_of_ideal_prime_lem p)⁻¹ * zmodPrimeDef_2 p (g 1 0) * primeZmodZmodDef_2 ((g 0 0 * x ^ 2 - 2 * x * y + g 1 1 * y ^ 2) / g 1 0)

theorem matrix_linear_eq_of_zmod_lem_188 {g : SL(2, ZMod p)} (hg : g 1 0 = 0) (x y : ZMod p) :
    matrixZmodZmodDef_10 g x y =
      if y = g 0 0 * x then zmodPrimeDef_2 p (g 0 0) * primeZmodZmodDef_2 (g 0 0 * g 0 1 * x ^ 2) else 0 := by
  simp [matrixZmodZmodDef_10, hg]

theorem matrix_linear_eq_of_zmod_lem_56 {g : SL(2, ZMod p)} (hg : g 1 0 ≠ 0) (x y : ZMod p) :
    matrixZmodZmodDef_10 g x y = (matrix_linear_dvd_of_ideal_prime_lem p)⁻¹ * zmodPrimeDef_2 p (g 1 0) *
      primeZmodZmodDef_2 ((g 0 0 * x ^ 2 - 2 * x * y + g 1 1 * y ^ 2) / g 1 0) := by
  simp [matrixZmodZmodDef_10, hg]

theorem matrix_linear_eq_of_matrix_zmod_lem_54 {s : SL(2, ZMod p)} (hs : s 1 0 = 0) (K : Matrix (ZMod p) (ZMod p) ℂ)
    (x y : ZMod p) : (matrixZmodZmodDef_10 s * K) x y =
      zmodPrimeDef_2 p (s 0 0) * primeZmodZmodDef_2 (s 0 0 * s 0 1 * x ^ 2) * K (s 0 0 * x) y := by
  simp [Matrix.mul_apply, matrix_linear_eq_of_zmod_lem_188 hs, ite_mul, zero_mul, Finset.sum_ite_eq']

theorem matrix_linear_eq_of_zmod_lem_142 {s : SL(2, ZMod p)} (hs : s 1 0 = 0) (g : SL(2, ZMod p)) :
    matrixZmodZmodDef_10 (s * g) = matrixZmodZmodDef_10 s * matrixZmodZmodDef_10 g := by
  have hds := core_arithmetic_eq_lem_76 s
  rw [hs, mul_zero, sub_zero] at hds
  have ha : s 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hds
  have hd : s 1 1 = (s 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hds
  have matrix_linear_eq_lem_8896 : (s * g) 0 0 = s 0 0 * g 0 0 + s 0 1 * g 1 0 := mul_apply' s g 0 0
  have h_eq_hyp_6922 : (s * g) 0 1 = s 0 0 * g 0 1 + s 0 1 * g 1 1 := mul_apply' s g 0 1
  have artin_galois_ne_zero_lem_828 : (s * g) 1 0 = (s 0 0)⁻¹ * g 1 0 := by rw [mul_apply', hs, hd, zero_mul, zero_add]
  have h_eq_hyp_3380 : (s * g) 1 1 = (s 0 0)⁻¹ * g 1 1 := by rw [mul_apply', hs, hd, zero_mul, zero_add]
  ext x y
  rw [matrix_linear_eq_of_matrix_zmod_lem_54 hs]
  by_cases hg : g 1 0 = 0
  · have matrix_linear_eq_lem_5466 := core_arithmetic_eq_lem_76 g
    rw [hg, mul_zero, sub_zero] at matrix_linear_eq_lem_5466
    have hsg : (s * g) 1 0 = 0 := by rw [artin_galois_ne_zero_lem_828, hg, mul_zero]
    rw [matrix_linear_eq_of_zmod_lem_188 hsg, matrix_linear_eq_of_zmod_lem_188 hg, matrix_linear_eq_lem_8896, h_eq_hyp_6922, hg, mul_zero, add_zero]
    by_cases hy : y = s 0 0 * g 0 0 * x
    · have hy' : y = g 0 0 * (s 0 0 * x) := by rw [hy]; ring
      rw [ite_eq_left_of_eq_true _ _ (eq_true hy), ite_eq_left_of_eq_true _ _ (eq_true hy'), map_mul]
      have : primeZmodZmodDef_2 (s 0 0 * g 0 0 * (s 0 0 *  g 0 1 + s 0 1 * g 1 1) * x ^ 2) =
          primeZmodZmodDef_2 (s 0 0 * s 0 1 * x ^ 2) * primeZmodZmodDef_2 (g 0 0 * g 0 1 * (s 0 0 * x) ^ 2) := by
        rw [← zmod_ne_zero_lem_4]
        congr 1
        linear_combination s 0 0 * s 0 1 * x ^ 2 * matrix_linear_eq_lem_5466
      rw [this]
      ring
    · have hy' : ¬ y = g 0 0 * (s 0 0 * x) := fun h => hy (by rw [h]; ring)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hy), ite_eq_right_of_eq_false _ _ (eq_false hy'), mul_zero]
  · have coeff_ne_zero_of_val_lem : (s * g) 1 0 ≠ 0 := by rw [artin_galois_ne_zero_lem_828]; exact mul_ne_zero (inv_ne_zero ha) hg
    rw [matrix_linear_eq_of_zmod_lem_56 coeff_ne_zero_of_val_lem, matrix_linear_eq_of_zmod_lem_56          hg, matrix_linear_eq_lem_8896, artin_galois_ne_zero_lem_828, h_eq_hyp_3380, map_mul, matrix_linear_eq_of_zmod_lem_112 ha]
    have : primeZmodZmodDef_2 (((s 0 0 * g 0 0 +     s 0 1 * g 1 0) * x ^ 2 - 2 * x * y + (s 0 0)⁻¹ * g 1 1 * y ^ 2) /
        ((s 0 0)⁻¹ * g 1 0)) = primeZmodZmodDef_2    (s 0 0 * s 0 1 * x ^ 2) *
          primeZmodZmodDef_2 ((g 0 0 * (s 0 0 *      x) ^ 2 - 2 * (s 0 0 * x) * y + g 1 1 * y ^ 2) / g 1 0) := by
      rw [← zmod_ne_zero_lem_4]
      congr 1
      field_simp
      ring
    rw [this]
    ring

def matrixDetZmodDef_10 (p : ℕ) [Fact p.Prime] : SL(2, ZMod p) := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

theorem matrix_linear_eq_zero_lem_1388 : (matrixDetZmodDef_10 p) 0 0 = 0 ∧ (matrixDetZmodDef_10 p) 0 1 = -1 ∧ (matrixDetZmodDef_10 p) 1 0 = 1 ∧
    (matrixDetZmodDef_10 p) 1 1 = 0 := by
  simp [matrixDetZmodDef_10]

theorem matrix_linear_eq_of_zmod_lem_62 (hp : 5 ≤ p) (g : SL(2, ZMod p)) :
    matrixZmodZmodDef_10 (matrixDetZmodDef_10 p * g) = matrixZmodZmodDef_10 (matrixDetZmodDef_10 p) * matrixZmodZmodDef_10 g := by
  obtain ⟨h_step_hyp_42138, h_step_hyp_7078, h_step_hyp_57548, h_step_hyp_36948⟩ := matrix_linear_eq_zero_lem_1388 (p := p)
  have hw : ∀ x z : ZMod p, matrixZmodZmodDef_10 (matrixDetZmodDef_10 p) x z = (matrix_linear_dvd_of_ideal_prime_lem p)⁻¹ * primeZmodZmodDef_2 (-2 * x * z) := by
    intro x z
    rw [matrix_linear_eq_of_zmod_lem_56 (by rw [h_step_hyp_57548]; exact one_ne_zero), h_step_hyp_42138, h_step_hyp_57548, h_step_hyp_36948, map_one, mul_one]
    congr 2
    ring
  have matrix_linear_eq_lem_8896 : (matrixDetZmodDef_10 p * g) 0 0 = - g 1 0 := by rw [mul_apply', h_step_hyp_42138, h_step_hyp_7078]; ring
  have h_eq_hyp_6922 : (matrixDetZmodDef_10 p * g) 0 1 = - g 1 1 := by rw [mul_apply', h_step_hyp_42138, h_step_hyp_7078]; ring
  have artin_galois_ne_zero_lem_828 : (matrixDetZmodDef_10 p * g) 1 0 = g 0 0 := by rw [mul_apply', h_step_hyp_57548, h_step_hyp_36948]; ring
  have h_eq_hyp_3380 : (matrixDetZmodDef_10 p * g) 1 1 = g 0 1 := by rw [mul_apply', h_step_hyp_57548, h_step_hyp_36948]; ring
  have hG := matrix_linear_ne_zero_lem_382 hp
  have matrix_linear_eq_lem_5466 := core_arithmetic_eq_lem_76 g
  ext x y
  simp only [Matrix.mul_apply, hw]
  by_cases hc : g 1 0 = 0
  ·
    rw [hc, mul_zero, sub_zero] at matrix_linear_eq_lem_5466
    have ha : g 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one matrix_linear_eq_lem_5466
    rw [matrix_linear_eq_of_zmod_lem_56 (by rw [artin_galois_ne_zero_lem_828]; exact ha), matrix_linear_eq_lem_8896, artin_galois_ne_zero_lem_828, h_eq_hyp_3380]
    simp only [matrix_linear_eq_of_zmod_lem_188 hc, mul_ite, mul_zero]
    have hz : ∀ z : ZMod p, (y = g 0 0 * z) ↔ (z = (g 0 0)⁻¹ * y) := by
      intro z
      constructor
      · intro h; rw [h, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      · intro h; rw [h, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
    simp only [hz, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hc, neg_zero, zero_mul, zero_sub]
    have : primeZmodZmodDef_2 ((-(2 * x * y) + g 0 1 * y ^ 2) / g 0 0) =
        primeZmodZmodDef_2 (-2 * x * ((g 0 0)⁻¹ * y)) * primeZmodZmodDef_2 (g 0 0 * g 0 1 * ((g 0 0)⁻¹ * y) ^ 2) := by
      rw [← zmod_ne_zero_lem_4]
      congr 1
      field_simp
    rw [this]
    ring
  · by_cases ha : g 0 0 = 0
    ·
      rw [matrix_linear_eq_of_zmod_lem_188 (by rw [artin_galois_ne_zero_lem_828]; exact ha), matrix_linear_eq_lem_8896, h_eq_hyp_6922]
      simp only [matrix_linear_eq_of_zmod_lem_56 hc]
      have key : ∀ z : ZMod p, (matrix_linear_dvd_of_ideal_prime_lem p)⁻¹ * primeZmodZmodDef_2 (-2 * x * z) * ((matrix_linear_dvd_of_ideal_prime_lem p)⁻¹ * zmodPrimeDef_2 p (g 1 0) *
          primeZmodZmodDef_2 ((g 0 0 * z ^ 2 - 2 * z * y + g 1 1 * y ^ 2) / g 1 0)) =
          (matrix_linear_dvd_of_ideal_prime_lem p)⁻¹ ^ 2 * zmodPrimeDef_2 p (g 1 0) * primeZmodZmodDef_2 (g 1 1 * y ^ 2 / g 1 0) *
            primeZmodZmodDef_2 (z * (-2 * x - 2 * y / g 1 0)) := by
        intro z
        have : primeZmodZmodDef_2 (-2 * x * z) * primeZmodZmodDef_2 ((g 0 0 * z ^ 2 - 2 * z * y + g 1 1 * y ^ 2) / g 1 0) =
            primeZmodZmodDef_2 (g 1 1 * y ^ 2 / g 1 0) * primeZmodZmodDef_2 (z * (-2 * x - 2 * y / g 1 0)) := by
          rw [← zmod_ne_zero_lem_4, ← zmod_ne_zero_lem_4]
          congr 1
          rw [ha]
          field_simp
          ring
        linear_combination (matrix_linear_dvd_of_ideal_prime_lem p)⁻¹ ^ 2 * zmodPrimeDef_2 p (g 1 0) * this
      simp only [key]
      rw [← Finset.mul_sum, zmod_eq_zero_of_sum_lem_12 hp]
      have h2 := zmod_ne_zero_lem_84 hp
      have h_diff_on_diff_eventually_hyp : (-2 * x - 2 * y / g 1 0 = 0) ↔ (y = -g 1 0 * x) := by
        have hr : -2 * x - 2 * y / g 1 0 = -(2 * (g 1 0 * x + y)) / g 1 0 := by
          field_simp
          ring
        rw [hr, neg_div, neg_eq_zero, div_eq_zero_iff, or_iff_left hc, mul_eq_zero, or_iff_right h2]
        constructor
        · intro h; linear_combination h
        · intro h; linear_combination h
      by_cases hy : y = -g 1 0 * x
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hy), ite_eq_left_of_eq_true _ _ (eq_true (h_diff_on_diff_eventually_hyp.2 hy)), hy]
        have hχ : zmodPrimeDef_2 p (-g 1 0) = zmodPrimeDef_2 p (-1) * zmodPrimeDef_2 p (g 1 0) := by
          rw [← map_mul, neg_one_mul]
        have hψ : g 1 1 * (-g 1 0 * x) ^ 2 / g 1 0 = -g 1 0 * -g 1 1 * x ^ 2 := by
          field_simp
        rw [hχ, hψ, ← matrix_linear_eq_lem_3988 hp]
        ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hy), ite_eq_right_of_eq_false _ _ (eq_false (fun h => hy (h_diff_on_diff_eventually_hyp.1 h))),
          mul_zero]
    ·
      rw [matrix_linear_eq_of_zmod_lem_56 (by rw [artin_galois_ne_zero_lem_828]; exact ha), matrix_linear_eq_lem_8896, artin_galois_ne_zero_lem_828, h_eq_hyp_3380]
      simp only [matrix_linear_eq_of_zmod_lem_56 hc]
      have hb : g 0 1 = (g 0 0 * g 1 1 - 1) / g 1 0 := by
        rw [eq_div_iff hc]
        linear_combination -matrix_linear_eq_lem_5466
      have key : ∀ z : ZMod p, (matrix_linear_dvd_of_ideal_prime_lem p)⁻¹ * primeZmodZmodDef_2 (-2 * x * z) * ((matrix_linear_dvd_of_ideal_prime_lem p)⁻¹ * zmodPrimeDef_2 p (g 1 0) *
          primeZmodZmodDef_2 ((g 0 0 * z ^ 2 - 2 * z * y + g 1 1 * y ^ 2) / g 1 0)) =
          (matrix_linear_dvd_of_ideal_prime_lem p)⁻¹ ^ 2 * zmodPrimeDef_2 p (g 1 0) *
            primeZmodZmodDef_2 ((-g 1 0 * x ^ 2 - 2 * x * y + g 0 1 * y ^ 2) / g 0 0) *
            primeZmodZmodDef_2 (g 0 0 / g 1 0 * (z - (g 1 0 * x + y) / g 0 0) ^ 2) := by
        intro z
        have : primeZmodZmodDef_2 (-2 * x * z) * primeZmodZmodDef_2 ((g 0 0 * z ^ 2 - 2 * z * y + g 1 1 * y ^ 2) / g 1 0) =
            primeZmodZmodDef_2 ((-g 1 0 * x ^ 2 - 2 * x * y + g 0 1 * y ^ 2) / g 0 0) *
              primeZmodZmodDef_2 (g 0 0 / g 1 0 * (z - (g 1 0 * x + y) / g 0 0) ^ 2) := by
          rw [← zmod_ne_zero_lem_4, ← zmod_ne_zero_lem_4]
          congr 1
          rw [hb]
          field_simp
          ring
        linear_combination (matrix_linear_dvd_of_ideal_prime_lem p)⁻¹ ^ 2 * zmodPrimeDef_2 p (g 1 0) * this
      simp only [key]
      rw [← Finset.mul_sum]
      have hshift : ∑ z : ZMod p, primeZmodZmodDef_2 (g 0 0 / g 1 0 * (z - (g 1 0 * x + y) / g 0 0) ^ 2) =
          ∑ z : ZMod p, primeZmodZmodDef_2 (g 0 0 / g 1 0 * z ^ 2) :=
        Fintype.sum_equiv (Equiv.subRight ((g 1 0 * x + y) / g 0 0)) _ _ (fun z => rfl)
      have hχ : zmodPrimeDef_2 p (g 0 0 / g 1 0) = zmodPrimeDef_2 p (g 0 0) * zmodPrimeDef_2 p (g 1 0) := by
        rw [div_eq_mul_inv, map_mul, matrix_linear_eq_of_zmod_lem_112 hc]
      rw [hshift, zmod_eq_of_sum_lem_6 hp (div_ne_zero ha hc), hχ]
      have hcc := zmod_ne_zero_lem_46 hc
      calc (matrix_linear_dvd_of_ideal_prime_lem p)⁻¹ * zmodPrimeDef_2 p (g 0 0) *
            primeZmodZmodDef_2 ((-g 1 0 * x ^ 2 - 2 * x * y + g 0 1 * y ^ 2) / g 0 0)
          = (matrix_linear_dvd_of_ideal_prime_lem p)⁻¹ * zmodPrimeDef_2 p (g 0 0) *
            primeZmodZmodDef_2 ((-g 1 0 * x ^ 2 - 2 * x * y + g 0 1 * y ^ 2) / g 0 0) *
              ((zmodPrimeDef_2 p (g 1 0) * zmodPrimeDef_2 p (g 1 0)) * ((matrix_linear_dvd_of_ideal_prime_lem p)⁻¹ * matrix_linear_dvd_of_ideal_prime_lem p)) := by
            rw [hcc, inv_mul_cancel₀ hG, mul_one, mul_one]
        _ = _ := by ring

def IsMatrixDetZmodExistsPred2 (t b : ZMod p) (ht : t ≠ 0) : SL(2, ZMod p) :=
  ⟨!![t, b; 0, t⁻¹], by simp [Matrix.det_fin_two, ht]⟩

theorem factor_zeros_in_closed_ball {g : SL(2, ZMod p)} (hc : g 1 0 ≠ 0) :
    ∃ u v : SL(2, ZMod p), u 1 0 = 0 ∧ v 1 0 = 0 ∧ g = u * (matrixDetZmodDef_10 p * v) := by
  refine ⟨IsMatrixDetZmodExistsPred2 1 (g 0 0 / g 1 0) one_ne_zero, IsMatrixDetZmodExistsPred2 (g 1 0) (g 1 1) hc, by simp [IsMatrixDetZmodExistsPred2],
    by simp [IsMatrixDetZmodExistsPred2], ?_⟩
  have matrix_linear_eq_lem_5466 := core_arithmetic_eq_lem_76 g
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [mul_apply'] <;> simp [IsMatrixDetZmodExistsPred2, matrixDetZmodDef_10]
  · field_simp
  · field_simp
    linear_combination -matrix_linear_eq_lem_5466

theorem matrix_linear_eq_of_zmod_lem_10 (hp : 5 ≤ p) (g h : SL(2, ZMod p)) :
    matrixZmodZmodDef_10 (g * h) = matrixZmodZmodDef_10 g * matrixZmodZmodDef_10 h := by
  by_cases hc : g 1 0 = 0
  · exact matrix_linear_eq_of_zmod_lem_142 hc h
  · obtain ⟨u, v, hu, core_arithmetic_eq_lem_15176, rfl⟩ := factor_zeros_in_closed_ball hc
    simp only [mul_assoc, matrix_linear_eq_of_zmod_lem_142 hu, matrix_linear_eq_of_zmod_lem_142 core_arithmetic_eq_lem_15176, matrix_linear_eq_of_zmod_lem_62 hp]

theorem zmod_eq_lem_578 : primeZmodZmodDef_2 (0 : ZMod p) = 1 := by
  rw [← zmod_eq_lem_446, AddChar.map_zero_eq_one]

theorem zmod_eq_zero_lem_28 : matrixZmodZmodDef_10 (1 : SL(2, ZMod p)) = 1 := by
  have h : (1 : SL(2, ZMod p)) 1 0 = 0 := by simp
  ext x y
  rw [matrix_linear_eq_of_zmod_lem_188 h]
  simp [Matrix.one_apply, eq_comm, zmod_eq_lem_578]

theorem matrix_linear_eq_of_zmod_lem_22 (g : SL(2, ZMod p)) : g⁻¹ 0 0 = g 1 1 ∧ g⁻¹ 0 1 = -g 0 1 ∧ g⁻¹ 1 0 = -g 1 0 ∧
    g⁻¹ 1 1 = g 0 0 := by
  simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

theorem zmod_eq_lem_806 (a : ZMod p) : star (zmodPrimeDef_2 p a) = zmodPrimeDef_2 p a := by
  rw [zmod_eq_lem_768]
  simp

theorem matrix_linear_le_of_zmod_lem_12 (t : ZMod p) : star (primeZmodZmodDef_2 t) = primeZmodZmodDef_2 (-t) := by
  rw [← zmod_eq_lem_446, ← zmod_eq_lem_446, AddChar.map_neg_eq_conj]
  rfl

theorem matrix_linear_eq_lem_6354 (hp : 5 ≤ p) : star (matrix_linear_dvd_of_ideal_prime_lem p)⁻¹ = zmodPrimeDef_2 p (-1) * (matrix_linear_dvd_of_ideal_prime_lem p)⁻¹ := by
  have hm := zmod_ne_zero_lem_46 (p := p) (neg_ne_zero.mpr one_ne_zero)
  rw [star_inv₀, zmod_eq_lem_94 hp, mul_inv]
  congr 1
  exact inv_eq_of_mul_eq_one_right hm

theorem matrix_linear_eq_of_zmod_lem_34 (hp : 5 ≤ p) (g : SL(2, ZMod p)) : (matrixZmodZmodDef_10 g)ᴴ = matrixZmodZmodDef_10 g⁻¹ := by
  obtain ⟨h_step_hyp_32140, h_step_hyp_46456, core_arithmetic_le_lem_6098, core_arithmetic_le_lem_1468⟩ := matrix_linear_eq_of_zmod_lem_22 g
  have matrix_linear_eq_lem_5466 := core_arithmetic_eq_lem_76 g
  ext x y
  rw [Matrix.conjTranspose_apply]
  by_cases hc : g 1 0 = 0
  · have hci : g⁻¹ 1 0 = 0 := by rw [core_arithmetic_le_lem_6098, hc, neg_zero]
    rw [hc, mul_zero, sub_zero] at matrix_linear_eq_lem_5466
    have ha : g 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one matrix_linear_eq_lem_5466
    have hd : g 1 1 = (g 0 0)⁻¹ := eq_inv_of_mul_eq_one_right matrix_linear_eq_lem_5466
    rw [matrix_linear_eq_of_zmod_lem_188 hc, matrix_linear_eq_of_zmod_lem_188       hci, h_step_hyp_32140, h_step_hyp_46456, hd, matrix_linear_eq_of_zmod_lem_112 ha]
    by_cases hx : x = g 0 0 * y
    · have hy : y = (g 0 0)⁻¹ * x := by rw [hx, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hx), ite_eq_left_of_eq_true _ _ (eq_true hy), star_mul',
        zmod_eq_lem_806, matrix_linear_le_of_zmod_lem_12,                hx]
      congr 2
      field_simp
    · have hy : ¬ y = (g 0 0)⁻¹ * x := fun h => hx (by rw [h, ← mul_assoc, mul_inv_cancel₀ ha, one_mul])
      rw [ite_eq_right_of_eq_false _ _ (eq_false hx), ite_eq_right_of_eq_false _ _ (eq_false hy), star_zero]
  · have hci : g⁻¹ 1 0 ≠ 0 := by rw [core_arithmetic_le_lem_6098]; exact neg_ne_zero.mpr hc
    rw [matrix_linear_eq_of_zmod_lem_56 hc, matrix_linear_eq_of_zmod_lem_56       hci, h_step_hyp_32140, core_arithmetic_le_lem_6098, core_arithmetic_le_lem_1468, star_mul', star_mul', matrix_linear_eq_lem_6354 hp,
      zmod_eq_lem_806, matrix_linear_le_of_zmod_lem_12]
    have hχ : zmodPrimeDef_2 p (-g 1     0) = zmodPrimeDef_2 p (-1) * zmodPrimeDef_2 p (g 1 0) := by
      rw [← map_mul, neg_one_mul]
    rw [hχ]
    have : -((g 0 0 * y ^ 2 - 2 * y * x + g 1 1 * x ^ 2) / g 1 0) =
        (g 1 1 * x ^ 2 - 2 * x * y + g 0 0 * y ^ 2) / -g 1 0 := by
      rw [div_neg, neg_inj]
      ring
    rw [this]
    ring

theorem matrix_linear_eq_of_zmod_lem_72 (hp : 5 ≤ p) (g : SL(2, ZMod p)) :
    matrixZmodZmodDef_10 g * (matrixZmodZmodDef_10 g)ᴴ = 1 := by
  rw [matrix_linear_eq_of_zmod_lem_34 hp, ← matrix_linear_eq_of_zmod_lem_10 hp, mul_inv_cancel, zmod_eq_zero_lem_28]

theorem zmod_mem_lem_54 (t : ZMod p) : primeZmodZmodDef_2 t ∈ matrixZmodPrimeDef p := by
  have h : ∀ u : ZMod p, (ZMod.stdAddChar u : ℂ) = ZMod.stdAddChar (1 : ZMod p) ^ u.val := by
    intro u
    have e : ((u.val : ℕ) : ZMod p) = u.val • (1 : ZMod p) := (nsmul_one _).symm
    conv_lhs => rw [← ZMod.natCast_zmod_val u, e]
    exact AddChar.map_nsmul_eq_pow _ _ _
  unfold primeZmodZmodDef_2 matrixZmodPrimeDef
  rw [h ((48 : ZMod p)⁻¹ * t)]
  exact pow_mem (Subring.subset_closure (Set.mem_singleton (ZMod.stdAddChar (1 : ZMod p) : ℂ))) _

theorem matrix_linear_mem_of_zmod_lem_18 (a : ZMod p) : zmodPrimeDef_2 p a ∈ matrixZmodPrimeDef p := by
  rw [zmod_eq_lem_768]
  exact intCast_mem _ _

theorem matrix_linear_le_lem_294 : matrix_linear_dvd_of_ideal_prime_lem p ∈ matrixZmodPrimeDef p := by
  refine Subring.sum_mem _ fun a _ => Subring.mul_mem _ (matrix_linear_mem_of_zmod_lem_18 a) ?_
  rw [zmod_eq_lem_446]
  exact zmod_mem_lem_54 a

theorem matrix_linear_eq_lem_7474 (hp : 5 ≤ p) : (p : ℂ) ^ 2 * (matrix_linear_dvd_of_ideal_prime_lem p)⁻¹ = p * zmodPrimeDef_2 p (-1) * matrix_linear_dvd_of_ideal_prime_lem p := by
  have val_fld_4718 := matrix_linear_eq_lem_13544 hp
  have hm := zmod_ne_zero_lem_46 (p := p) (neg_ne_zero.mpr one_ne_zero)
  rw [mul_comm, inv_mul_eq_iff_eq_mul₀ (matrix_linear_ne_zero_lem_382 hp)]
  linear_combination (-(p : ℂ) * zmodPrimeDef_2 p (-1)) * val_fld_4718 - (p : ℂ) ^ 2 * hm

theorem matrix_linear_mem_of_zmod_lem_4 (hp : 5 ≤ p) (g : SL(2, ZMod p)) (x y : ZMod p) :
    (p : ℂ) ^ 2 * matrixZmodZmodDef_10 g x y ∈ matrixZmodPrimeDef p := by
  have matrix_linear_eq_lem_7668 : ((p : ℂ) ^ 2) ∈ matrixZmodPrimeDef p := Subring.pow_mem _ (natCast_mem _ p) _
  by_cases hc : g 1 0 = 0
  · rw [matrix_linear_eq_of_zmod_lem_188 hc]
    split_ifs
    · exact Subring.mul_mem _ matrix_linear_eq_lem_7668 (Subring.mul_mem _ (matrix_linear_mem_of_zmod_lem_18 _) (zmod_mem_lem_54 _))
    · rw [mul_zero]
      exact Subring.zero_mem _
  · rw [matrix_linear_eq_of_zmod_lem_56 hc, ← mul_assoc, ← mul_assoc, matrix_linear_eq_lem_7474 hp]
    refine Subring.mul_mem _ (Subring.mul_mem _ (Subring.mul_mem _ (Subring.mul_mem _
      (natCast_mem _ p) (matrix_linear_mem_of_zmod_lem_18 _)) matrix_linear_le_lem_294) (matrix_linear_mem_of_zmod_lem_18 _)) (zmod_mem_lem_54 _)

def matrixZmodPrimeDef_4 (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ where
  toFun := matrixZmodZmodDef_10
  map_one' := zmod_eq_zero_lem_28
  map_mul' := matrix_linear_eq_of_zmod_lem_10 hp

theorem matrix_linear_eq_lem_440 (hp : 5 ≤ p) : IsMatrixZmodMatrixExistsPred2 (matrixZmodPrimeDef_4 p hp) :=
  ⟨fun g => matrix_linear_eq_of_zmod_lem_72 hp g, fun g x y => matrix_linear_mem_of_zmod_lem_4 hp g x y,
    fun g hg => ⟨(matrix_linear_dvd_of_ideal_prime_lem p)⁻¹ * zmodPrimeDef_2 p (g 1 0), fun x y => matrix_linear_eq_of_zmod_lem_56 hg x y⟩,
    fun g hg => ⟨zmodPrimeDef_2 p (g 0 0), fun h => by rw [h, map_one], fun x y => matrix_linear_eq_of_zmod_lem_188 hg x y⟩⟩

end MatrixLinearNs2628

theorem matrix_linear_eq_lem_13250 : MatrixLinearNs2628 := fun p _ hp => ⟨MatrixLinearNs2628.matrixZmodPrimeDef_4 p hp, MatrixLinearNs2628.matrix_linear_eq_lem_440 hp⟩


end Corollaries
