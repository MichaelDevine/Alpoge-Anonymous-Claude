module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix8

@[expose] public section

noncomputable section

namespace AuxNs3019

open Matrix
open scoped MatrixGroups

namespace AuxNs6167

variable {p : ℕ} [Fact p.Prime]

def zmodPrimeComplexDef (p : ℕ) [Fact p.Prime] : AddChar (ZMod p) ℂ :=
  (ZMod.stdAddChar (N := p)).mulShift (48 : ZMod p)⁻¹

theorem eq_of_zmod_lem_141 (t : ZMod p) : zmodPrimeComplexDef p t = zmodComplexDef_9 t := by
  simp [zmodPrimeComplexDef, zmodComplexDef_9, AddChar.mulShift_apply]

theorem eq_of_zmod_lem_7 (u v : ZMod p) : zmodComplexDef_9 (u + v) = zmodComplexDef_9 u * zmodComplexDef_9 v := by
  simp only [← eq_of_zmod_lem_141, AddChar.map_add_eq_mul]

theorem zmod_ne_zero_lem_31 (hp : 5 ≤ p) : (48 : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ 48 := (ZMod.natCast_eq_zero_iff 48 p).1 (by exact_mod_cast h)
  have hle : p ≤ 48 := Nat.le_of_dvd (by norm_num) hd
  have hpr := (Fact.out : p.Prime)
  interval_cases p <;> simp_all (config := {decide := true})

theorem zmod_ne_zero_lem_16 (hp : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  apply zmod_ne_zero_lem_31 hp
  have : (48 : ZMod p) = 2 * 24 := by norm_num
  rw [this, h, zero_mul]

theorem zmod_ne_lem_8 (hp : 5 ≤ p) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  omega

theorem aux_lem_4923 (hp : 5 ≤ p) : (zmodPrimeComplexDef p).IsPrimitive := by
  intro a ha
  rw [zmodPrimeComplexDef, AddChar.mulShift_mulShift]
  exact ZMod.isPrimitive_stdAddChar p (mul_ne_zero (inv_ne_zero (zmod_ne_zero_lem_31 hp)) ha)

def zmodPrimeComplexDef_2 (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

theorem zmod_complex_eq_lem_18 (a : ZMod p) : zmodPrimeComplexDef_2 p a = (quadraticChar (ZMod p) a : ℂ) := by
  simp [zmodPrimeComplexDef_2, MulChar.ringHomComp_apply]

theorem aux_lem_4428 : (zmodPrimeComplexDef_2 p).IsQuadratic :=
  (quadraticChar_isQuadratic (ZMod p)).comp _

theorem aux_ne_lem_43 (hp : 5 ≤ p) : zmodPrimeComplexDef_2 p ≠ 1 := by
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' (zmod_ne_lem_8 hp)
  intro h
  have := congrArg (fun χ : MulChar (ZMod p) ℂ => χ a) h
  simp [zmod_complex_eq_lem_18, ha, MulChar.one_apply a.isUnit] at this
  norm_num at this

theorem eq_of_zmod_lem_89 {a : ZMod p} (ha : a ≠ 0) : zmodPrimeComplexDef_2 p a * zmodPrimeComplexDef_2 p a = 1 := by
  rw [zmod_complex_eq_lem_18, ← Int.cast_mul, ← sq, quadraticChar_sq_one ha, Int.cast_one]

theorem eq_of_zmod_lem_240 {a : ZMod p} (ha : a ≠ 0) : zmodPrimeComplexDef_2 p a⁻¹ = zmodPrimeComplexDef_2 p a := by
  have h1 : zmodPrimeComplexDef_2 p a * zmodPrimeComplexDef_2 p a⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ ha, map_one]
  calc zmodPrimeComplexDef_2 p a⁻¹ = zmodPrimeComplexDef_2 p a * zmodPrimeComplexDef_2 p a * zmodPrimeComplexDef_2 p a⁻¹ := by
        rw [eq_of_zmod_lem_89 ha, one_mul]
    _ = zmodPrimeComplexDef_2 p a := by rw [mul_assoc, h1, mul_one]

def aux_sym_3533 (p : ℕ) [Fact p.Prime] : ℂ := gaussSum (zmodPrimeComplexDef_2 p) (zmodPrimeComplexDef p)

theorem aux_eq_lem_16032 (hp : 5 ≤ p) : aux_sym_3533 p ^ 2 = zmodPrimeComplexDef_2 p (-1) * p := by
  have h := gaussSum_sq (aux_ne_lem_43 hp) aux_lem_4428 (aux_lem_4923 hp)
  rw [ZMod.card] at h
  exact h

theorem aux_ne_zero_lem_505 (hp : 5 ≤ p) : aux_sym_3533 p ≠ 0 := by
  intro h
  have h2 := aux_eq_lem_16032 hp
  rw [h, zero_pow two_ne_zero] at h2
  have hm1 : zmodPrimeComplexDef_2 p (-1) ≠ 0 := by
    intro h0
    have := eq_of_zmod_lem_89 (p := p) (neg_ne_zero.mpr one_ne_zero)
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact mul_ne_zero hm1 hp0 h2.symm

theorem zmod_complex_eq_zero_lem_6 (hp : 5 ≤ p) (β : ZMod p) :
    ∑ z : ZMod p, zmodComplexDef_9 (z * β) = if β = 0 then (p : ℂ) else 0 := by
  simp_rw [← eq_of_zmod_lem_141]
  rw [AddChar.sum_mulShift β (aux_lem_4923 hp), ZMod.card]
  split_ifs <;> simp

theorem zmod_sum_eq_of_complex_lem (hp : 5 ≤ p) (f : ZMod p → ℂ) :
    ∑ z : ZMod p, f (z ^ 2) = ∑ t : ZMod p, (zmodPrimeComplexDef_2 p t + 1) * f t := by
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun z : ZMod p => z ^ 2)]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hc := quadraticChar_card_sqrts (zmod_ne_lem_8 hp) t
  rw [Finset.sum_congr rfl (g := fun _ => f t) (fun z hz => by rw [(Finset.mem_filter.1 hz).2]),
    Finset.sum_const, nsmul_eq_mul, zmod_complex_eq_lem_18]
  congr 1
  have : ((Finset.univ.filter fun z : ZMod p => z ^ 2 = t).card : ℤ) = quadraticChar (ZMod p) t + 1 := by
    rw [← hc, Set.toFinset_ofPred]
  exact_mod_cast this

theorem zmod_sum_eq_lem_4 (hp : 5 ≤ p) {α : ZMod p} (hα : α ≠ 0) :
    ∑ z : ZMod p, zmodComplexDef_9 (α * z ^ 2) = zmodPrimeComplexDef_2 p α * aux_sym_3533 p := by
  rw [zmod_sum_eq_of_complex_lem hp (fun t => zmodComplexDef_9 (α * t))]
  simp_rw [add_mul, one_mul, Finset.sum_add_distrib]
  have h0 : ∑ t : ZMod p, zmodComplexDef_9 (α * t) = 0 := by
    simp_rw [mul_comm α]
    rw [zmod_complex_eq_zero_lem_6 hp, ite_eq_right_iff.2 fun h => absurd h hα]
  have h1 : ∑ t : ZMod p, zmodPrimeComplexDef_2 p t * zmodComplexDef_9 (α * t) =
      gaussSum (zmodPrimeComplexDef_2 p) ((zmodPrimeComplexDef p).mulShift (Units.mk0 α hα)) := by
    simp [gaussSum, AddChar.mulShift_apply, eq_of_zmod_lem_141]
  rw [h0, add_zero, h1, gaussSum_mulShift_eq, aux_lem_4428.inv, aux_sym_3533]
  rfl

theorem zmod_sum_eq_lem_11 (hp : 5 ≤ p) : ∑ z : ZMod p, zmodComplexDef_9 (z ^ 2) = aux_sym_3533 p := by
  simpa using zmod_sum_eq_lem_4 hp (α := 1) one_ne_zero

theorem aux_eq_lem_1416 (hp : 5 ≤ p) : star (aux_sym_3533 p) = zmodPrimeComplexDef_2 p (-1) * aux_sym_3533 p := by
  rw [← zmod_sum_eq_lem_4 hp (neg_ne_zero.mpr one_ne_zero), ← zmod_sum_eq_lem_11 hp, star_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← eq_of_zmod_lem_141, ← eq_of_zmod_lem_141, neg_one_mul, AddChar.map_neg_eq_conj]
  rfl


theorem mul_apply' (s g : SL(2, ZMod p)) (i j : Fin 2) : (s * g) i j = s i 0 * g 0 j + s i 1 * g 1 j := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem aux_lem_137 (g : SL(2, ZMod p)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have := g.2
  rwa [Matrix.det_fin_two] at this

theorem aux_eq_lem_4785 (hp : 5 ≤ p) : (aux_sym_3533 p)⁻¹ ^ 2 * p = zmodPrimeComplexDef_2 p (-1) := by
  have hm := eq_of_zmod_lem_89 (p := p) (neg_ne_zero.mpr one_ne_zero)
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [inv_pow, aux_eq_lem_16032 hp, mul_inv, mul_assoc, inv_mul_cancel₀ hp0, mul_one]
  calc (zmodPrimeComplexDef_2 p (-1))⁻¹ = (zmodPrimeComplexDef_2 p (-1))⁻¹ * (zmodPrimeComplexDef_2 p (-1) * zmodPrimeComplexDef_2 p (-1)) := by
        rw [hm, mul_one]
    _ = zmodPrimeComplexDef_2 p (-1) := by
        rw [← mul_assoc, inv_mul_cancel₀ (left_ne_zero_of_mul_eq_one hm), one_mul]

def matrixZmodComplexDef_14 (g : SL(2, ZMod p)) : Matrix (ZMod p) (ZMod p) ℂ := Matrix.of fun x y =>
  if g 1 0 = 0 then
    (if y = g 0 0 * x then zmodPrimeComplexDef_2 p (g 0 0) * zmodComplexDef_9 (g 0 0 * g 0 1 * x ^ 2) else 0)
  else (aux_sym_3533 p)⁻¹ * zmodPrimeComplexDef_2 p (g 1 0) * zmodComplexDef_9 ((g 0 0 * x ^ 2 - 2 * x * y + g 1 1 * y ^ 2) / g 1 0)

theorem eq_of_zmod_lem_364 {g : SL(2, ZMod p)} (hg : g 1 0 = 0) (x y : ZMod p) :
    matrixZmodComplexDef_14 g x y =
      if y = g 0 0 * x then zmodPrimeComplexDef_2 p (g 0 0) * zmodComplexDef_9 (g 0 0 * g 0 1 * x ^ 2) else 0 := by
  simp [matrixZmodComplexDef_14, hg]

theorem eq_of_zmod_lem_109 {g : SL(2, ZMod p)} (hg : g 1 0 ≠ 0) (x y : ZMod p) :
    matrixZmodComplexDef_14 g x y = (aux_sym_3533 p)⁻¹ * zmodPrimeComplexDef_2 p (g 1 0) *
      zmodComplexDef_9 ((g 0 0 * x ^ 2 - 2 * x * y + g 1 1 * y ^ 2) / g 1 0) := by
  simp [matrixZmodComplexDef_14, hg]

theorem of_matrix_zmod_lem_16 {s : SL(2, ZMod p)} (hs : s 1 0 = 0) (K : Matrix (ZMod p) (ZMod p) ℂ)
    (x y : ZMod p) : (matrixZmodComplexDef_14 s * K) x y =
      zmodPrimeComplexDef_2 p (s 0 0) * zmodComplexDef_9 (s 0 0 * s 0 1 * x ^ 2) * K (s 0 0 * x) y := by
  simp [Matrix.mul_apply, eq_of_zmod_lem_364 hs, ite_mul, zero_mul, Finset.sum_ite_eq']

theorem eq_of_zmod_lem_288 {s : SL(2, ZMod p)} (hs : s 1 0 = 0) (g : SL(2, ZMod p)) :
    matrixZmodComplexDef_14 (s * g) = matrixZmodComplexDef_14 s * matrixZmodComplexDef_14 g := by
  have hds := aux_lem_137 s
  rw [hs, mul_zero, sub_zero] at hds
  have ha : s 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hds
  have hd : s 1 1 = (s 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hds
  have aux_sym_6981 : (s * g) 0 0 = s 0 0 * g 0 0 + s 0 1 * g 1 0 := mul_apply' s g 0 0
  have h_step_39727 : (s * g) 0 1 = s 0 0 * g 0 1 + s 0 1 * g 1 1 := mul_apply' s g 0 1
  have aux_sym_10327 : (s * g) 1 0 = (s 0 0)⁻¹ * g 1 0 := by rw [mul_apply', hs, hd, zero_mul, zero_add]
  have h_step_19138 : (s * g) 1 1 = (s 0 0)⁻¹ * g 1 1 := by rw [mul_apply', hs, hd, zero_mul, zero_add]
  ext x y
  rw [of_matrix_zmod_lem_16 hs]
  by_cases hg : g 1 0 = 0
  · have aux_sym_4448 := aux_lem_137 g
    rw [hg, mul_zero, sub_zero] at aux_sym_4448
    have hsg : (s * g) 1 0 = 0 := by rw [aux_sym_10327, hg, mul_zero]
    rw [eq_of_zmod_lem_364 hsg, eq_of_zmod_lem_364 hg, aux_sym_6981, h_step_39727, hg, mul_zero, add_zero]
    by_cases hy : y = s 0 0 * g 0 0 * x
    · have hy' : y = g 0 0 * (s 0 0 * x) := by rw [hy]; ring
      rw [ite_eq_left_of_eq_true _ _ (eq_true hy), ite_eq_left_of_eq_true _ _ (eq_true hy'), map_mul]
      have : zmodComplexDef_9 (s 0 0 * g 0 0 * (s 0 0 *  g 0 1 + s 0 1 * g 1 1) * x ^ 2) =
          zmodComplexDef_9 (s 0 0 * s 0 1 * x ^ 2) * zmodComplexDef_9 (g 0 0 * g 0 1 * (s 0 0 * x) ^ 2) := by
        rw [← eq_of_zmod_lem_7]
        congr 1
        linear_combination s 0 0 * s 0 1 * x ^ 2 * aux_sym_4448
      rw [this]
      ring
    · have hy' : ¬ y = g 0 0 * (s 0 0 * x) := fun h => hy (by rw [h]; ring)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hy), ite_eq_right_of_eq_false _ _ (eq_false hy'), mul_zero]
  · have aux_sym_8036 : (s * g) 1 0 ≠ 0 := by rw [aux_sym_10327]; exact mul_ne_zero (inv_ne_zero ha) hg
    rw [eq_of_zmod_lem_109 aux_sym_8036, eq_of_zmod_lem_109          hg, aux_sym_6981, aux_sym_10327, h_step_19138, map_mul, eq_of_zmod_lem_240 ha]
    have : zmodComplexDef_9 (((s 0 0 * g 0 0 +     s 0 1 * g 1 0) * x ^ 2 - 2 * x * y + (s 0 0)⁻¹ * g 1 1 * y ^ 2) /
        ((s 0 0)⁻¹ * g 1 0)) = zmodComplexDef_9    (s 0 0 * s 0 1 * x ^ 2) *
          zmodComplexDef_9 ((g 0 0 * (s 0 0 *      x) ^ 2 - 2 * (s 0 0 * x) * y + g 1 1 * y ^ 2) / g 1 0) := by
      rw [← eq_of_zmod_lem_7]
      congr 1
      field_simp
      ring
    rw [this]
    ring

def matrixZmodPrimeDef_18 (p : ℕ) [Fact p.Prime] : SL(2, ZMod p) := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

theorem aux_eq_zero_lem_1779 : (matrixZmodPrimeDef_18 p) 0 0 = 0 ∧ (matrixZmodPrimeDef_18 p) 0 1 = -1 ∧ (matrixZmodPrimeDef_18 p) 1 0 = 1 ∧
    (matrixZmodPrimeDef_18 p) 1 1 = 0 := by
  simp [matrixZmodPrimeDef_18]

theorem eq_of_zmod_lem_110 (hp : 5 ≤ p) (g : SL(2, ZMod p)) :
    matrixZmodComplexDef_14 (matrixZmodPrimeDef_18 p * g) = matrixZmodComplexDef_14 (matrixZmodPrimeDef_18 p) * matrixZmodComplexDef_14 g := by
  obtain ⟨h_step_37167, h_step_6199, h_step_50930, h_step_32620⟩ := aux_eq_zero_lem_1779 (p := p)
  have hw : ∀ x z : ZMod p, matrixZmodComplexDef_14 (matrixZmodPrimeDef_18 p) x z = (aux_sym_3533 p)⁻¹ * zmodComplexDef_9 (-2 * x * z) := by
    intro x z
    rw [eq_of_zmod_lem_109 (by rw [h_step_50930]; exact one_ne_zero), h_step_37167, h_step_50930, h_step_32620, map_one, mul_one]
    congr 2
    ring
  have aux_sym_6981 : (matrixZmodPrimeDef_18 p * g) 0 0 = - g 1 0 := by rw [mul_apply', h_step_37167, h_step_6199]; ring
  have h_step_39727 : (matrixZmodPrimeDef_18 p * g) 0 1 = - g 1 1 := by rw [mul_apply', h_step_37167, h_step_6199]; ring
  have aux_sym_10327 : (matrixZmodPrimeDef_18 p * g) 1 0 = g 0 0 := by rw [mul_apply', h_step_50930, h_step_32620]; ring
  have h_step_19138 : (matrixZmodPrimeDef_18 p * g) 1 1 = g 0 1 := by rw [mul_apply', h_step_50930, h_step_32620]; ring
  have hG := aux_ne_zero_lem_505 hp
  have aux_sym_4448 := aux_lem_137 g
  ext x y
  simp only [Matrix.mul_apply, hw]
  by_cases hc : g 1 0 = 0
  ·
    rw [hc, mul_zero, sub_zero] at aux_sym_4448
    have ha : g 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one aux_sym_4448
    rw [eq_of_zmod_lem_109 (by rw [aux_sym_10327]; exact ha), aux_sym_6981, aux_sym_10327, h_step_19138]
    simp only [eq_of_zmod_lem_364 hc, mul_ite, mul_zero]
    have hz : ∀ z : ZMod p, (y = g 0 0 * z) ↔ (z = (g 0 0)⁻¹ * y) := by
      intro z
      constructor
      · intro h; rw [h, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      · intro h; rw [h, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
    simp only [hz, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hc, neg_zero, zero_mul, zero_sub]
    have : zmodComplexDef_9 ((-(2 * x * y) + g 0 1 * y ^ 2) / g 0 0) =
        zmodComplexDef_9 (-2 * x * ((g 0 0)⁻¹ * y)) * zmodComplexDef_9 (g 0 0 * g 0 1 * ((g 0 0)⁻¹ * y) ^ 2) := by
      rw [← eq_of_zmod_lem_7]
      congr 1
      field_simp
    rw [this]
    ring
  · by_cases ha : g 0 0 = 0
    ·
      rw [eq_of_zmod_lem_364 (by rw [aux_sym_10327]; exact ha), aux_sym_6981, h_step_39727]
      simp only [eq_of_zmod_lem_109 hc]
      have key : ∀ z : ZMod p, (aux_sym_3533 p)⁻¹ * zmodComplexDef_9 (-2 * x * z) * ((aux_sym_3533 p)⁻¹ * zmodPrimeComplexDef_2 p (g 1 0) *
          zmodComplexDef_9 ((g 0 0 * z ^ 2 - 2 * z * y + g 1 1 * y ^ 2) / g 1 0)) =
          (aux_sym_3533 p)⁻¹ ^ 2 * zmodPrimeComplexDef_2 p (g 1 0) * zmodComplexDef_9 (g 1 1 * y ^ 2 / g 1 0) *
            zmodComplexDef_9 (z * (-2 * x - 2 * y / g 1 0)) := by
        intro z
        have : zmodComplexDef_9 (-2 * x * z) * zmodComplexDef_9 ((g 0 0 * z ^ 2 - 2 * z * y + g 1 1 * y ^ 2) / g 1 0) =
            zmodComplexDef_9 (g 1 1 * y ^ 2 / g 1 0) * zmodComplexDef_9 (z * (-2 * x - 2 * y / g 1 0)) := by
          rw [← eq_of_zmod_lem_7, ← eq_of_zmod_lem_7]
          congr 1
          rw [ha]
          field_simp
          ring
        linear_combination (aux_sym_3533 p)⁻¹ ^ 2 * zmodPrimeComplexDef_2 p (g 1 0) * this
      simp only [key]
      rw [← Finset.mul_sum, zmod_complex_eq_zero_lem_6 hp]
      have h2 := zmod_ne_zero_lem_16 hp
      have h_step_28198 : (-2 * x - 2 * y / g 1 0 = 0) ↔ (y = -g 1 0 * x) := by
        have hr : -2 * x - 2 * y / g 1 0 = -(2 * (g 1 0 * x + y)) / g 1 0 := by
          field_simp
          ring
        rw [hr, neg_div, neg_eq_zero, div_eq_zero_iff, or_iff_left hc, mul_eq_zero, or_iff_right h2]
        constructor
        · intro h; linear_combination h
        · intro h; linear_combination h
      by_cases hy : y = -g 1 0 * x
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hy), ite_eq_left_of_eq_true _ _ (eq_true (h_step_28198.2 hy)), hy]
        have hχ : zmodPrimeComplexDef_2 p (-g 1 0) = zmodPrimeComplexDef_2 p (-1) * zmodPrimeComplexDef_2 p (g 1 0) := by
          rw [← map_mul, neg_one_mul]
        have hψ : g 1 1 * (-g 1 0 * x) ^ 2 / g 1 0 = -g 1 0 * -g 1 1 * x ^ 2 := by
          field_simp
        rw [hχ, hψ, ← aux_eq_lem_4785 hp]
        ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hy), ite_eq_right_of_eq_false _ _ (eq_false (fun h => hy (h_step_28198.1 h))),
          mul_zero]
    ·
      rw [eq_of_zmod_lem_109 (by rw [aux_sym_10327]; exact ha), aux_sym_6981, aux_sym_10327, h_step_19138]
      simp only [eq_of_zmod_lem_109 hc]
      have hb : g 0 1 = (g 0 0 * g 1 1 - 1) / g 1 0 := by
        rw [eq_div_iff hc]
        linear_combination -aux_sym_4448
      have key : ∀ z : ZMod p, (aux_sym_3533 p)⁻¹ * zmodComplexDef_9 (-2 * x * z) * ((aux_sym_3533 p)⁻¹ * zmodPrimeComplexDef_2 p (g 1 0) *
          zmodComplexDef_9 ((g 0 0 * z ^ 2 - 2 * z * y + g 1 1 * y ^ 2) / g 1 0)) =
          (aux_sym_3533 p)⁻¹ ^ 2 * zmodPrimeComplexDef_2 p (g 1 0) *
            zmodComplexDef_9 ((-g 1 0 * x ^ 2 - 2 * x * y + g 0 1 * y ^ 2) / g 0 0) *
            zmodComplexDef_9 (g 0 0 / g 1 0 * (z - (g 1 0 * x + y) / g 0 0) ^ 2) := by
        intro z
        have : zmodComplexDef_9 (-2 * x * z) * zmodComplexDef_9 ((g 0 0 * z ^ 2 - 2 * z * y + g 1 1 * y ^ 2) / g 1 0) =
            zmodComplexDef_9 ((-g 1 0 * x ^ 2 - 2 * x * y + g 0 1 * y ^ 2) / g 0 0) *
              zmodComplexDef_9 (g 0 0 / g 1 0 * (z - (g 1 0 * x + y) / g 0 0) ^ 2) := by
          rw [← eq_of_zmod_lem_7, ← eq_of_zmod_lem_7]
          congr 1
          rw [hb]
          field_simp
          ring
        linear_combination (aux_sym_3533 p)⁻¹ ^ 2 * zmodPrimeComplexDef_2 p (g 1 0) * this
      simp only [key]
      rw [← Finset.mul_sum]
      have hshift : ∑ z : ZMod p, zmodComplexDef_9 (g 0 0 / g 1 0 * (z - (g 1 0 * x + y) / g 0 0) ^ 2) =
          ∑ z : ZMod p, zmodComplexDef_9 (g 0 0 / g 1 0 * z ^ 2) :=
        Fintype.sum_equiv (Equiv.subRight ((g 1 0 * x + y) / g 0 0)) _ _ (fun z => rfl)
      have hχ : zmodPrimeComplexDef_2 p (g 0 0 / g 1 0) = zmodPrimeComplexDef_2 p (g 0 0) * zmodPrimeComplexDef_2 p (g 1 0) := by
        rw [div_eq_mul_inv, map_mul, eq_of_zmod_lem_240 hc]
      rw [hshift, zmod_sum_eq_lem_4 hp (div_ne_zero ha hc), hχ]
      have hcc := eq_of_zmod_lem_89 hc
      calc (aux_sym_3533 p)⁻¹ * zmodPrimeComplexDef_2 p (g 0 0) *
            zmodComplexDef_9 ((-g 1 0 * x ^ 2 - 2 * x * y + g 0 1 * y ^ 2) / g 0 0)
          = (aux_sym_3533 p)⁻¹ * zmodPrimeComplexDef_2 p (g 0 0) *
            zmodComplexDef_9 ((-g 1 0 * x ^ 2 - 2 * x * y + g 0 1 * y ^ 2) / g 0 0) *
              ((zmodPrimeComplexDef_2 p (g 1 0) * zmodPrimeComplexDef_2 p (g 1 0)) * ((aux_sym_3533 p)⁻¹ * aux_sym_3533 p)) := by
            rw [hcc, inv_mul_cancel₀ hG, mul_one, mul_one]
        _ = _ := by ring

def matrixZmodDef_46 (t b : ZMod p) (ht : t ≠ 0) : SL(2, ZMod p) :=
  ⟨!![t, b; 0, t⁻¹], by simp [Matrix.det_fin_two, ht]⟩

theorem aux_lem_6728 {g : SL(2, ZMod p)} (hc : g 1 0 ≠ 0) :
    ∃ u v : SL(2, ZMod p), u 1 0 = 0 ∧ v 1 0 = 0 ∧ g = u * (matrixZmodPrimeDef_18 p * v) := by
  refine ⟨matrixZmodDef_46 1 (g 0 0 / g 1 0) one_ne_zero, matrixZmodDef_46 (g 1 0) (g 1 1) hc, by simp [matrixZmodDef_46],
    by simp [matrixZmodDef_46], ?_⟩
  have aux_sym_4448 := aux_lem_137 g
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [mul_apply'] <;> simp [matrixZmodDef_46, matrixZmodPrimeDef_18]
  · field_simp
  · field_simp
    linear_combination -aux_sym_4448

theorem eq_of_zmod_lem_23 (hp : 5 ≤ p) (g h : SL(2, ZMod p)) :
    matrixZmodComplexDef_14 (g * h) = matrixZmodComplexDef_14 g * matrixZmodComplexDef_14 h := by
  by_cases hc : g 1 0 = 0
  · exact eq_of_zmod_lem_288 hc h
  · obtain ⟨u, v, hu, aux_sym_6589, rfl⟩ := aux_lem_6728 hc
    simp only [mul_assoc, eq_of_zmod_lem_288 hu, eq_of_zmod_lem_288 aux_sym_6589, eq_of_zmod_lem_110 hp]

theorem zmod_eq_lem_132 : zmodComplexDef_9 (0 : ZMod p) = 1 := by
  rw [← eq_of_zmod_lem_141, AddChar.map_zero_eq_one]

theorem zmod_eq_lem_90 : matrixZmodComplexDef_14 (1 : SL(2, ZMod p)) = 1 := by
  have h : (1 : SL(2, ZMod p)) 1 0 = 0 := by simp
  ext x y
  rw [eq_of_zmod_lem_364 h]
  simp [Matrix.one_apply, eq_comm, zmod_eq_lem_132]

theorem eq_of_zmod_lem_47 (g : SL(2, ZMod p)) : g⁻¹ 0 0 = g 1 1 ∧ g⁻¹ 0 1 = -g 0 1 ∧ g⁻¹ 1 0 = -g 1 0 ∧
    g⁻¹ 1 1 = g 0 0 := by
  simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

theorem eq_of_zmod_lem_265 (a : ZMod p) : star (zmodPrimeComplexDef_2 p a) = zmodPrimeComplexDef_2 p a := by
  rw [zmod_complex_eq_lem_18]
  simp

theorem eq_of_zmod_lem_251 (t : ZMod p) : star (zmodComplexDef_9 t) = zmodComplexDef_9 (-t) := by
  rw [← eq_of_zmod_lem_141, ← eq_of_zmod_lem_141, AddChar.map_neg_eq_conj]
  rfl

theorem aux_eq_lem_7451 (hp : 5 ≤ p) : star (aux_sym_3533 p)⁻¹ = zmodPrimeComplexDef_2 p (-1) * (aux_sym_3533 p)⁻¹ := by
  have hm := eq_of_zmod_lem_89 (p := p) (neg_ne_zero.mpr one_ne_zero)
  rw [star_inv₀, aux_eq_lem_1416 hp, mul_inv]
  congr 1
  exact inv_eq_of_mul_eq_one_right hm

theorem eq_of_zmod_lem_74 (hp : 5 ≤ p) (g : SL(2, ZMod p)) : (matrixZmodComplexDef_14 g)ᴴ = matrixZmodComplexDef_14 g⁻¹ := by
  obtain ⟨h_step_28348, h_step_41029, aux_sym_9909, aux_sym_2429⟩ := eq_of_zmod_lem_47 g
  have aux_sym_4448 := aux_lem_137 g
  ext x y
  rw [Matrix.conjTranspose_apply]
  by_cases hc : g 1 0 = 0
  · have hci : g⁻¹ 1 0 = 0 := by rw [aux_sym_9909, hc, neg_zero]
    rw [hc, mul_zero, sub_zero] at aux_sym_4448
    have ha : g 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one aux_sym_4448
    have hd : g 1 1 = (g 0 0)⁻¹ := eq_inv_of_mul_eq_one_right aux_sym_4448
    rw [eq_of_zmod_lem_364 hc, eq_of_zmod_lem_364       hci, h_step_28348, h_step_41029, hd, eq_of_zmod_lem_240 ha]
    by_cases hx : x = g 0 0 * y
    · have hy : y = (g 0 0)⁻¹ * x := by rw [hx, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hx), ite_eq_left_of_eq_true _ _ (eq_true hy), star_mul',
        eq_of_zmod_lem_265, eq_of_zmod_lem_251,                hx]
      congr 2
      field_simp
    · have hy : ¬ y = (g 0 0)⁻¹ * x := fun h => hx (by rw [h, ← mul_assoc, mul_inv_cancel₀ ha, one_mul])
      rw [ite_eq_right_of_eq_false _ _ (eq_false hx), ite_eq_right_of_eq_false _ _ (eq_false hy), star_zero]
  · have hci : g⁻¹ 1 0 ≠ 0 := by rw [aux_sym_9909]; exact neg_ne_zero.mpr hc
    rw [eq_of_zmod_lem_109 hc, eq_of_zmod_lem_109       hci, h_step_28348, aux_sym_9909, aux_sym_2429, star_mul', star_mul', aux_eq_lem_7451 hp,
      eq_of_zmod_lem_265, eq_of_zmod_lem_251]
    have hχ : zmodPrimeComplexDef_2 p (-g 1     0) = zmodPrimeComplexDef_2 p (-1) * zmodPrimeComplexDef_2 p (g 1 0) := by
      rw [← map_mul, neg_one_mul]
    rw [hχ]
    have : -((g 0 0 * y ^ 2 - 2 * y * x + g 1 1 * x ^ 2) / g 1 0) =
        (g 1 1 * x ^ 2 - 2 * x * y + g 0 0 * y ^ 2) / -g 1 0 := by
      rw [div_neg, neg_inj]
      ring
    rw [this]
    ring

theorem eq_of_zmod_lem_132 (hp : 5 ≤ p) (g : SL(2, ZMod p)) :
    matrixZmodComplexDef_14 g * (matrixZmodComplexDef_14 g)ᴴ = 1 := by
  rw [eq_of_zmod_lem_74 hp, ← eq_of_zmod_lem_23 hp, mul_inv_cancel, zmod_eq_lem_90]

theorem mem_of_zmod_lem_17 (t : ZMod p) : zmodComplexDef_9 t ∈ aux_sym_540 p := by
  have h : ∀ u : ZMod p, (ZMod.stdAddChar u : ℂ) = ZMod.stdAddChar (1 : ZMod p) ^ u.val := by
    intro u
    have e : ((u.val : ℕ) : ZMod p) = u.val • (1 : ZMod p) := (nsmul_one _).symm
    conv_lhs => rw [← ZMod.natCast_zmod_val u, e]
    exact AddChar.map_nsmul_eq_pow _ _ _
  unfold zmodComplexDef_9 aux_sym_540
  rw [h ((48 : ZMod p)⁻¹ * t)]
  exact pow_mem (Subring.subset_closure (Set.mem_singleton (ZMod.stdAddChar (1 : ZMod p) : ℂ))) _

theorem mem_of_zmod_lem_14 (a : ZMod p) : zmodPrimeComplexDef_2 p a ∈ aux_sym_540 p := by
  rw [zmod_complex_eq_lem_18]
  exact intCast_mem _ _

theorem aux_mem_lem_342 : aux_sym_3533 p ∈ aux_sym_540 p := by
  refine Subring.sum_mem _ fun a _ => Subring.mul_mem _ (mem_of_zmod_lem_14 a) ?_
  rw [eq_of_zmod_lem_141]
  exact mem_of_zmod_lem_17 a

theorem complex_eq_lem_397 (hp : 5 ≤ p) : (p : ℂ) ^ 2 * (aux_sym_3533 p)⁻¹ = p * zmodPrimeComplexDef_2 p (-1) * aux_sym_3533 p := by
  have aux_sym_7803 := aux_eq_lem_16032 hp
  have hm := eq_of_zmod_lem_89 (p := p) (neg_ne_zero.mpr one_ne_zero)
  rw [mul_comm, inv_mul_eq_iff_eq_mul₀ (aux_ne_zero_lem_505 hp)]
  linear_combination (-(p : ℂ) * zmodPrimeComplexDef_2 p (-1)) * aux_sym_7803 - (p : ℂ) ^ 2 * hm

theorem complex_mem_of_zmod_lem (hp : 5 ≤ p) (g : SL(2, ZMod p)) (x y : ZMod p) :
    (p : ℂ) ^ 2 * matrixZmodComplexDef_14 g x y ∈ aux_sym_540 p := by
  have aux_sym_6094 : ((p : ℂ) ^ 2) ∈ aux_sym_540 p := Subring.pow_mem _ (natCast_mem _ p) _
  by_cases hc : g 1 0 = 0
  · rw [eq_of_zmod_lem_364 hc]
    split_ifs
    · exact Subring.mul_mem _ aux_sym_6094 (Subring.mul_mem _ (mem_of_zmod_lem_14 _) (mem_of_zmod_lem_17 _))
    · rw [mul_zero]
      exact Subring.zero_mem _
  · rw [eq_of_zmod_lem_109 hc, ← mul_assoc, ← mul_assoc, complex_eq_lem_397 hp]
    refine Subring.mul_mem _ (Subring.mul_mem _ (Subring.mul_mem _ (Subring.mul_mem _
      (natCast_mem _ p) (mem_of_zmod_lem_14 _)) aux_mem_lem_342) (mem_of_zmod_lem_14 _)) (mem_of_zmod_lem_17 _)

def matrixZmodPrimeDef_22 (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ where
  toFun := matrixZmodComplexDef_14
  map_one' := zmod_eq_lem_90
  map_mul' := eq_of_zmod_lem_23 hp

theorem aux_lem_1113 (hp : 5 ≤ p) : matrixZmodComplexDef_7 (matrixZmodPrimeDef_22 p hp) :=
  ⟨fun g => eq_of_zmod_lem_132 hp g, fun g x y => complex_mem_of_zmod_lem hp g x y,
    fun g hg => ⟨(aux_sym_3533 p)⁻¹ * zmodPrimeComplexDef_2 p (g 1 0), fun x y => eq_of_zmod_lem_109 hg x y⟩,
    fun g hg => ⟨zmodPrimeComplexDef_2 p (g 0 0), fun h => by rw [h, map_one], fun x y => eq_of_zmod_lem_364 hg x y⟩⟩

end AuxNs6167

theorem aux_lem_31480 : AuxNs6167 := fun p _ hp => ⟨AuxNs6167.matrixZmodPrimeDef_22 p hp, AuxNs6167.aux_lem_1113 hp⟩


end AuxNs3019
