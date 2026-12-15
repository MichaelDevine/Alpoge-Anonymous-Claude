module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart16

@[expose] public section

open Set

namespace PlacedTensorLiouville

namespace CoreArithmeticNs2526
variable {P : Type} {F : LogPlacedTensorCost P} {G : ConvexMeasureNs1390 P} {L : ℝ} {A B C D : P}

def IsCoreArithmeticLePred118 (G : ConvexMeasureNs1390 P) (A B C D : P) (x y : ℝ) : P := G.polynomial_rings_eq_lem_2166 (G.polynomial_rings_eq_lem_2166 A B x) (G.polynomial_rings_eq_lem_2166 D C x) y

private theorem abelian_heights_iff_lem_62 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem core_arithmetic_le_lem_3910 (complexAnalyticDef_134 : G.d B C ≤ L) (artin_galois_eq_lem_276 : G.d D A ≤ L) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    G.d (G.polynomial_rings_eq_lem_2166 A B x) (G.polynomial_rings_eq_lem_2166 D C x) ≤ L := by
  have := G.convex_measure_le_lem_2248 A B D C hx
  rw [G.log_card_ne_zero_lem A D] at this
  nlinarith [hx.1, hx.2]

theorem abs_le_lem_1674 (matrixLinearDef_184 : G.d A B ≤ L) (complexAnalyticDef_134 : G.d B C ≤ L) (cd : G.d C D ≤ L)
    (artin_galois_eq_lem_276 : G.d D A ≤ L) {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1) :
    G.d (IsCoreArithmeticLePred118 G A B C D x y) (IsCoreArithmeticLePred118 G A B C D x' y') ≤ |x - x'| * L + |y - y'| * L := by
  have h1 := G.convex_measure_le_lem_2248 (G.polynomial_rings_eq_lem_2166 A B x) (G.polynomial_rings_eq_lem_2166 D C x) (G.polynomial_rings_eq_lem_2166 A B x') (G.polynomial_rings_eq_lem_2166 D C x') hy
  rw [G.abs_eq_lem_808 A B hx hx', G.abs_eq_lem_808 D C hx hx', G.log_card_ne_zero_lem D C] at h1
  have := G.tensor_liouville_le_lem_212 (IsCoreArithmeticLePred118 G A B C D x y) (IsCoreArithmeticLePred118 G A B C D x' y) (IsCoreArithmeticLePred118 G A B C D x' y')
  simp only [IsCoreArithmeticLePred118] at this ⊢
  have a0 := abs_nonneg (x - x')
  nlinarith [mul_le_mul_of_nonneg_left matrixLinearDef_184 a0, mul_le_mul_of_nonneg_left cd a0, hy.1, hy.2,
    mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_3910 complexAnalyticDef_134 artin_galois_eq_lem_276 hx') (abs_nonneg (y - y')),
    G.abs_eq_lem_808 (G.polynomial_rings_eq_lem_2166 A B x') (G.polynomial_rings_eq_lem_2166 D C x') hy hy']

theorem core_arithmetic_le_lem_3950 {u v p : P} {r s h : ℝ} (hL : 0 ≤ L) (huv : L ≤ G.d u v)
    (hr : r ∈ Icc (0 : ℝ) 1) (hu : G.d u p ^ 2 ≤ L ^ 2 * (s ^ 2 + h))
    (core_arithmetic_eq_lem_15176 : G.d v p ^ 2 ≤ L ^ 2 * ((1 - s) ^ 2 + h)) :
    G.d (G.polynomial_rings_eq_lem_2166 u v r) p ^ 2 ≤ L ^ 2 * ((r - s) ^ 2 + h) := by
  have hc := G.combinatoricsGraphDef_36 hr (G.prop_fld_1826 u v r hr).1 (G.prop_fld_1826 u v r hr).2 p
  have h1 := sub_nonneg.2 hr.2
  nlinarith [mul_le_mul_of_nonneg_left hu h1, mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_15176 hr.1,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL huv 2) (mul_nonneg hr.1 h1)]

structure MatrixLinearExpansionNs (F : LogPlacedTensorCost P) (L : ℝ) (A B C D p : P) (ξ η : ℝ) : Prop where
  a : F.d A p ^ 2 ≤ L ^ 2 * (ξ ^ 2 + η ^ 2)
  b : F.d B p ^ 2 ≤ L ^ 2 * ((1 - ξ) ^ 2 + η ^ 2)
  c : F.d C p ^ 2 ≤ L ^ 2 * ((1 - ξ) ^ 2 + (1 - η) ^ 2)
  d : F.d D p ^ 2 ≤ L ^ 2 * (ξ ^ 2 + (1 - η) ^ 2)

private theorem coreArithmeticDef_2130 {X M E z : P} {s a b c : ℝ} (hL : 0 < L) (hs : 0 ≤ s)
    (h₁ : F.d X M = s * L) (h₂ : F.d M E = 1 / 2 * L) (h₃ : F.d X E = s * L + 1 / 2 * L)
    (hM : L ^ 2 * a ≤ F.d M z ^ 2) (hE : F.d E z ^ 2 ≤ L ^ 2 * b)
    (hc : c = (2 * s + 1) * a - 2 * s * b + s * (s + 1 / 2)) : L ^ 2 * c ≤ F.d X z ^ 2 := by
  have := core_arithmetic_le_lem_2786 F h₁ h₂ h₃ z
  have : (s + 1 / 2) * F.d M z ^ 2 ≤
      1 / 2 * F.d X z ^ 2 + s * F.d E z ^ 2 - s / 2 * (s + 1 / 2) * L ^ 2 :=
    le_of_mul_le_mul_left (by linarith) hL
  subst hc
  linarith [mul_le_mul_of_nonneg_left hM (by linarith : (0 : ℝ) ≤ 2 * s + 1),
    mul_le_mul_of_nonneg_left hE hs]

namespace CoreArithmeticNs8

theorem core_arithmetic_eq_lem_23712 (h : CoreArithmeticNs8 G.toLogPlacedTensorCost L A B C D) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    G.d (G.polynomial_rings_eq_lem_2166 A B x) (G.polynomial_rings_eq_lem_2166 D C x) = L := by
  have h1 := G.prop_fld_1826 A B x hx
  have h2 := G.prop_fld_1826 D C x hx
  rw [h.matrixLinearDef_184] at h1
  rw [G.log_card_ne_zero_lem D C, h.cd] at h2
  exact le_antisymm (core_arithmetic_le_lem_3910 h.complexAnalyticDef_134.le h.artin_galois_eq_lem_276.le hx) (h.core_arithmetic_le_lem_162 hx.2 h1.1 h1.2 h2.1 h2.2)

theorem core_arithmetic_le_lem_6152 (h : CoreArithmeticNs8 G.toLogPlacedTensorCost L A B C D) {p : P} {ξ η x y : ℝ}
    (hp : MatrixLinearExpansionNs G.toLogPlacedTensorCost L A B C D p ξ η) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    G.d (IsCoreArithmeticLePred118 G A B C D x y) p ^ 2 ≤ L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) := by
  have hL := h.tensor_liouville_le_lem_6
  have e1 := core_arithmetic_le_lem_3950 hL h.matrixLinearDef_184.ge hx hp.a hp.b
  have e2 := core_arithmetic_le_lem_3950 hL (by rw [G.log_card_ne_zero_lem]; exact h.cd.ge) hx hp.d hp.c
  have matrix_linear_eq_lem_9940 := core_arithmetic_le_lem_3950 (p := p) (s := η) (h := (x - ξ) ^ 2) hL (h.core_arithmetic_eq_lem_23712 hx).ge hy
    (by linarith) (by linarith)
  unfold IsCoreArithmeticLePred118
  linarith

theorem core_arithmetic_eq_lem_20974 (h : CoreArithmeticNs8 F L A B C D) : MatrixLinearExpansionNs F L A B C D A 0 0 := by
  constructor <;> simp [F.tensor_liouville_eq_zero_lem_36, F.log_card_ne_zero_lem B A, F.log_card_ne_zero_lem C A, h.matrixLinearDef_184, h.ac, h.artin_galois_eq_lem_276] <;> linarith

theorem core_arithmetic_eq_lem_15028 (h : CoreArithmeticNs8 F L A B C D) : MatrixLinearExpansionNs F L A B C D B 1 0 := by
  constructor <;> simp [F.tensor_liouville_eq_zero_lem_36, F.log_card_ne_zero_lem C B, F.log_card_ne_zero_lem D B, h.matrixLinearDef_184, h.complexAnalyticDef_134, h.IsMvpolyPolyCardExistsPred10] <;> linarith

theorem core_arithmetic_eq_lem_13622 (h : CoreArithmeticNs8 F L A B C D) : MatrixLinearExpansionNs F L A B C D C 1 1 := by
  constructor <;> simp [F.tensor_liouville_eq_zero_lem_36, F.log_card_ne_zero_lem D C, h.ac, h.complexAnalyticDef_134, h.cd] <;> linarith

theorem core_arithmetic_mem_lem_924 (h : CoreArithmeticNs8 F L A B C D) : MatrixLinearExpansionNs F L A B C D D 0 1 := by
  constructor <;> simp [F.tensor_liouville_eq_zero_lem_36, F.log_card_ne_zero_lem A D, h.artin_galois_eq_lem_276, h.IsMvpolyPolyCardExistsPred10, h.cd] <;> linarith

theorem core_arithmetic_prop_lem_2792 (h : CoreArithmeticNs8 G.toLogPlacedTensorCost L A B C D) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) : MatrixLinearExpansionNs G.toLogPlacedTensorCost L A B C D (IsCoreArithmeticLePred118 G A B C D x y) x y :=
  ⟨by rw [G.log_card_ne_zero_lem]; linarith [h.core_arithmetic_le_lem_6152 h.core_arithmetic_eq_lem_20974 hx hy],
    by rw [G.log_card_ne_zero_lem]; linarith [h.core_arithmetic_le_lem_6152 h.core_arithmetic_eq_lem_15028 hx hy],
    by rw [G.log_card_ne_zero_lem]; linarith [h.core_arithmetic_le_lem_6152 h.core_arithmetic_eq_lem_13622 hx hy],
    by rw [G.log_card_ne_zero_lem]; linarith [h.core_arithmetic_le_lem_6152 h.core_arithmetic_mem_lem_924 hx hy]⟩

private theorem sum_exists_lem_32 {p q m : P} (hpq : F.d p q = L) (hp : F.d p m ^ 2 ≤ L ^ 2 / 4)
    (hq : F.d q m ^ 2 ≤ L ^ 2 / 4) : F.d p m = 1 / 2 * L ∧ F.d m q = (1 - 1 / 2) * L := by
  have hL : 0 ≤ L := hpq ▸ F.tensor_liouville_eq_zero_lem_14 p q
  have h1 : F.d p m ≤ L / 2 := by nlinarith [F.tensor_liouville_eq_zero_lem_14 p m]
  have h2 : F.d q m ≤ L / 2 := by nlinarith [F.tensor_liouville_eq_zero_lem_14 q m]
  have := F.tensor_liouville_le_lem_212 p m q
  rw [F.log_card_ne_zero_lem m q] at this ⊢
  constructor <;> linarith

theorem core_arithmetic_le_lem_2188 (h : CoreArithmeticNs8 G.toLogPlacedTensorCost L A B C D) :
    L ≤ G.d (IsCoreArithmeticLePred118 G A B C D 0 (1 / 2)) (IsCoreArithmeticLePred118 G A B C D 1 (1 / 2)) := by
  have h0 := h.core_arithmetic_prop_lem_2792 (x := 0) ⟨le_rfl, zero_le_one⟩ abelian_heights_iff_lem_62
  have h1 := h.core_arithmetic_prop_lem_2792 (x := 1) ⟨zero_le_one, le_rfl⟩ abelian_heights_iff_lem_62
  obtain ⟨z₁, z₂⟩ := sum_exists_lem_32 (m := IsCoreArithmeticLePred118 G A B C D 0 (1 / 2)) h.artin_galois_eq_lem_276 (by linarith [h0.d])
    (by linarith [h0.a])
  obtain ⟨u₁, tensorLiouvilleDef_56⟩ := sum_exists_lem_32 (m := IsCoreArithmeticLePred118 G A B C D 1 (1 / 2)) ((G.log_card_ne_zero_lem C B).trans h.complexAnalyticDef_134)
    (by linarith [h1.c]) (by linarith [h1.b])
  exact h.core_arithmetic_prop_lem_40.core_arithmetic_prop_lem_40.core_arithmetic_prop_lem_40.core_arithmetic_le_lem_162 (by norm_num) z₁ z₂ u₁ tensorLiouvilleDef_56

theorem core_arithmetic_le_lem_506 (h : CoreArithmeticNs8 G.toLogPlacedTensorCost L A B C D) {x x' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) :
    L ^ 2 * (x - x') ^ 2 ≤ G.d (IsCoreArithmeticLePred118 G A B C D x (1 / 2)) (IsCoreArithmeticLePred118 G A B C D x' (1 / 2)) ^ 2 := by
  wlog hxx : x ≤ x' generalizing x x'
  · have := this hx' hx (by linarith)
    rw [G.log_card_ne_zero_lem]
    linarith
  have l1 := abs_le_lem_1674 h.matrixLinearDef_184.le h.complexAnalyticDef_134.le h.cd.le h.artin_galois_eq_lem_276.le ⟨le_rfl, zero_le_one⟩ abelian_heights_iff_lem_62 hx
    abelian_heights_iff_lem_62
  have sqrtNormIntegralDef := abs_le_lem_1674 h.matrixLinearDef_184.le h.complexAnalyticDef_134.le h.cd.le h.artin_galois_eq_lem_276.le hx' abelian_heights_iff_lem_62 ⟨zero_le_one, le_rfl⟩
    abelian_heights_iff_lem_62
  rw [abs_of_nonpos (by linarith [hx.1]), sub_self, abs_zero] at l1
  rw [abs_of_nonpos (by linarith [hx'.2]), sub_self, abs_zero] at sqrtNormIntegralDef
  set S := IsCoreArithmeticLePred118 G A B C D
  have key : (x' - x) * L ≤ G.d (S x (1 / 2)) (S x' (1 / 2)) := by
    linarith [h.core_arithmetic_le_lem_2188, G.tensor_liouville_le_lem_212 (S 0 (1 / 2)) (S x (1 / 2)) (S 1 (1 / 2)),
      G.tensor_liouville_le_lem_212 (S x (1 / 2)) (S x' (1 / 2)) (S 1 (1 / 2))]
  linarith [pow_le_pow_left₀ (mul_nonneg (sub_nonneg.2 hxx) h.tensor_liouville_le_lem_6) key 2]

theorem core_arithmetic_le_lem_2834 (h : CoreArithmeticNs8 G.toLogPlacedTensorCost L A B C D) {p : P} {ξ η x y : ℝ}
    (hp : MatrixLinearExpansionNs G.toLogPlacedTensorCost L A B C D p ξ η) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hmid : L ^ 2 * ((x - ξ) ^ 2 + (1 / 2 - η) ^ 2) ≤ G.d (IsCoreArithmeticLePred118 G A B C D x (1 / 2)) p ^ 2) :
    L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) ≤ G.d (IsCoreArithmeticLePred118 G A B C D x y) p ^ 2 := by
  rcases h.tensor_liouville_le_lem_6.eq_or_lt with hL | hL
  · rw [← hL]
    linarith [sq_nonneg (G.d (IsCoreArithmeticLePred118 G A B C D x y) p)]
  have hd : ∀ {t t'}, t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 →
      G.d (IsCoreArithmeticLePred118 G A B C D x t) (IsCoreArithmeticLePred118 G A B C D x t') = |t - t'| * L := fun ht ht' => by
    simp only [IsCoreArithmeticLePred118, G.abs_eq_lem_808 _ _ ht ht', h.core_arithmetic_eq_lem_23712 hx]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rcases le_total y (1 / 2) with h' | h'
  · exact coreArithmeticDef_2130 (s := 1 / 2 - y) hL (by linarith)
      ((hd hy abelian_heights_iff_lem_62).trans (by rw [abs_of_nonpos (by linarith)]; ring))
      ((hd abelian_heights_iff_lem_62 h1).trans (by rw [abs_of_nonpos (by norm_num)]; ring))
      ((hd hy h1).trans (by rw [abs_of_nonpos (by linarith)]; ring)) hmid (h.core_arithmetic_le_lem_6152 hp hx h1)
      (by ring)
  · exact coreArithmeticDef_2130 (s := y - 1 / 2) hL (by linarith)
      ((hd hy abelian_heights_iff_lem_62).trans (by rw [abs_of_nonneg (by linarith)]))
      ((hd abelian_heights_iff_lem_62 h0).trans (by rw [abs_of_nonneg (by norm_num)]; ring))
      ((hd hy h0).trans (by rw [abs_of_nonneg (by linarith)]; ring)) hmid (h.core_arithmetic_le_lem_6152 hp hx h0)
      (by ring)

theorem core_arithmetic_le_lem_5974 (h : CoreArithmeticNs8 G.toLogPlacedTensorCost L A B C D) {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1) :
    L ^ 2 * ((x - x') ^ 2 + (y - y') ^ 2) ≤
      G.d (IsCoreArithmeticLePred118 G A B C D x y) (IsCoreArithmeticLePred118 G A B C D x' y') ^ 2 := by
  have h1 := h.core_arithmetic_le_lem_2834 (h.core_arithmetic_prop_lem_2792 hx abelian_heights_iff_lem_62) hx' hy'
    (by linarith [h.core_arithmetic_le_lem_506 hx' hx])
  exact h.core_arithmetic_le_lem_2834 (h.core_arithmetic_prop_lem_2792 hx' hy') hx hy (by rw [G.log_card_ne_zero_lem]; linarith)

theorem core_arithmetic_eq_lem_20464 (h : CoreArithmeticNs8 G.toLogPlacedTensorCost L A B C D) {p : P} {ξ η x y : ℝ}
    (hp : MatrixLinearExpansionNs G.toLogPlacedTensorCost L A B C D p ξ η) (hξ : ξ ∈ Icc (0 : ℝ) 1) (hη : η ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    G.d (IsCoreArithmeticLePred118 G A B C D x y) p ^ 2 = L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) := by
  refine le_antisymm (h.core_arithmetic_le_lem_6152 hp hx hy) ?_
  have hb : G.d (IsCoreArithmeticLePred118 G A B C D ξ η) p = 0 := by
    nlinarith [G.tensor_liouville_eq_zero_lem_14 (IsCoreArithmeticLePred118 G A B C D ξ η) p, h.core_arithmetic_le_lem_6152 hp hξ hη]
  have t := G.tensor_liouville_le_lem_212 (IsCoreArithmeticLePred118 G A B C D x y) p (IsCoreArithmeticLePred118 G A B C D ξ η)
  rw [G.log_card_ne_zero_lem p, hb] at t
  linarith [pow_le_pow_left₀ (G.tensor_liouville_eq_zero_lem_14 _ _) t 2, h.core_arithmetic_le_lem_5974 hx hy hξ hη]

end CoreArithmeticNs8

end CoreArithmeticNs2526

end PlacedTensorLiouville
