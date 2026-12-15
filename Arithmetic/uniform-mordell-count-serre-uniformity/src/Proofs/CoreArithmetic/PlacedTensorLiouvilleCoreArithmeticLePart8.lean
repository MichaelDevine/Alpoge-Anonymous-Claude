module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart7

@[expose] public section

open Set

namespace PlacedTensorLiouville

namespace CoreArithmeticNs2526
variable {P : Type} {F : LogPlacedTensorCost P} {G : ConvexMeasureNs1390 P} {L : ℝ} {A B C D : P}

def IsCoreArithmeticLePred118 (G : ConvexMeasureNs1390 P) (A B C D : P) (x y : ℝ) : P := G.polynomial_rings_eq_lem_2166 (G.polynomial_rings_eq_lem_2166 A B x) (G.polynomial_rings_eq_lem_2166 D C x) y

theorem core_arithmetic_le_lem_3910 (complexAnalyticDef_134 : G.d B C ≤ L) (artin_galois_eq_lem_276 : G.d D A ≤ L) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    G.d (G.polynomial_rings_eq_lem_2166 A B x) (G.polynomial_rings_eq_lem_2166 D C x) ≤ L := by
  have h := G.convex_measure_le_lem_2248 A B D C hx
  rw [G.log_card_ne_zero_lem A D] at h
  nlinarith [hx.1, hx.2]

theorem abs_le_lem_1674 (matrixLinearDef_184 : G.d A B ≤ L) (complexAnalyticDef_134 : G.d B C ≤ L) (cd : G.d C D ≤ L) (artin_galois_eq_lem_276 : G.d D A ≤ L)
    {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1)
    (hy' : y' ∈ Icc (0 : ℝ) 1) :
    G.d (IsCoreArithmeticLePred118 G A B C D x y) (IsCoreArithmeticLePred118 G A B C D x' y') ≤ |x - x'| * L + |y - y'| * L := by
  refine (G.tensor_liouville_le_lem_212 _ (IsCoreArithmeticLePred118 G A B C D x' y) _).trans (add_le_add ?_ ?_)
  · have h := G.convex_measure_le_lem_2248 (G.polynomial_rings_eq_lem_2166 A B x) (G.polynomial_rings_eq_lem_2166 D C x) (G.polynomial_rings_eq_lem_2166 A B x') (G.polynomial_rings_eq_lem_2166 D C x') hy
    rw [G.abs_eq_lem_808 A B hx hx', G.abs_eq_lem_808 D C hx hx', G.log_card_ne_zero_lem D C] at h
    have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left matrixLinearDef_184 (abs_nonneg (x - x'))) (sub_nonneg.2 hy.2)
    have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cd (abs_nonneg (x - x'))) hy.1
    unfold IsCoreArithmeticLePred118
    linarith
  · rw [IsCoreArithmeticLePred118, IsCoreArithmeticLePred118, G.abs_eq_lem_808 _ _ hy hy']
    exact mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_3910 complexAnalyticDef_134 artin_galois_eq_lem_276 hx') (abs_nonneg _)

theorem core_arithmetic_le_lem_3950 {u v p : P} {r s h : ℝ} (hL : 0 ≤ L) (huv : L ≤ G.d u v) (hr : r ∈ Icc (0 : ℝ) 1)
    (hu : G.d u p ^ 2 ≤ L ^ 2 * (s ^ 2 + h)) (core_arithmetic_eq_lem_15176 : G.d v p ^ 2 ≤ L ^ 2 * ((1 - s) ^ 2 + h)) :
    G.d (G.polynomial_rings_eq_lem_2166 u v r) p ^ 2 ≤ L ^ 2 * ((r - s) ^ 2 + h) := by
  have core_arithmetic_mem_lem_832 := G.combinatoricsGraphDef_36 hr (G.prop_fld_1826 u v r hr).1 (G.prop_fld_1826 u v r hr).2 p
  have h₁ := mul_le_mul_of_nonneg_left hu (sub_nonneg.2 hr.2)
  have h₂ := mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_15176 hr.1
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL huv 2) (mul_nonneg hr.1 (sub_nonneg.2 hr.2))
  linarith

structure MatrixLinearExpansionNs (F : LogPlacedTensorCost P) (L : ℝ) (A B C D p : P) (ξ η : ℝ) : Prop where
  a : F.d A p ^ 2 ≤ L ^ 2 * (ξ ^ 2 + η ^ 2)
  b : F.d B p ^ 2 ≤ L ^ 2 * ((1 - ξ) ^ 2 + η ^ 2)
  c : F.d C p ^ 2 ≤ L ^ 2 * ((1 - ξ) ^ 2 + (1 - η) ^ 2)
  d : F.d D p ^ 2 ≤ L ^ 2 * (ξ ^ 2 + (1 - η) ^ 2)

namespace CoreArithmeticNs8

theorem core_arithmetic_eq_lem_23712 (h : CoreArithmeticNs8 G.toLogPlacedTensorCost L A B C D) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    G.d (G.polynomial_rings_eq_lem_2166 A B x) (G.polynomial_rings_eq_lem_2166 D C x) = L := by
  have supp_coeff_eq_lem_16 : G.d D C = L := G.log_card_ne_zero_lem C D ▸ h.cd
  refine le_antisymm (core_arithmetic_le_lem_3910 h.complexAnalyticDef_134.le h.artin_galois_eq_lem_276.le hx) (h.core_arithmetic_le_lem_162 hx.2 ?_ ?_ ?_ ?_)
  exacts [h.matrixLinearDef_184 ▸ (G.prop_fld_1826 A B x hx).1, h.matrixLinearDef_184 ▸ (G.prop_fld_1826 A B x hx).2, supp_coeff_eq_lem_16 ▸ (G.prop_fld_1826 D C x hx).1,
    supp_coeff_eq_lem_16 ▸ (G.prop_fld_1826 D C x hx).2]

theorem core_arithmetic_le_lem_6152 (h : CoreArithmeticNs8 G.toLogPlacedTensorCost L A B C D) {p : P} {ξ η x y : ℝ} (hp : MatrixLinearExpansionNs G.toLogPlacedTensorCost L A B C D p ξ η)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    G.d (IsCoreArithmeticLePred118 G A B C D x y) p ^ 2 ≤ L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) := by
  have h₁ := core_arithmetic_le_lem_3950 h.tensor_liouville_le_lem_6 h.matrixLinearDef_184.ge hx hp.a hp.b
  have h₂ := core_arithmetic_le_lem_3950 h.tensor_liouville_le_lem_6 (G.log_card_ne_zero_lem C D ▸ h.cd.ge) hx hp.d hp.c
  rw [add_comm] at h₁ h₂ ⊢
  exact core_arithmetic_le_lem_3950 h.tensor_liouville_le_lem_6 (h.core_arithmetic_eq_lem_23712 hx).ge hy h₁ h₂

theorem core_arithmetic_eq_lem_20974 (h : CoreArithmeticNs8 F L A B C D) : MatrixLinearExpansionNs F L A B C D A 0 0 :=
  ⟨by simp [F.tensor_liouville_eq_zero_lem_36], by simp [F.log_card_ne_zero_lem B A, h.matrixLinearDef_184], by rw [F.log_card_ne_zero_lem, h.ac]; linarith, by simp [h.artin_galois_eq_lem_276]⟩

theorem core_arithmetic_eq_lem_15028 (h : CoreArithmeticNs8 F L A B C D) : MatrixLinearExpansionNs F L A B C D B 1 0 :=
  ⟨by simp [h.matrixLinearDef_184], by simp [F.tensor_liouville_eq_zero_lem_36], by simp [F.log_card_ne_zero_lem C B, h.complexAnalyticDef_134], by rw [F.log_card_ne_zero_lem, h.IsMvpolyPolyCardExistsPred10]; linarith⟩

theorem core_arithmetic_eq_lem_13622 (h : CoreArithmeticNs8 F L A B C D) : MatrixLinearExpansionNs F L A B C D C 1 1 :=
  ⟨by rw [h.ac]; linarith, by simp [h.complexAnalyticDef_134], by simp [F.tensor_liouville_eq_zero_lem_36], by simp [F.log_card_ne_zero_lem D C, h.cd]⟩

theorem core_arithmetic_mem_lem_924 (h : CoreArithmeticNs8 F L A B C D) : MatrixLinearExpansionNs F L A B C D D 0 1 :=
  ⟨by simp [F.log_card_ne_zero_lem A D, h.artin_galois_eq_lem_276], by rw [h.IsMvpolyPolyCardExistsPred10]; linarith, by simp [h.cd], by simp [F.tensor_liouville_eq_zero_lem_36]⟩

theorem core_arithmetic_prop_lem_2792 (h : CoreArithmeticNs8 G.toLogPlacedTensorCost L A B C D) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    MatrixLinearExpansionNs G.toLogPlacedTensorCost L A B C D (IsCoreArithmeticLePred118 G A B C D x y) x y := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [G.log_card_ne_zero_lem]
  · exact (h.core_arithmetic_le_lem_6152 h.core_arithmetic_eq_lem_20974 hx hy).trans_eq (by ring)
  · exact (h.core_arithmetic_le_lem_6152 h.core_arithmetic_eq_lem_15028 hx hy).trans_eq (by ring)
  · exact (h.core_arithmetic_le_lem_6152 h.core_arithmetic_eq_lem_13622 hx hy).trans_eq (by ring)
  · exact (h.core_arithmetic_le_lem_6152 h.core_arithmetic_mem_lem_924 hx hy).trans_eq (by ring)

theorem core_arithmetic_le_lem_2188 (h : CoreArithmeticNs8 G.toLogPlacedTensorCost L A B C D) :
    L ≤ G.d (IsCoreArithmeticLePred118 G A B C D 0 (1 / 2)) (IsCoreArithmeticLePred118 G A B C D 1 (1 / 2)) := by
  have hL := h.tensor_liouville_le_lem_6
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hl := h.core_arithmetic_prop_lem_2792 (left_mem_Icc.2 zero_le_one) hm
  have hr := h.core_arithmetic_prop_lem_2792 (right_mem_Icc.2 zero_le_one) hm
  have det_eq_lem_278 : ∀ {u v m : P}, G.d u v = L → G.d u m ^ 2 ≤ (L / 2) ^ 2 → G.d v m ^ 2 ≤ (L / 2) ^ 2 →
      G.d u m = 1 / 2 * L ∧ G.d m v = (1 - 1 / 2) * L := fun {u v m} huv hu core_arithmetic_eq_lem_15176 => by
    have h₁ := le_of_sq_le_sq hu (by positivity)
    have h₂ := le_of_sq_le_sq core_arithmetic_eq_lem_15176 (by positivity)
    have h₃ := G.tensor_liouville_le_lem_212 u m v
    rw [G.log_card_ne_zero_lem v m] at h₂
    constructor <;> linarith
  obtain ⟨l₁, l₂⟩ := det_eq_lem_278 h.artin_galois_eq_lem_276 (hl.d.trans_eq (by ring)) (hl.a.trans_eq (by ring))
  obtain ⟨r₁, r₂⟩ := det_eq_lem_278 (G.log_card_ne_zero_lem B C ▸ h.complexAnalyticDef_134) (hr.c.trans_eq (by ring)) (hr.b.trans_eq (by ring))
  exact h.core_arithmetic_prop_lem_40.core_arithmetic_prop_lem_40.core_arithmetic_prop_lem_40.core_arithmetic_le_lem_162 (by norm_num) l₁ l₂ r₁ r₂

theorem core_arithmetic_le_lem_506 (h : CoreArithmeticNs8 G.toLogPlacedTensorCost L A B C D) {x x' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) :
    L ^ 2 * (x - x') ^ 2 ≤ G.d (IsCoreArithmeticLePred118 G A B C D x (1 / 2)) (IsCoreArithmeticLePred118 G A B C D x' (1 / 2)) ^ 2 := by
  wlog hle : x ≤ x' generalizing x x'
  · rw [G.log_card_ne_zero_lem, ← neg_sub, neg_sq]
    exact this hx' hx (not_le.1 hle).le
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h₀ := abs_le_lem_1674 h.matrixLinearDef_184.le h.complexAnalyticDef_134.le h.cd.le h.artin_galois_eq_lem_276.le (left_mem_Icc.2 zero_le_one) hm hx hm
  have h₁ := abs_le_lem_1674 h.matrixLinearDef_184.le h.complexAnalyticDef_134.le h.cd.le h.artin_galois_eq_lem_276.le hx' hm (right_mem_Icc.2 zero_le_one) hm
  rw [sub_self, abs_zero, abs_of_nonpos (by linarith [hx.1])] at h₀
  rw [sub_self, abs_zero, abs_of_nonpos (by linarith [hx'.2])] at h₁
  have t₁ := G.tensor_liouville_le_lem_212 (IsCoreArithmeticLePred118 G A B C D 0 (1 / 2)) (IsCoreArithmeticLePred118 G A B C D x (1 / 2)) (IsCoreArithmeticLePred118 G A B C D 1 (1 / 2))
  have t₂ := G.tensor_liouville_le_lem_212 (IsCoreArithmeticLePred118 G A B C D x (1 / 2)) (IsCoreArithmeticLePred118 G A B C D x' (1 / 2)) (IsCoreArithmeticLePred118 G A B C D 1 (1 / 2))
  have := pow_le_pow_left₀ (mul_nonneg h.tensor_liouville_le_lem_6 (sub_nonneg.2 hle))
    (show L * (x' - x) ≤ G.d (IsCoreArithmeticLePred118 G A B C D x (1 / 2)) (IsCoreArithmeticLePred118 G A B C D x' (1 / 2)) by linarith [h.core_arithmetic_le_lem_2188]) 2
  linarith

theorem core_arithmetic_le_lem_2834 (h : CoreArithmeticNs8 G.toLogPlacedTensorCost L A B C D) {p : P} {ξ η x y : ℝ} (hp : MatrixLinearExpansionNs G.toLogPlacedTensorCost L A B C D p ξ η)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hmid : L ^ 2 * ((x - ξ) ^ 2 + (1 / 2 - η) ^ 2) ≤ G.d (IsCoreArithmeticLePred118 G A B C D x (1 / 2)) p ^ 2) :
    L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) ≤ G.d (IsCoreArithmeticLePred118 G A B C D x y) p ^ 2 := by
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have col : ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      G.d (IsCoreArithmeticLePred118 G A B C D x s) (IsCoreArithmeticLePred118 G A B C D x t) = |s - t| * L := fun hs ht => by
    rw [IsCoreArithmeticLePred118, IsCoreArithmeticLePred118, G.abs_eq_lem_808 _ _ hs ht, h.core_arithmetic_eq_lem_23712 hx]
  rcases h.tensor_liouville_le_lem_6.eq_or_lt with rfl | hL
  · simpa using sq_nonneg _
  obtain ⟨e, he, s, hs, h₁, h₂, h₃, coreArithmeticDef_2274⟩ : ∃ e ∈ Icc (0 : ℝ) 1, ∃ s ≥ 0, |y - 1 / 2| = s ∧ |1 / 2 - e| = 1 / 2 ∧
      |y - e| = s + 1 / 2 ∧
      (s + 1 / 2) * (1 / 2 - η) ^ 2 = (y - η) ^ 2 / 2 + s * (e - η) ^ 2 - s * (s + 1 / 2) / 2 := by
    rcases le_total y (1 / 2) with hle | hle
    · refine ⟨1, right_mem_Icc.2 zero_le_one, 1 / 2 - y, by linarith, ?_, by norm_num, ?_, by ring⟩
      · rw [abs_of_nonpos (by linarith), neg_sub]
      · rw [abs_of_nonpos (by linarith [hy.2])]; ring
    · refine ⟨0, left_mem_Icc.2 zero_le_one, y - 1 / 2, by linarith, abs_of_nonneg (by linarith), by norm_num, ?_,
        by ring⟩
      rw [abs_of_nonneg (by linarith [hy.1])]; ring
  have key := core_arithmetic_le_lem_2786 G.toLogPlacedTensorCost (col hy hm) (col hm he) (by rw [col hy he, h₁, h₂, h₃]; ring) p
  rw [h₁, h₂] at key
  have artin_galois_eq_lem_4406 : (s + 1 / 2) * G.d (IsCoreArithmeticLePred118 G A B C D x (1 / 2)) p ^ 2 ≤ G.d (IsCoreArithmeticLePred118 G A B C D x y) p ^ 2 / 2 +
      s * G.d (IsCoreArithmeticLePred118 G A B C D x e) p ^ 2 - s * (s + 1 / 2) * L ^ 2 / 2 := le_of_mul_le_mul_left (by linarith) hL
  have h₄ := mul_le_mul_of_nonneg_left (h.core_arithmetic_le_lem_6152 hp hx he) hs
  have h₅ := mul_le_mul_of_nonneg_left hmid (show 0 ≤ s + 1 / 2 by linarith)
  have h₆ := congrArg (L ^ 2 * ·) coreArithmeticDef_2274
  beta_reduce at h₆
  linarith

theorem core_arithmetic_le_lem_5974 (h : CoreArithmeticNs8 G.toLogPlacedTensorCost L A B C D) {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1) :
    L ^ 2 * ((x - x') ^ 2 + (y - y') ^ 2) ≤ G.d (IsCoreArithmeticLePred118 G A B C D x y) (IsCoreArithmeticLePred118 G A B C D x' y') ^ 2 := by
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine h.core_arithmetic_le_lem_2834 (h.core_arithmetic_prop_lem_2792 hx' hy') hx hy ?_
  have := h.core_arithmetic_le_lem_2834 (h.core_arithmetic_prop_lem_2792 hx hm) hx' hy' (by simpa using h.core_arithmetic_le_lem_506 hx' hx)
  rw [G.log_card_ne_zero_lem]
  linarith

theorem core_arithmetic_eq_lem_20464 (h : CoreArithmeticNs8 G.toLogPlacedTensorCost L A B C D) {p : P} {ξ η x y : ℝ} (hp : MatrixLinearExpansionNs G.toLogPlacedTensorCost L A B C D p ξ η)
    (hξ : ξ ∈ Icc (0 : ℝ) 1) (hη : η ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    G.d (IsCoreArithmeticLePred118 G A B C D x y) p ^ 2 = L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) := by
  refine le_antisymm (h.core_arithmetic_le_lem_6152 hp hx hy) ((h.core_arithmetic_le_lem_5974 hx hy hξ hη).trans (pow_le_pow_left₀ (G.tensor_liouville_eq_zero_lem_14 _ _) ?_ 2))
  have h0 : G.d (IsCoreArithmeticLePred118 G A B C D ξ η) p = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by simpa using h.core_arithmetic_le_lem_6152 hp hξ hη) (sq_nonneg _))
  have := G.tensor_liouville_le_lem_212 (IsCoreArithmeticLePred118 G A B C D x y) p (IsCoreArithmeticLePred118 G A B C D ξ η)
  rwa [G.log_card_ne_zero_lem p, h0, add_zero] at this

end CoreArithmeticNs8

end CoreArithmeticNs2526

end PlacedTensorLiouville
