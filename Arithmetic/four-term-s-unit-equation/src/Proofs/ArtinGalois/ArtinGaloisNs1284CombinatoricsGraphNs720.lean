import Proofs.ArtinGalois.ArtinGaloisNs1284AbsSumNe

noncomputable section

namespace Arithmetic2.ArtinGaloisNs1284

open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 IntermediateField

namespace ArtinGaloisNs688

variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}

structure CombinatoricsGraphNs720 (w : Valuation F Γ) (δ : F → F) : Prop where
  add : ∀ g h, w (δ (g + h) - δ g - δ h) ≤ w 2 * max (w g) (w h)
  mul : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h)
  prime : w (δ 2 - 2) ≤ w 2 * w 2

theorem core_arithmetic_prop_lem_874 (h : ConvexMeasureNs14 2 w δ) : CombinatoricsGraphNs720 w δ where
  add g k := by simpa using h.add g k
  mul g k := by simpa using h.mul g k
  prime := by simpa using h.prime

theorem polynomial_rings_eq_zero_lem (h : CombinatoricsGraphNs720 w δ) : δ 0 = 0 := by
  have h1 := h.add 0 0
  rw [add_zero, Valuation.map_zero, max_self, mul_zero,
    show δ 0 - δ 0 - δ 0 = -δ 0 by ring, Valuation.map_neg] at h1
  exact (Valuation.zero_iff w).1 (le_antisymm h1 zero_le)

theorem artin_galois_le_lem_1080 (h : CombinatoricsGraphNs720 w δ) : w (δ 1) ≤ w 2 := by
  have h1 := h.mul 1 1
  rw [mul_one, Valuation.map_one, mul_one, mul_one, one_mul,
    show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h1
  exact h1

theorem artin_galois_le_lem_3034 (h : CombinatoricsGraphNs720 w δ) : w (δ (-1)) ≤ w 2 := by
  have h1 := h.add 1 (-1)
  rw [Valuation.map_neg, Valuation.map_one, max_self, mul_one, add_neg_cancel, polynomial_rings_eq_zero_lem h] at h1
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact w.map_sub_le (by rw [Valuation.map_neg]; exact h1) (artin_galois_le_lem_1080 h)

theorem artin_galois_le_lem_588 (h : CombinatoricsGraphNs720 w δ) (g k : F) :
    w (δ (g - k) - δ g + δ k) ≤ w 2 * max (w g) (w k) := by
  have h1 := h.add g (-k)
  have h2 := h.mul (-1) k
  rw [Valuation.map_neg] at h1
  rw [Valuation.map_neg, Valuation.map_one, one_mul, neg_one_mul] at h2
  have e : δ (g - k) - δ g + δ k = (δ (g + -k) - δ g - δ (-k)) +
      (δ (-k) - -1 * δ k - k * δ (-1)) + k * δ (-1) := by
    rw [← sub_eq_add_neg]; ring
  rw [e]
  refine w.map_add_le (w.map_add_le h1 (h2.trans ?_)) ?_
  · exact mul_le_mul' le_rfl (le_max_right _ _)
  · rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul' (artin_galois_le_lem_3034 h) (le_max_right _ _)

theorem matrix_linear_eq_lem_192 (h : CombinatoricsGraphNs720 w δ) (X : F) :
    w (δ (X * (X + 2)) - 2 * (X + 1) * δ X - 2 * X) ≤ w 2 * (w X * max (w X) (w 2)) := by
  have e1 := h.add X 2
  have e0 := h.prime
  have e2 := h.mul X (X + 2)
  have e : δ (X * (X + 2)) - 2 * (X + 1) * δ X - 2 * X = (δ (X * (X + 2)) - X * δ (X + 2) -
      (X + 2) * δ X) + X * (δ (X + 2) - δ X - δ 2) + X * (δ 2 - 2) := by ring
  rw [e]
  refine w.map_add_le (w.map_add_le (e2.trans ?_) ?_) ?_
  · exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (w.map_add X 2))
  · rw [Valuation.map_mul]
    calc w X * w (δ (X + 2) - δ X - δ 2) ≤ w X * (w 2 * max (w X) (w 2)) :=
          mul_le_mul' le_rfl e1
      _ = w 2 * (w X * max (w X) (w 2)) := by rw [mul_left_comm]
  · rw [Valuation.map_mul]
    calc w X * w (δ 2 - 2) ≤ w X * (w 2 * max (w X) (w 2)) :=
          mul_le_mul' le_rfl (e0.trans (mul_le_mul' le_rfl (le_max_right _ _)))
      _ = w 2 * (w X * max (w X) (w 2)) := by rw [mul_left_comm]

theorem matrix_linear_prop_of_matrix_lem (h : CombinatoricsGraphNs720 w δ) (hc : w 2 ≤ 1) (x0 x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 : F) (M : Γ)
    (h0 : w x0 ≤ M) (h1 : w x1 ≤ M) (h2 : w core_arithmetic_le_lem_5742 ≤ M) (h3 : w core_arithmetic_le_lem_5916 ≤ M)
    (hr : x0 ^ 2 + core_arithmetic_le_lem_5916 ^ 2 = x1 ^ 2 + core_arithmetic_le_lem_5742 ^ 2) :
    w (2 * (x0 * δ x0 + core_arithmetic_le_lem_5916 * δ core_arithmetic_le_lem_5916 - x1 * δ x1 - core_arithmetic_le_lem_5742 * δ core_arithmetic_le_lem_5742) + (x0 + core_arithmetic_le_lem_5916 - x1 - core_arithmetic_le_lem_5742) ^ 2) ≤
      w 2 * w 2 * (M * M) := by
  obtain ⟨P, hP⟩ : ∃ P, P = x0 + core_arithmetic_le_lem_5916 := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = x1 + core_arithmetic_le_lem_5742 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = P - V := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = x0 * core_arithmetic_le_lem_5916 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = x1 * core_arithmetic_le_lem_5742 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = y - z := ⟨_, rfl⟩
  obtain ⟨MatrixLinearNs1474, hV2⟩ : ∃ MatrixLinearNs1474, MatrixLinearNs1474 = 2 * V := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = T + MatrixLinearNs1474 := ⟨_, rfl⟩
  have hTU : T * U = 2 * W := by subst_vars; linear_combination hr
  set c := w 2 with h_step_hyp_53444
  have e1 := h.mul T U
  rw [hTU] at e1
  have e2 := h.mul 2 W
  have matrix_linear_eq_lem_9940 := h.prime
  have matrix_linear_eq_lem_662 := h.add T MatrixLinearNs1474
  rw [← hU] at matrix_linear_eq_lem_662
  have matrix_linear_eq_lem_8308 := h.mul 2 V
  rw [← hV2] at matrix_linear_eq_lem_8308
  have core_arithmetic_eq_lem_18972 := artin_galois_le_lem_588 h P V
  rw [← hT] at core_arithmetic_eq_lem_18972
  have h_eq_hyp_5750 := h.add x0 core_arithmetic_le_lem_5916
  rw [← hP] at h_eq_hyp_5750
  have witt_subspace_eq_lem_2668 := h.add x1 core_arithmetic_le_lem_5742
  rw [← hV] at witt_subspace_eq_lem_2668
  have core_arithmetic_eq_lem_2660 := artin_galois_le_lem_588 h y z
  rw [← hW] at core_arithmetic_eq_lem_2660
  have artin_galois_ne_zero_lem_828 := h.mul x0 core_arithmetic_le_lem_5916
  rw [← hy] at artin_galois_ne_zero_lem_828
  have h_eq_hyp_3380 := h.mul x1 core_arithmetic_le_lem_5742
  rw [← hz] at h_eq_hyp_3380
  have key : 2 * (x0 * δ x0 + core_arithmetic_le_lem_5916 * δ core_arithmetic_le_lem_5916 - x1 * δ x1 - core_arithmetic_le_lem_5742 * δ core_arithmetic_le_lem_5742) + (x0 + core_arithmetic_le_lem_5916 - x1 - core_arithmetic_le_lem_5742) ^ 2 =
      2 * T ^ 2 - T * V * (δ 2 - 2) - T * (δ U - δ T - δ MatrixLinearNs1474) - T * (δ MatrixLinearNs1474 - 2 * δ V - V * δ 2)
      - (δ (2 * W) - T * δ U - U * δ T) + W * (δ 2 - 2) + (δ (2 * W) - 2 * δ W - W * δ 2)
      - 2 * P * ((δ T - δ P + δ V) + (δ P - δ x0 - δ core_arithmetic_le_lem_5916) - (δ V - δ x1 - δ core_arithmetic_le_lem_5742))
      - 2 * T * (δ V - δ x1 - δ core_arithmetic_le_lem_5742)
      + 2 * ((δ W - δ y + δ z) + (δ y - x0 * δ core_arithmetic_le_lem_5916 - core_arithmetic_le_lem_5916 * δ x0)
        - (δ z - x1 * δ core_arithmetic_le_lem_5742 - core_arithmetic_le_lem_5742 * δ x1)) := by
    subst_vars; linear_combination (-1 : F) * hr
  have hM : ∀ {a b : F}, w a ≤ M → w b ≤ M → w (a + b) ≤ M := fun ha hb => w.map_add_le ha hb
  have hPb : w P ≤ M := hP ▸ hM h0 h3
  have h_step_hyp_15584 : w V ≤ M := hV ▸ hM h1 h2
  have h_le_hyp_12414 : w T ≤ M := hT ▸ w.map_sub_le hPb h_step_hyp_15584
  have hyb : w y ≤ M * M := by rw [hy, Valuation.map_mul]; exact mul_le_mul' h0 h3
  have hzb : w z ≤ M * M := by rw [hz, Valuation.map_mul]; exact mul_le_mul' h1 h2
  have h_step_hyp_44912 : w W ≤ M * M := hW ▸ w.map_sub_le hyb hzb
  have h_step_hyp_2678 : w MatrixLinearNs1474 = c * w V := by rw [hV2, Valuation.map_mul]
  have h_subset_hyp_200 : w T * w U = c * w W := by rw [← Valuation.map_mul, hTU, Valuation.map_mul]
  have hcM : c * w V ≤ M := (mul_le_of_le_one_left' hc).trans h_step_hyp_15584
  have h_step_hyp_38052 : w T * max (w T) (w MatrixLinearNs1474) ≤ c * (M * M) := by
    by_cases hlt : w MatrixLinearNs1474 < w T
    · have hUT : w U = w T := by rw [hU]; exact w.map_add_eq_of_lt_left hlt
      rw [max_eq_left hlt.le]
      calc w T * w T = w T * w U := by rw [hUT]
        _ = c * w W := h_subset_hyp_200
        _ ≤ c * (M * M) := mul_le_mul' le_rfl h_step_hyp_44912
    · have hle : w T ≤ w MatrixLinearNs1474 := le_of_not_gt hlt
      rw [max_eq_right hle]
      calc w T * w MatrixLinearNs1474 ≤ w MatrixLinearNs1474 * w MatrixLinearNs1474 := mul_le_mul' hle le_rfl
        _ = (c * w V) * (c * w V) := by rw [h_step_hyp_2678]
        _ ≤ (c * M) * M := mul_le_mul' (mul_le_mul' le_rfl h_step_hyp_15584) hcM
        _ = c * (M * M) := mul_assoc _ _ _
  have h_step_hyp_26376 : w T * w T ≤ c * (M * M) := (mul_le_mul' le_rfl (le_max_left _ _)).trans h_step_hyp_38052
  rw [key]
  generalize δ (2 * W) - T * δ U - U * δ T = CoreArithmeticNs3744 at e1 ⊢
  generalize δ (2 * W) - 2 * δ W - W * δ 2 = E2 at e2 ⊢
  generalize δ 2 - 2 = PolynomialRingsNs606 at matrix_linear_eq_lem_9940 ⊢
  generalize δ U - δ T - δ MatrixLinearNs1474 = CoreArithmeticNs2568 at matrix_linear_eq_lem_662 ⊢
  generalize δ MatrixLinearNs1474 - 2 * δ V - V * δ 2 = ArtinGaloisNs896 at matrix_linear_eq_lem_8308 ⊢
  generalize δ T - δ P + δ V = E6 at core_arithmetic_eq_lem_18972 ⊢
  generalize δ P - δ x0 - δ core_arithmetic_le_lem_5916 = E7 at h_eq_hyp_5750 ⊢
  generalize δ V - δ x1 - δ core_arithmetic_le_lem_5742 = E8 at witt_subspace_eq_lem_2668 ⊢
  generalize δ W - δ y + δ z = WittSubspaceStruct238 at core_arithmetic_eq_lem_2660 ⊢
  generalize δ y - x0 * δ core_arithmetic_le_lem_5916 - core_arithmetic_le_lem_5916 * δ x0 = h_eq_hyp_1310 at artin_galois_ne_zero_lem_828 ⊢
  generalize δ z - x1 * δ core_arithmetic_le_lem_5742 - core_arithmetic_le_lem_5742 * δ x1 = h_step_hyp_29254 at h_eq_hyp_3380 ⊢
  have matrixDef_390 : c * max (w x0) (w core_arithmetic_le_lem_5916) ≤ c * M := mul_le_mul' le_rfl (max_le h0 h3)
  have cM' : c * max (w x1) (w core_arithmetic_le_lem_5742) ≤ c * M := mul_le_mul' le_rfl (max_le h1 h2)
  have val_fld_2500 : w E6 ≤ c * M := core_arithmetic_eq_lem_18972.trans (mul_le_mul' le_rfl (max_le hPb h_step_hyp_15584))
  have val_fld_2352 : w E7 ≤ c * M := h_eq_hyp_5750.trans matrixDef_390
  have h_eq_hyp_6982 : w E8 ≤ c * M := witt_subspace_eq_lem_2668.trans cM'
  have coreArithmeticDef_306 : w WittSubspaceStruct238 ≤ c * (M * M) := core_arithmetic_eq_lem_2660.trans (mul_le_mul' le_rfl (max_le hyb hzb))
  have h_eq_hyp_9614 : w h_eq_hyp_1310 ≤ c * (M * M) := artin_galois_ne_zero_lem_828.trans (mul_le_mul' le_rfl (mul_le_mul' h0 h3))
  have coreArithmeticDef_976 : w h_step_hyp_29254 ≤ c * (M * M) := h_eq_hyp_3380.trans (mul_le_mul' le_rfl (mul_le_mul' h1 h2))
  refine w.map_add_le (w.map_sub_le (w.map_sub_le (w.map_add_le (w.map_add_le (w.map_sub_le
    (w.map_sub_le (w.map_sub_le (w.map_sub_le ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · rw [Valuation.map_mul, Valuation.map_pow, pow_two]
    calc c * (w T * w T) ≤ c * (c * (M * M)) := mul_le_mul' le_rfl h_step_hyp_26376
      _ = c * c * (M * M) := (mul_assoc _ _ _).symm
  · rw [Valuation.map_mul, Valuation.map_mul]
    calc w T * w V * w PolynomialRingsNs606 ≤ M * M * (c * c) := mul_le_mul' (mul_le_mul' h_le_hyp_12414 h_step_hyp_15584) matrix_linear_eq_lem_9940
      _ = c * c * (M * M) := mul_comm _ _
  · rw [Valuation.map_mul]
    calc w T * w CoreArithmeticNs2568 ≤ w T * (c * max (w T) (w MatrixLinearNs1474)) := mul_le_mul' le_rfl matrix_linear_eq_lem_662
      _ = c * (w T * max (w T) (w MatrixLinearNs1474)) := mul_left_comm _ _ _
      _ ≤ c * (c * (M * M)) := mul_le_mul' le_rfl h_step_hyp_38052
      _ = c * c * (M * M) := (mul_assoc _ _ _).symm
  · rw [Valuation.map_mul]
    calc w T * w ArtinGaloisNs896 ≤ M * (c * (c * M)) := mul_le_mul' h_le_hyp_12414 (matrix_linear_eq_lem_8308.trans (mul_le_mul' le_rfl
          (mul_le_mul' le_rfl h_step_hyp_15584)))
      _ = c * c * (M * M) := by ac_rfl
  · calc w CoreArithmeticNs3744 ≤ c * (w T * w U) := e1
      _ = c * (c * w W) := by rw [h_subset_hyp_200]
      _ ≤ c * (c * (M * M)) := mul_le_mul' le_rfl (mul_le_mul' le_rfl h_step_hyp_44912)
      _ = c * c * (M * M) := (mul_assoc _ _ _).symm
  · rw [Valuation.map_mul]
    calc w W * w PolynomialRingsNs606 ≤ M * M * (c * c) := mul_le_mul' h_step_hyp_44912 matrix_linear_eq_lem_9940
      _ = c * c * (M * M) := mul_comm _ _
  · calc w E2 ≤ c * (c * w W) := e2
      _ ≤ c * (c * (M * M)) := mul_le_mul' le_rfl (mul_le_mul' le_rfl h_step_hyp_44912)
      _ = c * c * (M * M) := (mul_assoc _ _ _).symm
  · rw [Valuation.map_mul, Valuation.map_mul]
    calc c * w P * w (E6 + E7 - E8) ≤ c * M * (c * M) :=
          mul_le_mul' (mul_le_mul' le_rfl hPb) (w.map_sub_le (w.map_add_le val_fld_2500 val_fld_2352) h_eq_hyp_6982)
      _ = c * c * (M * M) := by ac_rfl
  · rw [Valuation.map_mul, Valuation.map_mul]
    calc c * w T * w E8 ≤ c * M * (c * M) := mul_le_mul' (mul_le_mul' le_rfl h_le_hyp_12414) h_eq_hyp_6982
      _ = c * c * (M * M) := by ac_rfl
  · rw [Valuation.map_mul]
    calc c * w (WittSubspaceStruct238 + h_eq_hyp_1310 - h_step_hyp_29254) ≤ c * (c * (M * M)) :=
          mul_le_mul' le_rfl (w.map_sub_le (w.map_add_le coreArithmeticDef_306 h_eq_hyp_9614) coreArithmeticDef_976)
      _ = c * c * (M * M) := (mul_assoc _ _ _).symm

theorem core_arithmetic_exists_lem_700 (h : CombinatoricsGraphNs720 w δ) (hc : w 2 ≤ 1) (a : F) :
    w (a ^ 4 * δ (a ^ 4) - 4 * a ^ 7 * δ a) ≤ w 2 * w a ^ 8 := by
  have f1 := h.mul (a ^ 2) (a ^ 2)
  rw [show a ^ 2 * a ^ 2 = a ^ 4 by ring] at f1
  have f2 := h.mul a a
  rw [show a * a = a ^ 2 by ring] at f2
  have e : a ^ 4 * δ (a ^ 4) - 4 * a ^ 7 * δ a = a ^ 4 * (δ (a ^ 4) - a ^ 2 * δ (a ^ 2) -
      a ^ 2 * δ (a ^ 2)) + 2 * a ^ 6 * (δ (a ^ 2) - a * δ a - a * δ a) := by ring
  rw [e]
  refine w.map_add_le ?_ ?_
  · rw [Valuation.map_mul, Valuation.map_pow]
    calc w a ^ 4 * w (δ (a ^ 4) - a ^ 2 * δ (a ^ 2) - a ^ 2 * δ (a ^ 2))
        ≤ w a ^ 4 * (w 2 * (w (a ^ 2) * w (a ^ 2))) := mul_le_mul' le_rfl f1
      _ = w 2 * w a ^ 8 := by
        rw [Valuation.map_pow, mul_left_comm, ← pow_add, ← pow_add]
  · rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow]
    calc w 2 * w a ^ 6 * w (δ (a ^ 2) - a * δ a - a * δ a) ≤ w 2 * w a ^ 6 * (w a * w a) :=
          mul_le_mul' le_rfl (f2.trans (mul_le_of_le_one_left' hc))
      _ = w 2 * w a ^ 8 := by rw [mul_assoc, ← pow_two, ← pow_add]

end ArtinGaloisNs688

theorem ArtinGaloisNs688 : MatrixLinearNs100 := by
  intro K F _ _ _ _ _ w δ hw hap
  have h := ArtinGaloisNs688.core_arithmetic_prop_lem_874 hap
  have hc : w 2 ≤ 1 := hw.le
  have h_ne_zero_hyp_740 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).2 two_ne_zero
  have hc0 : (0 : Γ) < w 2 := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 h_ne_zero_hyp_740)
  have h4 : w (4 : F) = w 2 * w 2 := by rw [← Valuation.map_mul]; norm_num
  refine ⟨fun a ha => ?_, fun B hB => ?_⟩
  · have hN : ∀ i, w (a i) ≤ norm_le_lem w a := fun i =>
      Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
    have hx : ∀ i, w (a i ^ 4) ≤ norm_le_lem w a ^ 4 := fun i => by
      rw [Valuation.map_pow]; exact pow_le_pow_left' (hN i) 4
    have h_norm_lt_hyp_26 := ArtinGaloisNs688.matrix_linear_prop_of_matrix_lem h hc (a 0 ^ 4) (a 1 ^ 4) (a 2 ^ 4) (a 3 ^ 4) (norm_le_lem w a ^ 4)
      (hx 0) (hx 1) (hx 2) (hx 3) (by linear_combination ha)
    have hq : ∀ i, w (2 * (a i ^ 4 * δ (a i ^ 4) - 4 * a i ^ 7 * δ (a i))) ≤
        w 2 * w 2 * (norm_le_lem w a ^ 4 * norm_le_lem w a ^ 4) := fun i => by
      rw [Valuation.map_mul]
      calc _ ≤ w 2 * (w 2 * norm_le_lem w a ^ 8) := mul_le_mul' le_rfl ((ArtinGaloisNs688.core_arithmetic_exists_lem_700 h hc (a i)).trans
            (mul_le_mul' le_rfl (pow_le_pow_left' (hN i) 8)))
        _ = w 2 * w 2 * (norm_le_lem w a ^ 4 * norm_le_lem w a ^ 4) := by rw [← pow_add, mul_assoc]
    rw [← mul_le_mul_iff_right₀ hc0, ← Valuation.map_mul]
    have e : 2 * (4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) -
        a 2 ^ 7 * δ (a 2)) + (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2) =
        (2 * (a 0 ^ 4 * δ (a 0 ^ 4) + a 3 ^ 4 * δ (a 3 ^ 4) - a 1 ^ 4 * δ (a 1 ^ 4) -
          a 2 ^ 4 * δ (a 2 ^ 4)) + (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2)
        - 2 * (a 0 ^ 4 * δ (a 0 ^ 4) - 4 * a 0 ^ 7 * δ (a 0))
        - 2 * (a 3 ^ 4 * δ (a 3 ^ 4) - 4 * a 3 ^ 7 * δ (a 3))
        + 2 * (a 1 ^ 4 * δ (a 1 ^ 4) - 4 * a 1 ^ 7 * δ (a 1))
        + 2 * (a 2 ^ 4 * δ (a 2 ^ 4) - 4 * a 2 ^ 7 * δ (a 2)) := by
      field_simp; ring
    rw [e]
    calc _ ≤ w 2 * w 2 * (norm_le_lem w a ^ 4 * norm_le_lem w a ^ 4) := w.map_add_le (w.map_add_le (w.map_sub_le
            (w.map_sub_le h_norm_lt_hyp_26 (hq 0)) (hq 3)) (hq 1)) (hq 2)
      _ = w 2 * (w 2 * norm_le_lem w a ^ 8) := by rw [mul_assoc, ← pow_add]
  · have hB1 : w B ≤ 1 := by
      rw [show B = (B - 1) + 1 by ring]
      exact w.map_add_le hB.le (by rw [Valuation.map_one])
    obtain ⟨s, hs⟩ : ∃ s, s = B - 1 := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = s * (s + 2) := ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = q * (q + 2) := ⟨_, rfl⟩
    have hq' : q = B ^ 2 - 1 := by subst_vars; ring
    have hQ' : Q = B ^ 4 - 1 := by subst_vars; ring
    have hbe : B ^ 8 - 1 = Q * (Q + 2) := by subst_vars; ring
    have hs1 : w s ≤ 1 := hs ▸ hB.le
    have h_step_hyp_44994 : ∀ X : F, w X ≤ 1 → w (X * (X + 2)) ≤ 1 := fun X hX => by
      rw [Valuation.map_mul]
      exact mul_le_one' hX (w.map_add_le hX hc)
    have polynomial_rings_eq_lem_774 : w q ≤ 1 := hq ▸ h_step_hyp_44994 s hs1
    have h_step_hyp_9322 : w Q ≤ 1 := hQ ▸ h_step_hyp_44994 q polynomial_rings_eq_lem_774
    have CoreArithmeticNs3954 := ArtinGaloisNs688.matrix_linear_eq_lem_192 h s
    rw [← hq] at CoreArithmeticNs3954
    have G2 := ArtinGaloisNs688.matrix_linear_eq_lem_192 h q
    rw [← hQ] at G2
    have ArtinGaloisNs2546 := ArtinGaloisNs688.matrix_linear_eq_lem_192 h Q
    have PolynomialRingsNs1206 := ArtinGaloisNs688.artin_galois_le_lem_588 h B 1
    rw [← hs, Valuation.map_one, max_eq_right hB1, mul_one] at PolynomialRingsNs1206
    have d1 := ArtinGaloisNs688.artin_galois_le_lem_1080 h
    rw [← mul_le_mul_iff_right₀ hc0, ← Valuation.map_mul, hbe, ← hq', ← hQ']
    have e : 2 * (δ (Q * (Q + 2)) / 2 - 4 * B ^ 7 * δ B - Q) =
        2 * (4 * B ^ 7 * (δ s - δ B + δ 1)) - 2 * (4 * B ^ 7 * δ 1) + 2 * (4 * B ^ 6 * s)
        + 2 * (2 * B ^ 6 * (δ q - 2 * (s + 1) * δ s - 2 * s)) + 2 * (2 * B ^ 4 * q)
        + 2 * (B ^ 4 * (δ Q - 2 * (q + 1) * δ q - 2 * q))
        + (δ (Q * (Q + 2)) - 2 * (Q + 1) * δ Q - 2 * Q) := by
      field_simp
      subst hQ hq hs
      ring
    rw [e]
    set c := w 2 with h_step_hyp_53444
    generalize δ s - δ B + δ 1 = PolynomialRingsNs498 at PolynomialRingsNs1206 ⊢
    generalize δ q - 2 * (s + 1) * δ s - 2 * s = A1 at CoreArithmeticNs3954 ⊢
    generalize δ Q - 2 * (q + 1) * δ q - 2 * q = A2 at G2 ⊢
    generalize δ (Q * (Q + 2)) - 2 * (Q + 1) * δ Q - 2 * Q = MatrixLinearNs2338 at ArtinGaloisNs2546 ⊢
    have h_step_hyp_21354 : w (4 * B ^ 7) ≤ c * c := by
      rw [Valuation.map_mul, h4, Valuation.map_pow]
      exact mul_le_of_le_one_right' (pow_le_one' hB1 7)
    have h_step_hyp_2046 : w (4 * B ^ 6) ≤ c * c := by
      rw [Valuation.map_mul, h4, Valuation.map_pow]
      exact mul_le_of_le_one_right' (pow_le_one' hB1 6)
    have hc1 : c * c ≤ c := mul_le_of_le_one_right' hc
    set AbelianHeightsNs314 := max (w (2 * q)) (max (w 4) (w (Q * (Q + 2)))) with h_step_hyp_16512
    have h_le_hyp_9184 : c * c ≤ AbelianHeightsNs314 := h4 ▸ le_max_of_le_right (le_max_left _ _)
    have h_exp_le_hyp_150 : c * w q ≤ AbelianHeightsNs314 := by rw [← Valuation.map_mul]; exact le_max_left _ _
    have absDef_436 : ∀ Y : F, w Y ≤ AbelianHeightsNs314 → w (2 * Y) ≤ c * AbelianHeightsNs314 := fun Y hY => by
      rw [Valuation.map_mul]; exact mul_le_mul' le_rfl hY
    refine w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le (w.map_sub_le
      (absDef_436 _ ?_) (absDef_436 _ ?_)) (absDef_436 _ ?_)) (absDef_436 _ ?_)) (absDef_436 _ ?_)) (absDef_436 _ ?_)) ?_
    · rw [Valuation.map_mul]
      exact (mul_le_of_le_one_right' (PolynomialRingsNs1206.trans hc)).trans (h_step_hyp_21354.trans h_le_hyp_9184)
    · rw [Valuation.map_mul]
      exact (mul_le_of_le_one_right' (d1.trans hc)).trans (h_step_hyp_21354.trans h_le_hyp_9184)
    · rw [Valuation.map_mul]
      exact (mul_le_of_le_one_right' (hs1)).trans (h_step_hyp_2046.trans h_le_hyp_9184)
    · rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow]
      refine le_trans ?_ h_le_hyp_9184
      calc c * w B ^ 6 * w A1 ≤ c * 1 * (c * 1) := mul_le_mul' (mul_le_mul' le_rfl
            (pow_le_one' hB1 6)) (CoreArithmeticNs3954.trans (mul_le_mul' le_rfl (mul_le_one' hs1 (max_le hs1 hc))))
        _ = c * c := by simp only [mul_one]
    · rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow]
      calc c * w B ^ 4 * w q ≤ c * 1 * w q := mul_le_mul' (mul_le_mul' le_rfl
            (pow_le_one' hB1 4)) le_rfl
        _ ≤ AbelianHeightsNs314 := by rw [mul_one]; exact h_exp_le_hyp_150
    · rw [Valuation.map_mul, Valuation.map_pow]
      calc w B ^ 4 * w A2 ≤ 1 * (c * (w q * 1)) := mul_le_mul' (pow_le_one' hB1 4)
            (G2.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl (max_le polynomial_rings_eq_lem_774 hc))))
        _ ≤ AbelianHeightsNs314 := by rw [one_mul, mul_one]; exact h_exp_le_hyp_150
    · refine ArtinGaloisNs2546.trans (mul_le_mul' le_rfl ?_)
      by_cases hlt : c < w Q
      · rw [max_eq_left hlt.le]
        have : w (Q + 2) = w Q := w.map_add_eq_of_lt_left hlt
        calc w Q * w Q = w Q * w (Q + 2) := by rw [this]
          _ = w (Q * (Q + 2)) := (Valuation.map_mul _ _ _).symm
          _ ≤ AbelianHeightsNs314 := le_max_of_le_right (le_max_right _ _)
      · rw [max_eq_right (le_of_not_gt hlt)]
        exact (mul_le_mul' (le_of_not_gt hlt) le_rfl).trans h_le_hyp_9184


end Arithmetic2.ArtinGaloisNs1284
