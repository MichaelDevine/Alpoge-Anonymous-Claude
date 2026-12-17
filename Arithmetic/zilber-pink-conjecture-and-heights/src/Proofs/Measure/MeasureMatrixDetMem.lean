import Mathlib
import Proofs.Measure.MeasurableMeasureIntegrable162
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278
open Matrix Complex
open W hiding AuxNs363 auxDef_5371 auxDef_1415 complexLogFinsetDef_2 auxDef_2554 auxDef_650 aux_sym_10258 auxDef_12462 complexDef_426 linIndepComplexDef_14 auxDef_14276 auxDef_4593 auxDef_5508 complexDef_477 galoisDerivationFinrankDef complexInnerProdNormDef_4 complexNormSumDef_8 aux_sym_672
open aux_sym_10665 (aux_sym_5701 aux_sym_364 aux_sym_4497 aux_decl_156 aux_sym_6806)
open MeasureTheory Metric

theorem complex_deriv_mem_of_finset_lem {m : ℕ} {ι : Type} (u : Finset ι) (F : ι → (Fin m → ℂ) → ℂ)
    (h : ∀ i, Differentiable ℂ (F i)) : Differentiable ℂ (fun Z => ∑ i ∈ u, F i Z) := by
  have := Differentiable.sum (u := u) (A := F) (fun i _ => h i)
  convert this using 1
  ext Z
  simp [Finset.sum_apply]

theorem complex_deriv_mem_of_finset_lem_7 {m : ℕ} {ι : Type} (u : Finset ι) (F : ι → (Fin m → ℂ) → ℂ)
    (h : ∀ i, Differentiable ℂ (F i)) : Differentiable ℂ (fun Z => ∏ i ∈ u, F i Z) := by
  classical
  refine Finset.induction_on u (by simp only [Finset.prod_empty]; exact differentiable_const _) ?_
  intro a s ha ih
  simp only [Finset.prod_insert ha]
  exact (h a).mul ih

theorem complex_deriv_lem_9 {m : ℕ} (C : aux_sym_5046 m ℂ) (A : (Fin m → ℂ) → aux_sym_5046 m ℂ)
    (hA : ∀ i j, Differentiable ℂ (fun Z => A Z i j)) (i j : Fin m) :
    Differentiable ℂ (fun Z => (C * A Z) i j) := by
  simp only [Matrix.mul_apply]
  exact complex_deriv_mem_of_finset_lem _ (fun l Z => C i l * A Z l j) (fun l => (hA l j).const_mul _)

theorem complex_deriv_lem_204 {m : ℕ} (C : aux_sym_5046 m ℂ) (A : (Fin m → ℂ) → aux_sym_5046 m ℂ)
    (hA : ∀ i j, Differentiable ℂ (fun Z => A Z i j)) (i j : Fin m) :
    Differentiable ℂ (fun Z => (A Z * C) i j) := by
  simp only [Matrix.mul_apply]
  exact complex_deriv_mem_of_finset_lem _ (fun l Z => A Z i l * C l j) (fun l => (hA i l).mul_const _)

theorem complex_deriv_lem_110 {m : ℕ} (A B : (Fin m → ℂ) → aux_sym_5046 m ℂ)
    (hA : ∀ i j, Differentiable ℂ (fun Z => A Z i j)) (hB : ∀ i j, Differentiable ℂ (fun Z => B Z i j)) (i j : Fin m) :
    Differentiable ℂ (fun Z => (A Z * B Z) i j) := by
  simp only [Matrix.mul_apply]
  exact complex_deriv_mem_of_finset_lem _ (fun l Z => A Z i l * B Z l j) (fun l => (hA i l).mul (hB l j))

theorem det_complex_lem_2 {m : ℕ} (A : (Fin m → ℂ) → aux_sym_5046 m ℂ)
    (hA : ∀ i j, Differentiable ℂ (fun Z => A Z i j)) : Differentiable ℂ (fun Z => (A Z).det) := by
  simp only [Matrix.det_apply']
  exact complex_deriv_mem_of_finset_lem _ (fun σ Z => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A Z (σ i) i)
    (fun σ => (complex_deriv_mem_of_finset_lem_7 _ (fun i Z => A Z (σ i) i) (fun i => hA _ _)).const_mul _)

theorem complex_deriv_lem_87 (D : AuxStruct54) (i j : Fin D.n) : Differentiable ℂ (fun Z : aux_sym_3583 D.n ℂ => ad D.L ℂ Z i j) := by
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact complex_deriv_mem_of_finset_lem _ (fun l Z => Z l * ((D.L.c l).map (Int.cast : ℤ → ℂ)) i j) (fun l => (differentiable_apply l).mul_const _)

theorem complex_deriv_lem_48 (D : AuxStruct54) (i j : Fin D.n) : Differentiable ℂ (fun Z : aux_sym_3583 D.n ℂ => D.e2 Z i j) := by
  have h2 : ∀ i j, Differentiable ℂ (fun Z : aux_sym_3583 D.n ℂ => (ad D.L ℂ Z ^ 2) i j) := by
    intro i j
    simp only [sq]
    exact complex_deriv_lem_110 _ _ (complex_deriv_lem_87 D) (complex_deriv_lem_87 D) i j
  simp only [AuxStruct54.e2, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact ((differentiable_const _).add (complex_deriv_lem_87 D i j)).add ((h2 i j).const_mul _)

theorem of_complex_lem_568 (D : AuxStruct54) (M : aux_sym_5046 D.n ℂ) : D.aux_sym_8435 (fun x => D.aux_sym_9256 M x) := by
  refine ⟨fun Z => (D.aux_sym_68 D.y₀ * M * D.e2 Z * D.aux_sym_68 D.y₀ + (1 - D.aux_sym_68 D.y₀)).det, ?_, fun y _ => rfl⟩
  apply Differentiable.differentiableOn
  apply det_complex_lem_2
  intro i j
  simp only [Matrix.add_apply]
  exact (complex_deriv_lem_204 _ _ (complex_deriv_lem_9 _ _ (complex_deriv_lem_48 D)) i j).add (differentiable_const _)

theorem complex_norm_eq_lem_56 (D : AuxStruct54) (k : ℕ) (f : aux_sym_3583 D.n ℝ → ℂ) (x y : aux_sym_3583 D.n ℝ)
    (aux_sym_5952 : D.aux_sym_9256 (aux_sym_6806 D y) x ≠ 0) (hg : 0 < aux_sym_10665.aux_decl_156 D y) :
    aux_sym_2804 D k f x = ‖f x * D.aux_sym_9256 (aux_sym_6806 D y) x ^ k / ((√(aux_sym_10665.aux_decl_156 D y ^ k) : ℝ) : ℂ)‖ * √(aux_sym_7793 D x y ^ k) := by
  have h_step_35628 : 0 < ‖D.aux_sym_9256 (aux_sym_6806 D y) x‖ := norm_pos_iff.2 aux_sym_5952
  have hgx : 0 ≤ aux_sym_10665.aux_decl_156 D x := by
    show 0 ≤ ‖D.aux_sym_9256 (aux_sym_6806 D x) x‖
    exact norm_nonneg _
  have hs : 0 < √(aux_sym_10665.aux_decl_156 D y ^ k) := Real.sqrt_pos.2 (pow_pos hg k)
  unfold aux_sym_2804 aux_sym_7793
  rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  rw [div_pow, mul_pow, Real.sqrt_div' _ (pow_nonneg (sq_nonneg ‖D.aux_sym_9256 (aux_sym_6806 D y) x‖) k),
    Real.sqrt_mul (pow_nonneg hgx k),
    show (‖D.aux_sym_9256 (aux_sym_6806 D y) x‖ ^ 2) ^ k = (‖D.aux_sym_9256 (aux_sym_6806 D y) x‖ ^ k) ^ 2 by ring,
    Real.sqrt_sq (pow_nonneg (norm_nonneg _) k)]
  field_simp

theorem aux_le_lem_8329 (c₀ k : ℕ) (hk : 0 < k) : (1 + 1 / (k : ℝ)) ^ (c₀ * k) ≤ 3 ^ c₀ := by
  have h_step_20869 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : 1 + 1 / (k : ℝ) ≤ Real.exp (1 / k) := by
    have := Real.add_one_le_exp (1 / (k : ℝ)); linarith
  have h2 : (1 + 1 / (k : ℝ)) ^ k ≤ 3 := by
    calc (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp (1 / k) ^ k := pow_le_pow_left₀ (by positivity) h1 k
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; field_simp
      _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  rw [mul_comm, pow_mul]
  exact pow_le_pow_left₀ (by positivity) h2 c₀

theorem aux_le_lem_9880 (N : ℕ) {d : ℝ} (hd : 0 ≤ d) : 1 - N * d ≤ 1 / (1 + d) ^ N := by
  have h1 : (1 + d) ^ N ≤ Real.exp (N * d) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by have := Real.add_one_le_exp d; linarith) N
  have h2 : Real.exp (-(N * d)) ≤ 1 / (1 + d) ^ N := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) h1
  have h3 := Real.add_one_le_exp (-(N * d))
  linarith

theorem aux_lem_12569 (D : AuxStruct54) {x : aux_sym_3583 D.n ℝ} (hx : x ∈ D.X) : (D.aux_sym_6532 x).PosDef := by
  have h1 : x ∈ aux_sym_8060 D.L := connectedComponentIn_subset (aux_sym_8060 D.L) D.y₀ hx
  simp only [aux_sym_8060, Set.mem_ofPred_eq] at h1
  exact h1.2

theorem aux_le_lem_6556 (D : AuxStruct54) {x : aux_sym_3583 D.n ℝ} (hx : x ∈ D.X) (v : aux_sym_3583 D.n ℝ) : 0 ≤ aux_sym_8639 D x v := by
  have h := (aux_lem_12569 D hx).posSemidef.dotProduct_mulVec_nonneg v
  simpa [aux_sym_8639] using h

set_option maxHeartbeats 1000000 in
theorem aux_lem_7293 : auxDef_4853 := by
  intro h_step_11496 aux_sym_4231 h_step_54961 n
  obtain ⟨c₀, hc₀, hN⟩ := aux_sym_4231 n
  obtain ⟨c₁, hc₁, hC⟩ := h_step_54961 n
  refine ⟨c₁ + 2 * 3 ^ c₀ * c₁ + c₀ + 1, ?_⟩
  intro D h_step_30864 t k f r hRA h_step_36891 hf hk hr aux_sym_7917 x hx y hy aux_sym_446
  have h_step_2826 : ((c₁ + 2 * 3 ^ c₀ * c₁ + c₀ + 1 : ℕ) : ℝ) = (c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1 := by push_cast; ring
  rw [h_step_2826]
  have h_step_44705 : y ∈ D.X := hy.1
  have h_step_51427 : x ∈ D.X := hx.1
  have h_step_17142 : (0 : ℝ) < k := by exact_mod_cast hk
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_step_33197 : (1 : ℝ) ≤ c₁ := by exact_mod_cast hc₁
  have h_step_9163 : (1 : ℝ) ≤ c₀ := by exact_mod_cast hc₀
  have h3 : (1 : ℝ) ≤ 3 ^ c₀ := one_le_pow₀ (by norm_num)
  have hnx : aux_sym_2804 D k f x ≤ 1 := aux_sym_7917 x hx
  have hny : aux_sym_2804 D k f y ≤ 1 := aux_sym_7917 y hy
  have h_step_55042 : 0 ≤ aux_sym_2804 D k f x := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have h_step_4695 : 0 ≤ aux_sym_2804 D k f y := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  by_cases h_step_34892 : 1 ≤ ((c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1) * k * r
  · exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  push Not at h_step_34892
  have aux_sym_9197 : (1 : ℝ) ≤ (c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1 := by
    have : (0 : ℝ) ≤ 2 * 3 ^ c₀ * c₁ := by positivity
    have : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg _
    linarith
  have h_step_47369 : (1 : ℝ) ≤ ((c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1) * k := one_le_mul_of_one_le_of_one_le aux_sym_9197 aux_sym_6640
  have hr1 : r < 1 := by
    calc r = 1 * r := (one_mul r).symm
      _ ≤ (((c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1) * k) * r := mul_le_mul_of_nonneg_right h_step_47369 hr
      _ < 1 := h_step_34892
  have h_step_9277 : (c₁ : ℝ) * k * r < 1 := by
    have h_step_43568 : (c₁ : ℝ) ≤ (c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1 := by
      have : (0 : ℝ) ≤ 2 * 3 ^ c₀ * c₁ := by positivity
      have : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg _
      linarith
    calc (c₁ : ℝ) * k * r ≤ ((c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1) * k * r :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_step_43568 h_step_17142.le) hr
      _ < 1 := h_step_34892
  have h_step_12771 : r ^ 2 ≤ k * r := by
    calc r ^ 2 = r * r := sq r
      _ ≤ 1 * r := mul_le_mul_of_nonneg_right hr1.le hr
      _ ≤ k * r := mul_le_mul_of_nonneg_right aux_sym_6640 hr
  have hrr1 : r ^ 2 ≤ r := by
    calc r ^ 2 = r * r := sq r
      _ ≤ 1 * r := mul_le_mul_of_nonneg_right hr1.le hr
      _ = r := one_mul r
  have hInv : AuxNs262 D t y := ⟨hRA, h_step_36891, hy.2, h_step_44705⟩
  obtain ⟨d, -, -, β, χ, hch⟩ := hC D h_step_30864 t y hInv
  have h_step_49406 : aux_decl_452 D y x ≤ r ^ 2 := aux_sym_446.2
  have h_step_14568 : 0 ≤ aux_decl_452 D y x := aux_le_lem_6556 D h_step_44705 _
  have hsym : aux_decl_452 D y x = aux_decl_452 D x y := ((h_step_11496 D y h_step_44705).2.2.1 x h_step_51427).2.2.1
  have h_step_1037 : (c₁ : ℝ) * aux_decl_452 D y x < 1 := by
    have e1 : (c₁ : ℝ) * aux_decl_452 D y x ≤ c₁ * r ^ 2 := mul_le_mul_of_nonneg_left h_step_49406 (by positivity)
    have e2 := mul_le_mul_of_nonneg_left h_step_12771 (by positivity : (0 : ℝ) ≤ c₁)
    linarith
  obtain ⟨a₀, ha₀, hxa⟩ := hch.aux_sym_1139.2 x hx h_step_1037
  have h_step_30991 : χ 0 = y := hch.aux_sym_1139.1
  have h_step_32323 : (0 : Fin d → ℂ) ∈ ball (0 : Fin d → ℂ) 1 := mem_ball_self one_pos
  have h_step_37209 := hch.pt 0 h_step_32323
  have h_step_26714 := hch.pt a₀ ha₀
  have h_step_20757 : ‖a₀‖ ^ 2 ≤ c₁ * aux_decl_452 D x y := by
    have := ((h_step_26714.2.2) 0 h_step_32323).1
    rwa [sub_zero, hxa, h_step_30991] at this
  have h_step_50814 : ‖a₀‖ ≤ c₁ * r := by
    have h2 : ‖a₀‖ ^ 2 ≤ ((c₁ : ℝ) * r) ^ 2 := by
      rw [← hsym] at h_step_20757
      calc ‖a₀‖ ^ 2 ≤ c₁ * aux_decl_452 D y x := h_step_20757
        _ ≤ c₁ * r ^ 2 := mul_le_mul_of_nonneg_left h_step_49406 (by positivity)
        _ = 1 * (c₁ * r ^ 2) := (one_mul _).symm
        _ ≤ c₁ * (c₁ * r ^ 2) := mul_le_mul_of_nonneg_right h_step_33197 (by positivity)
        _ = ((c₁ : ℝ) * r) ^ 2 := by ring
    calc ‖a₀‖ = √(‖a₀‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √(((c₁ : ℝ) * r) ^ 2) := Real.sqrt_le_sqrt h2
      _ = c₁ * r := Real.sqrt_sq (by positivity)
  have h_step_9750 : ∀ x' ∈ D.X, D.aux_sym_9256 (aux_sym_6806 D y) x' ≠ 0 := fun x' hx' => ((h_step_11496 D y h_step_44705).2.2.1 x' hx').2.1
  have hg : 0 < aux_sym_10665.aux_decl_156 D y := by
    show 0 < ‖D.aux_sym_9256 (aux_sym_6806 D y) y‖
    exact norm_pos_iff.2 (h_step_9750 y h_step_44705)
  obtain ⟨φ, h_step_20666, hφ⟩ := ((h_step_11496 D y h_step_44705).1 f).1 hf
  obtain ⟨ψ, h_step_32322, hψ⟩ := ((h_step_11496 D y h_step_44705).1 (fun x' => D.aux_sym_9256 (aux_sym_6806 D y) x')).1 (of_complex_lem_568 D (aux_sym_6806 D y))
  set s : ℂ := ((√(aux_sym_10665.aux_decl_156 D y ^ k) : ℝ) : ℂ) with hs
  set F : (Fin d → ℂ) → ℂ := fun b => φ (β b) * ψ (β b) ^ k / s with h_step_29193
  have h_step_47360 : ∀ b ∈ ball (0 : Fin d → ℂ) 1, F b = f (χ b) * D.aux_sym_9256 (aux_sym_6806 D y) (χ b) ^ k / s := by
    intro b hb
    have hpb := hch.pt b hb
    have h_step_46079 : χ b ∈ D.X := hpb.1.1
    rw [h_step_29193]
    simp only
    rw [← hpb.2.1, ← hφ _ h_step_46079, ← hψ _ h_step_46079]
  have hmaps : Set.MapsTo β (ball 0 1) (D.co y '' D.X) := fun b hb => ⟨χ b, (hch.pt b hb).1.1, (hch.pt b hb).2.1⟩
  have h_step_55963 : DifferentiableOn ℂ F (ball 0 1) := by
    have h1 : DifferentiableOn ℂ (fun b => φ (β b)) (ball 0 1) := h_step_20666.comp β.differentiable.differentiableOn hmaps
    have h2 : DifferentiableOn ℂ (fun b => ψ (β b)) (ball 0 1) := h_step_32322.comp β.differentiable.differentiableOn hmaps
    have h3 : DifferentiableOn ℂ (fun b => φ (β b) * ψ (β b) ^ k) (ball 0 1) := h1.mul (h2.pow k)
    rw [h_step_29193]
    simp only [div_eq_mul_inv]
    exact h3.mul_const s⁻¹
  have h_step_27063 : ∀ b ∈ ball (0 : Fin d → ℂ) 1, aux_sym_2804 D k f (χ b) = ‖F b‖ * √(aux_sym_7793 D (χ b) y ^ k) := by
    intro b hb
    rw [h_step_47360 b hb]
    exact complex_norm_eq_lem_56 D k f (χ b) y (h_step_9750 _ (hch.pt b hb).1.1) hg
  have h_step_12079 : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one h_step_17142]; exact aux_sym_6640
  have aux_sym_6142 : (0 : ℝ) < 1 / k := by positivity
  have h_step_9688 : ∀ b ∈ ball (0 : Fin d → ℂ) (1 / k), ‖F b‖ ≤ 3 ^ c₀ := by
    intro b hb
    have hb1 : b ∈ ball (0 : Fin d → ℂ) 1 := ball_subset_ball h_step_12079 hb
    have hpb := hch.pt b hb1
    have h_step_46079 : χ b ∈ D.X := hpb.1.1
    have hnb : aux_sym_2804 D k f (χ b) ≤ 1 := aux_sym_7917 _ hpb.1
    have aux_sym_9715 : ‖b‖ < 1 / k := by rwa [mem_ball, dist_zero_right] at hb
    have h_step_42959 : aux_decl_452 D y (χ b) ≤ 1 / k := by
      have h := (h_step_37209.2.2 b hb1).2
      rw [h_step_30991, zero_sub, norm_neg] at h
      have h_step_27555 : ‖b‖ ≤ 1 := le_trans aux_sym_9715.le h_step_12079
      calc aux_decl_452 D y (χ b) ≤ ‖b‖ ^ 2 := h
        _ = ‖b‖ * ‖b‖ := sq _
        _ ≤ ‖b‖ * 1 := mul_le_mul_of_nonneg_left h_step_27555 (norm_nonneg _)
        _ = ‖b‖ := mul_one _
        _ ≤ 1 / k := aux_sym_9715.le
    have h_step_5680 : 0 ≤ aux_decl_452 D y (χ b) := aux_le_lem_6556 D h_step_44705 _
    obtain ⟨h_step_22640, -, h_step_18911, -⟩ := hN D h_step_30864 (χ b) h_step_46079 y h_step_44705
    have hk' : 1 ≤ aux_sym_7793 D (χ b) y ^ k * (1 + 1 / (k : ℝ)) ^ (c₀ * k) := by
      calc (1 : ℝ) ≤ (aux_sym_7793 D (χ b) y * (1 + aux_decl_452 D y (χ b)) ^ c₀) ^ k := one_le_pow₀ h_step_18911
        _ = aux_sym_7793 D (χ b) y ^ k * (1 + aux_decl_452 D y (χ b)) ^ (c₀ * k) := by rw [mul_pow, ← pow_mul]
        _ ≤ aux_sym_7793 D (χ b) y ^ k * (1 + 1 / (k : ℝ)) ^ (c₀ * k) := by gcongr
    have hE := aux_le_lem_8329 c₀ k hk
    rw [h_step_27063 b hb1] at hnb
    have h_step_9751 : 0 < aux_sym_7793 D (χ b) y ^ k := pow_pos h_step_22640 k
    have hsq : ‖F b‖ ^ 2 * aux_sym_7793 D (χ b) y ^ k ≤ 1 := by
      have h := pow_le_one₀ (n := 2) (by positivity) hnb
      rwa [mul_pow, Real.sq_sqrt h_step_9751.le] at h
    have h_step_54353 : (0 : ℝ) ≤ (1 + 1 / (k : ℝ)) ^ (c₀ * k) := by positivity
    have e1 := mul_le_mul_of_nonneg_left hk' (sq_nonneg ‖F b‖)
    have e2 := mul_le_mul_of_nonneg_right hsq h_step_54353
    have h_step_32283 : (3 : ℝ) ^ c₀ ≤ (3 ^ c₀ : ℝ) ^ 2 := le_self_pow₀ h3 two_ne_zero
    have aux_sym_4641 : ‖F b‖ ^ 2 ≤ (3 ^ c₀ : ℝ) ^ 2 := by linarith
    calc ‖F b‖ = √(‖F b‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √((3 ^ c₀ : ℝ) ^ 2) := Real.sqrt_le_sqrt aux_sym_4641
      _ = 3 ^ c₀ := Real.sqrt_sq (by positivity)
  have h_step_36427 : DifferentiableOn ℂ F (ball 0 (1 / k)) := h_step_55963.mono (ball_subset_ball h_step_12079)
  have aux_sym_5060 : Set.MapsTo F (ball 0 (1 / k)) (closedBall (F 0) (2 * 3 ^ c₀)) := by
    intro b hb
    rw [mem_closedBall, dist_eq_norm]
    have h0 : (0 : Fin d → ℂ) ∈ ball (0 : Fin d → ℂ) (1 / k) := mem_ball_self aux_sym_6142
    calc ‖F b - F 0‖ ≤ ‖F b‖ + ‖F 0‖ := norm_sub_le _ _
      _ ≤ 3 ^ c₀ + 3 ^ c₀ := add_le_add (h_step_9688 b hb) (h_step_9688 0 h0)
      _ = 2 * 3 ^ c₀ := by ring
  have h_step_23880 : a₀ ∈ ball (0 : Fin d → ℂ) (1 / k) := by
    rw [mem_ball, dist_zero_right, lt_div_iff₀ h_step_17142]
    calc ‖a₀‖ * k ≤ c₁ * r * k := mul_le_mul_of_nonneg_right h_step_50814 h_step_17142.le
      _ = c₁ * k * r := by ring
      _ < 1 := h_step_9277
  have h_step_49462 := dist_le_div_mul_dist_of_mapsTo_ball h_step_36427 aux_sym_5060 h_step_23880
  rw [dist_zero_right, dist_eq_norm, div_div_eq_mul_div, div_one] at h_step_49462
  have hxv : aux_sym_2804 D k f x = ‖F a₀‖ * √(aux_sym_7793 D x y ^ k) := by rw [← hxa]; exact h_step_27063 a₀ ha₀
  have h_step_53309 : aux_sym_7793 D y y = 1 := by
    show aux_sym_10665.aux_decl_156 D y * aux_sym_10665.aux_decl_156 D y / ‖D.aux_sym_9256 (aux_sym_6806 D y) y‖ ^ 2 = 1
    have e : aux_sym_10665.aux_decl_156 D y = ‖D.aux_sym_9256 (aux_sym_6806 D y) y‖ := rfl
    rw [← e]; field_simp
  have hyv : aux_sym_2804 D k f y = ‖F 0‖ := by
    rw [← h_step_30991, h_step_27063 0 h_step_32323, h_step_30991, h_step_53309, one_pow, Real.sqrt_one, mul_one]
  obtain ⟨h_step_22640, h_step_36804, h_step_18911, -⟩ := hN D h_step_30864 x h_step_51427 y h_step_44705
  have h_step_50013 : aux_sym_7793 D x y ≤ 1 := by
    have : 0 ≤ aux_decl_452 D y x / c₀ := div_nonneg h_step_14568 (Nat.cast_nonneg _)
    calc aux_sym_7793 D x y = aux_sym_7793 D x y * 1 := (mul_one _).symm
      _ ≤ aux_sym_7793 D x y * (1 + aux_decl_452 D y x / c₀) := mul_le_mul_of_nonneg_left (by linarith) h_step_22640.le
      _ ≤ 1 := h_step_36804
  set P := √(aux_sym_7793 D x y ^ k) with hP
  have hu0 : 0 ≤ aux_sym_7793 D x y ^ k := pow_nonneg h_step_22640.le k
  have hu1 : aux_sym_7793 D x y ^ k ≤ 1 := pow_le_one₀ h_step_22640.le h_step_50013
  have hP0 : 0 ≤ P := Real.sqrt_nonneg _
  have hP1 : P ≤ 1 := Real.sqrt_le_one.2 hu1
  have h_step_32599 : aux_sym_7793 D x y ^ k ≤ P := by
    have := Real.mul_self_sqrt hu0
    rw [← hP] at this
    calc aux_sym_7793 D x y ^ k = P * P := this.symm
      _ ≤ P * 1 := mul_le_mul_of_nonneg_left hP1 hP0
      _ = P := mul_one P
  have aux_sym_8976 : 1 / (1 + aux_decl_452 D y x) ^ (c₀ * k) ≤ aux_sym_7793 D x y ^ k := by
    have h1 : (1 : ℝ) ≤ aux_sym_7793 D x y ^ k * (1 + aux_decl_452 D y x) ^ (c₀ * k) := by
      calc (1 : ℝ) ≤ (aux_sym_7793 D x y * (1 + aux_decl_452 D y x) ^ c₀) ^ k := one_le_pow₀ h_step_18911
        _ = aux_sym_7793 D x y ^ k * (1 + aux_decl_452 D y x) ^ (c₀ * k) := by rw [mul_pow, ← pow_mul]
    rw [div_le_iff₀ (by positivity)]
    exact h1
  have h_step_32777 := aux_le_lem_9880 (c₀ * k) h_step_14568
  push_cast at h_step_32777
  have h1P : 1 - P ≤ c₀ * k * r := by
    have : (c₀ : ℝ) * k * aux_decl_452 D y x ≤ c₀ * k * r := by
      have : aux_decl_452 D y x ≤ r := le_trans h_step_49406 hrr1
      exact mul_le_mul_of_nonneg_left this (by positivity)
    linarith
  have hF0 : ‖F 0‖ ≤ 1 := by rw [← hyv]; exact hny
  have h_step_24373 : 0 ≤ ‖F 0‖ := norm_nonneg _
  have hw := abs_norm_sub_norm_le (F a₀) (F 0)
  rw [abs_le] at hw
  rw [hxv, hyv]
  have hw0 : 0 ≤ ‖F a₀ - F 0‖ := norm_nonneg _
  have hfin : ‖F a₀ - F 0‖ ≤ 2 * 3 ^ c₀ * c₁ * k * r := by
    calc ‖F a₀ - F 0‖ ≤ 2 * 3 ^ c₀ * k * ‖a₀‖ := h_step_49462
      _ ≤ 2 * 3 ^ c₀ * k * (c₁ * r) := by gcongr
      _ = 2 * 3 ^ c₀ * c₁ * k * r := by ring
  have h_step_20869 : 0 ≤ (k : ℝ) * r := by positivity
  rw [abs_le]
  have h_step_44363 : (0 : ℝ) ≤ c₁ * (k * r) := mul_nonneg (Nat.cast_nonneg _) h_step_20869
  have h_step_27225 : (0 : ℝ) ≤ c₀ * (k * r) := mul_nonneg (Nat.cast_nonneg _) h_step_20869
  constructor
  · linarith [h_step_44363, h_step_27225, mul_nonneg (by linarith : (0:ℝ) ≤ 1 - ‖F 0‖) (by linarith : (0:ℝ) ≤ 1 - P), mul_nonneg (by linarith : (0:ℝ) ≤ ‖F a₀ - F 0‖ + (‖F a₀‖ - ‖F 0‖)) hP0,
      mul_nonneg h_step_24373 (by linarith : (0:ℝ) ≤ 1 - P), mul_nonneg hw0 (by linarith : (0:ℝ) ≤ 1 - P)]
  · linarith [h_step_44363, h_step_27225, mul_nonneg (by linarith : (0:ℝ) ≤ ‖F a₀ - F 0‖ - (‖F a₀‖ - ‖F 0‖)) hP0,
      mul_nonneg h_step_24373 (by linarith : (0:ℝ) ≤ 1 - P), mul_nonneg hw0 (by linarith : (0:ℝ) ≤ 1 - P)]

end aux_sym_6671.aux_sym_10278
