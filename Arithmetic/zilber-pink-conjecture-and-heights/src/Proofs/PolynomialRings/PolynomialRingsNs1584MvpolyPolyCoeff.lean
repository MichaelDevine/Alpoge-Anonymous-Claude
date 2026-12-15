import Mathlib
import Proofs.MatrixLinear.HProd94
import Proofs.CombinatoricsGraph.CoreArithmeticNs892CardLe700
import Proofs.CoreArithmetic.HCoreArithmeticEq
import Proofs.ComplexAnalytic.ComplexAnalyticNs116NormLe228

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.H.PolynomialRingsNs1584

open MvPolynomial Finset Metric

noncomputable section





def mvpolyPolyCoeffDef_50 (B : Finset (Fin 8 → ℕ)) (w : (Fin 8 → ℕ) → ℤ) : MvPolynomial (Fin 8) ℂ :=
  ∑ β ∈ B, monomial (Finsupp.equivFunOnFinite.symm β) (w β : ℂ)

theorem coeff_eq_lem_348 (B : Finset (Fin 8 → ℕ)) (w : (Fin 8 → ℕ) → ℤ) (β : Fin 8 → ℕ)
    (hβ : β ∈ B) : (mvpolyPolyCoeffDef_50 B w).coeff (Finsupp.equivFunOnFinite.symm β) = (w β : ℂ) := by
  unfold mvpolyPolyCoeffDef_50
  rw [coeff_sum, Finset.sum_eq_single β]
  · simp [coeff_monomial]
  · intro b _ hb
    rw [coeff_monomial, if_neg]
    intro h; exact hb (Finsupp.equivFunOnFinite.symm.injective h)
  · intro h; exact absurd hβ h

theorem polynomial_rings_ne_zero_lem_394 (B : Finset (Fin 8 → ℕ)) (w : (Fin 8 → ℕ) → ℤ) (h : ∃ β ∈ B, w β ≠ 0) :
    mvpolyPolyCoeffDef_50 B w ≠ 0 := by
  obtain ⟨β, hβ, hw⟩ := h
  intro h0
  have := coeff_eq_lem_348 B w β hβ
  rw [h0] at this
  exact hw (by simpa using this.symm)

theorem polynomial_rings_prop_lem_1370 (J : Finset (Fin 8)) (D : ℕ) (w : (Fin 8 → ℕ) → ℤ) :
    (mvpolyPolyCoeffDef_50 (IsMatrixLinearEqZeroPred6 J D) w).IsHomogeneous D := by
  unfold mvpolyPolyCoeffDef_50
  apply IsHomogeneous.sum
  intro β hβ
  apply isHomogeneous_monomial
  simp only [IsMatrixLinearEqZeroPred6, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hβ
  rw [Finsupp.degree_eq_sum]
  simpa using hβ.1

theorem supp_mem_lem_60 (J : Finset (Fin 8)) (D : ℕ) (w : (Fin 8 → ℕ) → ℤ) :
    mvpolyPolyCoeffDef_50 (IsMatrixLinearEqZeroPred6 J D) w ∈ supported ℂ (J : Set (Fin 8)) := by
  unfold mvpolyPolyCoeffDef_50
  refine Subalgebra.sum_mem _ fun β hβ => ?_
  simp only [IsMatrixLinearEqZeroPred6, Finset.mem_filter] at hβ
  rw [monomial_eq]
  refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ?_
  refine Subalgebra.prod_mem _ fun j hj => Subalgebra.pow_mem _ (X_mem_supported.2 ?_) _
  by_contra matrix_eq_zero_lem_168
  rw [Finsupp.mem_support_iff] at hj
  exact hj (by simpa using hβ.2 j matrix_eq_zero_lem_168)

theorem sum_prod_mem_lem_186 (B : Finset (Fin 8 → ℕ)) (w : (Fin 8 → ℕ) → ℤ) (y : Fin 8 → ℤ) :
    eval (fun j => (y j : ℂ)) (mvpolyPolyCoeffDef_50 B w) = ((∑ β ∈ B, w β * ∏ j, y j ^ β j : ℤ) : ℂ) := by
  unfold mvpolyPolyCoeffDef_50
  rw [map_sum]
  push_cast
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype]
  · simp
  · intro i; simp

theorem polynomial_rings_le_lem_966 (ε : ℝ) (hε : 0 < ε) : 1 ≤ matrixLinearDef_1290 ε := by
  unfold matrixLinearDef_1290
  exact Nat.lt_ceil.mpr (by rw [Nat.cast_zero]; positivity)

theorem polynomial_rings_eq_lem_6996 (δ' : ℕ) (ε : ℝ) (hδ : 1 ≤ δ') (hε : 0 < ε) :
    matrixLinearDef_1360 δ' ε + 1 = 2 ^ 26 * δ' ^ 8 * matrixLinearDef_1290 ε := by
  unfold matrixLinearDef_1360
  have h1 := polynomial_rings_le_lem_966 ε hε
  have : 0 < 2 ^ 26 * δ' ^ 8 * matrixLinearDef_1290 ε :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos (by omega) 8)) (by omega)
  omega

theorem matrix_linear_prop_of_poly_inj_lem (h_step_hyp_62540 : IsCardLePred40) (h1b : IsCardLePred20) (δ' : ℕ) (ε : ℝ) (hδ : 1 ≤ δ') (hε : 0 < ε) (z : ℕ)
    (hz3 : 3 ≤ z) (h_le_hyp_11242 : z ≤ 8) (J : Finset (Fin 8)) (matrix_eq_zero_lem_168 : J.card = z) :
    8 * (matrixLinearDef_1290 ε * (matrixLinearDef_1360 δ' ε + 1)) * (PolynomialRingsNs6 (z - 2) δ' (matrixLinearDef_982 δ' ε)).card ≤
      (IsMatrixLinearEqZeroPred6 J (matrixLinearDef_982 δ' ε)).card := by
  have he := polynomial_rings_eq_lem_6996 δ' ε hδ hε
  have hB := h1b J (matrixLinearDef_1360 δ' ε) (by rw [← Finset.card_pos, matrix_eq_zero_lem_168]; omega)
  have hG := h_step_hyp_62540 (z - 2) δ' (matrixLinearDef_982 δ' ε) (by omega) (by omega) hδ
  have hD : matrixLinearDef_982 δ' ε + 1 ≤ 8 * (matrixLinearDef_1360 δ' ε + 1) := by unfold matrixLinearDef_982; omega
  rw [matrix_eq_zero_lem_168] at hB
  obtain ⟨k, rfl⟩ : ∃ k, z = k + 3 := ⟨z - 3, by omega⟩
  have hk : k ≤ 5 := by omega
  rw [show k + 3 - 2 - 1 = k by omega] at hG
  rw [show k + 3 - 1 = k + 2 by omega] at hB
  have h_dvd_hyp_98 : 8 ^ k ≤ 8 ^ 5 := Nat.pow_le_pow_right (by norm_num) hk
  set E := matrixLinearDef_1360 δ' ε
  set h := matrixLinearDef_1290 ε
  calc 8 * (h * (E + 1)) * (PolynomialRingsNs6 (k + 3 - 2) δ' (matrixLinearDef_982 δ' ε)).card
      ≤ 8 * (h * (E + 1)) * (2 ^ 8 * δ' ^ 8 * (matrixLinearDef_982 δ' ε + 1) ^ k) := Nat.mul_le_mul_left _ hG
    _ ≤ 8 * (h * (E + 1)) * (2 ^ 8 * δ' ^ 8 * (8 * (E + 1)) ^ k) := by gcongr
    _ = 8 * 2 ^ 8 * (δ' ^ 8 * h) * 8 ^ k * (E + 1) ^ (k + 1) := by rw [mul_pow]; ring
    _ ≤ 8 * 2 ^ 8 * (δ' ^ 8 * h) * 8 ^ 5 * (E + 1) ^ (k + 1) := by gcongr
    _ = (E + 1) * (E + 1) ^ (k + 1) := by rw [he]; ring
    _ = (E + 1) ^ (k + 2) := by ring
    _ ≤ _ := by unfold matrixLinearDef_982; exact hB





theorem norm_abs_exists_of_card_lem {ι K : Type} [Fintype K] [DecidableEq ι] (B : Finset ι) (c : K → ι → ℂ)
    (h_step_hyp_28228 : ℝ) (hc : ∀ k, ∀ β ∈ B, ‖c k β‖ ≤ h_step_hyp_28228) (X : ℕ) (hX : 1 ≤ X)
    (hcard : (2 * (⌈(X : ℝ) * (B.card * X * h_step_hyp_28228)⌉₊ + 1) + 1) ^ (2 * Fintype.card K) <
      (X + 1) ^ B.card) :
    ∃ w : ι → ℤ, (∃ β ∈ B, w β ≠ 0) ∧ (∀ β, |w β| ≤ X) ∧
      ∀ k, ‖∑ β ∈ B, (w β : ℂ) * c k β‖ ≤ 2 / X := by
  classical
  set N : ℕ := ⌈(X : ℝ) * (B.card * X * h_step_hyp_28228)⌉₊ + 1 with hN
  let S : (↥B → Fin (X + 1)) → K → ℂ := fun v k => ∑ β : ↥B, (((v β : ℕ) : ℂ)) * c k β
  let part : Bool → ℂ → ℝ := fun b z => if b then z.re else z.im
  let f : (↥B → Fin (X + 1)) → K × Bool → ℤ := fun v coreArithmeticDef_352 => ⌊(X : ℝ) * part coreArithmeticDef_352.2 (S v coreArithmeticDef_352.1)⌋
  have h_step_hyp_62182 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hS : ∀ v k, ‖S v k‖ ≤ B.card * X * h_step_hyp_28228 := by
    intro v k
    calc ‖S v k‖ ≤ ∑ β : ↥B, ‖(((v β : ℕ) : ℂ)) * c k β‖ := norm_sum_le _ _
      _ ≤ ∑ _β : ↥B, (X : ℝ) * h_step_hyp_28228 := by
          refine Finset.sum_le_sum fun β _ => ?_
          rw [norm_mul, Complex.norm_natCast]
          have h1 : ((v β : ℕ) : ℝ) ≤ X := by exact_mod_cast Nat.lt_succ_iff.mp (v β).isLt
          have h2 := hc k β.1 β.2
          calc ((v β : ℕ) : ℝ) * ‖c k β‖ ≤ X * ‖c k β‖ :=
                mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
            _ ≤ X * h_step_hyp_28228 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = B.card * X * h_step_hyp_28228 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
  have core_arithmetic_le_lem_6836 : ∀ b z, |part b z| ≤ ‖z‖ := by
    intro b z; cases b
    · exact Complex.abs_im_le_norm z
    · exact Complex.abs_re_le_norm z
  have hmaps : Set.MapsTo f (Finset.univ : Finset (↥B → Fin (X + 1)))
      (Fintype.piFinset fun _ : K × Bool => Finset.Icc (-(N : ℤ)) N) := by
    intro v _
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro coreArithmeticDef_352
    rw [Finset.mem_Icc]
    have hp := (abs_le.mp ((core_arithmetic_le_lem_6836 coreArithmeticDef_352.2 (S v coreArithmeticDef_352.1)).trans (hS v coreArithmeticDef_352.1)))
    have hc1 : (X : ℝ) * (B.card * X * h_step_hyp_28228) ≤ ⌈(X : ℝ) * (B.card * X * h_step_hyp_28228)⌉₊ := Nat.le_ceil _
    have h_step_hyp_61424 : (0 : ℝ) ≤ X := by positivity
    constructor
    · have := Int.sub_one_lt_floor ((X : ℝ) * part coreArithmeticDef_352.2 (S v coreArithmeticDef_352.1))
      have h3 : (X : ℝ) * (-(B.card * X * h_step_hyp_28228)) ≤ X * part coreArithmeticDef_352.2 (S v coreArithmeticDef_352.1) :=
        mul_le_mul_of_nonneg_left hp.1 h_step_hyp_61424
      have h4 : (-(N : ℤ) : ℝ) < ⌊(X : ℝ) * part coreArithmeticDef_352.2 (S v coreArithmeticDef_352.1)⌋ := by
        push_cast [hN]; linarith
      exact_mod_cast h4.le
    · have h3 : (X : ℝ) * part coreArithmeticDef_352.2 (S v coreArithmeticDef_352.1) ≤ X * (B.card * X * h_step_hyp_28228) :=
        mul_le_mul_of_nonneg_left hp.2 h_step_hyp_61424
      have h5 : (⌊(X : ℝ) * part coreArithmeticDef_352.2 (S v coreArithmeticDef_352.1)⌋ : ℝ) ≤ (N : ℤ) := by
        have := Int.floor_le ((X : ℝ) * part coreArithmeticDef_352.2 (S v coreArithmeticDef_352.1))
        push_cast [hN]; linarith
      exact_mod_cast h5
  have hct : (Fintype.piFinset fun _ : K × Bool => Finset.Icc (-(N : ℤ)) N).card <
      (Finset.univ : Finset (↥B → Fin (X + 1))).card := by
    rw [Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      Fintype.card_prod, Fintype.card_bool]
    have : (N + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
    rw [this, mul_comm (Fintype.card K) 2]
    exact hcard
  obtain ⟨v, -, v', -, coeff_ne_zero_of_val_lem, hfe⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hct hmaps
  let w : ι → ℤ := fun β => if h : β ∈ B then ((v ⟨β, h⟩ : ℕ) : ℤ) - ((v' ⟨β, h⟩ : ℕ) : ℤ) else 0
  refine ⟨w, ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := Function.ne_iff.mp coeff_ne_zero_of_val_lem
    refine ⟨b.1, b.2, ?_⟩
    simp only [w, dif_pos b.2]
    intro h0
    apply hb
    apply Fin.ext
    have : ((v b : ℕ) : ℤ) = ((v' b : ℕ) : ℤ) := by simpa using sub_eq_zero.mp h0
    exact_mod_cast this
  · intro β
    simp only [w]
    split_ifs with h
    · have h1 := Nat.lt_succ_iff.mp (v ⟨β, h⟩).isLt
      have h2 := Nat.lt_succ_iff.mp (v' ⟨β, h⟩).isLt
      rw [abs_le]; constructor <;> omega
    · simp
  · intro k
    have hsum : ∑ β ∈ B, (w β : ℂ) * c k β = S v k - S v' k := by
      rw [← Finset.sum_coe_sort B]
      simp only [S, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      simp only [w, dif_pos β.2]
      push_cast; ring
    rw [hsum]
    have h_step_hyp_61424 : (0 : ℝ) < X := by positivity
    have key : ∀ b, |part b (S v k - S v' k)| < 1 / X := by
      intro b
      have hf := congrFun hfe (k, b)
      simp only [f] at hf
      have := Int.abs_sub_lt_one_of_floor_eq_floor hf
      rw [← mul_sub] at this
      have hl : part b (S v k) - part b (S v' k) = part b (S v k - S v' k) := by
        cases b <;> simp [part]
      rw [hl, abs_mul, abs_of_pos h_step_hyp_61424] at this
      rw [lt_div_iff₀ h_step_hyp_61424]; linarith
    have h1 := key true
    have h2 := key false
    simp only [part, if_true, Bool.false_eq_true, if_false] at h1 h2
    calc ‖S v k - S v' k‖ ≤ |(S v k - S v' k).re| + |(S v k - S v' k).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 2 / X := by rw [show (2 : ℝ) / X = 1 / X + 1 / X by ring]; linarith





theorem matrix_linear_prop_of_matrix_lem {ι : Type} (B Γ : Finset ι) (n : ℕ) (w : ι → ℤ) (lp artinGaloisDef_864 h_step_hyp_60456 : ι → ℂ)
    (φv : ι → ι → ℂ) (a : ι → ι → ℕ → ℂ) (τ R : ℂ) (e h_step_hyp_46444 Y X h_step_hyp_28228 ε0 : ℝ)
    (he : ∀ β ∈ B, ‖h_step_hyp_60456 β - ∑ γ ∈ Γ, φv β γ * artinGaloisDef_864 γ‖ ≤ e)
    (hρ : ∀ β ∈ B, ∀ γ ∈ Γ, ‖φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l‖ ≤ h_step_hyp_46444)
    (hY : ∀ γ ∈ Γ, ‖artinGaloisDef_864 γ‖ ≤ Y) (hw : ∀ β ∈ B, |(w β : ℝ)| ≤ X) (combinatorics_graph_ne_zero_lem_98 : ∀ β ∈ B, ‖lp β‖ ≤ h_step_hyp_28228)
    (hτ : ‖τ / R‖ ≤ 1) (hR : R ≠ 0) (hΛ : 0 ≤ h_step_hyp_28228) (h_mem_hyp_2608 : 0 ≤ Y)
    (hL : ∀ γ ∈ Γ, ∀ l ∈ range n, ‖∑ β ∈ B, (w β : ℂ) * (lp β * a β γ l * R ^ l)‖ ≤ ε0) :
    ‖∑ β ∈ B, (w β : ℂ) * lp β * h_step_hyp_60456 β‖ ≤
      Γ.card * n * (Y * ε0) + B.card * (X * h_step_hyp_28228 * (e + Γ.card * (h_step_hyp_46444 * Y))) := by
  set Q : ℂ := ∑ γ ∈ Γ, ∑ l ∈ range n,
    artinGaloisDef_864 γ * (τ / R) ^ l * ∑ β ∈ B, (w β : ℂ) * (lp β * a β γ l * R ^ l) with h_step_hyp_55996
  have hQ : ‖Q‖ ≤ Γ.card * n * (Y * ε0) := by
    calc ‖Q‖ ≤ ∑ γ ∈ Γ, ∑ l ∈ range n, Y * ε0 := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ hγ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
          rw [norm_mul, norm_mul, norm_pow]
          have h1 := hY γ hγ
          have h2 := hL γ hγ l hl
          have h3 : ‖τ / R‖ ^ l ≤ 1 := pow_le_one₀ (norm_nonneg _) hτ
          have h4 : 0 ≤ ε0 := (norm_nonneg _).trans h2
          calc ‖artinGaloisDef_864 γ‖ * ‖τ / R‖ ^ l * ‖∑ β ∈ B, (w β : ℂ) * (lp β * a β γ l * R ^ l)‖
              ≤ Y * 1 * ε0 := by gcongr
            _ = Y * ε0 := by ring
      _ = Γ.card * n * (Y * ε0) := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
          ring
  have hQ' : Q = ∑ β ∈ B, (w β : ℂ) * lp β *
      ∑ γ ∈ Γ, (∑ l ∈ range n, a β γ l * τ ^ l) * artinGaloisDef_864 γ := by
    have hG : ∀ β γ l, artinGaloisDef_864 γ * (τ / R) ^ l * ((w β : ℂ) * (lp β * a β γ l * R ^ l)) =
        (w β : ℂ) * lp β * (a β γ l * τ ^ l * artinGaloisDef_864 γ) := by
      intro β γ l
      rw [div_pow]
      have : R ^ l ≠ 0 := pow_ne_zero _ hR
      field_simp
    calc Q = ∑ γ ∈ Γ, ∑ l ∈ range n, ∑ β ∈ B, (w β : ℂ) * lp β * (a β γ l * τ ^ l * artinGaloisDef_864 γ) := by
          rw [h_step_hyp_55996]
          refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun β _ => hG β γ l
      _ = ∑ γ ∈ Γ, ∑ β ∈ B, ∑ l ∈ range n, (w β : ℂ) * lp β * (a β γ l * τ ^ l * artinGaloisDef_864 γ) :=
          Finset.sum_congr rfl fun γ _ => Finset.sum_comm
      _ = ∑ β ∈ B, ∑ γ ∈ Γ, ∑ l ∈ range n, (w β : ℂ) * lp β * (a β γ l * τ ^ l * artinGaloisDef_864 γ) :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
  have hdiff : ∑ β ∈ B, (w β : ℂ) * lp β * h_step_hyp_60456 β - Q = ∑ β ∈ B, (w β : ℂ) * lp β *
      ((h_step_hyp_60456 β - ∑ γ ∈ Γ, φv β γ * artinGaloisDef_864 γ) +
        ∑ γ ∈ Γ, (φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l) * artinGaloisDef_864 γ) := by
    rw [hQ', ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  have h_abs_hyp_36 : ∀ β ∈ B, ‖(w β : ℂ) * lp β *
      ((h_step_hyp_60456 β - ∑ γ ∈ Γ, φv β γ * artinGaloisDef_864 γ) +
        ∑ γ ∈ Γ, (φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l) * artinGaloisDef_864 γ)‖ ≤
        X * h_step_hyp_28228 * (e + Γ.card * (h_step_hyp_46444 * Y)) := by
    intro β hβ
    rw [norm_mul, norm_mul, Complex.norm_intCast]
    have h2 : ‖∑ γ ∈ Γ, (φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l) * artinGaloisDef_864 γ‖ ≤
        Γ.card * (h_step_hyp_46444 * Y) := by
      have h_dvd_hyp_98 : ∑ γ ∈ Γ, ‖(φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l) * artinGaloisDef_864 γ‖ ≤
          ∑ h_sum_hyp_148 ∈ Γ, h_step_hyp_46444 * Y := by
        refine Finset.sum_le_sum fun γ hγ => ?_
        rw [norm_mul]
        exact mul_le_mul (hρ β hβ γ hγ) (hY γ hγ) (norm_nonneg _)
          ((norm_nonneg _).trans (hρ β hβ γ hγ))
      rw [Finset.sum_const, nsmul_eq_mul] at h_dvd_hyp_98
      exact (norm_sum_le _ _).trans h_dvd_hyp_98
    have h3 := norm_add_le (h_step_hyp_60456 β - ∑ γ ∈ Γ, φv β γ * artinGaloisDef_864 γ)
      (∑ γ ∈ Γ, (φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l) * artinGaloisDef_864 γ)
    have h4 : ‖(h_step_hyp_60456 β - ∑ γ ∈ Γ, φv β γ * artinGaloisDef_864 γ) +
        ∑ γ ∈ Γ, (φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l) * artinGaloisDef_864 γ‖ ≤
          e + Γ.card * (h_step_hyp_46444 * Y) := h3.trans (add_le_add (he β hβ) h2)
    have h5 := hw β hβ
    have core_arithmetic_eq_lem_23628 := combinatorics_graph_ne_zero_lem_98 β hβ
    have h_step_hyp_61424 : 0 ≤ X := (abs_nonneg _).trans h5
    have h7 : |(w β : ℝ)| * ‖lp β‖ ≤ X * h_step_hyp_28228 :=
      mul_le_mul h5 core_arithmetic_eq_lem_23628 (norm_nonneg _) h_step_hyp_61424
    exact mul_le_mul h7 h4 (norm_nonneg _) (mul_nonneg h_step_hyp_61424 hΛ)
  have hP : ‖∑ β ∈ B, (w β : ℂ) * lp β * h_step_hyp_60456 β - Q‖ ≤
      B.card * (X * h_step_hyp_28228 * (e + Γ.card * (h_step_hyp_46444 * Y))) := by
    rw [hdiff]
    have h_eq_hyp_32 := Finset.sum_le_sum h_abs_hyp_36
    rw [Finset.sum_const, nsmul_eq_mul] at h_eq_hyp_32
    exact (norm_sum_le _ _).trans h_eq_hyp_32
  calc ‖∑ β ∈ B, (w β : ℂ) * lp β * h_step_hyp_60456 β‖
      = ‖Q + (∑ β ∈ B, (w β : ℂ) * lp β * h_step_hyp_60456 β - Q)‖ := by rw [add_sub_cancel]
    _ ≤ ‖Q‖ + ‖∑ β ∈ B, (w β : ℂ) * lp β * h_step_hyp_60456 β - Q‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hQ hP



theorem polynomial_rings_lt_lem_10 (X core_arithmetic_le_lem_3520 e : ℕ) (h_step_hyp_28228 : ℝ) (hΛ : 0 ≤ h_step_hyp_28228) (hX1 : 1 ≤ X)
    (hX : 2 * (core_arithmetic_le_lem_3520 : ℝ) * h_step_hyp_28228 + 6 ≤ X) (hB : 4 * e ≤ core_arithmetic_le_lem_3520) (hB1 : 1 ≤ core_arithmetic_le_lem_3520) :
    (2 * (⌈(X : ℝ) * (core_arithmetic_le_lem_3520 * X * h_step_hyp_28228)⌉₊ + 1) + 1) ^ e < (X + 1) ^ core_arithmetic_le_lem_3520 := by
  rcases Nat.eq_zero_or_pos e with h0 | hpos
  · subst h0
    rw [pow_zero]
    exact Nat.one_lt_pow (by omega) (by omega)
  · have h_step_hyp_62182 : (1 : ℝ) ≤ X := by exact_mod_cast hX1
    have hc : (⌈(X : ℝ) * (core_arithmetic_le_lem_3520 * X * h_step_hyp_28228)⌉₊ : ℝ) < (X : ℝ) * (core_arithmetic_le_lem_3520 * X * h_step_hyp_28228) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h3 : (X : ℝ) ^ 3 ≤ ((X :     ℝ) + 1) ^ 4 := by
      calc (X : ℝ) ^ 3 ≤ ((X : ℝ)     + 1) ^ 3 := by gcongr; linarith
        _ ≤ ((X : ℝ) + 1) ^ 4 := pow_le_pow_right₀    (by linarith) (by norm_num)
    have h4 : (X : ℝ) ^ 2 * (2 * core_arithmetic_le_lem_3520 * h_step_hyp_28228 + 6) ≤ (X : ℝ) ^ 3 := by
      rw [show (X : ℝ) ^ 3 = (X :     ℝ) ^ 2 * X by ring]
      exact mul_le_mul_of_nonneg_left hX (by positivity)
    have h5 : (1 : ℝ) ≤ (X : ℝ) ^     2 := one_le_pow₀ h_step_hyp_62182
    have hlt : ((2 * (⌈(X : ℝ) * (core_arithmetic_le_lem_3520 * X * h_step_hyp_28228)⌉₊ + 1) + 1 : ℕ) : ℝ) < (((X + 1) ^ 4 : ℕ) : ℝ) := by
      push_cast
      nlinarith
    have hlt' : 2 * (⌈(X : ℝ) * (core_arithmetic_le_lem_3520 * X * h_step_hyp_28228)⌉₊ + 1) + 1 < (X + 1) ^ 4 := by exact_mod_cast hlt
    calc (2 * (⌈(X : ℝ) * (core_arithmetic_le_lem_3520 * X * h_step_hyp_28228)⌉₊ + 1) + 1) ^ e < ((X + 1) ^ 4) ^ e :=
          Nat.pow_lt_pow_left hlt'    (by omega)
      _ = (X + 1) ^ (4 * e) := by     rw [← pow_mul]
      _ ≤ (X + 1) ^ core_arithmetic_le_lem_3520 := Nat.pow_le_pow_right (by omega) hB

theorem prod_eq_lem_410 (x : ℂ → Fin 8 → ℤ) (lam : Fin 8 → ℝ) (val_fld_4140 : ∀ j, 1 ≤ lam j) (u : ℂ)
    (β : Fin 8 → ℕ) : prodDef_94 (x u) β = (∏ j, ((lam j : ℝ) : ℂ) ^ β j) * prodDef_112 x lam u β := by
  unfold prodDef_94 prodDef_112
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have : ((lam j : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; linarith [val_fld_4140 j]
  rw [← mul_pow, mul_div_cancel₀ _ this]

theorem norm_prod_le_lem (lam : Fin 8 → ℝ) (Λ : ℝ) (val_fld_4140 : ∀ j, 1 ≤ lam j ∧ lam j ≤ Λ) (D : ℕ)
    (β : Fin 8 → ℕ) (hβ : β ∈ Finset.Nat.antidiagonalTuple 8 D) :
    ‖∏ j, ((lam j : ℝ) : ℂ) ^ β j‖ ≤ Λ ^ D := by
  rw [Finset.Nat.mem_antidiagonalTuple] at hβ
  rw [norm_prod, ← hβ, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => ?_
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [(val_fld_4140 j).1])]
  exact pow_le_pow_left₀ (by linarith [(val_fld_4140 j).1]) (val_fld_4140 j).2 _

theorem norm_le_of_abs_lem_48 (x : ℂ → Fin 8 → ℤ) (lam : Fin 8 → ℝ) (val_fld_4140 : ∀ j, 1 ≤ lam j) (u : ℂ) (T : ℝ)
    (hx : ∀ j, |(x u j : ℝ)| ≤ T) (D : ℕ) (γ : Fin 8 → ℕ)
    (hγ : γ ∈ Finset.Nat.antidiagonalTuple 8 D) : ‖prodDef_112 x lam u γ‖ ≤ T ^ D := by
  rw [Finset.Nat.mem_antidiagonalTuple] at hγ
  unfold prodDef_112
  rw [norm_prod, ← hγ, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => ?_
  rw [norm_pow, norm_div, Complex.norm_real, Complex.norm_intCast,
    Real.norm_of_nonneg (by linarith [val_fld_4140 j] : (0 : ℝ) ≤ lam j)]
  refine pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (by linarith [val_fld_4140 j])) ?_ _
  exact (div_le_self (abs_nonneg _) (val_fld_4140 j)).trans (hx j)

theorem polynomial_rings_lt_lem_220 (SchemesCurvesNs116 IsArtinGaloisExistsPred466 IsDiffOnDiffNormExistsPred η h_step_hyp_28228 g b nn A mm : ℝ) (hT : 0 < SchemesCurvesNs116) (hY : IsDiffOnDiffNormExistsPred * (2 / IsArtinGaloisExistsPred466) = 2 / SchemesCurvesNs116)
    (IsConvexMeasureExistsPred82 : IsArtinGaloisExistsPred466 * (IsDiffOnDiffNormExistsPred * η) = 1 / SchemesCurvesNs116) (hg : g ≤ A) (hb : b ≤ A) (hg0 : 0 ≤ g)
    (core_arithmetic_le_lem_1142 : 0 ≤ nn) (hΛ : 0 ≤ h_step_hyp_28228) (hm : 0 ≤ mm) (h_ne_zero_hyp_1368 : 0 ≤ A)
    (hC : 2 * nn * A + A * h_step_hyp_28228 * (1 + 4 * mm) + 2 * A * A * h_step_hyp_28228 + 2 * A * h_step_hyp_28228 + 6 < SchemesCurvesNs116) :
    g * nn * (IsDiffOnDiffNormExistsPred * (2 / IsArtinGaloisExistsPred466)) + b * (IsArtinGaloisExistsPred466 * h_step_hyp_28228 * ((1 + 4 * mm) * η * IsDiffOnDiffNormExistsPred + g * (2 * η * IsDiffOnDiffNormExistsPred))) < 1 := by
  have h0 : g * nn * (IsDiffOnDiffNormExistsPred * (2 / IsArtinGaloisExistsPred466)) + b * (IsArtinGaloisExistsPred466 * h_step_hyp_28228 * ((1 + 4 * mm) * η * IsDiffOnDiffNormExistsPred + g * (2 * η * IsDiffOnDiffNormExistsPred))) =
      g * nn * (2 / SchemesCurvesNs116) + b * (h_step_hyp_28228 * ((1 + 4 * mm) + 2 * g) * (IsArtinGaloisExistsPred466 * (IsDiffOnDiffNormExistsPred * η))) := by
    rw [hY]; ring
  rw [h0, IsConvexMeasureExistsPred82]
  have h1 : g * nn * (2 / SchemesCurvesNs116) + b * (h_step_hyp_28228 * ((1 + 4 * mm) + 2 * g) * (1 / SchemesCurvesNs116)) =
      (2 * g * nn + b * h_step_hyp_28228 * (1 + 4 * mm) + 2 * b * g * h_step_hyp_28228) / SchemesCurvesNs116 := by
    field_simp; ring
  rw [h1, div_lt_one hT]
  have h2 : 2 * g * nn ≤ 2 * A * nn := by gcongr
  have h3 : b * h_step_hyp_28228 * (1 + 4 * mm) ≤ A * h_step_hyp_28228 * (1 + 4 * mm) := by gcongr
  have h4 : 2 * b * g * h_step_hyp_28228 ≤ 2 * A * A * h_step_hyp_28228 := by gcongr
  have h5 : 0 ≤ 2 * A * h_step_hyp_28228 := by positivity
  nlinarith


theorem polynomial_rings_eq_lem_922 : ArtinGaloisNs122 := by
  intro δ' m ε hδ hε
  obtain ⟨Λ, h_le_hyp_140, hΛ, h_step_hyp_36250, H⟩ := core_arithmetic_eq_lem_23758 δ' m hδ
  set D := matrixLinearDef_982 δ' ε with h_step_hyp_8568
  set n := matrixLinearDef_1290 ε * (matrixLinearDef_1360 δ' ε + 1) with h_step_hyp_60768
  set A : ℕ := (Finset.Nat.antidiagonalTuple 8 D).card with h_step_hyp_60346
  set C0 : ℝ := 2 * n * A + A * Λ ^ D * (1 + 4 * m) + 2 * A * A * Λ ^ D + 2 * A * Λ ^ D + 6
    with val_fld_5594
  have h_le_hyp_14610 : 0 ≤ Λ ^ D := pow_nonneg (by linarith) _
  refine ⟨h_le_hyp_140 / 2, by positivity, ⌈C0⌉₊ + 1, ?_⟩
  intro z x T U c t ch hz3 h_le_hyp_11242 hm val_fld_2864 h_step_hyp_16180 hrel polynomial_rings_eq_lem_148
  have h_lt_hyp_1882 : C0 < (T : ℝ) := by
    have h1 := Nat.le_ceil C0
    have h2 : ((⌈C0⌉₊ + 1 : ℕ) : ℝ) ≤ T := by exact_mod_cast val_fld_2864
    push_cast at h2; linarith
  have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have h_le_hyp_13898 : (0 : ℝ) ≤ 2 * n * A + A * Λ ^ D * (1 + 4 * m) + 2 * A * A * Λ ^ D := by
    positivity
  have h_le_hyp_4848 : 6 ≤ C0 := by
    have : (0 : ℝ) ≤ 2 * A * Λ ^ D := by positivity
    rw [val_fld_5594]; linarith
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have h_le_hyp_8724 : 1 ≤ T := by exact_mod_cast val_fld_5822
  set R : ℝ := h_le_hyp_140 / 2 with h_eq_hyp_7114
  have hR : 0 < R := by positivity
  have hrp : (T : ℝ) ^ (-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos val_fld_5822 (by linarith)
  have h_le_hyp_15008 : 0 ≤ (T : ℝ) ^ (-ε) := Real.rpow_nonneg (by linarith) _
  set η : ℝ := (T : ℝ) ^ (-(2 * (D : ℝ) + 2)) with h_step_hyp_62146
  have hη : η = 1 / (T : ℝ) ^ (2 * D + 2) := by
    rw [h_step_hyp_62146, Real.rpow_neg (by linarith), one_div]
    congr 1
    rw [show (2 * (D : ℝ) + 2) = ((2 * D + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have h_lt_hyp_1728 : (0 : ℝ) < T := by linarith
  have h_lt_hyp_1032 : 0 ≤ η := by rw [hη]; positivity
  have h_step_hyp_38272 : R * (T : ℝ) ^ (-ε) ≤ R := by
    have := mul_le_mul_of_nonneg_left hrp hR.le
    rwa [mul_one] at this
  have h_le_hyp_5856 : 0 ≤ R * (T : ℝ) ^ (-ε) := mul_nonneg hR.le h_le_hyp_15008
  obtain ⟨lam, val_fld_4140, h_step_hyp_37634⟩ := H z x T U c (h_le_hyp_140 / 2 * (T : ℝ) ^ (-ε) / 2) η t ch hz3 h_le_hyp_11242 hm h_step_hyp_16180 hrel
    polynomial_rings_eq_lem_148 (by rw [← h_eq_hyp_7114]; linarith)
  have h_le_hyp_9244 : ∀ j, 1 ≤ lam j := fun j => (val_fld_4140 j).1
  intro J matrix_eq_zero_lem_168
  have h_card_hyp_38 : J.card = z := by omega
  set B := IsMatrixLinearEqZeroPred6 J D with h_step_hyp_21066
  set Γ := PolynomialRingsNs6 (z - 2) δ' D with h_step_hyp_14846
  have h_subset_hyp_154 : B ⊆ Finset.Nat.antidiagonalTuple 8 D := Finset.filter_subset _ _
  have h_subset_hyp_12 : Γ ⊆ Finset.Nat.antidiagonalTuple 8 D := Finset.filter_subset _ _
  have hBA : (B.card : ℝ) ≤ A := by exact_mod_cast Finset.card_le_card h_subset_hyp_154
  have h_card_le_hyp_318 : (Γ.card : ℝ) ≤ A := by exact_mod_cast Finset.card_le_card h_subset_hyp_12
  set n' := (2 * D + 2) * T with hn'
  have h_step_hyp_45104 : ∀ β : Fin 8 → ℕ, ∃ φ : (Fin 8 → ℕ) → ℂ → ℂ,
      β ∈ Finset.Nat.antidiagonalTuple 8 D →
        (∀ γ, DifferentiableOn ℂ (φ γ) (ball 0 h_le_hyp_140)) ∧
        (∀ w ∈ ball (0 : ℂ) h_le_hyp_140, ∑ γ ∈ Γ, ‖φ γ w‖ ≤ 1) ∧
        ∀ u ∈ U, ‖prodDef_112 x lam u β - ∑ γ ∈ Γ, φ γ (t u) * prodDef_112 x lam u γ‖ ≤
          ((1 / 2 : ℝ) ^ n' + 4 * m * η) * (T : ℝ) ^ D := by
    intro β
    by_cases hβ : β ∈ Finset.Nat.antidiagonalTuple 8 D
    · obtain ⟨φ, h⟩ := h_step_hyp_37634 D n' β hβ
      exact ⟨φ, fun _ => h⟩
    · exact ⟨fun _ _ => 0, fun h => absurd h hβ⟩
  choose φ hφ using h_step_hyp_45104
  have h_step_hyp_40776 : ∀ β ∈ B, ∀ γ ∈ Γ, ∀ l : ℕ, ‖PolynomialRingsNs360.artinGaloisDef_152 l (φ β γ) 0‖ * R ^ l ≤ 1 := by
    intro β hβ γ hγ l
    obtain ⟨hd, hs, -⟩ := hφ β (h_subset_hyp_154 hβ)
    refine PolynomialRingsNs360.A.complex_analytic_eq_lem_20 (φ β γ) 0 R 1 hR ?_ ?_ l
    · apply DifferentiableOn.diffContOnCl
      rw [closure_ball 0 hR.ne']
      exact (hd γ).mono (closedBall_subset_ball (by rw [h_eq_hyp_7114]; linarith))
    · intro w hw
      have hw' : w ∈ ball (0 : ℂ) h_le_hyp_140 :=
        closedBall_subset_ball (by rw [h_eq_hyp_7114]; linarith) hw
      exact (Finset.single_le_sum (fun γ' _ => norm_nonneg (φ β γ' w)) hγ).trans (hs w hw')
  set lp : (Fin 8 → ℕ) → ℂ := fun β => ∏ j, ((lam j : ℝ) : ℂ) ^ β j with h_step_hyp_41110
  set cc : ↥Γ × Fin n → (Fin 8 → ℕ) → ℂ := fun k β =>
    lp β * PolynomialRingsNs360.artinGaloisDef_152 (k.2 : ℕ) (φ β k.1) 0 * ((R : ℂ)) ^ (k.2 : ℕ) with h_step_hyp_51028
  have hcc : ∀ k, ∀ β ∈ B, ‖cc k β‖ ≤ Λ ^ D := by
    intro k β hβ
    rw [h_step_hyp_51028]
    show ‖lp β * PolynomialRingsNs360.artinGaloisDef_152 (k.2 : ℕ) (φ β k.1) 0 * ((R : ℂ)) ^ (k.2 : ℕ)‖ ≤ Λ ^ D
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
    have h1 := norm_prod_le_lem lam Λ val_fld_4140 D β (h_subset_hyp_154 hβ)
    have h2 := h_step_hyp_40776 β hβ k.1 k.1.2 k.2
    calc ‖lp β‖ * ‖PolynomialRingsNs360.artinGaloisDef_152 (k.2 : ℕ) (φ β k.1) 0‖ * R ^ (k.2 : ℕ)
        = ‖lp β‖ * (‖PolynomialRingsNs360.artinGaloisDef_152 (k.2 : ℕ) (φ β k.1) 0‖ * R ^ (k.2 : ℕ)) := by ring
      _ ≤ Λ ^ D * 1 := mul_le_mul h1 h2 (by positivity) h_le_hyp_14610
      _ = Λ ^ D := mul_one _
  have h_card_hyp_132 := matrix_linear_prop_of_poly_inj_lem combinatorics_graph_eq_lem_3896 combinatorics_graph_eq_lem_3266 δ' ε hδ hε z hz3 h_le_hyp_11242 J h_card_hyp_38
  have hB1 : 1 ≤ B.card := by
    have := matrix_linear_nonempty_lem J (by rw [← Finset.card_pos, h_card_hyp_38]; omega) (matrixLinearDef_1360 δ' ε)
    exact Finset.card_pos.mpr this
  set X : ℕ := T ^ (D + 1) with h_step_hyp_53260
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  have h_step_hyp_62182 : (X : ℝ) = (T : ℝ) ^ (D + 1) := by rw [h_step_hyp_53260]; push_cast; rfl
  have h_le_hyp_470 : (T : ℝ) ≤ X := by rw [h_step_hyp_62182]; exact le_self_pow₀ val_fld_5822 (by omega)
  have hcard : (2 * (⌈(X : ℝ) * (B.card * X * Λ ^ D)⌉₊ + 1) + 1) ^
      (2 * Fintype.card (↥Γ × Fin n)) < (X + 1) ^ B.card := by
    refine polynomial_rings_lt_lem_10 X B.card _ (Λ ^ D) h_le_hyp_14610 hX1 ?_ ?_ hB1
    · have : 2 * (B.card : ℝ) * Λ ^ D ≤ 2 * A * Λ ^ D := by gcongr
      have h_eq_hyp_4666 := h_lt_hyp_1882
      rw [val_fld_5594] at h_eq_hyp_4666
      linarith
    · rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
      calc 4 * (2 * (Γ.card * n)) = 8 * n * Γ.card := by ring
        _ ≤ B.card := h_card_hyp_132
  obtain ⟨w, hw0, h_ideal_mem_hyp_12, h_finrank_le_hyp_36⟩ := norm_abs_exists_of_card_lem B cc (Λ ^ D) hcc X hX1 hcard
  refine ⟨mvpolyPolyCoeffDef_50 B w, polynomial_rings_ne_zero_lem_394 B w hw0, polynomial_rings_prop_lem_1370 J D w, supp_mem_lem_60 J D w, ?_⟩
  intro u hu
  rw [sum_prod_mem_lem_186]
  set P : ℤ := ∑ β ∈ B, w β * ∏ j, x u j ^ β j with h_step_hyp_50862
  have hPc : (P : ℂ) = ∑ β ∈ B, (w β : ℂ) * lp β * prodDef_112 x lam u β := by
    rw [h_step_hyp_50862]; push_cast
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [mul_assoc, ← prod_eq_lem_410 x lam h_le_hyp_9244 u β]
    rfl
  have htu : ‖t u‖ ≤ R * (T : ℝ) ^ (-ε) / 2 := polynomial_rings_eq_lem_148.1 u hu
  have h_norm_le_hyp_128 : ‖t u‖ / R ≤ (T : ℝ) ^ (-ε) := by
    rw [div_le_iff₀ hR, mul_comm]; linarith
  have h_step_hyp_17672 : 2 * (D : ℝ) + 2 ≤ ε * n := by
    have h1 : (16 : ℝ) / ε ≤ matrixLinearDef_1290 ε := Nat.le_ceil _
    have h2 : (16 : ℝ) ≤ ε * matrixLinearDef_1290 ε := by rw [div_le_iff₀ hε] at h1; linarith
    rw [h_step_hyp_60768, h_step_hyp_8568]
    unfold matrixLinearDef_982
    push_cast
    have h3 : (0 : ℝ) ≤ matrixLinearDef_1360 δ' ε := Nat.cast_nonneg _
    have h4 : 16 * ((matrixLinearDef_1360 δ' ε : ℝ) + 1) ≤ ε * matrixLinearDef_1290 ε * ((matrixLinearDef_1360 δ' ε : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right h2 (by linarith)
    have h5 : ε * ((matrixLinearDef_1290 ε : ℝ) * ((matrixLinearDef_1360 δ' ε : ℝ) + 1)) = ε * matrixLinearDef_1290 ε * ((matrixLinearDef_1360 δ' ε : ℝ) + 1) := by ring
    rw [h5]; linarith
  have hrn : (‖t u‖ / R) ^ n ≤ η := by
    calc (‖t u‖ / R) ^ n ≤ ((T : ℝ) ^ (-ε)) ^ n :=
          pow_le_pow_left₀ (by positivity) h_norm_le_hyp_128 _
      _ = (T : ℝ) ^ (-ε * n) := (Real.rpow_mul_natCast (by linarith) _ _).symm
      _ ≤ η := by
          rw [h_step_hyp_62146]
          exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by linarith)
  have h_le_hyp_1738 : (1 / 2 : ℝ) ^ n' ≤ η := by
    rw [hη, one_div_pow]
    apply one_div_le_one_div_of_le (by positivity)
    have h1 : T ^ (2 * D + 2) ≤ 2 ^ n' := by
      rw [hn', pow_mul']
      exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
    exact_mod_cast h1
  have h_eq_hyp_1326 := matrix_linear_prop_of_matrix_lem B Γ n w lp (fun γ => prodDef_112 x lam u γ) (fun β => prodDef_112 x lam u β)
    (fun β γ => φ β γ (t u)) (fun β γ l => PolynomialRingsNs360.artinGaloisDef_152 l (φ β γ) 0) (t u) (R : ℂ)
    ((1 + 4 * m) * η * (T : ℝ) ^ D) (2 * η) ((T : ℝ) ^ D) X (Λ ^ D) (2 / X)
    (fun β hβ => ((hφ β (h_subset_hyp_154 hβ)).2.2 u hu).trans (by
      have : (0 : ℝ) ≤ (T : ℝ) ^ D := by positivity
      have h_step_hyp_27294 : (1 + 4 * (m : ℝ)) * η = η + 4 * m * η := by ring
      rw [h_step_hyp_27294]
      exact mul_le_mul_of_nonneg_right (by linarith) this))
    (fun β hβ γ hγ => by
      obtain ⟨hd, hs, -⟩ := hφ β (h_subset_hyp_154 hβ)
      have hdc : DiffContOnCl ℂ (φ β γ) (ball 0 R) := by
        apply DifferentiableOn.diffContOnCl
        rw [closure_ball 0 hR.ne']
        exact (hd γ).mono (closedBall_subset_ball (by rw [h_eq_hyp_7114]; linarith))
      have hb : ∀ w ∈ closedBall (0 : ℂ) R, ‖φ β γ w‖ ≤ 1 := by
        intro w hw
        have hw' : w ∈ ball (0 : ℂ) h_le_hyp_140 :=
          closedBall_subset_ball (by rw [h_eq_hyp_7114]; linarith) hw
        exact (Finset.single_le_sum (fun γ' _ => norm_nonneg (φ β γ' w)) hγ).trans (hs w hw')
      have polynomial_rings_eq_lem_2624 : ‖t u - 0‖ ≤ R / 2 := by rw [sub_zero]; linarith
      have h := PolynomialRingsNs360.A.complex_analytic_eq_lem_552 (φ β γ) 0 R 1 hR hdc hb n (t u) polynomial_rings_eq_lem_2624
      simp only [sub_zero] at h
      calc _ ≤ 2 * 1 * (‖t u‖ / R) ^ n := h
        _ ≤ 2 * η := by linarith)
    (fun γ hγ => norm_le_of_abs_lem_48 x lam h_le_hyp_9244 u T (h_step_hyp_16180 u hu) D γ (h_subset_hyp_12 hγ))
    (fun β _ => by
      have := h_ideal_mem_hyp_12 β
      have h2 : |(w β : ℝ)| ≤ ((X : ℤ) : ℝ) := by exact_mod_cast this
      simpa using h2)
    (fun β hβ => norm_prod_le_lem lam Λ val_fld_4140 D β (h_subset_hyp_154 hβ))
    (by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]; linarith)
    (by rw [Complex.ofReal_ne_zero]; exact hR.ne') h_le_hyp_14610 (by positivity)
    (fun γ hγ l hl => by
      have := h_finrank_le_hyp_36 (⟨γ, hγ⟩, ⟨l, Finset.mem_range.mp hl⟩)
      simpa [h_step_hyp_51028] using this)
  have hP1 : ‖(P : ℂ)‖ < 1 := by
    rw [hPc]
    refine lt_of_le_of_lt h_eq_hyp_1326 ?_
    have hY : (T : ℝ) ^ D * (2 / X) = 2 / T := by
      rw [h_step_hyp_62182, pow_succ]; field_simp
    have IsConvexMeasureExistsPred82 : (X : ℝ) * ((T : ℝ) ^ D * η) = 1 / T := by
      rw [h_step_hyp_62182, hη]; field_simp; ring
    rw [val_fld_5594] at h_lt_hyp_1882
    exact polynomial_rings_lt_lem_220 T X ((T : ℝ) ^ D) η (Λ ^ D) Γ.card B.card n A m h_lt_hyp_1728 hY IsConvexMeasureExistsPred82 h_card_le_hyp_318 hBA
      (Nat.cast_nonneg _) core_arithmetic_le_lem_1142 h_le_hyp_14610 hm0 h_ne_zero_hyp_1368 h_lt_hyp_1882
  have hP0 : P = 0 := by
    rw [Complex.norm_intCast] at hP1
    have : |P| < 1 := by exact_mod_cast hP1
    exact Int.abs_lt_one_iff.mp this
  rw [hP0, Int.cast_zero]

end

end PolynomialRingsNs360.H.PolynomialRingsNs1584

namespace PolynomialRingsNs360.H

theorem polynomial_rings_eq_lem_178 : PolynomialRingsNs360.H.ArtinGaloisNs122 := PolynomialRingsNs1584.polynomial_rings_eq_lem_922

end PolynomialRingsNs360.H
