module
public import Proofs.MatrixLinear.SharpFormLogHeightSubmodule

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open Matrix Height Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs1664
open Fintype (card)

private theorem det_prod_prop_of_matrix_lem_2 {ν : Type} [Fintype ν] {m : ℕ} (B : Matrix (Fin m) ν ℚ)
    (R : Matrix ν (Fin m) ℚ) :
    (B * R).det = ∑ σ : Fin m → ν, (∏ t, R (σ t) t) * (B.submatrix id σ).det := by
  classical
  simp only [det_apply, mul_apply, Finset.prod_univ_sum, Finset.smul_sum, Finset.mul_sum,
    submatrix_apply, id, Fintype.piFinset_univ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.prod_mul_distrib]
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> simp [h] <;> ring

private theorem det_eq_of_matrix_lem_70 {ν : Type} [Fintype ν] [DecidableEq ν] {m : ℕ}
    (B : Matrix (Fin m) ν ℚ) (R : Matrix ν (Fin m) ℚ) (a : Fin m) (l : ν) :
    ((B * R)⁻¹ * B) a l = (B * R.updateCol a (Pi.single l 1)).det / (B * R).det := by
  have h₁ : B * R.updateCol a (Pi.single l 1) = (B * R).updateCol a fun b => B b l := by
    ext b c
    by_cases hc : c = a
    · subst hc
      simp [mul_apply, Pi.single_apply]
    · simp [mul_apply, hc]
  rw [h₁, ← cramer_apply, cramer_eq_adjugate_mulVec, inv_def, Ring.inverse_eq_inv']
  simp only [mul_apply, mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem log_height_log_le_of_abs_lem_4 {ι : Type} [Finite ι] (x : ι → ℤ) (K : ℕ) (hK : 1 ≤ K)
    (hx : ∀ i, |x i| ≤ K) : logHeight (((↑) : ℤ → ℚ) ∘ x) ≤ Real.log K := by
  classical
  have := Fintype.ofFinite ι
  have hK' : (0 : ℝ) ≤ Real.log K := Real.log_nonneg (by exact_mod_cast hK)
  by_cases h₀ : x = 0
  · subst h₀
    have : (((↑) : ℤ → ℚ) ∘ (0 : ι → ℤ)) = 0 := by ext; simp
    rw [this, logHeight_zero]
    exact hK'
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := by simpa [funext_iff] using h₀
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨y, hy, hg⟩ := Finset.extract_gcd x Finset.univ_nonempty
  have hg₀ : Finset.univ.gcd x ≠ 0 := by
    intro h
    exact hi₀ (by rw [hy i₀ (Finset.mem_univ _), h, zero_mul])
  have hxy : ((↑) : ℤ → ℚ) ∘ x = ((Finset.univ.gcd x : ℤ) : ℚ) • (((↑) : ℤ → ℚ) ∘ y) := by
    ext i
    simp [hy i (Finset.mem_univ _)]
  rw [hxy, logHeight_smul_eq_logHeight _ (by exact_mod_cast hg₀), logHeight_eq_log_mulHeight]
  refine Real.log_le_log (mulHeight_pos _) ?_
  rw [Rat.mulHeight_eq_max_abs_of_gcd_eq_one hg]
  have hyx : ∀ i, |y i| ≤ (K : ℤ) := by
    intro i
    refine le_trans ?_ (hx i)
    rw [hy i (Finset.mem_univ _), abs_mul]
    have : (1 : ℤ) ≤ |Finset.univ.gcd x| := Int.one_le_abs hg₀
    nlinarith [abs_nonneg (y i)]
  have : (⨆ i, |y i|) ≤ (K : ℤ) := ciSup_le hyx
  exact_mod_cast this

private theorem log_height_det_le_of_matrix_abs_lem {ν : Type} [Fintype ν] {m : ℕ} (B : Matrix (Fin m) ν ℚ)
    (R₁ R₂ : Matrix ν (Fin m) ℤ) (K : ℕ) (hK : 1 ≤ K) (h₁ : ∀ l i, |R₁ l i| ≤ K)
    (h₂ : ∀ l i, |R₂ l i| ≤ K) :
    logHeight₁ ((B * R₁.map ((↑) : ℤ → ℚ)).det / (B * R₂.map ((↑) : ℤ → ℚ)).det) ≤
      logHeightSubmoduleDetDef B + m * Real.log (card ν) + m * Real.log K := by
  rw [logHeight₁_div_eq_logHeight]
  let R : Fin 2 → Matrix ν (Fin m) ℤ := ![R₁, R₂]
  let A : Fin 2 × (Fin m → ν) → ℤ := fun h_step_hyp_16934 => ∏ t, R h_step_hyp_16934.1 (h_step_hyp_16934.2 t) t
  have core_arithmetic_eq_lem_15176 : ![(B * R₁.map ((↑) : ℤ → ℚ)).det, (B * R₂.map ((↑) : ℤ → ℚ)).det] =
      fun j => ∑ σ, (((↑) : ℤ → ℚ) ∘ A) (j, σ) *
        (fun σ : Fin m → ν => (B.submatrix id σ).det) σ := by
    ext j
    fin_cases j <;> simp [A, R, det_prod_prop_of_matrix_lem_2]
  rw [core_arithmetic_eq_lem_15176]
  refine (logHeight_linearMap_apply_le _ _).trans ?_
  have hA : logHeight (((↑) : ℤ → ℚ) ∘ A) ≤ Real.log ((K ^ m : ℕ) : ℝ) := by
    refine log_height_log_le_of_abs_lem_4 A (K ^ m) (Nat.one_le_pow _ _ hK) fun h_step_hyp_16934 => ?_
    have hR : ∀ l i, |R h_step_hyp_16934.1 l i| ≤ K := by
      rcases h_step_hyp_16934 with ⟨j, σ⟩
      fin_cases j
      · exact h₁
      · exact h₂
    simp only [A, Finset.abs_prod]
    push_cast
    calc ∏ t, |R h_step_hyp_16934.1 (h_step_hyp_16934.2 t) t| ≤ ∏ _t : Fin m, (K : ℤ) := by
          gcongr with t
          exact hR _ _
      _ = (K : ℤ) ^ m := by simp
  rw [NumberField.totalWeight_eq_finrank, Module.finrank_self, Nat.card_fun,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin] 
  push_cast at hA ⊢
  rw [Real.log_pow] at hA ⊢
  unfold logHeightSubmoduleDetDef
  linarith

private def matrixDef_528 {ν : Type} [DecidableEq ν] {m : ℕ} (I : Fin m → ν) : Matrix ν (Fin m) ℤ :=
  Matrix.of fun l j => if l = I j then 1 else 0

private theorem combinatorics_graph_eq_of_matrix_lem_80 {ν : Type} [Fintype ν] [DecidableEq ν] {m : ℕ}
    (B : Matrix (Fin m) ν ℚ) (I : Fin m → ν) :
    B * (matrixDef_528 I).map ((↑) : ℤ → ℚ) = B.submatrix id I := by
  ext a j
  simp [matrixDef_528, mul_apply]

private def matrixDef_666 {ν : Type} [Fintype ν] {m : ℕ} (e : ν ≃ Fin (card ν)) (i : ℕ) :
    Matrix ν (Fin m) ℤ :=
  Matrix.of fun l j => ((e l : ℕ) : ℤ) ^ (j : ℕ) * (i : ℤ) ^ (e l : ℕ)

private theorem polynomial_rings_le_lem_1388 (a j i n : ℕ) (ha : a ≤ n) (hj : j ≤ n) (hi : i ≤ n ^ 2) :
    a ^ j * i ^ a ≤ 2 ^ (3 * n ^ 2) := by
  have h₁ : a ^ j ≤ 2 ^ (n ^ 2) :=
    calc a ^ j ≤ (2 ^ a) ^ j := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
      _ = 2 ^ (a * j) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (n ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hi' : i ≤ 2 ^ (2 * n) := by
    have hn : n ≤ 2 ^ n := (Nat.lt_two_pow_self).le
    calc i ≤ n ^ 2 := hi
      _ = n * n := sq n
      _ ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul hn hn
      _ = 2 ^ (2 * n) := by rw [← pow_add]; ring_nf
  have h₂ : i ^ a ≤ 2 ^ (2 * n ^ 2) :=
    calc i ^ a ≤ (2 ^ (2 * n)) ^ a := Nat.pow_le_pow_left hi' _
      _ = 2 ^ (2 * n * a) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (2 * n ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  calc a ^ j * i ^ a ≤ 2 ^ (n ^ 2) * 2 ^ (2 * n ^ 2) := Nat.mul_le_mul h₁ h₂
    _ = 2 ^ (3 * n ^ 2) := by rw [← pow_add]; ring_nf

private theorem abs_prop_lem_70 {ν : Type} [Fintype ν] {m : ℕ} (hm : m ≤ card ν)
    (e : ν ≃ Fin (card ν)) (i : ℕ) (hi : i ≤ card ν ^ 2) (l : ν) (j : Fin m) :
    |matrixDef_666 (m := m) e i l j| ≤ 2 ^ (3 * card ν ^ 2) := by
  have h := polynomial_rings_le_lem_1388 (e l) j i (card ν) (e l).2.le (j.2.le.trans hm) hi
  have h' : ((((e l : ℕ) ^ (j : ℕ) * i ^ (e l : ℕ) : ℕ)) : ℤ) ≤ ((2 ^ (3 * card ν ^ 2) : ℕ) : ℤ) :=
    by exact_mod_cast h
  simp only [matrixDef_666, of_apply]
  rw [abs_of_nonneg (by positivity)]
  push_cast at h'
  exact h'

private theorem combinatorics_graph_exists_of_padic_norm_matrix_lem {ν : Type} [Fintype ν] {m : ℕ} (h_step_hyp_33864 : LinIndepMatrixDetStruct2)
    (e : ν ≃ Fin (card ν)) (p : ℕ) [Fact p.Prime] (hp : card ν ^ 2 < p)
    (B : Matrix (Fin m) ν ℚ) (I : Fin m → ν) (hI : (B.submatrix id I).det ≠ 0)
    (hint : ∀ a l, padicNorm p (((B.submatrix id I)⁻¹ * B) a l) ≤ 1) :
    ∃ i ≤ card ν ^ 2, (B * (matrixDef_666 (m := m) e i).map ((↑) : ℤ → ℚ)).det ≠ 0 ∧
      ∀ a l, padicNorm p (((B * (matrixDef_666 (m := m) e i).map ((↑) : ℤ → ℚ))⁻¹ * B) a l) ≤ 1 := by
  classical
  have h_step_hyp_1166 : IsUnit (B.submatrix id I).det := isUnit_iff_ne_zero.mpr hI
  have h_step_hyp_22550 : ∀ a b, ((B.submatrix id I)⁻¹ * B) a (I b) = if a = b then 1 else 0 := by
    intro a b
    have h : ((B.submatrix id I)⁻¹ * B).submatrix id I = 1 := by
      have : ((B.submatrix id I)⁻¹ * B).submatrix id I =
          (B.submatrix id I)⁻¹ * B.submatrix id I := by
        ext; simp [mul_apply]
      rw [this, nonsing_inv_mul _ h_step_hyp_1166]
    simpa [one_apply] using congrFun (congrFun h a) b
  let C' : Matrix (Fin m) ν ℤ_[p] := Matrix.of fun a l =>
    ⟨((((B.submatrix id I)⁻¹ * B) a l : ℚ) : ℚ_[p]), by
      rw [Padic.eq_padicNorm]; exact_mod_cast hint a l⟩
  have h_step_hyp_49158 : ∀ a b, C' a (I b) = if a = b then 1 else 0 := by
    intro a b
    apply Subtype.ext
    change ((((B.submatrix id I)⁻¹ * B) a (I b) : ℚ) : ℚ_[p]) = _
    rw [h_step_hyp_22550]
    split_ifs <;> simp
  have matrixLinearDef_1242 : LinearIndependent (ZMod p) ((C'.map PadicInt.toZMod).submatrix id e.symm).row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg b
    have := congrFun hg (e (I b))
    simpa [row, h_step_hyp_49158, Finset.sum_apply, apply_ite] using this
  have hc : ∀ c : ℕ, 0 < c → c ≤ card ν ^ 2 → (c : ZMod p) ≠ 0 := by
    intro c hc0 core_arithmetic_mem_lem_832 h
    rw [ZMod.natCast_eq_zero_iff] at h
    have := Nat.le_of_dvd hc0 h
    omega
  obtain ⟨i, hi, diff_det_eq_of_matrix_lem_6⟩ := h_step_hyp_33864 (ZMod p) m (card ν) _ matrixLinearDef_1242 hc
  refine ⟨i, hi, ?_⟩
  let h_matrix_hyp_18 : Matrix ν (Fin m) ℚ := (matrixDef_666 (m := m) e i).map ((↑) : ℤ → ℚ)
  let M' : Matrix (Fin m) (Fin m) ℤ_[p] := C' * (matrixDef_666 (m := m) e i).map ((↑) : ℤ → ℤ_[p])
  have h_step_hyp_40868 : (C'.map PadicInt.toZMod).submatrix id e.symm * (Matrix.of fun (l : Fin (card ν))
      (j : Fin m) => ((l : ℕ) : ZMod p) ^ (j : ℕ) * (i : ZMod p) ^ (l : ℕ)) =
      M'.map PadicInt.toZMod := by
    simp only [M']
    rw [Matrix.map_mul]
    ext a j
    simp only [mul_apply, submatrix_apply, id, of_apply]
    refine Fintype.sum_equiv e.symm _ _ fun l => ?_
    simp [matrixDef_666]
  have hunit : IsUnit M'.det := by
    have h0 : PadicInt.toZMod M'.det ≠ 0 := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, ← h_step_hyp_40868]
      exact diff_det_eq_of_matrix_lem_6
    by_contra h_eq_hyp_2426
    apply h0
    have hmem : M'.det ∈ IsLocalRing.maximalIdeal ℤ_[p] := (IsLocalRing.mem_maximalIdeal _).mpr h_eq_hyp_2426
    rw [← PadicInt.ker_toZMod] at hmem
    exact hmem
  have mvpoly_poly_coeff_eq_lem_106 : M'.map PadicInt.Coe.ringHom =
      ((B.submatrix id I)⁻¹ * B * h_matrix_hyp_18).map (Rat.castHom ℚ_[p]) := by
    simp only [M']
    rw [Matrix.map_mul, Matrix.map_mul]
    congr 1
  have h_det_ne_zero_hyp_44 : ((B.submatrix id I)⁻¹ * B * h_matrix_hyp_18).det ≠ 0 := by
    intro h
    have h1 : PadicInt.Coe.ringHom M'.det = 0 := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, mvpoly_poly_coeff_eq_lem_106, ← RingHom.mapMatrix_apply,
        ← RingHom.map_det, h, map_zero]
    exact (hunit.map PadicInt.Coe.ringHom).ne_zero h1
  have h_det_ne_zero_hyp_2 : (B * h_matrix_hyp_18).det ≠ 0 := by
    rw [Matrix.mul_assoc, det_mul] at h_det_ne_zero_hyp_44
    exact right_ne_zero_of_mul h_det_ne_zero_hyp_44
  have hX : ((B.submatrix id I)⁻¹ * B * h_matrix_hyp_18)⁻¹ * ((B.submatrix id I)⁻¹ * B) = (B * h_matrix_hyp_18)⁻¹ * B := by
    rw [Matrix.mul_assoc, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ h_step_hyp_1166, Matrix.mul_assoc,
      mul_nonsing_inv_cancel_left _ _ h_step_hyp_1166]
  refine ⟨h_det_ne_zero_hyp_2, fun a l => ?_⟩
  rw [← hX]
  have h_le_hyp_1094 : IsUnit (((B.submatrix id I)⁻¹ * B * h_matrix_hyp_18).map (Rat.castHom ℚ_[p])).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero _).mpr h_det_ne_zero_hyp_44)
  have hXY : (((B.submatrix id I)⁻¹ * B * h_matrix_hyp_18)⁻¹ * ((B.submatrix id I)⁻¹ * B)).map
      (Rat.castHom ℚ_[p]) = (M'⁻¹ * C').map PadicInt.Coe.ringHom := by
    have h1 : ((B.submatrix id I)⁻¹ * B * h_matrix_hyp_18).map (Rat.castHom ℚ_[p]) *
        (((B.submatrix id I)⁻¹ * B * h_matrix_hyp_18)⁻¹ * ((B.submatrix id I)⁻¹ * B)).map (Rat.castHom ℚ_[p]) =
        ((B.submatrix id I)⁻¹ * B).map (Rat.castHom ℚ_[p]) := by
      rw [← Matrix.map_mul, mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr h_det_ne_zero_hyp_44)]
    have h2 : ((B.submatrix id I)⁻¹ * B * h_matrix_hyp_18).map (Rat.castHom ℚ_[p]) *
        (M'⁻¹ * C').map PadicInt.Coe.ringHom =
          ((B.submatrix id I)⁻¹ * B).map (Rat.castHom ℚ_[p]) := by
      rw [← mvpoly_poly_coeff_eq_lem_106, ← Matrix.map_mul, mul_nonsing_inv_cancel_left _ _ hunit]
      ext a l
      rfl
    rw [← nonsing_inv_mul_cancel_left _ ((((B.submatrix id I)⁻¹ * B * h_matrix_hyp_18)⁻¹ *
      ((B.submatrix id I)⁻¹ * B)).map (Rat.castHom ℚ_[p])) h_le_hyp_1094, h1, ← h2,
      nonsing_inv_mul_cancel_left _ _ h_le_hyp_1094]
  have h3 := congrFun (congrFun hXY a) l
  simp only [map_apply] at h3
  have h4 : ‖((((((B.submatrix id I)⁻¹ * B * h_matrix_hyp_18)⁻¹ * ((B.submatrix id I)⁻¹ * B)) a l : ℚ)) :
      ℚ_[p])‖ ≤ 1 := by
    have : (Rat.castHom ℚ_[p]) ((((B.submatrix id I)⁻¹ * B * h_matrix_hyp_18)⁻¹ *
        ((B.submatrix id I)⁻¹ * B)) a l) = ((((B.submatrix id I)⁻¹ * B * h_matrix_hyp_18)⁻¹ *
        ((B.submatrix id I)⁻¹ * B)) a l : ℚ_[p]) := rfl
    rw [← this, h3]
    exact PadicInt.norm_le_one _
  rw [Padic.eq_padicNorm] at h4
  exact_mod_cast h4

private theorem log_le_lem_1044 (m n : ℕ) (hm : m ≤ n) :
    m * Real.log n + m * Real.log ((2 ^ (3 * n ^ 2) : ℕ) : ℝ) ≤ 5 * (n : ℝ) ^ 3 := by
  have h_le_hyp_10594 : (m : ℝ) ≤ n := by exact_mod_cast hm
  have h_card_le_hyp_258 : Real.log n ≤ n := Real.log_le_self (Nat.cast_nonneg _)
  have h_log_le_hyp_494 : 0 ≤ Real.log n := Real.log_natCast_nonneg _
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have h_log_lt_hyp_26 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have diff_on_diff_exists_lem_8 : Real.log ((2 ^ (3 * n ^ 2) : ℕ) : ℝ) = 3 * (n : ℝ) ^ 2 * Real.log 2 := by
    push_cast
    rw [Real.log_pow]
    push_cast
    ring
  have hn : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h
      nlinarith
  have t₁ : (m : ℝ) * Real.log n ≤ n * n := mul_le_mul h_le_hyp_10594 h_card_le_hyp_258 h_log_le_hyp_494 (Nat.cast_nonneg _)
  have t₂ : (m : ℝ) * (3 * (n : ℝ) ^ 2 * Real.log 2) ≤ n * (3 * (n : ℝ) ^ 2 * 1) :=
    mul_le_mul h_le_hyp_10594 (by gcongr) (by positivity) (Nat.cast_nonneg _)
  rw [diff_on_diff_exists_lem_8]
  nlinarith

theorem ArtinGaloisHelpersNs2 : IsMatrixLinearEqPred1614 := by
  intro hPL core_arithmetic_eq_lem_21894 h_step_hyp_33864 ν _ m B hB
  classical
  have hm : m ≤ card ν := by
    have := hB.fintype_card_le_finrank
    simpa [Module.finrank_fintype_fun_eq_card] using this
  choose I h_step_hyp_61400 h_ideal_le_hyp_12 using fun w : Option Nat.Primes =>
    core_arithmetic_eq_lem_21894 ℚ ν (Fin m) (MatrixLinearNs12.norm_iff_lem w) (fun _ => 1) B (fun _ => one_ne_zero) hB
  have diff_on_diff_exists_lem_8 : ∀ w, abelianHeightsDef_496 (fun _ : ν => (1 : ℚ)) B (I w) = B.submatrix id (I w) := by
    intro w
    ext a b
    simp [abelianHeightsDef_496]
  have h_eq_hyp_626 : ∀ w, (B.submatrix id (I w)).det ≠ 0 := fun w => by simpa [diff_on_diff_exists_lem_8] using h_step_hyp_61400 w
  have h_step_hyp_27364 : ∀ w a l, padicNormAbsPrimeDef w (((B.submatrix id (I w))⁻¹ * B) a l) ≤ 1 := by
    intro w a l
    have := h_ideal_le_hyp_12 w a l
    simp only [diff_on_diff_exists_lem_8, div_one] at this
    rwa [hPL.1] at this
  let e : ν ≃ Fin (card ν) := Fintype.equivFin ν
  let h_step_hyp_38162 : ℕ → Option Nat.Primes := fun k => if h : k.Prime then some ⟨k, h⟩ else none
  let coord : Finset (Matrix ν (Fin m) ℤ) :=
    (Finset.range (card ν ^ 2 + 1)).image fun k => matrixDef_528 (I (h_step_hyp_38162 k))
  let power : Finset (Matrix ν (Fin m) ℤ) :=
    (Finset.range (card ν ^ 2 + 1)).image fun i => matrixDef_666 e i
  have hbound : ∀ Q ∈ coord ∪ power, ∀ l i, |Q l i| ≤ 2 ^ (3 * card ν ^ 2) := by
    intro Q hQ l i
    rcases Finset.mem_union.mp hQ with hQ | hQ
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hQ
      simp only [matrixDef_528, of_apply]
      split_ifs
      · rw [abs_one]
        exact one_le_pow₀ (by norm_num)
      · rw [abs_zero]
        positivity
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hQ
      exact abs_prop_lem_70 hm e k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) l i
  have h_le_hyp_3772 : ∀ Q ∈ coord ∪ power, ∀ a l,
      logHeight₁ (((B * Q.map ((↑) : ℤ → ℚ))⁻¹ * B) a l) ≤ logHeightSubmoduleDetDef B + 5 * card ν ^ 3 := by
    intro Q hQ a l
    rw [det_eq_of_matrix_lem_70]
    have h_det_eq_hyp_6 : (Q.map ((↑) : ℤ → ℚ)).updateCol a (Pi.single l 1) =
        (Q.updateCol a (Pi.single l 1)).map ((↑) : ℤ → ℚ) := by
      ext l' j
      by_cases hj : j = a
      · subst hj
        by_cases hl : l' = l
        · subst hl
          simp
        · simp [hl]
      · simp [hj]
    rw [h_det_eq_hyp_6]
    have hK : 1 ≤ 2 ^ (3 * card ν ^ 2) := Nat.one_le_two_pow
    refine (log_height_det_le_of_matrix_abs_lem B _ Q (2 ^ (3 * card ν ^ 2)) hK ?_ ?_).trans ?_
    · intro l' j
      by_cases hj : j = a
      · subst hj
        by_cases hl : l' = l
        · subst hl
          simp only [updateCol_self, Pi.single_eq_same, abs_one]
          exact_mod_cast hK
        · simp only [updateCol_self, Pi.single_apply, hl, ite_false, abs_zero]
          positivity
      · simp only [updateCol_ne hj]
        exact_mod_cast hbound Q hQ l' j
    · intro l' j
      exact_mod_cast hbound Q hQ l' j
    · have := log_le_lem_1044 m (card ν) hm
      linarith
  refine ⟨(coord ∪ power).filter fun Q => (B * Q.map ((↑) : ℤ → ℚ)).det ≠ 0, ?_, ?_, ?_⟩
  · calc _ ≤ (coord ∪ power).card := Finset.card_filter_le _ _
      _ ≤ coord.card + power.card := Finset.card_union_le _ _
      _ ≤ (card ν ^ 2 + 1) + (card ν ^ 2 + 1) :=
          add_le_add (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp))
      _ = 2 * card ν ^ 2 + 2 := by ring
  · intro Q hQ
    obtain ⟨hQ, diff_det_eq_of_matrix_lem_6⟩ := Finset.mem_filter.mp hQ
    exact ⟨hbound Q hQ, diff_det_eq_of_matrix_lem_6, h_le_hyp_3772 Q hQ⟩
  · have h_step_hyp_46074 : ∀ k ≤ card ν ^ 2, ∃ Q ∈ (coord ∪ power).filter
        (fun Q => (B * Q.map ((↑) : ℤ → ℚ)).det ≠ 0),
        (∀ i l, padicNormAbsPrimeDef (h_step_hyp_38162 k) (((B * Q.map ((↑) : ℤ → ℚ))⁻¹ * B) i l) ≤ 1) ∧
          (h_step_hyp_38162 k = none → ∀ i, ∑ l, |Q l i| ≤ 1) := by
      intro k hk
      refine ⟨matrixDef_528 (I (h_step_hyp_38162 k)), Finset.mem_filter.mpr ⟨Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩), ?_⟩, ?_, ?_⟩
      · rw [combinatorics_graph_eq_of_matrix_lem_80]
        exact h_eq_hyp_626 _
      · intro i l
        rw [combinatorics_graph_eq_of_matrix_lem_80]
        exact h_step_hyp_27364 _ i l
      · intro _ i
        simp only [matrixDef_528, of_apply]
        rw [Finset.sum_congr rfl fun l _ => apply_ite (fun x : ℤ => |x|) _ _ _]
        simp
    intro w
    rcases w with _ | q
    · have := h_step_hyp_46074 0 (Nat.zero_le _)
      simpa [h_step_hyp_38162, Nat.not_prime_zero] using this
    · by_cases matrix_linear_lt_lem_254 : (q : ℕ) ≤ card ν ^ 2
      · have hw : h_step_hyp_38162 q = some q := by
          simp only [h_step_hyp_38162, q.2, dite_true]
          exact congrArg some (Subtype.ext rfl)
        have := h_step_hyp_46074 q matrix_linear_lt_lem_254
        rw [hw] at this
        exact this
      · have : Fact (q : ℕ).Prime := ⟨q.2⟩
        obtain ⟨i, hi, diff_det_eq_of_matrix_lem_6, hint⟩ := combinatorics_graph_exists_of_padic_norm_matrix_lem h_step_hyp_33864 e (q : ℕ) (by omega) B (I (some q))
          (h_eq_hyp_626 _) fun a l => by
            have := h_step_hyp_27364 (some q) a l
            simp only [padicNormAbsPrimeDef, Option.elim] at this
            exact_mod_cast this
        refine ⟨matrixDef_666 e i, Finset.mem_filter.mpr ⟨Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩), diff_det_eq_of_matrix_lem_6⟩,
          fun a l => ?_, fun h => absurd h (by simp)⟩
        simp only [padicNormAbsPrimeDef, Option.elim]
        exact_mod_cast hint a l

end Arithmetic2.V.SharpForm
