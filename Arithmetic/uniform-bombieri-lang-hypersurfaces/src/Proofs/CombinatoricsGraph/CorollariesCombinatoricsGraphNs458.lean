module
public import Proofs.CoreArithmetic.CorollariesAbs250
public import Proofs.CoreArithmetic.CorollariesDetEqMatrix
public import Proofs.MatrixLinear.CorollariesMatrixDetEq

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private structure CombinatoricsGraphNs458 (κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))) : Prop where
  det : ∀ X, (κ X).det = X.det
  pair : ∀ X Y, matrixZmodMatrixDef_16 (κ X) (κ Y) = matrixZmodMatrixDef_16 X Y
  smul : ∀ (k : ZMod p) X, κ (k • X) = k • κ X

private theorem CombinatoricsGraphNs458.trans {σ κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))}
    (hσ : CombinatoricsGraphNs458 σ) (hκ : CombinatoricsGraphNs458 κ) : CombinatoricsGraphNs458 (σ.trans κ) :=
  ⟨fun X => by simp [hκ.det, hσ.det], fun X Y => by simp [hκ.pair, hσ.pair],
    fun k X => by simp [hκ.smul, hσ.smul]⟩

private theorem CombinatoricsGraphNs458.symm {σ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))}
    (hσ : CombinatoricsGraphNs458 σ) : CombinatoricsGraphNs458 σ.symm :=
  ⟨fun X => by rw [← hσ.det, Equiv.apply_symm_apply],
    fun X Y => by rw [← hσ.pair, Equiv.apply_symm_apply, Equiv.apply_symm_apply],
    fun k X => σ.injective (by rw [hσ.smul, Equiv.apply_symm_apply, Equiv.apply_symm_apply])⟩

private theorem CombinatoricsGraphNs458.combinatorics_graph_iff_of_matrix_zmod_lem {κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))}
    (hκ : CombinatoricsGraphNs458 κ) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : κ X = 0 ↔ X = 0 := by
  have h0 : κ 0 = 0 := by simpa using hκ.smul 0 0
  exact ⟨fun h => κ.injective (h.trans h0.symm), fun h => h ▸ h0⟩

private theorem CombinatoricsGraphNs458.combinatorics_graph_eq_of_matrix_zmod_lem_8 {κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))}
    (hκ : CombinatoricsGraphNs458 κ) (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ) :
    IsMatrixZmodMatrixExistsPred (κ ψ) (κ X) m = IsMatrixZmodMatrixExistsPred ψ X m := by
  simp only [IsMatrixZmodMatrixExistsPred, hκ.pair, ← hκ.smul, κ.injective.eq_iff]

private theorem CombinatoricsGraphNs458.sum_zmod_eq_of_matrix_lem_4 {κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))}
    (hκ : CombinatoricsGraphNs458 κ) (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ∑ Y, ZMod.stdAddChar (matrixZmodMatrixDef_16 (κ X) Y) * f Y =
      ∑ Y, ZMod.stdAddChar (matrixZmodMatrixDef_16 X Y) * f (κ Y) := by
  rw [← Equiv.sum_comp κ]
  simp only [hκ.pair]

private theorem matrix_zmod_eq_of_det_lem {a b : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hab : a.det * b.det = 1) :
    ∃ σ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p)), CombinatoricsGraphNs458 σ ∧ ∀ X, σ X = a * X * b := by
  have ha : IsUnit a.det := IsUnit.of_mul_eq_one _ hab
  have hb : IsUnit b.det := IsUnit.of_mul_eq_one_right _ hab
  refine ⟨⟨fun X => a * X * b, fun X => a⁻¹ * X * b⁻¹, fun X => ?_, fun X => ?_⟩,
    ⟨fun X => ?_, fun X Y => ?_, fun k X => ?_⟩, fun X => rfl⟩
  · simp only [mul_assoc, mul_nonsing_inv _ hb, mul_one, nonsing_inv_mul_cancel_left _ _ ha]
  · simp only [mul_assoc, nonsing_inv_mul _ hb, mul_one, mul_nonsing_inv_cancel_left _ _ ha]
  · change (a * X * b).det = X.det
    rw [det_mul, det_mul]
    linear_combination X.det * hab
  · change matrixZmodMatrixDef_16 (a * X * b) (a * Y * b) = matrixZmodMatrixDef_16 X Y
    rw [← one_mul (matrixZmodMatrixDef_16 X Y), ← hab]
    simp only [matrixZmodMatrixDef_16, adjugate_fin_two, trace_fin_two, det_fin_two, mul_apply, Fin.sum_univ_two,
      of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    ring
  · simp

private theorem matrix_zmod_eq_lem_48 :
    ∃ σ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p)), CombinatoricsGraphNs458 σ ∧ ∀ X, σ X = X.adjugate := by
  have hinv : Function.Involutive fun X : Matrix (Fin 2) (Fin 2) (ZMod p) => X.adjugate := by
    intro X
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]
  refine ⟨hinv.toPerm _, ⟨fun X => ?_, fun X Y => ?_, fun k X => ?_⟩, fun X => rfl⟩
  · simp [det_adjugate]
  · change matrixZmodMatrixDef_16 X.adjugate Y.adjugate = matrixZmodMatrixDef_16 X Y
    simp only [matrixZmodMatrixDef_16, adjugate_fin_two, trace_fin_two, mul_apply, Fin.sum_univ_two,
      of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    ring
  · simp [adjugate_smul]

open Classical in
private noncomputable def matrixZmodMatrixDef_10 (h_eq_hyp_6376 ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    Finset (Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))) :=
  Finset.univ.filter fun κ => CombinatoricsGraphNs458 κ ∧ κ ψ = h_eq_hyp_6376

private theorem combinatorics_graph_iff_of_matrix_zmod_lem_2 {h_eq_hyp_6376 ψ : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))} :
    κ ∈ matrixZmodMatrixDef_10 h_eq_hyp_6376 ψ ↔ CombinatoricsGraphNs458 κ ∧ κ ψ = h_eq_hyp_6376 := by
  simp [matrixZmodMatrixDef_10]

private theorem sum_mem_of_matrix_zmod_lem_16 {R : Type*} [AddCommMonoid R]
    {σ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))} (hσ : CombinatoricsGraphNs458 σ)
    (h_eq_hyp_6376 ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (f : Matrix (Fin 2) (Fin 2) (ZMod p) → R) :
    ∑ κ ∈ matrixZmodMatrixDef_10 h_eq_hyp_6376 (σ ψ), f (κ (σ X)) = ∑ κ ∈ matrixZmodMatrixDef_10 h_eq_hyp_6376 ψ, f (κ X) := by
  refine Finset.sum_nbij' (fun κ => σ.trans κ) (fun κ => σ.symm.trans κ) (fun κ hκ => ?_)
    (fun κ hκ => ?_) (fun κ _ => ?_) (fun κ _ => ?_) (fun κ _ => rfl)
  · rw [combinatorics_graph_iff_of_matrix_zmod_lem_2] at hκ ⊢
    exact ⟨hσ.trans hκ.1, hκ.2⟩
  · rw [combinatorics_graph_iff_of_matrix_zmod_lem_2] at hκ ⊢
    exact ⟨hσ.symm.trans hκ.1, by simpa using hκ.2⟩
  · ext1 X
    simp
  · ext1 X
    simp

private theorem card_eq_of_matrix_det_lem {h_eq_hyp_6376 ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (h₀ : h_eq_hyp_6376.det ≠ 0)
    (h : ψ.det = h_eq_hyp_6376.det) : (matrixZmodMatrixDef_10 h_eq_hyp_6376 ψ).card = (matrixZmodMatrixDef_10 h_eq_hyp_6376 h_eq_hyp_6376).card := by
  have hu : IsUnit h_eq_hyp_6376.det := isUnit_iff_ne_zero.2 h₀
  obtain ⟨σ, hσ, h_step_hyp_59742⟩ := matrix_zmod_eq_of_det_lem (a := ψ * h_eq_hyp_6376⁻¹) (b := 1) (by
    rw [det_one, mul_one, det_mul, h, ← det_mul, mul_nonsing_inv _ hu, det_one])
  have e : σ h_eq_hyp_6376 = ψ := by rw [h_step_hyp_59742, mul_one, nonsing_inv_mul_cancel_right _ _ hu]
  have := sum_mem_of_matrix_zmod_lem_16 hσ h_eq_hyp_6376 h_eq_hyp_6376 0 fun _ => (1 : ℕ)
  rw [e] at this
  simpa using this

private theorem card_lt_of_matrix_zmod_lem (h_eq_hyp_6376 : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    0 < (matrixZmodMatrixDef_10 h_eq_hyp_6376 h_eq_hyp_6376).card :=
  Finset.card_pos.2 ⟨Equiv.refl _, combinatorics_graph_iff_of_matrix_zmod_lem_2.2
    ⟨⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, rfl⟩⟩

private theorem has_sum_iff_lem_2 {a : ℤ → ℂ} {q s : ℂ} (hq : q ≠ 0) {M : ℕ} (B : ℕ)
    (ha : ∀ m : ℤ, m < -(M : ℤ) → a m = 0) :
    HasSum (fun n : ℕ => a ((n : ℤ) - (M + B : ℕ)) * q ^ n) (q ^ (M + B) * s) ↔
      HasSum (fun n : ℕ => a ((n : ℤ) - M) * q ^ n) (q ^ M * s) := by
  have hz : ∑ i ∈ Finset.range B, a ((i : ℤ) - (M + B : ℕ)) * q ^ i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [ha _ (by simp only [Finset.mem_range] at hi; push_cast; omega), zero_mul]
  rw [← hasSum_nat_add_iff' B, hz, sub_zero, ← hasSum_mul_left_iff (pow_ne_zero B hq)
    (f := fun n : ℕ => a ((n : ℤ) - M) * q ^ n)]
  have e : (fun n : ℕ => a (((n + B : ℕ) : ℤ) - (M + B : ℕ)) * q ^ (n + B)) =
      fun n : ℕ => q ^ B * (a ((n : ℤ) - M) * q ^ n) := by
    funext n
    rw [show ((n + B : ℕ) : ℤ) - (M + B : ℕ) = (n : ℤ) - M by push_cast; ring, pow_add]
    ring
  rw [e, show q ^ (M + B) * s = q ^ B * (q ^ M * s) by ring]

private theorem CoreArithmeticNs320.combinatorics_graph_prop_of_matrix_zmod_lem_2 {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A M : ℕ}
    {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (h : CoreArithmeticNs320 F A c)
    (hM : ∀ (m : ℤ) X, m < -(M : ℤ) → c m X = 0) : CoreArithmeticNs320 F M c := by
  intro X
  obtain ⟨⟨hd, hs⟩, polynomial_rings_le_of_mvpoly_poly_lem_152, hcong⟩ := h X
  refine ⟨⟨hd, fun τ => ?_⟩, fun m => hM m X, hcong⟩
  have hq : Function.Periodic.qParam (p : ℝ) τ ≠ 0 := Complex.exp_ne_zero _
  have h1 := (has_sum_iff_lem_2 (a := fun m => c m X) hq M polynomial_rings_le_of_mvpoly_poly_lem_152).2 (hs τ)
  rw [Nat.add_comm] at h1
  exact (has_sum_iff_lem_2 (a := fun m => c m X) hq A fun m => hM m X).1 h1

open Classical in
private theorem matrix_linear_eq_of_matrix_zmod_lem_34 (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (i m : ℕ) :
    matrixSumZmodDef_6 ψ i (m, X) = if matrixZmodDef_18 i = m ∧ CoreArithmeticNs2188 ψ i X then 1 else 0 := by
  simp only [matrixSumZmodDef_6, Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.mk.injEq]
  by_cases h : matrixZmodDef_18 i = m <;> simp [h]

private theorem matrix_det_zmod_eq_zero_lem_6 (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ) :
    matrixDetSumDef ψ (m, X) = if m = 0 then
      (if X.det = 0 ∧ matrixZmodMatrixDef_16 X ψ = 0 then 1 else 0) + (if X = 0 then 1 else 0) else 0 := by
  simp only [matrixDetSumDef, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
    Prod.mk.injEq]
  rcases eq_or_ne m 0 with rfl | h
  · simp [eq_comm (a := (0 : Matrix (Fin 2) (Fin 2) (ZMod p)))]
  · simp [h, h.symm]

open Classical in
private theorem sum_mem_of_matrix_zmod_lem_10 (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (n : ℕ) (w : ℕ → ℚ) (m : ℕ) :
    matrixSumZmodDef_4 ψ n w (m, X) = matrixDetSumDef ψ (m, X) +
      ∑ i ∈ Finset.range n, if matrixZmodDef_18 i = m ∧ CoreArithmeticNs2188 ψ i X then w i else 0 := by
  simp [matrixSumZmodDef_4, matrix_linear_eq_of_matrix_zmod_lem_34]

open Classical in
private theorem sum_mem_of_matrix_det_lem_4 (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) {M m : ℕ} (hm : 0 < m)
    (hM : m ≤ M) (hX : (m : ZMod p) = X.det) :
    IsMatrixZmodMatrixExistsPred ψ X m = ∑ i ∈ Finset.range (3 * M),
      if matrixZmodDef_18 i = m ∧ CoreArithmeticNs2188 ψ i X then matrixZmodDef_12 p i else 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [← Finset.sum_subset (s₁ := {3 * k, 3 * k + 1, 3 * k + 2})]
  · have e0 : matrixZmodDef_18 (3 * k) = k + 1 := by unfold matrixZmodDef_18; omega
    have e1 : matrixZmodDef_18 (3 * k + 1) = k + 1 := by unfold matrixZmodDef_18; omega
    have e2 : matrixZmodDef_18 (3 * k + 2) = k + 1 := by unfold matrixZmodDef_18; omega
    have m0 : 3 * k % 3 = 0 := by omega
    have m1 : (3 * k + 1) % 3 = 1 := by omega
    have log_sum_prod_exists_lem : (3 * k + 2) % 3 = 2 := by omega
    rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp)]
    simp only [CoreArithmeticNs2188, matrixZmodDef_12, IsMatrixZmodMatrixExistsPred, e0, e1, e2, m0, m1, log_sum_prod_exists_lem, hX]
    by_cases h0 : X = 0
    · subst h0
      have : ∃ k : ZMod p, (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) = k • ψ := ⟨0, by simp⟩
      simp [this, matrixZmodMatrixDef_16]
    · simp [h0]
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hi ⊢
    omega
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [ite_eq_right]
    unfold matrixZmodDef_18
    omega

private theorem combinatorics_graph_le_of_matrix_det_lem {ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)} {M m : ℕ} {w : ℕ → ℚ}
    (hw : ∀ i < 3 * M, matrixZmodDef_12 p i / 2 ≤ (w i : ℝ) ∧ (w i : ℝ) ≤ 2 * matrixZmodDef_12 p i)
    (hm : 0 < m) (hM : m ≤ M) (hX : (m : ZMod p) = X.det) :
    IsMatrixZmodMatrixExistsPred ψ X m / 2 ≤ (matrixSumZmodDef_4 ψ (3 * M) w (m, X) : ℝ) ∧
      (matrixSumZmodDef_4 ψ (3 * M) w (m, X) : ℝ) ≤ 2 * IsMatrixZmodMatrixExistsPred ψ X m := by
  rw [sum_mem_of_matrix_det_lem_4 ψ X hm hM hX, sum_mem_of_matrix_zmod_lem_10, matrix_det_zmod_eq_zero_lem_6, ite_eq_right hm.ne', zero_add,
    Finset.sum_div, Finset.mul_sum]
  push_cast
  constructor <;> refine Finset.sum_le_sum fun i hi => ?_ <;> split_ifs
  · exact (hw i (Finset.mem_range.1 hi)).1
  · simp
  · exact (hw i (Finset.mem_range.1 hi)).2
  · simp

private theorem combinatorics_graph_eq_zero_of_matrix_zmod_lem (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) {M m : ℕ} (w : ℕ → ℚ)
    (hM : M < m) : matrixSumZmodDef_4 ψ (3 * M) w (m, X) = 0 := by
  rw [sum_mem_of_matrix_zmod_lem_10, matrix_det_zmod_eq_zero_lem_6, ite_eq_right (by omega), zero_add]
  refine Finset.sum_eq_zero fun i hi => ite_eq_right ?_
  have := Finset.mem_range.1 hi
  unfold matrixZmodDef_18
  omega

private theorem combinatorics_graph_eq_zero_of_matrix_det_lem (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) {X : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (n : ℕ) (w : ℕ → ℚ) (hX : X.det = 0) :
    matrixSumZmodDef_4 ψ n w (0, X) = (if matrixZmodMatrixDef_16 X ψ = 0 then 1 else 0) + (if X = 0 then 1 else 0) := by
  simp [sum_mem_of_matrix_zmod_lem_10, matrix_det_zmod_eq_zero_lem_6, hX, matrixZmodDef_18]

theorem combinatorics_graph_exists_of_matrix_zmod_lem_2 {t : ZMod p} (ht : t ≠ 0)
    (hp : 1000 ≤ p) {M₀ : ℕ} (hM : p ^ 2 ≤ M₀) {w' : ℕ → ℚ}
    (hw' : ∀ i < 3 * M₀, matrixZmodDef_12 p i / 2 ≤ (w' i : ℝ) ∧ (w' i : ℝ) ≤ 2 * matrixZmodDef_12 p i)
    {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hF : CoreArithmeticNs3774 F)
    (hP : MatrixLinearNs930 F (matrixSumZmodDef_4 (absDef_250 t) (3 * M₀) w')) :
    ∃ N₀ c F', CoreArithmeticNs3226 t N₀ M₀ c F' := by
  obtain ⟨⟨-, hS⟩, A, d, c, hd, hc, hq⟩ := hF
  obtain ⟨A', c', hc', h_step_hyp_54798⟩ := hP
  obtain rfl := hc.coeff_eq_of_mvpoly_poly_lem_10 hc'
  choose z hz using hq
  have h_mvpoly_poly_hyp_58 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have deriv_card_coeff_prop_lem : ∀ m X, (z m X : ℂ) = d * c m X := fun m X => by rw [hz]; field_simp
  have h_step_hyp_8818 : ∀ (m : ℕ) X, (z (-(m : ℤ)) X : ℚ) = d * matrixSumZmodDef_4 (absDef_250 t) (3 * M₀) w' (m, X) :=
    fun m X => by
      have := deriv_card_coeff_prop_lem (-(m : ℤ)) X
      rw [h_step_hyp_54798] at this
      exact_mod_cast this
  have h_step_hyp_21172 : ∀ m X, c m X = 0 → z m X = 0 := fun m X h => by
    have := deriv_card_coeff_prop_lem m X
    rw [h, mul_zero] at this
    exact_mod_cast this
  have hcM : CoreArithmeticNs320 F M₀ c := hc.combinatorics_graph_prop_of_matrix_zmod_lem_2 fun m X hm => by
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = -(n : ℤ) := ⟨(-m).toNat, by omega⟩
    rw [h_step_hyp_54798, combinatorics_graph_eq_zero_of_matrix_zmod_lem _ _ _ (by omega), Rat.cast_zero]
  have diff_det_eq_of_matrix_lem_6 : (absDef_250 t).det = t := by simp [absDef_250, det_fin_two]
  have hinv : ∀ {σ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))}, CombinatoricsGraphNs458 σ → ∀ ψ m X,
      (2 * p : ℤ) * ∑ κ ∈ matrixZmodMatrixDef_10 (absDef_250 t) (σ ψ), z m (κ (σ X)) =
        (2 * p : ℤ) * ∑ κ ∈ matrixZmodMatrixDef_10 (absDef_250 t) ψ, z m (κ X) := fun hσ ψ m X => by
    rw [sum_mem_of_matrix_zmod_lem_16 hσ]
  refine ⟨2 * p * d * (matrixZmodMatrixDef_10 (absDef_250 t) (absDef_250 t)).card,
    fun ψ m X => (2 * p : ℤ) * ∑ κ ∈ matrixZmodMatrixDef_10 (absDef_250 t) ψ, z m (κ X),
    fun ψ X τ => 2 * p * d * ∑ κ ∈ matrixZmodMatrixDef_10 (absDef_250 t) ψ, F (κ X) τ,
    Nat.mul_pos (Nat.mul_pos (by omega) hd) (card_lt_of_matrix_zmod_lem _), hM, fun ψ hψ => ?_⟩
  rw [← card_eq_of_matrix_det_lem (ψ := ψ) (by rwa [diff_det_eq_of_matrix_lem_6]) (by rw [diff_det_eq_of_matrix_lem_6, hψ])]
  refine ⟨fun X => ⟨?_, fun τ => ?_⟩, fun X τ => ?_, fun m X => dvd_mul_right _ _,
    fun m X hm => ?_, fun m X hm => ?_, fun X hX => ?_, fun m X hm hmM hX => ?_,
    fun g h m X => ?_, fun m X => ?_, fun u m X => ?_⟩
  · refine mdifferentiable_const.mul ?_
    have := MDifferentiable.sum (t := matrixZmodMatrixDef_10 (absDef_250 t) ψ) fun κ _ => (hcM (κ X)).1.1
    convert this using 1
    ext τ
    simp
  · have := (hasSum_sum (s := matrixZmodMatrixDef_10 (absDef_250 t) ψ) fun κ _ => (hcM (κ X)).1.2 τ).mul_left
      (2 * p * d : ℂ)
    convert this using 1
    · funext n
      push_cast
      simp only [deriv_card_coeff_prop_lem, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    · rw [← Finset.mul_sum]
      ring
  · have e : ∀ κ ∈ matrixZmodMatrixDef_10 (absDef_250 t) ψ, F (κ X) (ModularGroup.S • τ) =
        ∑ Y, ((p : ℂ) ^ 2)⁻¹ * (ZMod.stdAddChar (matrixZmodMatrixDef_16 X Y) * F (κ Y) τ) := fun κ hκ => by
      rw [hS, matrixZmodDef_8, (combinatorics_graph_iff_of_matrix_zmod_lem_2.1 hκ).1.sum_zmod_eq_of_matrix_lem_4, Finset.mul_sum]
    beta_reduce
    rw [Finset.sum_congr rfl e, Finset.sum_comm]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun κ _ => ?_
    ring
  · beta_reduce
    rw [Finset.sum_eq_zero fun κ _ => h_step_hyp_21172 _ _ ((hcM (κ X)).2.1 m hm), mul_zero]
  · beta_reduce
    rw [Finset.sum_eq_zero fun κ hκ => h_step_hyp_21172 _ _
      ((hcM (κ X)).2.2 m (by rwa [(combinatorics_graph_iff_of_matrix_zmod_lem_2.1 hκ).1.det])), mul_zero]
  · have e : ∀ κ ∈ matrixZmodMatrixDef_10 (absDef_250 t) ψ, z 0 (κ X) =
        d * ((if matrixZmodMatrixDef_16 X ψ = 0 then 1 else 0) + (if X = 0 then 1 else 0)) := fun κ hκ => by
      obtain ⟨hκ, h_step_hyp_13656⟩ := combinatorics_graph_iff_of_matrix_zmod_lem_2.1 hκ
      have := h_step_hyp_8818 0 (κ X)
      rw [combinatorics_graph_eq_zero_of_matrix_det_lem _ _ _ (by rwa [hκ.det]), ← h_step_hyp_13656, hκ.pair] at this
      simp only [hκ.combinatorics_graph_iff_of_matrix_zmod_lem] at this
      apply Int.cast_injective (α := ℚ)
      simpa using this
    beta_reduce
    rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul]
    push_cast
    ring
  · have e : ∀ κ ∈ matrixZmodMatrixDef_10 (absDef_250 t) ψ, d * (IsMatrixZmodMatrixExistsPred ψ X m / 2) ≤ (z (-(m : ℤ)) (κ X) : ℝ) ∧
        (z (-(m : ℤ)) (κ X) : ℝ) ≤ d * (2 * IsMatrixZmodMatrixExistsPred ψ X m) := fun κ hκ => by
      obtain ⟨hκ, h_step_hyp_13656⟩ := combinatorics_graph_iff_of_matrix_zmod_lem_2.1 hκ
      have h1 : (z (-(m : ℤ)) (κ X) : ℝ) = d * (matrixSumZmodDef_4 (absDef_250 t) (3 * M₀) w' (m, κ X) : ℝ) := by
        exact_mod_cast congrArg (Rat.cast : ℚ → ℝ) (h_step_hyp_8818 m (κ X))
      have h2 := combinatorics_graph_le_of_matrix_det_lem (ψ := absDef_250 t) (X := κ X) hw' hm hmM (by rwa [hκ.det])
      rw [← hκ.combinatorics_graph_eq_of_matrix_zmod_lem_8, h_step_hyp_13656, h1]
      exact ⟨by gcongr; exact h2.1, by gcongr; exact h2.2⟩
    have l1 := Finset.card_nsmul_le_sum _ _ _ fun κ hκ => (e κ hκ).1
    have sqrtNormIntegralDef := Finset.sum_le_card_nsmul _ _ _ fun κ hκ => (e κ hκ).2
    rw [nsmul_eq_mul] at l1 sqrtNormIntegralDef
    have hp0 : (0 : ℝ) ≤ 2 * p := by positivity
    push_cast
    exact ⟨by linarith [mul_le_mul_of_nonneg_left l1 hp0],
      by linarith [mul_le_mul_of_nonneg_left sqrtNormIntegralDef hp0]⟩
  · obtain ⟨σ, hσ, e⟩ := matrix_zmod_eq_of_det_lem (a := g.1) (b := h.1) (by simp)
    simpa only [e] using hinv hσ ψ m X
  · obtain ⟨σ, hσ, e⟩ := matrix_zmod_eq_lem_48 (p := p)
    simpa only [e] using hinv hσ ψ m X
  · obtain ⟨σ, hσ, e⟩ := matrix_zmod_eq_of_det_lem (a := (u : Matrix (Fin 2) (Fin 2) (ZMod p)))
      (b := (u⁻¹ : GL (Fin 2) (ZMod p))) (by rw [← det_mul, Units.mul_inv, det_one])
    simpa only [e] using hinv hσ ψ m X

end Corollaries
