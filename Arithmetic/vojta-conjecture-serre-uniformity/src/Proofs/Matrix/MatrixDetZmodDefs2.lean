module
public import Proofs.Matrix.MatrixDetZmod12
public import Proofs.Matrix.MatrixDetZmodEq6
public import Proofs.Matrix.MatrixDetSubmoduleEq14

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime] {h_step_5050 h_step_17928 : ℕ → ℝ} {q : ℚ}

private structure AuxNs2982 (κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))) : Prop where
  det : ∀ X, (κ X).det = X.det
  pair : ∀ X Y, matrixTraceZmodDef_2 (κ X) (κ Y) = matrixTraceZmodDef_2 X Y
  smul : ∀ (k : ZMod p) X, κ (k • X) = k • κ X

private theorem AuxNs2982.trans {σ κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))}
    (hσ : AuxNs2982 σ) (hκ : AuxNs2982 κ) : AuxNs2982 (σ.trans κ) :=
  ⟨fun X => by simp [hκ.det, hσ.det], fun X Y => by simp [hκ.pair, hσ.pair],
    fun k X => by simp [hκ.smul, hσ.smul]⟩

private theorem AuxNs2982.symm {σ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))}
    (hσ : AuxNs2982 σ) : AuxNs2982 σ.symm :=
  ⟨fun X => by rw [← hσ.det, Equiv.apply_symm_apply],
    fun X Y => by rw [← hσ.pair, Equiv.apply_symm_apply, Equiv.apply_symm_apply],
    fun k X => σ.injective (by rw [hσ.smul, Equiv.apply_symm_apply, Equiv.apply_symm_apply])⟩

private theorem AuxNs2982.iff_of_matrix_zmod_lem {κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))}
    (hκ : AuxNs2982 κ) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : κ X = 0 ↔ X = 0 := by
  have h0 : κ 0 = 0 := by simpa using hκ.smul 0 0
  exact ⟨fun h => κ.injective (h.trans h0.symm), fun h => h ▸ h0⟩

private theorem AuxNs2982.eq_of_matrix_zmod_lem_92 {κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))}
    (hκ : AuxNs2982 κ) (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ) :
    auxDef_11477 h_step_5050 h_step_17928 (κ ψ) (κ X) m = auxDef_11477 h_step_5050 h_step_17928 ψ X m := by
  simp only [auxDef_11477, hκ.pair, ← hκ.smul, κ.injective.eq_iff]

private theorem AuxNs2982.zmod_sum_of_matrix_lem_2 {κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))}
    (hκ : AuxNs2982 κ) (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ∑ Y, ZMod.stdAddChar (matrixTraceZmodDef_2 (κ X) Y) * f Y =
      ∑ Y, ZMod.stdAddChar (matrixTraceZmodDef_2 X Y) * f (κ Y) := by
  rw [← Equiv.sum_comp κ]
  simp only [hκ.pair]

private theorem matrix_zmod_eq_of_det_lem {a b : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hab : a.det * b.det = 1) :
    ∃ σ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p)), AuxNs2982 σ ∧ ∀ X, σ X = a * X * b := by
  have ha : IsUnit a.det := IsUnit.of_mul_eq_one _ hab
  have hb : IsUnit b.det := IsUnit.of_mul_eq_one_right _ hab
  refine ⟨⟨fun X => a * X * b, fun X => a⁻¹ * X * b⁻¹, fun X => ?_, fun X => ?_⟩,
    ⟨fun X => ?_, fun X Y => ?_, fun k X => ?_⟩, fun X => rfl⟩
  · simp only [mul_assoc, mul_nonsing_inv _ hb, mul_one, nonsing_inv_mul_cancel_left _ _ ha]
  · simp only [mul_assoc, nonsing_inv_mul _ hb, mul_one, mul_nonsing_inv_cancel_left _ _ ha]
  · change (a * X * b).det = X.det
    rw [det_mul, det_mul]
    linear_combination X.det * hab
  · change matrixTraceZmodDef_2 (a * X * b) (a * Y * b) = matrixTraceZmodDef_2 X Y
    rw [← one_mul (matrixTraceZmodDef_2 X Y), ← hab]
    simp only [matrixTraceZmodDef_2, adjugate_fin_two, trace_fin_two, det_fin_two, mul_apply, Fin.sum_univ_two,
      of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    ring
  · simp

private theorem matrix_zmod_eq_lem_25 :
    ∃ σ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p)), AuxNs2982 σ ∧ ∀ X, σ X = X.adjugate := by
  have hinv : Function.Involutive fun X : Matrix (Fin 2) (Fin 2) (ZMod p) => X.adjugate := by
    intro X
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]
  refine ⟨hinv.toPerm _, ⟨fun X => ?_, fun X Y => ?_, fun k X => ?_⟩, fun X => rfl⟩
  · simp [det_adjugate]
  · change matrixTraceZmodDef_2 X.adjugate Y.adjugate = matrixTraceZmodDef_2 X Y
    simp only [matrixTraceZmodDef_2, adjugate_fin_two, trace_fin_two, mul_apply, Fin.sum_univ_two,
      of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    ring
  · simp [adjugate_smul]

open Classical in
private noncomputable def matrixZmodFinsetDef_4 (h_step_36782 ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    Finset (Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))) :=
  Finset.univ.filter fun κ => AuxNs2982 κ ∧ κ ψ = h_step_36782

private theorem iff_of_matrix_zmod_lem_6 {h_step_36782 ψ : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))} :
    κ ∈ matrixZmodFinsetDef_4 h_step_36782 ψ ↔ AuxNs2982 κ ∧ κ ψ = h_step_36782 := by
  simp [matrixZmodFinsetDef_4]

private theorem sum_eq_of_matrix_zmod_lem_8 {R : Type*} [AddCommMonoid R]
    {σ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))} (hσ : AuxNs2982 σ)
    (h_step_36782 ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (f : Matrix (Fin 2) (Fin 2) (ZMod p) → R) :
    ∑ κ ∈ matrixZmodFinsetDef_4 h_step_36782 (σ ψ), f (κ (σ X)) = ∑ κ ∈ matrixZmodFinsetDef_4 h_step_36782 ψ, f (κ X) := by
  refine Finset.sum_nbij' (fun κ => σ.trans κ) (fun κ => σ.symm.trans κ) (fun κ hκ => ?_)
    (fun κ hκ => ?_) (fun κ _ => ?_) (fun κ _ => ?_) (fun κ _ => rfl)
  · rw [iff_of_matrix_zmod_lem_6] at hκ ⊢
    exact ⟨hσ.trans hκ.1, hκ.2⟩
  · rw [iff_of_matrix_zmod_lem_6] at hκ ⊢
    exact ⟨hσ.symm.trans hκ.1, by simpa using hκ.2⟩
  · ext1 X
    simp
  · ext1 X
    simp

private theorem card_eq_of_matrix_det_lem_2 {h_step_36782 ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (h₀ : h_step_36782.det ≠ 0)
    (h : ψ.det = h_step_36782.det) : (matrixZmodFinsetDef_4 h_step_36782 ψ).card = (matrixZmodFinsetDef_4 h_step_36782 h_step_36782).card := by
  have hu : IsUnit h_step_36782.det := isUnit_iff_ne_zero.2 h₀
  obtain ⟨σ, hσ, h_step_52860⟩ := matrix_zmod_eq_of_det_lem (a := ψ * h_step_36782⁻¹) (b := 1) (by
    rw [det_one, mul_one, det_mul, h, ← det_mul, mul_nonsing_inv _ hu, det_one])
  have e : σ h_step_36782 = ψ := by rw [h_step_52860, mul_one, nonsing_inv_mul_cancel_right _ _ hu]
  have := sum_eq_of_matrix_zmod_lem_8 hσ h_step_36782 h_step_36782 0 fun _ => (1 : ℕ)
  rw [e] at this
  simpa using this

private theorem card_lt_of_matrix_zmod_lem (h_step_36782 : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    0 < (matrixZmodFinsetDef_4 h_step_36782 h_step_36782).card :=
  Finset.card_pos.2 ⟨Equiv.refl _, iff_of_matrix_zmod_lem_6.2
    ⟨⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, rfl⟩⟩

private theorem iff_of_complex_lem_87 {a : ℤ → ℂ} {q s : ℂ} (hq : q ≠ 0) {M : ℕ} (B : ℕ)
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

private theorem AuxNs596.of_complex_lem_561 {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A M : ℕ}
    {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (h : AuxNs596 F A c)
    (hM : ∀ (m : ℤ) X, m < -(M : ℤ) → c m X = 0) : AuxNs596 F M c := by
  intro X
  obtain ⟨⟨hd, hs⟩, aux_sym_8976, hcong⟩ := h X
  refine ⟨⟨hd, fun τ => ?_⟩, fun m => hM m X, hcong⟩
  have hq : Function.Periodic.qParam (p : ℝ) τ ≠ 0 := Complex.exp_ne_zero _
  have h1 := (iff_of_complex_lem_87 (a := fun m => c m X) hq M aux_sym_8976).2 (hs τ)
  rw [Nat.add_comm] at h1
  exact (iff_of_complex_lem_87 (a := fun m => c m X) hq A fun m => hM m X).1 h1

open Classical in
private theorem eq_of_matrix_zmod_lem_50 (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (i m : ℕ) :
    matrixZmodFinsetDef_6 ψ i (m, X) = if auxDef_11728 i = m ∧ AuxNs3722 ψ i X then 1 else 0 := by
  simp only [matrixZmodFinsetDef_6, Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.mk.injEq]
  by_cases h : auxDef_11728 i = m <;> simp [h]

private theorem det_eq_zero_of_matrix_zmod_lem (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ) :
    matrixDetZmodDef_4 q ψ (m, X) = if m = 0 then
      (if X.det = 0 ∧ matrixTraceZmodDef_2 X ψ = 0 then 1 else 0) + (if X = 0 then q else 0) else 0 := by
  simp only [matrixDetZmodDef_4, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
    Prod.mk.injEq, Finsupp.smul_apply, smul_eq_mul]
  rcases eq_or_ne m 0 with rfl | h
  · simp [eq_comm (a := (0 : Matrix (Fin 2) (Fin 2) (ZMod p)))]
  · simp [h, h.symm]

open Classical in
private theorem finset_sum_eq_of_matrix_lem_4 (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (n : ℕ) (w : ℕ → ℚ) (m : ℕ) :
    auxDef_10545 q ψ n w (m, X) = matrixDetZmodDef_4 q ψ (m, X) +
      ∑ i ∈ Finset.range n, if auxDef_11728 i = m ∧ AuxNs3722 ψ i X then w i else 0 := by
  simp [auxDef_10545, eq_of_matrix_zmod_lem_50]

open Classical in
private theorem finset_sum_eq_of_matrix_lem (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) {M m : ℕ} (hm : 0 < m)
    (hM : m ≤ M) (hX : (m : ZMod p) = X.det) :
    auxDef_11477 h_step_5050 h_step_17928 ψ X m = ∑ i ∈ Finset.range (3 * M),
      if auxDef_11728 i = m ∧ AuxNs3722 ψ i X then auxDef_8802 h_step_5050 h_step_17928 i else 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [← Finset.sum_subset (s₁ := {3 * k, 3 * k + 1, 3 * k + 2})]
  · have e0 : auxDef_11728 (3 * k) = k + 1 := by unfold auxDef_11728; omega
    have e1 : auxDef_11728 (3 * k + 1) = k + 1 := by unfold auxDef_11728; omega
    have e2 : auxDef_11728 (3 * k + 2) = k + 1 := by unfold auxDef_11728; omega
    have m0 : 3 * k % 3 = 0 := by omega
    have m1 : (3 * k + 1) % 3 = 1 := by omega
    have aux_sym_1112 : (3 * k + 2) % 3 = 2 := by omega
    rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp)]
    simp only [AuxNs3722, auxDef_8802, auxDef_11477, e0, e1, e2, m0, m1, aux_sym_1112, hX]
    by_cases h0 : X = 0
    · subst h0
      have : ∃ k : ZMod p, (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) = k • ψ := ⟨0, by simp⟩
      simp [this, matrixTraceZmodDef_2]
    · simp [h0]
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hi ⊢
    omega
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [ite_eq_right]
    unfold auxDef_11728
    omega

private theorem le_of_matrix_det_lem_40 {ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)} {M m : ℕ} {w : ℕ → ℚ}
    (hw : ∀ i < 3 * M, 9999 / 10000 * auxDef_8802 h_step_5050 h_step_17928 i ≤ (w i : ℝ) ∧
      (w i : ℝ) ≤ 10001 / 10000 * auxDef_8802 h_step_5050 h_step_17928 i)
    (hm : 0 < m) (hM : m ≤ M) (hX : (m : ZMod p) = X.det) :
    9999 / 10000 * auxDef_11477 h_step_5050 h_step_17928 ψ X m ≤ (auxDef_10545 q ψ (3 * M) w (m, X) : ℝ) ∧
      (auxDef_10545 q ψ (3 * M) w (m, X) : ℝ) ≤ 10001 / 10000 * auxDef_11477 h_step_5050 h_step_17928 ψ X m := by
  rw [finset_sum_eq_of_matrix_lem ψ X hm hM hX, finset_sum_eq_of_matrix_lem_4, det_eq_zero_of_matrix_zmod_lem, ite_eq_right hm.ne', zero_add,
    Finset.mul_sum, Finset.mul_sum]
  push_cast
  constructor <;> refine Finset.sum_le_sum fun i hi => ?_ <;> split_ifs
  · exact (hw i (Finset.mem_range.1 hi)).1
  · simp
  · exact (hw i (Finset.mem_range.1 hi)).2
  · simp

private theorem eq_zero_of_matrix_zmod_lem_2 (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) {M m : ℕ} (w : ℕ → ℚ)
    (hM : M < m) : auxDef_10545 q ψ (3 * M) w (m, X) = 0 := by
  rw [finset_sum_eq_of_matrix_lem_4, det_eq_zero_of_matrix_zmod_lem, ite_eq_right (by omega), zero_add]
  refine Finset.sum_eq_zero fun i hi => ite_eq_right ?_
  have := Finset.mem_range.1 hi
  unfold auxDef_11728
  omega

private theorem eq_zero_of_matrix_det_lem_7 (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) {X : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (n : ℕ) (w : ℕ → ℚ) (hX : X.det = 0) :
    auxDef_10545 q ψ n w (0, X) = (if matrixTraceZmodDef_2 X ψ = 0 then 1 else 0) + (if X = 0 then q else 0) := by
  simp [finset_sum_eq_of_matrix_lem_4, det_eq_zero_of_matrix_zmod_lem, hX, auxDef_11728]

theorem exists_of_matrix_zmod_lem_6 {t : ZMod p} (ht : t ≠ 0)
    (hp : 37 ≤ p) {M₀ : ℕ} (hM : p ^ 2 ≤ M₀) {w' : ℕ → ℚ}
    (hw' : ∀ i < 3 * M₀, 9999 / 10000 * auxDef_8802 h_step_5050 h_step_17928 i ≤ (w' i : ℝ) ∧
      (w' i : ℝ) ≤ 10001 / 10000 * auxDef_8802 h_step_5050 h_step_17928 i)
    (hO : ∀ n : ℕ, 0 < n → exp (-2 * π * n / √p) / 1000 ≤ h_step_5050 n ∧ h_step_5050 n ≤ 39 * exp (-(n : ℝ) / √p))
    (hL : ∀ n : ℕ, 0 < n →
      exp (-2 * π * n / (p * √p)) / 1000 ≤ h_step_17928 n ∧ h_step_17928 n ≤ 39 * exp (-(n : ℝ) / (p * √p)))
    {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hF : AuxNs6511 F)
    (hP : AuxNs2393 F (auxDef_10545 q (aux_decl_666 t) (3 * M₀) w')) :
    ∃ N₀ c F', AuxNs5506 t N₀ M₀ c F' ∧ matrixDetZmodDef_2 h_step_5050 h_step_17928 t N₀ M₀ c := by
  obtain ⟨⟨-, hS⟩, A, d₀, c, hd₀, hc, hq₀⟩ := hF
  obtain ⟨d, h_step_33361, hq⟩ : ∃ d : ℕ, 10 ^ 7 ≤ d ∧ ∀ m X, ∃ z : ℤ, c m X = z / d := by
    refine ⟨10 ^ 7 * d₀, Nat.le_mul_of_pos_right _ hd₀, fun m X => ?_⟩
    obtain ⟨z, hz⟩ := hq₀ m X
    refine ⟨10 ^ 7 * z, ?_⟩
    rw [hz, Int.cast_mul, Nat.cast_mul, Int.cast_pow, Nat.cast_pow, Int.cast_ofNat, Nat.cast_ofNat,
      mul_div_mul_left _ _ (by norm_num)]
  have hd : 0 < d := by omega
  obtain ⟨A', c', hc', h_step_48520⟩ := hP
  obtain rfl := hc.aux_sym_213 hc'
  choose z hz using hq
  have h_step_21744 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have aux_sym_1439 : ∀ m X, (z m X : ℂ) = d * c m X := fun m X => by rw [hz]; field_simp
  have h_step_7754 : ∀ (m : ℕ) X, (z (-(m : ℤ)) X : ℚ) = d * auxDef_10545 q (aux_decl_666 t) (3 * M₀) w' (m, X) :=
    fun m X => by
      have := aux_sym_1439 (-(m : ℤ)) X
      rw [h_step_48520] at this
      exact_mod_cast this
  have h_step_18726 : ∀ m X, c m X = 0 → z m X = 0 := fun m X h => by
    have := aux_sym_1439 m X
    rw [h, mul_zero] at this
    exact_mod_cast this
  have hcM : AuxNs596 F M₀ c := hc.of_complex_lem_561 fun m X hm => by
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = -(n : ℤ) := ⟨(-m).toNat, by omega⟩
    rw [h_step_48520, eq_zero_of_matrix_zmod_lem_2 _ _ _ (by omega), Rat.cast_zero]
  have aux_sym_6395 : (aux_decl_666 t).det = t := by simp [aux_decl_666, det_fin_two]
  have hinv : ∀ {σ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))}, AuxNs2982 σ → ∀ ψ m X,
      (2 * p : ℤ) * ∑ κ ∈ matrixZmodFinsetDef_4 (aux_decl_666 t) (σ ψ), z m (κ (σ X)) =
        (2 * p : ℤ) * ∑ κ ∈ matrixZmodFinsetDef_4 (aux_decl_666 t) ψ, z m (κ X) := fun hσ ψ m X => by
    rw [sum_eq_of_matrix_zmod_lem_8 hσ]
  have h_step_18966 : matrixDetZmodDef_2 h_step_5050 h_step_17928 t (2 * p * d * (matrixZmodFinsetDef_4 (aux_decl_666 t) (aux_decl_666 t)).card) M₀
      fun ψ m X => (2 * p : ℤ) * ∑ κ ∈ matrixZmodFinsetDef_4 (aux_decl_666 t) ψ, z m (κ X) := by
    intro ψ hψ m X hm hmM hX
    rw [← card_eq_of_matrix_det_lem_2 (ψ := ψ) (by rwa [aux_sym_6395]) (by rw [aux_sym_6395, hψ])]
    have e : ∀ κ ∈ matrixZmodFinsetDef_4 (aux_decl_666 t) ψ,
        d * (9999 / 10000 * auxDef_11477 h_step_5050 h_step_17928 ψ X m) ≤ (z (-(m : ℤ)) (κ X) : ℝ) ∧
        (z (-(m : ℤ)) (κ X) : ℝ) ≤ d * (10001 / 10000 * auxDef_11477 h_step_5050 h_step_17928 ψ X m) := fun κ hκ => by
      obtain ⟨hκ, h_step_12050⟩ := iff_of_matrix_zmod_lem_6.1 hκ
      have h1 : (z (-(m : ℤ)) (κ X) : ℝ) = d * (auxDef_10545 q (aux_decl_666 t) (3 * M₀) w' (m, κ X) : ℝ) := by
        exact_mod_cast congrArg (Rat.cast : ℚ → ℝ) (h_step_7754 m (κ X))
      have h2 := le_of_matrix_det_lem_40 (q := q) (ψ := aux_decl_666 t) (X := κ X) hw' hm hmM (by rwa [hκ.det])
      rw [← hκ.eq_of_matrix_zmod_lem_92, h_step_12050, h1]
      exact ⟨by gcongr; exact h2.1, by gcongr; exact h2.2⟩
    have l1 := Finset.card_nsmul_le_sum _ _ _ fun κ hκ => (e κ hκ).1
    have aux_sym_1247 := Finset.sum_le_card_nsmul _ _ _ fun κ hκ => (e κ hκ).2
    rw [nsmul_eq_mul] at l1 aux_sym_1247
    have hp0 : (0 : ℝ) ≤ 2 * p := by positivity
    push_cast
    exact ⟨by linarith [mul_le_mul_of_nonneg_left l1 hp0],
      by linarith [mul_le_mul_of_nonneg_left aux_sym_1247 hp0]⟩
  refine ⟨2 * p * d * (matrixZmodFinsetDef_4 (aux_decl_666 t) (aux_decl_666 t)).card,
    fun ψ m X => (2 * p : ℤ) * ∑ κ ∈ matrixZmodFinsetDef_4 (aux_decl_666 t) ψ, z m (κ X),
    fun ψ X τ => 2 * p * d * ∑ κ ∈ matrixZmodFinsetDef_4 (aux_decl_666 t) ψ, F (κ X) τ,
    ⟨h_step_33361.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans
      (Nat.le_mul_of_pos_right _ (card_lt_of_matrix_zmod_lem _))), hM, fun ψ hψ => ?_⟩, h_step_18966⟩
  rw [← card_eq_of_matrix_det_lem_2 (ψ := ψ) (by rwa [aux_sym_6395]) (by rw [aux_sym_6395, hψ])]
  refine ⟨fun X => ⟨?_, fun τ => ?_⟩, fun X τ => ?_, fun m X => dvd_mul_right _ _,
    fun m X hm => ?_, fun m X hm => ?_, fun X hX h_step_54353 => ?_, fun m X hm hmM hX => ?_,
    fun g h m X => ?_, fun m X => ?_, fun u m X => ?_⟩
  · refine mdifferentiable_const.mul ?_
    have := MDifferentiable.sum (t := matrixZmodFinsetDef_4 (aux_decl_666 t) ψ) fun κ _ => (hcM (κ X)).1.1
    convert this using 1
    ext τ
    simp
  · have := (hasSum_sum (s := matrixZmodFinsetDef_4 (aux_decl_666 t) ψ) fun κ _ => (hcM (κ X)).1.2 τ).mul_left
      (2 * p * d : ℂ)
    convert this using 1
    · funext n
      push_cast
      simp only [aux_sym_1439, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    · rw [← Finset.mul_sum]
      ring
  · have e : ∀ κ ∈ matrixZmodFinsetDef_4 (aux_decl_666 t) ψ, F (κ X) (ModularGroup.S • τ) =
        ∑ Y, ((p : ℂ) ^ 2)⁻¹ * (ZMod.stdAddChar (matrixTraceZmodDef_2 X Y) * F (κ Y) τ) := fun κ hκ => by
      rw [hS, matrixZmodComplexDef_13, (iff_of_matrix_zmod_lem_6.1 hκ).1.zmod_sum_of_matrix_lem_2, Finset.mul_sum]
    beta_reduce
    rw [Finset.sum_congr rfl e, Finset.sum_comm]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun κ _ => ?_
    ring
  · beta_reduce
    rw [Finset.sum_eq_zero fun κ _ => h_step_18726 _ _ ((hcM (κ X)).2.1 m hm), mul_zero]
  · beta_reduce
    rw [Finset.sum_eq_zero fun κ hκ => h_step_18726 _ _
      ((hcM (κ X)).2.2 m (by rwa [(iff_of_matrix_zmod_lem_6.1 hκ).1.det])), mul_zero]
  · have e : ∀ κ ∈ matrixZmodFinsetDef_4 (aux_decl_666 t) ψ, z 0 (κ X) =
        d * (if matrixTraceZmodDef_2 X ψ = 0 then 1 else 0) := fun κ hκ => by
      obtain ⟨hκ, h_step_12050⟩ := iff_of_matrix_zmod_lem_6.1 hκ
      have := h_step_7754 0 (κ X)
      rw [eq_zero_of_matrix_det_lem_7 _ _ _ (by rwa [hκ.det]), ← h_step_12050, hκ.pair] at this
      simp only [hκ.iff_of_matrix_zmod_lem, h_step_54353, ↓reduceIte, add_zero] at this
      apply Int.cast_injective (α := ℚ)
      simpa using this
    beta_reduce
    rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul]
    split_ifs <;> push_cast <;> ring
  · have h := h_step_18966 ψ hψ m X hm hmM hX
    rw [← card_eq_of_matrix_det_lem_2 (ψ := ψ) (by rwa [aux_sym_6395]) (by rw [aux_sym_6395, hψ])] at h
    have h1 : matrixZmodExpDef ψ X m / 1000 ≤ auxDef_11477 h_step_5050 h_step_17928 ψ X m ∧ 0 ≤ matrixZmodExpDef ψ X m ∧
        auxDef_11477 h_step_5050 h_step_17928 ψ X m ≤ 39 * matrixZmodExpDef_2 ψ X m ∧ 0 ≤ matrixZmodExpDef_2 ψ X m := by
      unfold matrixZmodExpDef auxDef_11477 matrixZmodExpDef_2
      refine ⟨?_, by positivity, ?_, by positivity⟩ <;> split_ifs <;>
        linarith [(hO m hm).1, (hO m hm).2, (hL m hm).1, (hL m hm).2]
    generalize (2 * p * d * (matrixZmodFinsetDef_4 (aux_decl_666 t) ψ).card : ℕ) = N at h ⊢
    have hN : (0 : ℝ) ≤ N := N.cast_nonneg
    exact ⟨by linarith [h.1, mul_le_mul_of_nonneg_left h1.1 hN, mul_nonneg hN h1.2.1],
      by linarith [h.2, mul_le_mul_of_nonneg_left h1.2.2.1 hN, mul_nonneg hN h1.2.2.2]⟩
  · obtain ⟨σ, hσ, e⟩ := matrix_zmod_eq_of_det_lem (a := g.1) (b := h.1) (by simp)
    simpa only [e] using hinv hσ ψ m X
  · obtain ⟨σ, hσ, e⟩ := matrix_zmod_eq_lem_25 (p := p)
    simpa only [e] using hinv hσ ψ m X
  · obtain ⟨σ, hσ, e⟩ := matrix_zmod_eq_of_det_lem (a := (u : Matrix (Fin 2) (Fin 2) (ZMod p)))
      (b := (u⁻¹ : GL (Fin 2) (ZMod p))) (by rw [← det_mul, Units.mul_inv, det_one])
    simpa only [e] using hinv hσ ψ m X

end AuxNs3019
