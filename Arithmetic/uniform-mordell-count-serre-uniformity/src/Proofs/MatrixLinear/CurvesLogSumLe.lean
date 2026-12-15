module
public import Proofs.ArtinGalois.CurvesDefsArtinGalois1298
import Proofs.WittSubspace.CorollariesFinrankLt70

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module AbcStatement Matrix

private theorem log_sum_le_lem_10 {F ι : Type} [Field F] [NumberField F] (s : Finset ι)
    (g : ι → F) : ht (∑ i ∈ s, g i) ≤ ∑ i ∈ s, (ht (g i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [log_le_lem_156 (g a) (∑ i ∈ s, g i)]

private theorem sum_prod_le_lem_40 {F ι : Type} [Field F] [NumberField F] (s : Finset ι)
    (g : ι → F) : ht (∏ i ∈ s, g i) ≤ ∑ i ∈ s, ht (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [log_height_le_lem_132 (g a) (∏ i ∈ s, g i)]

private theorem det_card_le_of_matrix_lem_46 {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι F) {H : ℝ} (hM : ∀ i j, ht (M i j) ≤ H) :
    ht M.det ≤ (Fintype.card ι).factorial * (Fintype.card ι * H + Real.log 2) := by
  rw [Matrix.det_apply]
  refine (log_sum_le_lem_10 _ _).trans ?_
  have h_abs_hyp_36 : ∀ π : Equiv.Perm ι, ht (Equiv.Perm.sign π • ∏ i, M (π i) i) ≤
      Fintype.card ι * H := by
    intro π
    have h1 : ht (Equiv.Perm.sign π • ∏ i, M (π i) i) = ht (∏ i, M (π i) i) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h, Units.smul_def, log_height_le_lem_20]
    rw [h1]
    refine (sum_prod_le_lem_40 _ _).trans ?_
    calc ∑ i, ht (M (π i) i) ≤ ∑ _i : ι, H := Finset.sum_le_sum fun i _ => hM _ _
      _ = Fintype.card ι * H := by simp
  calc ∑ π, (ht (Equiv.Perm.sign π • ∏ i, M (π i) i) + Real.log 2)
      ≤ ∑ h_step_hyp_26946 : Equiv.Perm ι, (Fintype.card ι * H + Real.log 2) :=
        Finset.sum_le_sum fun π _ => by linarith [h_abs_hyp_36 π]
    _ = (Fintype.card ι).factorial * (Fintype.card ι * H + Real.log 2) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

private theorem MatrixDetCardStruct2 {F : Type} [Field F] {p q : ℕ}
    (A : Matrix (Fin p) (Fin q) F) (b : Fin p → F) (hb : ∃ x, A *ᵥ x = b) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (C : Matrix κ κ F) (d : κ → F)
      (x : Fin q → F), Fintype.card κ ≤ q ∧ (∀ k l, ∃ i j, C k l = A i j) ∧
      (∀ k, ∃ i, d k = b i) ∧ A *ᵥ x = b ∧
      ∀ j, x j = 0 ∨ ∃ k, x j = (C.updateCol k d).det / C.det := by
  classical
  obtain ⟨x₀, hx₀⟩ := hb
  obtain ⟨κ, a, ha, h_mem_hyp_2074, hli⟩ := exists_linearIndependent' F A.col
  have : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  have h_exists_hyp_286 : b ∈ Submodule.span F (Set.range A.col) := by
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨x₀, ?_⟩
    rw [← hx₀]
    funext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.col, mul_comm]
  rw [← h_mem_hyp_2074, Submodule.mem_span_range_iff_exists_fun] at h_exists_hyp_286
  obtain ⟨c, hc⟩ := h_exists_hyp_286
  let M : Matrix (Fin p) κ F := Matrix.of fun i k => A i (a k)
  have h_step_hyp_38942 : M.col = A.col ∘ a := rfl
  have hrank : M.rank = Fintype.card κ := by
    rw [rank_eq_finrank_span_cols, h_step_hyp_38942, finrank_span_eq_card hli]
  obtain ⟨ρ, r₀, hr₀, h_eq_hyp_4730, h_lin_indep_hyp_58⟩ := exists_linearIndependent' F M.row
  have : Finite ρ := Finite.of_injective r₀ hr₀
  let _ : Fintype ρ := Fintype.ofFinite ρ
  have hcard : Fintype.card ρ = Fintype.card κ := by
    rw [← finrank_span_eq_card h_lin_indep_hyp_58, h_eq_hyp_4730, ← rank_eq_finrank_span_row, hrank]
  let e : κ ≃ ρ := Fintype.equivOfCardEq hcard.symm
  let C : Matrix κ κ F := Matrix.of fun k l => A (r₀ (e k)) (a l)
  let d : κ → F := fun k => b (r₀ (e k))
  have h_step_hyp_59386 : C.row = (M.row ∘ r₀) ∘ e := rfl
  have h_step_hyp_12770 : IsUnit C := by
    rw [← linearIndependent_rows_iff_isUnit, h_step_hyp_59386]
    exact h_lin_indep_hyp_58.comp e e.injective
  have diff_det_eq_of_matrix_lem_6 : C.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det C).mp h_step_hyp_12770).ne_zero
  have h_compact_hyp_6 : C *ᵥ c = d := by
    funext k
    have h := congrFun hc (r₀ (e k))
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col, smul_eq_mul] at h
    simp only [C, d, Matrix.mulVec, dotProduct, Matrix.of_apply, ← h]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have h_matrix_hyp_8 : ∀ k, c k = (C.updateCol k d).det / C.det := by
    intro k
    have h : C.det • c = C.cramer d := by
      rw [← h_compact_hyp_6, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 := congrFun h k
    rw [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply] at h2
    rw [← h2, mul_div_cancel_left₀ _ diff_det_eq_of_matrix_lem_6]
  let x : Fin q → F := fun j => ∑ k, if a k = j then c k else 0
  refine ⟨κ, inferInstance, inferInstance, C, d, x, ?_, fun k l => ⟨_, _, rfl⟩,
    fun k => ⟨_, rfl⟩, ?_, ?_⟩
  · simpa using Fintype.card_le_of_injective a ha
  · funext i
    have h := congrFun hc i
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col, smul_eq_mul] at h
    rw [← h]
    simp only [x, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact mul_comm _ _
  · intro j
    by_cases hj : ∃ k, a k = j
    · obtain ⟨k, rfl⟩ := hj
      right
      refine ⟨k, ?_⟩
      simp only [x, ha.eq_iff]
      rw [Finset.sum_ite_eq' Finset.univ k]
      simp [h_matrix_hyp_8 k]
    · left
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [ite_eq_right_iff]
      exact fun h => (hj ⟨k, h⟩).elim

private theorem polynomial_rings_le_lem_1816 {n N : ℕ} (h : n + 2 ≤ N) :
    2 * (n + 1).factorial ≤ N ^ N := by
  have hN : 2 ≤ N := by omega
  calc 2 * (n + 1).factorial ≤ 2 * (n + 1) ^ (n + 1) :=
        Nat.mul_le_mul_left _ (Nat.factorial_le_pow _)
    _ ≤ N * N ^ (n + 1) := Nat.mul_le_mul hN (Nat.pow_le_pow_left (by omega) _)
    _ = N ^ (n + 2) := by ring
    _ ≤ N ^ N := Nat.pow_le_pow_right (by omega) h

theorem matrix_linear_eq_lem_3172 : MatrixStruct74 := by
  intro F _ _ p q A b H hH hA hb h_exists_hyp_20
  obtain ⟨κ, _, _, C, d, x, hcard, hC, hd, hx, hxj⟩ := MatrixDetCardStruct2 A b h_exists_hyp_20
  refine ⟨x, hx, fun j => ?_⟩
  set n := Fintype.card κ with hn
  have h_le_hyp_9776 : ∀ k l, ht (C k l) ≤ H := fun k l => by
    obtain ⟨i, j, h⟩ := hC k l
    rw [h]
    exact hA i j
  have h_mem_hyp_4184 : ∀ k, ∀ i l, ht (C.updateCol k d i l) ≤ H := fun k i l => by
    rw [Matrix.updateCol_apply]
    split_ifs
    · obtain ⟨i', h⟩ := hd i
      rw [h]
      exact hb i'
    · exact h_le_hyp_9776 i l
  have diff_on_diff_exists_lem_8 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have log_height_abs_le_lem : ((2 * (n + 1).factorial : ℕ) : ℝ) ≤ ((p + q + 2 : ℕ) : ℝ) ^ (p + q + 2) := by
    exact_mod_cast polynomial_rings_le_lem_1816 (by omega)
  push_cast at log_height_abs_le_lem
  rw [Nat.factorial_succ] at log_height_abs_le_lem
  push_cast at log_height_abs_le_lem
  have hfac : (0 : ℝ) ≤ n.factorial := by positivity
  have hbound : 2 * (n.factorial * (n * H + Real.log 2)) ≤
      ((p : ℝ) + q + 2) ^ (p + q + 2) * (1 + H) := by
    have h1 : (n : ℝ) * H + Real.log 2 ≤ (n + 1) * (1 + H) := by nlinarith
    calc 2 * (n.factorial * (n * H + Real.log 2))
        ≤ 2 * (n.factorial * ((n + 1) * (1 + H))) := by gcongr
      _ = 2 * ((n + 1) * n.factorial) * (1 + H) := by ring
      _ ≤ ((p : ℝ) + q + 2) ^ (p + q + 2) * (1 + H) := by gcongr
  rcases hxj j with h | ⟨k, h⟩
  · rw [h, mvpoly_poly_sum_ne_zero_lem_2]
    have : (0 : ℝ) ≤ ((p : ℝ) + q + 2) ^ (p + q + 2) := by positivity
    nlinarith
  · rw [h]
    calc ht ((C.updateCol k d).det / C.det)
        ≤ ht (C.updateCol k d).det + ht C.det := log_height_le_lem_150 _ _
      _ ≤ n.factorial * (n * H + Real.log 2) + n.factorial * (n * H + Real.log 2) :=
          add_le_add (det_card_le_of_matrix_lem_46 _ (h_mem_hyp_4184 k)) (det_card_le_of_matrix_lem_46 _ h_le_hyp_9776)
      _ = 2 * (n.factorial * (n * H + Real.log 2)) := by ring
      _ ≤ _ := hbound

end Corollaries.Curves
