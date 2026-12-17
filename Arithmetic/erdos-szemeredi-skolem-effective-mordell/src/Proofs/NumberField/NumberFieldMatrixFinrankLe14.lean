module
public import Proofs.NumberField.NumberFieldFinrankLinIndep2
public import Proofs.NumberField.NumberFieldPlaceFinrankEq31
public import Proofs.NumberField.NumberFieldPlaceMatrixLe40

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField Height

theorem le_of_number_field_lem_120 {F : Type} [Field F] [NumberField F] {n : ℕ} (α : Fin n → F) :
    aux_sym_9179 (Fin.cons 1 α : Fin (n + 1) → F) ≤ aux_sym_9179 α := by
  set u : Fin (n + 1) → F := Fin.cons 1 α with hu
  set a : Fin (n + 1 + 1) → F := Fin.cons 1 u with ha
  have hcomp : a = u ∘ (Fin.cons 0 id : Fin (n + 1 + 1) → Fin (n + 1)) := by
    funext k
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · simp [ha, hu]
    · simp [ha]
  have hne1 : a ≠ 0 := fun h ↦ by simpa [ha] using congrFun h 0
  have hne2 : u ≠ 0 := fun h ↦ by simpa [hu] using congrFun h 0
  have e1 : auxDef_2074 a = mulHeight a := by
    rw [NumberField.mulHeight_eq hne1]
    rfl
  have e2 : auxDef_2074 u = mulHeight u := by
    rw [NumberField.mulHeight_eq hne2]
    rfl
  have hle : mulHeight a ≤ mulHeight u := by
    rw [hcomp]
    exact mulHeight_comp_le _ u
  show Real.log (auxDef_2074 a) / (Module.finrank ℚ F : ℝ) ≤ Real.log (auxDef_2074 u) / (Module.finrank ℚ F : ℝ)
  rw [e1, e2]
  exact div_le_div_of_nonneg_right (Real.log_le_log (mulHeight_pos a) hle) (Nat.cast_nonneg _)

theorem aux_lem_1527 : numberFieldFinrankLinIndepDef_4 := by
  intro F _ _ n α σ hα q hq y hy hyx
  set u : Fin (n + 1) → F := Fin.cons 1 α with hu
  set γ : F := ∑ j, u j * (y j : F) with hγ
  have h_step_29846 : γ ≠ 0 := by
    intro h
    apply hy
    funext j
    have h0 := Fintype.linearIndependent_iff.mp hα (fun j ↦ (y j : ℚ)) ?_ j
    · simpa using h0
    · calc ∑ j, (y j : ℚ) • u j = γ :=
            Finset.sum_congr rfl fun j _ ↦ by rw [Rat.smul_def, Rat.cast_intCast, mul_comm]
        _ = 0 := h
  have e0 : ringHomDef_106 σ α q 0 = q := rfl
  have aux_sym_4847 : ∀ i : Fin n, ringHomDef_106 σ α q i.succ = round ((q : ℝ) * σ (α i)) := fun i ↦ rfl
  have hyx' : (y 0 : ℝ) * q + ∑ i : Fin n, (y i.succ : ℝ) * (round ((q : ℝ) * σ (α i)) : ℝ) = 0 := by
    have h := congrArg (Int.cast : ℤ → ℝ) hyx
    rw [dotProduct, Fin.sum_univ_succ, e0] at h
    simp only [aux_sym_4847] at h
    push_cast at h
    exact h
  have hs : σ γ = (y 0 : ℝ) + ∑ i : Fin n, σ (α i) * (y i.succ : ℝ) := by
    rw [hγ, map_sum, Fin.sum_univ_succ]
    simp [hu]
  have h_step_28051 : (q : ℝ) * σ γ =
      ∑ i : Fin n, (y i.succ : ℝ) * ((q : ℝ) * σ (α i) - round ((q : ℝ) * σ (α i))) := by
    have h1 : ∑ i : Fin n, (y i.succ : ℝ) * ((q : ℝ) * σ (α i) - round ((q : ℝ) * σ (α i))) =
        ∑ i : Fin n, (q : ℝ) * (σ (α i) * (y i.succ : ℝ)) -
          ∑ i : Fin n, (y i.succ : ℝ) * (round ((q : ℝ) * σ (α i)) : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hs, mul_add, Finset.mul_sum, h1]
    linear_combination hyx'
  have h_step_17361 : ∀ j, |(y j : ℝ)| ≤ aux_sym_7327 y := fun j ↦ Finite.le_ciSup_of_le j le_rfl
  have hS1 : 1 ≤ aux_sym_7327 y := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
    have h1 : (1 : ℝ) ≤ |(y j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
    exact h1.trans (h_step_17361 j)
  have hbound : |(q : ℝ)| * |σ γ| ≤ ((n : ℝ) + 1) * aux_sym_7327 y := by
    rw [← abs_mul, h_step_28051]
    calc |∑ i : Fin n, (y i.succ : ℝ) * ((q : ℝ) * σ (α i) - round ((q : ℝ) * σ (α i)))|
        ≤ ∑ i : Fin n, |(y i.succ : ℝ) * ((q : ℝ) * σ (α i) - round ((q : ℝ) * σ (α i)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, aux_sym_7327 y * 1 := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]
          exact mul_le_mul (h_step_17361 _) ((abs_sub_round _).trans (by norm_num)) (abs_nonneg _)
            (by linarith)
      _ = (n : ℝ) * aux_sym_7327 y := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      _ ≤ ((n : ℝ) + 1) * aux_sym_7327 y := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hL := aux_lem_26263 F (Complex.ofRealHom.comp σ) γ h_step_29846
  have hnorm : ‖(Complex.ofRealHom.comp σ) γ‖ = |σ γ| := by
    rw [RingHom.comp_apply, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm] at hL
  have hH : aux_sym_9179 ![γ] ≤ aux_sym_9179 α + Real.log (((n : ℝ) + 1) * aux_sym_7327 y) := by
    have h1 := aux_lem_6828 F (n + 1) u y hy
    have h2 := le_of_number_field_lem_120 α
    rw [← hγ] at h1
    rw [← hu] at h2
    push_cast at h1
    linarith
  have hd : (0 : ℝ) ≤ Module.finrank ℚ F := Nat.cast_nonneg _
  have aux_sym_1386 : 0 < |(q : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hq)
  have h_step_4359 : 0 < |σ γ| := lt_of_lt_of_le (Real.exp_pos _) hL
  have h_step_19180 : -((Module.finrank ℚ F : ℝ) * aux_sym_9179 ![γ]) ≤ Real.log |σ γ| := by
    have h := Real.log_le_log (Real.exp_pos _) hL
    rwa [Real.log_exp] at h
  have h_step_47213 : Real.log |(q : ℝ)| + Real.log |σ γ| ≤ Real.log ((n : ℝ) + 1) + Real.log (aux_sym_7327 y) := by
    rw [← Real.log_mul aux_sym_1386.ne' h_step_4359.ne', ← Real.log_mul (by positivity) (by linarith)]
    exact Real.log_le_log (mul_pos aux_sym_1386 h_step_4359) hbound
  have h := mul_le_mul_of_nonneg_left hH hd
  linarith

end aux_sym_5167.AuxNs191.AuxNs380
