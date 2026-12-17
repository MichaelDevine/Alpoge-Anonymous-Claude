import Proofs.NumberField.NumberFieldPlaceFinrank61
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
open _root_.NumberField

theorem aux_lem_32580 {A : ℕ → ℕ → ℕ → ℕ} (hS : auxDef_9189 A) (hSP : numberFieldPlaceFinrankDef_11)
    (hT : numberFieldLogSumDef) (h0 : numberFieldLogDef_21) (h_step_20790 : numberFieldPlaceLogDef_7) : auxDef_7604 (aux_decl_815 A) := by
  intro n d t hn K _ _ hd x hsum h_step_48919
  obtain ⟨T, h_step_14247, aux_sym_5389, hfr, hN1, h_step_30614⟩ := hSP K n hn x hsum h_step_48919
  obtain ⟨h_step_15753, h_step_23340⟩ := hT K n (by omega) x hsum h_step_48919
  obtain ⟨_, hD0, h_step_8177, _⟩ := h_step_20790 K n 0 (fun _ => 0) T
  have h_step_21006 : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have h_step_34062 : 0 ≤ placeFinrankIdealDef_2 x := by rw [← hN1]; positivity
  have h_step_8519 : aux_sym_8602 (auxDef_12414 (K := K) n) = 1 + Real.log |(discr K : ℝ)| := h0 K n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h_step_46531 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have h_step_31351 : Real.log n ≤ n := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hcast : (aux_decl_815 A n d t : ℝ) = (A n d ((t + 1) * (n.choose 2 + 1)) : ℝ) + 2 * n * n := by
    simp only [aux_decl_815]; push_cast; ring
  rw [hcast, ← hN1]
  set t' : ℕ := (t + 1) * (n.choose 2 + 1) with ht'
  have ha0 : (0 : ℝ) ≤ (A n d t' : ℝ) := Nat.cast_nonneg _
  have h_step_9595 : (1 : ℝ) ≤ 1 + Real.log |(discr K : ℝ)| := by linarith
  have aux_sym_989 : (0 : ℝ) ≤ (n.choose 2 : ℝ) := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have aux_sym_6804 : 0 ≤ Real.log (placeIdealFinsetDef T) / (Module.finrank ℚ K : ℝ) := by positivity
  have hnn : (n : ℝ) * n ≤ (n : ℝ) * n * (1 + Real.log |(discr K : ℝ)|) :=
    le_mul_of_one_le_right (by positivity) h_step_9595
  have h_step_56121 : (n : ℝ) * Real.log n ≤ (n : ℝ) * n := mul_le_mul_of_nonneg_left h_step_31351 (by positivity)
  have hright : 0 ≤ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) * (Real.log (placeIdealFinsetDef T) / (Module.finrank
      ℚ K : ℝ)) :=
    by positivity
  have h_step_52633 : 0 ≤ (A n d t' : ℝ) * (1 + Real.log |(discr K : ℝ)|) := by positivity
  have h_step_23712 : (0 : ℝ) ≤ n * Real.log n := by positivity
  by_cases h_step_34892 : (A n d t' : ℝ) * aux_sym_8602 (auxDef_12414 (K := K) n) < aux_decl_372 (fun j : Fin n => x j.succ)
  · have key := hS n d t' hn K hd x hsum h_step_48919 h_step_34892 T h_step_14247 aux_sym_5389 hfr
    have he'0 : (0 : ℝ) ≤ 1 / ((t' : ℝ) + 1) := by positivity
    have hmono : ((n : ℝ) + 1 / ((t' : ℝ) + 1)) * aux_decl_372 (fun j : Fin n => x j.succ) ≤
        ((n : ℝ) + 1 / ((t' : ℝ) + 1)) * aux_decl_372 x := mul_le_mul_of_nonneg_left h_step_15753 (by positivity)
    have aux_sym_5024 : ((n : ℝ) + 1) * aux_decl_372 x - n * Real.log n ≤ ((n : ℝ) + 1 / ((t' : ℝ) + 1)) * aux_decl_372 x +
        (n.choose 2 : ℝ) * (Real.log (placeIdealFinsetDef T) / (Module.finrank ℚ K : ℝ)) := by linarith
    have h_step_46824 : (1 : ℝ) ≤ t' := by
      have : 1 ≤ t' := by rw [ht']; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
      exact_mod_cast this
    have hinv : ((t' : ℝ) + 1) * (1 / ((t' : ℝ) + 1)) = 1 := by field_simp
    have h_step_15474 : ((t' : ℝ) + 1) * (1 / ((t' : ℝ) + 1)) * aux_decl_372 x = aux_decl_372 x := by rw [hinv, one_mul]
    have hmul := mul_le_mul_of_nonneg_left aux_sym_5024 (by positivity : (0 : ℝ) ≤ (t' : ℝ) + 1)
    have h_step_7688 : (t' : ℝ) * aux_decl_372 x ≤ ((t' : ℝ) + 1) * ((n.choose 2 : ℝ) *
        (Real.log (placeIdealFinsetDef T) / (Module.finrank ℚ K : ℝ))) + ((t' : ℝ) + 1) * (n * Real.log n) := by
      linarith
    have hte : (t' : ℝ) * (1 / ((t : ℝ) + 1)) = (n.choose 2 : ℝ) + 1 := by
      rw [ht']; push_cast; field_simp
    have hb1 : ((t' : ℝ) + 1) * (n.choose 2 : ℝ) ≤ (t' : ℝ) * ((n.choose 2 : ℝ) + 1 / ((t : ℝ) +
        1)) := by
      linarith
    have h1 := mul_le_mul_of_nonneg_right hb1 aux_sym_6804
    have h3 := mul_le_mul_of_nonneg_right h_step_46824 h_step_23712
    have hfin : (t' : ℝ) * aux_decl_372 x ≤ (t' : ℝ) * (((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) *
        (Real.log (placeIdealFinsetDef T) / (Module.finrank ℚ K : ℝ)) + 2 * (n * Real.log n)) := by
      linarith
    have hh' : aux_decl_372 x ≤ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) *
        (Real.log (placeIdealFinsetDef T) / (Module.finrank ℚ K : ℝ)) + 2 * (n * Real.log n) :=
      le_of_mul_le_mul_left hfin (by linarith)
    have : ((A n d t' : ℝ) + 2 * n * n) * (1 + Real.log |(discr K : ℝ)|) =
        (A n d t' : ℝ) * (1 + Real.log |(discr K : ℝ)|) + 2 * ((n : ℝ) * n * (1 + Real.log |(discr
            K : ℝ)|)) := by
      ring
    linarith
  · push_neg at h_step_34892
    rw [h_step_8519] at h_step_34892
    have hn2 : (n : ℝ) ≤ n * n := le_mul_of_one_le_right (by positivity) hn1
    have : ((A n d t' : ℝ) + 2 * n * n) * (1 + Real.log |(discr K : ℝ)|) =
        (A n d t' : ℝ) * (1 + Real.log |(discr K : ℝ)|) + 2 * ((n : ℝ) * n * (1 + Real.log |(discr
            K : ℝ)|)) := by
      ring
    linarith

end aux_sym_4781.AuxNs4098
