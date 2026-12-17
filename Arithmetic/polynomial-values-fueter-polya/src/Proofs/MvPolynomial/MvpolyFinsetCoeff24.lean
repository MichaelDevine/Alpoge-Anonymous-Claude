module
public import Proofs.Finset.FinsetSum24
public import Proofs.MvPolynomial.MvpolyMatrixFinsetNeZero

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs4518

open MvPolynomial

theorem aux_sym_5714 : mvpolyEvalDef_41 := by
  classical
  intro F k e hk he hF aux_sym_1068
  obtain ⟨mk, aux_sym_1068, h_step_40862, h_step_45975⟩ := aux_sym_1068
  set h := (pderiv 0)^[k - 2] F with hh
  set mt : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 k with hmt
  have h_step_4016 : mt 0 = 2 := by simp [hmt]
  have h_step_29348 : mt 1 = k := by simp [hmt]
  have hshift : ∀ m : Fin 2 →₀ ℕ, (m + Finsupp.single 0 (k - 2) : Fin 2 →₀ ℕ) 0 = m 0 + (k - 2) ∧
      (m + Finsupp.single 0 (k - 2) : Fin 2 →₀ ℕ) 1 = m 1 := by
    intro m; simp
  have hsupp : ∀ m ∈ h.support, (m 0 + m 1 ≤ k + 1 ∧ ¬ (m 0 = 1 ∧ m 1 = k)) ∨ m = mt := by
    intro m hm
    obtain ⟨r, -, hc⟩ := AuxNs5513.mvpoly_coeff_lem_13 (k - 2) F m
    have aux_sym_1617 : m + Finsupp.single 0 (k - 2) ∈ F.support := by
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      intro h0; apply hm; rw [hc, h0, zero_mul]
    obtain ⟨h1, h2⟩ := hF _ aux_sym_1617
    obtain ⟨a0, a1⟩ := hshift m
    rw [a0, a1] at h1 h2
    rcases h1 with h1 | ⟨h1, h_step_48525⟩
    · left; omega
    · right; ext i; fin_cases i <;> simp [hmt] <;> omega
  have hmem : mt ∈ h.support := by
    obtain ⟨r, hr, hc⟩ := AuxNs5513.mvpoly_coeff_lem_13 (k - 2) F mt
    have h_step_19234 : mt + Finsupp.single 0 (k - 2) = mk := by
      ext i; fin_cases i <;> simp [hmt] <;> omega
    rw [MvPolynomial.mem_support_iff] at aux_sym_1068 ⊢
    rw [hc, h_step_19234]
    exact mul_ne_zero aux_sym_1068 hr
  obtain ⟨C, aux_sym_9197, hC⟩ := AuxNs5513.aux_sym_216 k (h.coeff mt) (MvPolynomial.mem_support_iff.mp hmem)
    ((h.support.erase mt).filter fun m => m 0 = 0) ((h.support.erase mt).filter fun m => ¬ m 0 = 0)
    h.coeff (fun m => m 0) (fun m => m 1)
    (fun m hm => MvPolynomial.mem_support_iff.mp
      (Finset.mem_of_mem_erase (Finset.mem_filter.mp hm).1))
    (by
      intro m hm m' hm' h1
      have h0 := (Finset.mem_filter.mp hm).2
      have h_step_51736 := (Finset.mem_filter.mp hm').2
      ext i; fin_cases i
      · simp only [Fin.zero_eta]; rw [h0, h_step_51736]
      · exact h1)
    (by
      intro m hm
      obtain ⟨hm1, hm0⟩ := Finset.mem_filter.mp hm
      obtain ⟨aux_sym_8036, hms⟩ := Finset.mem_erase.mp hm1
      rcases hsupp m hms with h1 | h1
      · exact ⟨by omega, h1⟩
      · exact absurd h1 aux_sym_8036)
    he
  refine ⟨C, aux_sym_9197, fun B σ G s t hB h_step_31218 hσ hG hs ht h_step_31441 =>
    hC B σ G s t hB h_step_31218 hσ hG hs ht fun i => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := h_step_31441 i
  refine ⟨h1, h2, h3, h4, ?_⟩
  have aux_sym_6589 := AuxNs5513.eval_of_mvpoly_lem_9 h hmem (s i) (t i)
  rw [h_step_4016, h_step_29348] at aux_sym_6589
  rw [aux_sym_6589] at h5
  exact h5

end aux_sym_5167.AuxNs288.AuxNs4518
