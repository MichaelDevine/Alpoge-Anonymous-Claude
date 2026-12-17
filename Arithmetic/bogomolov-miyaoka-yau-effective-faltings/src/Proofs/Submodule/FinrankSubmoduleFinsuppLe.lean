import Proofs.Galois.GaloisIntermediateFieldValuation4
import Proofs.Submodule.SubmoduleLocalRingAlgHom

noncomputable section

namespace aux_sym_5167.AuxNs6291.Pair

open Module

namespace FinrankSubmoduleNs6

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

theorem aux_le_lem_4247 (hL : AuxNs2638) (A B : AuxNs84 k F) : aux_sym_2217 k A * aux_sym_2217 k B ≤ aux_sym_2217 k (A + B) := by
  rw [Submodule.mul_le]
  intro f hf g hg
  rw [hL.aux_sym_3971 k F] at hf hg ⊢
  intro P
  have h := P.aux_sym_1014 hL.aux_sym_7194 (hf P) (hg P)
  exact P.aux_lem_27824 (by simp only [Finsupp.add_apply]; omega) h

omit [AuxNs699 k F] in
theorem submodule_eq_lem_14 (M : Submodule k F) (n : ℕ) : M ^ n = @NPow.npow (Submodule k F) Monoid.toNPow n M := by
  induction n with
  | zero => rw [Submodule.pow_zero]; exact (pow_zero M).symm
  | succ n ih => rw [Submodule.pow_succ, ih]; exact (pow_succ M n).symm

theorem aux_le_lem_5802 (hL : AuxNs2638) (A : AuxNs84 k F) (n : ℕ) :
    @NPow.npow (Submodule k F) Monoid.toNPow n (aux_sym_2217 k A) ≤ aux_sym_2217 k (n • A) := by
  rw [← submodule_eq_lem_14]
  induction n with
  | zero =>
    rw [Submodule.pow_zero, zero_smul, Submodule.one_le]
    simpa using alg_hom_mem_lem_73 (k := k) (F := F) hL.aux_sym_3971 hL.fld_124 1
  | succ n ih =>
    rw [Submodule.pow_succ, succ_nsmul]
    exact (mul_le_mul' ih le_rfl).trans (aux_le_lem_4247 hL _ _)

theorem submodule_lem_9 (hL : AuxNs2638) (X : Frame k F) (U U₁ : Submodule k F) (hU : U ≤ X.R 2 0)
    (h₁ : U₁ ≤ U) : Module.Finite k (U₁ ^ 95 * U ^ 5 : Submodule k F) := by
  have hA : U ≤ aux_sym_2217 k ((2 : ℤ) • X.K + 0) := hU
  have hle : U₁ ^ 95 * U ^ 5 ≤ aux_sym_2217 k (95 • ((2 : ℤ) • X.K + 0) + 5 • ((2 : ℤ) • X.K + 0)) :=
    (mul_le_mul' ((pow_le_pow_left' (h₁.trans hA) 95).trans (aux_le_lem_5802 hL _ 95))
      ((pow_le_pow_left' hA 5).trans (aux_le_lem_5802 hL _ 5))).trans (aux_le_lem_4247 hL _ _)
  have := hL.fld_1753 k F (95 • ((2 : ℤ) • X.K + 0) + 5 • ((2 : ℤ) • X.K + 0))
  exact Submodule.finiteDimensional_of_le hle

end FinrankSubmoduleNs6

open FinrankSubmoduleNs6 in
theorem aux_sym_3687 : AuxNs5639 := by
  intro hL h_step_14129 h_step_44021 h_step_18195 k F _ _ _ _ X U U₁ c E hU h₁ hdim hg h_step_31574 h2 hlo hhi
  obtain ⟨s, hs, s', hs', Γ, hs0, h_step_44136, hcard, hΓ⟩ := h_step_14129 k F U₁ E X.K h_step_31574 h2
  obtain ⟨W, h_step_35085, h_step_47003, h_step_34603, h_step_29859⟩ := h_step_44021 k F X U c Γ hU hdim hg (by omega)
    fun P hP => (hΓ P hP).1
  have hT := h_step_18195 k F s s' Γ W 95 hs0 h_step_44136 (fun P hP => (hΓ P hP).2) h_step_47003 h_step_29859
  have h_step_26873 : Submodule.span k {s, s'} ≤ U₁ := by
    rw [Submodule.span_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact hs
    · exact hs'
  have hle : (Submodule.span k {s, s'} ^ 95 * W : Submodule k F) ≤ U₁ ^ 95 * U ^ 5 :=
    mul_le_mul' (pow_le_pow_left' h_step_26873 95) h_step_35085
  have := submodule_lem_9 hL X U U₁ hU h₁
  have e := submodule_eq_lem_14 (Submodule.span k {s, s'}) 95
  replace hT := e ▸ hT
  have key : (95 + 1) * finrank k W ≤ finrank k (U₁ ^ 95 * U ^ 5 : Submodule k F) :=
    le_trans hT (Submodule.finrank_mono hle)
  generalize finrank k (U₁ ^ 95 * U ^ 5 : Submodule k F) = b at key ⊢
  generalize finrank k W = a at key h_step_34603
  omega

end aux_sym_5167.AuxNs6291.Pair
