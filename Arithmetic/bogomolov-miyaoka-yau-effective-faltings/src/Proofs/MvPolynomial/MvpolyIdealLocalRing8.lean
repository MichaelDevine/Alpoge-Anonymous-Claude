import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankNeZero
noncomputable section
namespace aux_sym_5167.aux_sym_7037.AuxNs2059
open MvPolynomial AuxNs6291 IsLocalRing

variable {K : Type} [Field K] [Algebra ℂ K]

theorem of_complex_lem_363 (P : aux_sym_9762 ℂ K) {a : K} (h : P.aux_decl_218 1 a) : P.aux_decl_218 0 a := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (by omega)

theorem alg_hom_complex_lem_12 (hC : AuxNs2638) [AuxNs699 ℂ K] (P : aux_sym_9762 ℂ K) (c : ℂ) :
    P.aux_decl_218 0 (algebraMap ℂ K c) := by
  by_cases hc : c = 0
  · left; rw [hc, map_zero]
  · right; rw [hC.fld_124 ℂ K P c hc]

theorem alg_hom_complex_of_mvpoly_lem_6 (hC : AuxNs2638) [AuxNs699 ℂ K] (P : aux_sym_9762 ℂ K) {u v : K} (hu : P.aux_decl_218 1 u)
    (aux_sym_6589 : P.aux_decl_218 1 v) (f : MvPolynomial (Fin 2) ℂ) :
    P.aux_decl_218 1 (aeval ![u, v] f - algebraMap ℂ K (constantCoeff f)) := by
  induction f using MvPolynomial.induction_on with
  | C a => left; simp
  | add p q hp hq =>
    have := hC.aux_sym_3120 ℂ K P 1 _ _ hp hq
    convert this using 1
    simp only [map_add]; ring
  | mul_X p n hp =>
    have hw : P.aux_decl_218 1 (![u, v] n) := by fin_cases n <;> assumption
    have h0 : P.aux_decl_218 0 (aeval ![u, v] p) := by
      have := hC.aux_sym_3120 ℂ K P 0 _ _ (of_complex_lem_363 P hp) (alg_hom_complex_lem_12 hC P (constantCoeff p))
      simpa using this
    simp only [map_mul, aeval_X, constantCoeff_X, mul_zero, map_zero, sub_zero]
    by_cases ha : aeval ![u, v] p = 0
    · left; rw [ha, zero_mul]
    by_cases hw0 : ![u, v] n = 0
    · left; rw [hw0, mul_zero]
    right
    rw [hC.aux_sym_7194 ℂ K P _ _ ha hw0]
    rcases h0 with h0 | h0
    · exact absurd h0 ha
    rcases hw with hw | hw
    · exact absurd hw hw0
    omega

theorem mem_of_complex_lem_98 (P : aux_sym_9762 ℂ K) {b : K} (hb : 1 ≤ P.aux_sym_61 b) :
    ∃ h : b ∈ P.R, (⟨b, h⟩ : P.R) ∈ maximalIdeal P.R := by
  unfold aux_sym_9762.aux_sym_61 at hb
  split_ifs at hb with h_step_25814
  · refine ⟨h_step_25814, ?_⟩
    set S := {n : ℕ | ∃ h : b ∈ P.R, (⟨b, h⟩ : P.R) ∈ (maximalIdeal P.R) ^ n}
    have hS : 1 ≤ sSup S := by exact_mod_cast hb
    have aux_sym_8036 : S.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      rw [h] at hS
      simp at hS
    have aux_sym_7917 : BddAbove S := by
      by_contra h
      rw [Nat.sSup_of_not_bddAbove h] at hS
      omega
    obtain ⟨h, hm⟩ := Nat.sSup_mem aux_sym_8036 aux_sym_7917
    exact Ideal.pow_le_self (by omega) hm
  · omega

theorem alg_hom_complex_lem_18 (P : aux_sym_9762 ℂ K) {c : ℂ} (hc : c ≠ 0) :
    (⟨algebraMap ℂ K c, P.alg_hom_fld_13 c⟩ : P.R) ∉ maximalIdeal P.R := by
  rw [mem_maximalIdeal, mem_nonunits_iff, not_not]
  refine IsUnit.of_mul_eq_one (⟨algebraMap ℂ K c⁻¹, P.alg_hom_fld_13 _⟩ : P.R) (Subtype.ext ?_)
  simp only [MulMemClass.coe_mul, OneMemClass.coe_one, map_inv₀]
  exact mul_inv_cancel₀ ((map_ne_zero_iff _ (algebraMap ℂ K).injective).2 hc)

theorem of_complex_lem_148 (hC : AuxNs2638) [AuxNs699 ℂ K] (P : aux_sym_9762 ℂ K) {w : K}
    (hw : ∃ h : w ∈ P.R, (⟨w, h⟩ : P.R) ∈ maximalIdeal P.R) : P.aux_decl_218 1 w := by
  obtain ⟨hR, hm⟩ := hw
  have h1 := hC.aux_sym_7926 ℂ K P w ((hC.aux_sym_1768 ℂ K P w).1 hR)
  by_cases hc : P.val w = 0
  · rwa [hc, map_zero, sub_zero] at h1
  exfalso
  rcases h1 with h1 | h1
  · apply alg_hom_complex_lem_18 P hc
    convert hm using 2
    rw [sub_eq_zero] at h1; exact h1.symm
  · obtain ⟨hb, aux_sym_4348⟩ := mem_of_complex_lem_98 P h1
    apply alg_hom_complex_lem_18 P hc
    have := (maximalIdeal P.R).sub_mem hm aux_sym_4348
    convert this using 1
    ext; simp

theorem eq_zero_of_complex_aeval_lem (hC : AuxNs2638) [AuxNs699 ℂ K] {u v : K} (P : aux_sym_9762 ℂ K) (hu : P.aux_decl_218 1 u)
    (aux_sym_6589 : P.aux_decl_218 1 v) (D : ℕ) (y : ℕ × ℕ → ℂ) (h : aeval ![u, v] (aux_sym_5331 D y) = 0) : y (0, 0) = 0 := by
  have := alg_hom_complex_of_mvpoly_lem_6 hC P hu aux_sym_6589 (aux_sym_5331 D y)
  rw [h, constantCoeff_eq, coeff_lem_57] at this
  simp only [Finsupp.coe_zero, Pi.zero_apply, zero_le, and_self, if_true, zero_sub] at this
  by_contra hc
  rcases this with h0 | h0
  · exact hc (by simpa using h0)
  · rw [← map_neg, hC.fld_124 ℂ K P _ (neg_ne_zero.2 hc)] at h0
    omega

end aux_sym_5167.aux_sym_7037.AuxNs2059
