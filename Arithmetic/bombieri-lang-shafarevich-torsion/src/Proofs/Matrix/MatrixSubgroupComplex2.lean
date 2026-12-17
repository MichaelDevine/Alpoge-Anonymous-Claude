import Proofs.NumberField.NumberFieldMvpolyMatrixLe20
import Proofs.Matrix.MatrixLinearMapComplexIff2
import Proofs.NumberField.NumberFieldMatrixDet19

namespace AuxNs4304.AuxNs98.AuxNs303

open AuxNs2092.K Matrix

open private complex_compact_eq_of_matrix_lem from Proofs.NumberField.NumberFieldMvpolyMatrixLe20
open private complex_deriv_lem_171 from Proofs.Matrix.MatrixLinearMapComplexIff2

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem of_complex_lem_410 (X : AuxNs3983 g k Γ) {q : ℕ} {F : V (Fin g) → ℂ}
    (h : AuxNs3529 X.Ω X.lattice q F) : AuxNs4304.AuxNs6166 k X.Ω q F := by
  refine ⟨h.1, fun l => ?_⟩
  have mem : ((fun i => (l.1 i : ℚ)), fun i => (l.2 i : ℚ)) ∈ aux_sym_1701.AuxStruct291 (Fin g) := by
    simp only [aux_sym_1701.AuxStruct291, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, forall_const,
      AddSubgroup.mem_zmultiples_iff]
    exact ⟨fun i => ⟨l.1 i, by simp⟩, fun i => ⟨l.2 i, by simp⟩⟩
  convert h.2 _ (X.exponent _ mem) using 2
  ext i <;> simp [aux_sym_1701.aux_sym_152, aux_sym_5846]

private theorem of_matrix_complex_lem_55 {Ω : Matrix (Fin g) (Fin g) ℂ} {N M : ℕ} (h_step_54887 : aux_sym_4990 Ω) (hN : Even N)
    (b : aux_sym_6119 (Fin g) N) : AuxNs4304.AuxNs6166 M Ω (N ^ 2) fun a => aux_sym_317 N Ω a b := by
  refine ⟨⟨fun z => aux_sym_7047 N Ω z b, differentiable_pi.1 (complex_deriv_lem_171 h_step_54887 N) b, fun a => ?_⟩, fun l => funext fun a => ?_⟩
  · beta_reduce
    rw [congrFun (h_step_54887.aux_eq_lem_3278 N a) b, Pi.smul_apply, smul_eq_mul]
    push_cast
    rfl
  · have e1 : (M : ℝ) • aux_sym_5846 l = aux_sym_5846 ((M : ℤ) • l) := by
      ext i <;> simp [aux_sym_5846]
    rw [aux_sym_79, e1, congrFun (h_step_54887.aux_eq_lem_8871 hN a _) b, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← aux_sym_6445.aux_lem_32162,
      aux_eq_lem_11395]
    push_cast
    rw [show ((N : ℂ) ^ 2 * -(sym a (aux_sym_5846 ((M : ℤ) • l)) : ℂ) + (N : ℂ) ^ 2 * (sym a (aux_sym_5846 ((M : ℤ) • l)) : ℂ)) = 0 by
      ring, aux_sym_6445.aux_eq_lem_5043, one_mul]

theorem aux_lem_8576 {Ω : Matrix (Fin g) (Fin g) ℂ} {ι : Type} [Fintype ι] {N M : ℕ} (h_step_54887 : aux_sym_4990 Ω) (hN : Even N)
    (N₀ : N ≠ 0) (M₀ : M ≠ 0) {P : ι → V (Fin g) → ℂ} (hP : ∀ l, AuxNs4304.AuxNs6166 M Ω (N ^ 2) (P l)) :
    ∃ φ : (Fin g → ℂ) → ι ⊕ aux_sym_6119 (Fin g) N → ℂ, Cone Set.univ φ ∧
      ∀ a, ∃ e : ℂ, e ≠ 0 ∧ ∀ l, P l a = e * φ (aux_sym_5201 Ω a) (.inl l) := by
  obtain ⟨R, hR⟩ := h_step_54887.aux_lem_29120
  have E := aux_lem_1779 h_step_54887 hN N₀
  choose f hf e using fun l => (hP l).aux_sym_5811
  let φ : (Fin g → ℂ) → ι ⊕ aux_sym_6119 (Fin g) N → ℂ := fun z => Sum.elim (f · z) (aux_sym_7047 N Ω z)
  have fac (l a) : P l a = ex ((N : ℂ) ^ 2 * (aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 Ω a)) * φ (aux_sym_5201 Ω a) (.inl l) := by
    rw [e]
    push_cast
    rfl
  let ψ : ι ⊕ aux_sym_6119 (Fin g) N → V (Fin g) → ℂ := fun j a => Sum.elim (P · a) (aux_sym_317 N Ω a) j
  have value (a) : (ψ · a) = ex ((N : ℂ) ^ 2 * (aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 Ω a)) • φ (R a) := funext fun j => by
    rw [hR]
    cases j with
    | inl l => exact fac l a
    | inr b => exact congrFun (h_step_54887.aux_eq_lem_3278 N a) b
  have h_step_7180 : Differentiable ℂ φ := differentiable_pi.2 fun j => by
    cases j with
    | inl l => exact hf l
    | inr b => exact differentiable_pi.1 E.differentiable b
  let W : (ι ⊕ aux_sym_6119 (Fin g) N → ℂ) →L[ℂ] (aux_sym_6119 (Fin g) N → ℂ) :=
    ContinuousLinearMap.pi fun b => ContinuousLinearMap.proj (.inr b)
  have comp : aux_sym_7047 N Ω = W ∘ φ := rfl
  have compact : ∃ C, IsCompact C ∧ C ⊆ Set.univ ∧ ∀ z ∈ Set.univ, ∃ w ∈ C, ∃ c : ℂ, φ z = c • φ w := by
    have hψ (j) : AuxNs4304.AuxNs6166 M Ω (N ^ 2) (ψ j) := by
      cases j with
      | inl l => exact hP l
      | inr b => exact of_matrix_complex_lem_55 h_step_54887 hN b
    obtain ⟨C, hC, cover⟩ := complex_compact_eq_of_matrix_lem h_step_54887 E M₀ hψ
    refine ⟨_, hC.image R.continuous, Set.subset_univ _, fun z _ => ?_⟩
    obtain ⟨x, rfl⟩ := R.surjective z
    obtain ⟨a, ha, c, hc⟩ := cover x
    rw [value, value, ← eq_inv_smul_iff₀ (aux_sym_6445.aux_ne_zero_lem_866 _), smul_smul, smul_smul] at hc
    exact ⟨_, ⟨a, ha, rfl⟩, _, hc⟩
  refine ⟨φ, ⟨isOpen_univ, isPreconnected_univ, complex_of_deriv_lem_4 isOpen_univ h_step_7180.differentiableOn,
    fun z _ o => E.ne_zero z (by rw [comp, Function.comp_apply, o, map_zero]), compact,
    fun z _ t c ht => E.complex_fld_17 z t c (by
      rw [comp, (W.hasFDerivAt.comp z (h_step_7180 z).hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply, ht, map_smul,
        Function.comp_apply])⟩, fun a => ⟨_, aux_sym_6445.aux_ne_zero_lem_866 _, fun l => fac l a⟩⟩

end AuxNs4304.AuxNs98.AuxNs303
