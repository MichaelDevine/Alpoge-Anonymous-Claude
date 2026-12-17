import Proofs.Matrix.MatrixLinearMapSubgroupIff
import Proofs.NumberField.NumberFieldMatrixFinrank29
import Proofs.Matrix.MatrixSubmoduleLinearMapEqZero
import Proofs.Matrix.MatrixSubmoduleComplexIff
import Proofs.Matrix.MatrixLinearMapComplexEq2

namespace AuxNs4304.AuxNs98

open AuxNs2092.K aux_sym_1701 Matrix AuxNs3983

theorem aux_sym_3084 : AuxNs4974 := by
  intro g k Γ X U ν top h_step_20693 hU
  obtain ⟨e, he, hW⟩ := iff_of_submodule_complex_lem_2 X.aux_sym_5808 _ hU
  obtain ⟨⟨δ, δ₀, hδ⟩, u, hu, h_step_12282⟩ := AuxNs4974.aux_lem_6292 he top hW
  obtain ⟨F₁, F₂, h₁, h₂, z₁, n₁, n₂⟩ := AuxNs4974.aux_lem_11871 X.aux_sym_5808 (y := aux_sym_152 u) fun l hl =>
    hu (aux_iff_lem_994.2 ⟨l, aux_injective_lem_113 (by rw [hl, aux_eq_lem_2621])⟩)
  have int : ∀ m, ∃ m₁ m₂, (δ : ℝ) • (aux_sym_5846 m - e (aux_sym_5846 m)) = aux_sym_5846 m₁ ∧ (δ : ℝ) • e (aux_sym_5846 m) = aux_sym_5846 m₂ := fun m => by
    obtain ⟨m', hm'⟩ := hδ m
    rw [← Nat.cast_smul_eq_nsmul ℝ] at hm'
    refine ⟨(δ : ℤ) • m + (-1 : ℤ) • m', m', ?_, hm'⟩
    rw [aux_sym_6445.aux_lem_8507, aux_sym_6445.aux_eq_lem_10001, aux_sym_6445.aux_eq_lem_10001, ← hm', smul_sub]
    push_cast
    module
  have c₀ : ν * δ ≠ 0 := mul_ne_zero h_step_20693 δ₀
  have parts : ∀ l ∈ X.lattice, (∃ m, ((ν * δ : ℕ) : ℝ) • (aux_sym_152 l - e (aux_sym_152 l)) = aux_sym_5846 m) ∧
      ∃ m, ((ν * δ : ℕ) : ℝ) • e (aux_sym_152 l) = aux_sym_5846 m := by
    intro l hl
    obtain ⟨m, rfl⟩ := aux_iff_lem_994.1 (X.le hl)
    obtain ⟨m₁, m₂, hm₁, hm₂⟩ := int m
    rw [aux_eq_lem_2621]
    refine ⟨⟨(ν : ℤ) • m₁, ?_⟩, (ν : ℤ) • m₂, ?_⟩
    · rw [aux_sym_6445.aux_eq_lem_10001, ← hm₁, Nat.cast_mul, mul_smul, Int.cast_natCast]
    · rw [aux_sym_6445.aux_eq_lem_10001, ← hm₂, Nat.cast_mul, mul_smul, Int.cast_natCast]
  refine ⟨2 * (ν * δ), mul_ne_zero two_ne_zero c₀, even_two_mul _,
    fun x => F₁ (((ν * δ : ℕ) : ℝ) • (x - e x)) * F₂ (((ν * δ : ℕ) : ℝ) • e x), fun h0 => ?_,
    AuxNs4974.aux_lem_20929 X.aux_sym_5808 he _ h₁ h₂ parts, fun x v aux_sym_6589 hx => ?_⟩
  · have aux_sym_2847 : ((ν * δ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 c₀
    have := congrFun h0 (((ν * δ : ℕ) : ℝ)⁻¹ • aux_sym_152 u)
    simp only [map_smul, h_step_12282, smul_zero, sub_zero, smul_inv_smul₀ aux_sym_2847, Pi.zero_apply] at this
    exact mul_ne_zero n₁ n₂ this
  · obtain ⟨l, hl, hl'⟩ := AuxNs4304.AuxNs3983.aux_iff_lem_123.1 hx
    obtain ⟨m₀, rfl⟩ := aux_iff_lem_994.1 (X.le hl)
    obtain ⟨m₁, -, hm₁, -⟩ := int m₀
    have ev : e v = v := (hW v).2 aux_sym_6589
    have key : ((ν * δ : ℕ) : ℝ) • (x - e x) = aux_sym_5846 m₁ := by
      rw [← hm₁, ← aux_eq_lem_2621, hl', map_sub, map_nsmul, ev, ← Nat.cast_smul_eq_nsmul ℝ ν x,
        ← Nat.cast_smul_eq_nsmul ℝ ν (e x), Nat.cast_mul]
      module
    have z := congrFun (h₁.2 _ (aux_mem_lem_1041 m₁)) 0
    simp only [aux_sym_79, aux_eq_lem_2621, zero_add, z₁] at z
    show F₁ _ * F₂ _ = 0
    rw [key, (mul_eq_zero.1 z).resolve_left (aux_sym_6445.aux_ne_zero_lem_866 _), zero_mul]

end AuxNs4304.AuxNs98
