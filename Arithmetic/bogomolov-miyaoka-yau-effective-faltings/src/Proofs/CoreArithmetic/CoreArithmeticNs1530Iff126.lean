import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticStruct452

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.CoreArithmeticNs1530
open ArtinGaloisNs1868.V IsLocalRing

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [CoreArithmeticNs2252 K L]
  {W : ValuationSubring K}

theorem val_iff_lem_126 (h : CoreArithmeticStruct258) (hW : ∀ q : ℚ, (q : K) ∈ W) (b : MatrixLinearNs118 L W) :
    WittSubspaceWeightNs2 W b.ring ∧ ∀ x, ¬ ConvexMeasureNs1152 K b.ring x ∧ (x ∈ b.ring ↔ x ∈ b.1.V ∧ b.2.1 (b.1.zmodZmodDef x) ≤ 1) ∧
      (b.ring.valuation x < 1 ↔ x ∈ b.1.V ∧ b.2.1 (b.1.zmodZmodDef x) < 1) :=
  (h.basic K L W hW).2.2.2.1 b

theorem matrix_linear_le_lem_16 (h : CoreArithmeticStruct258) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L} (hf : Transcendental K f)
    (c : MatrixLinearNs1722 W f) {x₀ x₁ : L} (h₀ : x₀ ∈ matrixDef_200 c.D) (h₁ : x₁ ∈ matrixDef_200 c.D) (m₀ : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, x₀ ∈ V.V)
    (m₁ : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, x₁ ∈ V.V) (matrix_linear_prop_lem_1800 : ∀ b : MatrixLinearNs118 L W, b.1 ∈ tot_deg_sum_prod_exists_lem W f →
      b.2.1 (b.1.zmodZmodDef x₀) = WithZero.exp (c.E b.1 b.2) ∨ b.2.1 (b.1.zmodZmodDef x₁) = WithZero.exp (c.E b.1 b.2))
    (U : ValuationSubring L) (hU : WittSubspaceWeightNs2 W U) (hm : ¬ ConvexMeasureNs1152 K U f) :
    x₀ / c.t (core_arithmetic_eq_lem_236 W f U) ∈ core_arithmetic_eq_lem_236 W f U ∧ x₁ / c.t (core_arithmetic_eq_lem_236 W f U) ∈ core_arithmetic_eq_lem_236 W f U ∧
      ((x₀ / c.t (core_arithmetic_eq_lem_236 W f U))⁻¹ ∈ core_arithmetic_eq_lem_236 W f U ∨ (x₁ / c.t (core_arithmetic_eq_lem_236 W f U))⁻¹ ∈ core_arithmetic_eq_lem_236 W f U) := by
  obtain ⟨-, s2⟩ := (h.sections K L W hW f hf).1 c
  refine ⟨(s2 x₀ h₀ m₀).1 U hU hm, (s2 x₁ h₁ m₁).1 U hU hm, ?_⟩
  obtain ⟨b, hb1, hb⟩ := (h.val_fld_2490 K L W hW f hf U hU hm).1
  rw [← hb]
  obtain ⟨h_step_hyp_42998, hB⟩ := val_iff_lem_126 h hW b
  have key : ∀ x, x ∈ matrixDef_200 c.D → (∀ V ∈ tot_deg_sum_prod_exists_lem W f, x ∈ V.V) →
      b.2.1 (b.1.zmodZmodDef x) = WithZero.exp (c.E b.1 b.2) → (x / c.t (b.core_arithmetic_eq_lem_236 f))⁻¹ ∈ b.core_arithmetic_eq_lem_236 f := by
    intro x hx IsMatrixLinearLePred76 ex
    have mem : x / c.t (b.core_arithmetic_eq_lem_236 f) ∈ b.core_arithmetic_eq_lem_236 f := by rw [hb]; exact (s2 x hx IsMatrixLinearLePred76).1 U hU hm
    obtain ⟨-, -, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, -⟩ := (h.val_fld_5898 K L W hW f hf) b.ring h_step_hyp_42998
    refine combinatoricsGraphDef_634 _ mem ?_
    have hu := c.unit b hb1
    have core_arithmetic_ne_zero_lem_178 : b.1.zmodZmodDef (c.t (b.core_arithmetic_eq_lem_236 f)) ≠ 0 := b.1.val_iff_lem_198.2 hu
    have witt_subspace_prop_lem_328 : b.2.1 (b.1.zmodZmodDef (c.t (b.core_arithmetic_eq_lem_236 f))) = WithZero.exp (c.E b.1 b.2) := by
      rw [b.2.sum_eq_zero_lem_206 core_arithmetic_ne_zero_lem_178, c.closed b hb1]
    have r : b.1.zmodZmodDef (x / c.t (b.core_arithmetic_eq_lem_236 f)) = b.1.zmodZmodDef x / b.1.zmodZmodDef (c.t (b.core_arithmetic_eq_lem_236 f)) := b.1.core_arithmetic_eq_lem_23342 (IsMatrixLinearLePred76 _ hb1) hu
    have v1 : b.2.1 (b.1.zmodZmodDef (x / c.t (b.core_arithmetic_eq_lem_236 f))) = 1 := by
      rw [r, map_div₀, ex, witt_subspace_prop_lem_328, div_self WithZero.exp_ne_zero]
    have matrix_norm_iff_lem : ¬ b.ring.valuation (x / c.t (b.core_arithmetic_eq_lem_236 f)) < 1 := fun l => by
      have := ((hB _).2.2.1 l).2
      rw [v1] at this
      exact lt_irrefl _ this
    exact le_antisymm ((b.ring.valuation_le_one_iff _).2 (matrix_linear_eq_lem_12938 mem)) (not_lt.1 matrix_norm_iff_lem)
  rcases matrix_linear_prop_lem_1800 b hb1 with e | e
  · exact .inl (key x₀ h₀ m₀ e)
  · exact .inr (key x₁ h₁ m₁ e)

theorem core_arithmetic_eq_lem_14086 (h : CoreArithmeticStruct258) (hW : ∀ q : ℚ, (q : K) ∈ W) {f f' : L} (hf : Transcendental K f)
    (hf' : Transcendental K f') (hl : ∀ U, WittSubspaceWeightNs2 W U → ¬ ConvexMeasureNs1152 K U f → f' ∈ core_arithmetic_eq_lem_236 W f U ∨ f'⁻¹ ∈ core_arithmetic_eq_lem_236 W f U)
    (core_arithmetic_eq_lem_15176 : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, ConvexMeasureNs1152 K V.V f') : tot_deg_sum_prod_exists_lem W f' = tot_deg_sum_prod_exists_lem W f := by
  ext V
  refine ⟨fun hV => ?_, core_arithmetic_eq_lem_15176 V⟩
  by_contra hn
  have matrix_linear_prop_lem_1382 := ((h.val_fld_5898 K L W hW f hf) V.V V.above).2.2.2.2.2.2.1 hn
  have nm : ∀ x ∈ core_arithmetic_eq_lem_236 W f V.V, ¬ ConvexMeasureNs1152 K V.V x := fun x hx h_step_hyp_62116 => by
    obtain ⟨a, -, ha⟩ := matrix_linear_prop_lem_1382 x hx
    exact not_le.2 ha (h_step_hyp_62116.2 a)
  rcases hl V.V V.above hn with e | e
  · exact nm _ e hV
  · have := (h.closure K L W hW f' hf').2.2.1
    exact nm _ e (show V ∈ tot_deg_sum_prod_exists_lem W f'⁻¹ by rw [this]; exact hV)

theorem core_arithmetic_eq_lem_14492 (h : CoreArithmeticStruct258) (hW : ∀ q : ℚ, (q : K) ∈ W) {f f' : L} (hf : Transcendental K f)
    (hf' : Transcendental K f') (hl : ∀ U, WittSubspaceWeightNs2 W U → ¬ ConvexMeasureNs1152 K U f → f' ∈ core_arithmetic_eq_lem_236 W f U ∨ f'⁻¹ ∈ core_arithmetic_eq_lem_236 W f U)
    {U U' : ValuationSubring L} (hU : WittSubspaceWeightNs2 W U) (hm : ¬ ConvexMeasureNs1152 K U f) (hU' : WittSubspaceWeightNs2 W U')
    (e : core_arithmetic_eq_lem_236 W f U = core_arithmetic_eq_lem_236 W f U') : core_arithmetic_eq_lem_236 W f' U = core_arithmetic_eq_lem_236 W f' U' :=
  (((h.val_fld_5898 K L W hW f hf) U hU).2.2.2.2.2.2.2.2 f' hf' (hl U hU hm)).2 U' hU' e

def transfer (h : CoreArithmeticStruct258) (hW : ∀ q : ℚ, (q : K) ∈ W) {f f' : L} {m : ℕ} {Q : Fin m → CoreArithmeticNs226 K L}
    (ν : ArtinGaloisNs3152 W f Q) (hf' : Transcendental K f') (hc : tot_deg_sum_prod_exists_lem W f' = tot_deg_sum_prod_exists_lem W f)
    (hl : ∀ U, WittSubspaceWeightNs2 W U → ¬ ConvexMeasureNs1152 K U f → f' ∈ core_arithmetic_eq_lem_236 W f U ∨ f'⁻¹ ∈ core_arithmetic_eq_lem_236 W f U) : ArtinGaloisNs3152 W f' Q where
  N := ν.N
  core_arithmetic_eq_lem_14220 := ν.core_arithmetic_eq_lem_14220
  tr := hf'
  on b hb := hc ▸ ν.on b hb
  prop_fld_576 j := hc ▸ ν.prop_fld_576 j
  pair b hb := by
    obtain ⟨b', hb', ne, e⟩ := ν.pair b hb
    exact ⟨b', hb', ne, core_arithmetic_eq_lem_14492 h hW ν.tr hf' hl (val_iff_lem_126 h hW b').1 ((val_iff_lem_126 h hW b').2 f).1
      (val_iff_lem_126 h hW b).1 e⟩
  off := ν.off
  inj := ν.inj
  centre j := core_arithmetic_eq_lem_14492 h hW ν.tr hf' hl (val_iff_lem_126 h hW _).1 ((val_iff_lem_126 h hW _).2 f).1
    ((h.basic K L W hW).2.2.2.2 (Q j)).1 (ν.centre j)
  count := by rw [hc]; exact ν.count

end Arithmetic2.CoreArithmeticNs50.CoreArithmeticNs1530
