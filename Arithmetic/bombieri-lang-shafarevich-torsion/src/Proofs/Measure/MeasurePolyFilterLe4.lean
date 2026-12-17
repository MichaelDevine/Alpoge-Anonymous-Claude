module

public import Proofs.Measure.MeasurePolyRingHomEq2
public import Proofs.Measure.MeasurePolyFilterEq2
public import Proofs.Measure.MeasureIntegrableIntegralLe10

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355 AuxStruct26 AuxStruct26.Sub
namespace aux_sym_10033.AuxNs6303

section h_step_50272
variable {L : Type*} [aux_sym_7861 L]

theorem aux_le_lem_6930 {f g k : L → ℝ} (aux_sym_1305 : f ⊥ = 0) (aux_sym_6713 : g ⊥ = 0) (aux_sym_5270 : k ⊥ = 0) (top : f ⊤ - g ⊤ = k ⊤)
    (le : ∀ S, f S - g S ≤ k S) {x : aux_sym_6440 L} (hx : (Set.range x.step).Finite) :
    aux_sym_6440.integralDef_6 f x - aux_sym_6440.integralDef_6 g x ≤ aux_sym_6440.integralDef_6 k x := by
  have hf := AuxNs6445.integrable_le_lem_6 aux_sym_1305 hx
  have hg := AuxNs6445.integrable_le_lem_6 aux_sym_6713 hx
  have hk := AuxNs6445.integrable_le_lem_6 aux_sym_5270 hx
  rw [AuxNs6445.integral_le_of_integrable_lem_4 hf, AuxNs6445.integral_le_of_integrable_lem_4 hg, AuxNs6445.integral_le_of_integrable_lem_4 hk, ← integral_sub hf hg]
  refine integral_mono (hf.sub hg) hk fun a => ?_
  dsimp only
  split_ifs <;> linarith [le (x.step a)]
end h_step_50272

variable {K : Type} [Field K] [Infinite K] {Λ : AuxNs1460 K} {M : aux_sym_3844.{0} K}

namespace AuxNs5311
variable {j : ℕ} {s : OnePoint K} {c : AuxNs66 M} {F : aux_sym_8690 Λ M →o M.Sub Unit} (hF : AuxNs5311 j s c F)
include hF

private theorem aux_le_lem_5731 (y : M.F) (i : ℕ) (𝔟 : AuxNs4727 M) (h : 𝔟.AuxNs586) :
    aux_sym_8690.aux_sym_281 s y (aux_sym_8690.gen Λ (j + i) 𝔟 h) - aux_sym_8690.aux_sym_281 s ((Λ.Q j)⁻¹ • c.z) (aux_sym_8690.gen Λ (j + i) 𝔟 h) ≤
      aux_sym_6129 (aux_sym_6440.aux_sym_294 (F (aux_sym_8690.gen Λ (j + i) 𝔟 h))) (c.aux_sym_10573.aux_sym_4638 y ⊞₂ (Λ.Q j)⁻¹ • c.z') := by
  have scale : ∀ w : M.F, ((Λ.q ^ i : ℕ) : ℝ≥0) • w = Λ.Q (j + i) • (Λ.Q j)⁻¹ • w := fun w => by
    have := (Λ.aux_lt_lem_1298 j).ne'
    rw [← mul_smul]
    congr 1
    simp only [AuxNs1460.Q, pow_add, Nat.cast_mul] at this ⊢
    rw [mul_right_comm, mul_inv_cancel₀ this, one_mul]
  have aux_sym_10573 : ∀ w, (c.smul (Λ.q ^ i)).aux_sym_10573.aux_sym_4638 w = c.aux_sym_10573.aux_sym_4638 w := fun w =>
    aux_sym_6440.ext (funext fun a => hF.aux_eq_lem_10215 i _)
  have count := 𝔟.aux_le_lem_9143 (aux_sym_8781 (Λ.aux_sym_196 (j + i) s)) (c.smul (Λ.q ^ i)) (Λ.Q (j + i) • y)
  rw [aux_sym_10573, nnreal_eq_lem_84, nnreal_eq_lem_22, scale, scale, aux_sym_3844.AuxStruct334.aux_sym_4638, aux_sym_6440.eq_of_nnreal_lem_495, ← aux_sym_7451, eq_of_nnreal_lem_359] at count
  rw [aux_sym_8690.aux_eq_lem_3269, aux_sym_8690.aux_eq_lem_3269, hF.gen, AuxNs4727.auxDef_6051, AuxNs4727.auxDef_6051, ← sub_div, div_le_iff₀' (NNReal.coe_pos.2 (Λ.aux_lt_lem_1298 _))]
  exact count

theorem aux_le_lem_1022 (y : M.F) (x : aux_sym_8690 Λ M) : aux_sym_8690.aux_sym_281 s y x - aux_sym_8690.aux_sym_281 s ((Λ.Q j)⁻¹ • c.z) x ≤
    aux_sym_6129 (aux_sym_6440.aux_sym_294 (F x)) (c.aux_sym_10573.aux_sym_4638 y ⊞₂ (Λ.Q j)⁻¹ • c.z') := by
  set z := (Λ.Q j)⁻¹ • c.z
  set w := c.aux_sym_10573.aux_sym_4638 y ⊞₂ (Λ.Q j)⁻¹ • c.z'
  refine sub_nonpos.1 (AuxStruct315.aux_le_lem_4960 (aux_mem_lem_540 j)
    (f := fun x => aux_sym_8690.aux_sym_281 s y x - aux_sym_8690.aux_sym_281 s z x - aux_sym_6129 (aux_sym_6440.aux_sym_294 (F x)) w) (fun x ε hε => ?_) ?_ x)
  · have pos : 0 < aux_sym_2804 y + aux_sym_2804 z + aux_sym_2804 w + 1 := by linarith [aux_sym_6881 y, aux_sym_6881 z, aux_sym_6881 w]
    refine ⟨(ε / (aux_sym_2804 y + aux_sym_2804 z + aux_sym_2804 w + 1)) ^ 2, by positivity, fun x' aux_sym_3679 => ?_⟩
    have root : √(AuxStruct315.aux_decl_247 x x') ≤ ε / (aux_sym_2804 y + aux_sym_2804 z + aux_sym_2804 w + 1) := Real.sqrt_le_iff.2 ⟨by positivity, aux_sym_3679.le⟩
    have h₁ := aux_sym_8690.aux_le_lem_2807 s y x x'
    have h₂ := aux_sym_8690.aux_le_lem_2807 s z x' x
    have h₃ := (abs_le.1 (aux_sym_6440.aux_le_lem_3639 (F x)                 (F x') w)).1
    have h₄ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt     (hF.aux_le_lem_9037 x x')) (aux_sym_6881 w)
    rw [AuxStruct315.aux_eq_lem_10867] at h₂
    rw [le_div_iff₀ pos] at root
    nlinarith [Real.sqrt_nonneg (AuxStruct315.aux_decl_247 x x')]
  · rintro _ ⟨i, 𝔟, h, rfl⟩
    exact sub_nonpos.2 (hF.aux_le_lem_5731 y i 𝔟 h)

theorem aux_le_lem_2807 (y : M.F) (ξ : AuxNs4528 Λ M) : AuxNs4528.aux_sym_281 s y ξ - AuxNs4528.aux_sym_281 s ((Λ.Q j)⁻¹ • c.z) ξ ≤
    aux_sym_6129 (c.aux_sym_10573.aux_sym_4638 y ⊞₂ (Λ.Q j)⁻¹ • c.z') (aux_sym_6440.aux_decl_211 F hF.val hF.top ξ) := by
  set z := (Λ.Q j)⁻¹ • c.z with hz
  set w := c.aux_sym_10573.aux_sym_4638 y ⊞₂ (Λ.Q j)⁻¹ • c.z' with hw
  have cont : ∀ u : M.F, Continuous (AuxNs4528.aux_sym_281 s u : AuxNs4528 Λ M → ℝ) := fun u =>
    (LipschitzWith.of_le_add_mul ⟨aux_sym_2804 u, aux_sym_6881 u⟩ fun ξ η =>
      sub_le_iff_le_add'.1 (AuxNs4528.dist_le_lem_65 ξ η s u)).continuous
  refine aux_sym_6440.aux_lem_30340.induction (P := fun ξ => AuxNs4528.aux_sym_281 s y ξ - AuxNs4528.aux_sym_281 s z ξ ≤
    aux_sym_6129 w (aux_sym_6440.aux_decl_211 F hF.val hF.top ξ)) (fun ξ hξ => ?_) (isClosed_le ((cont y).sub (cont z))
      (continuous_lem_125.comp (continuous_const.prodMk (aux_sym_6440.aux_lem_22837 F hF.val hF.top).continuous))) ξ
  have top : ∀ u : M.F, aux_sym_8690.aux_sym_281 s u (⊤ : aux_sym_8690 Λ M) = u.aux_sym_181 := fun u => by rw [← aux_sym_8690.aux_eq_lem_1504, aux_sym_8690.aux_eq_lem_1582, aux_sym_6440.aux_eq_lem_4633]
  have bot : ∀ u : M.F, aux_sym_8690.aux_sym_281 s u (⊥ : aux_sym_8690 Λ M) = 0 := fun u => by
    rw [← aux_sym_8690.aux_eq_lem_16445, aux_sym_8690.aux_eq_lem_1582, aux_sym_6440.aux_eq_zero_lem_892, aux_eq_zero_lem_1076]
  have aux_sym_5298 : y.aux_sym_181 = z.aux_sym_181 + w.aux_sym_181 := by
    have law : (c.aux_sym_10573.aux_sym_4638 y).aux_sym_181 = y.aux_sym_181 := by rw [aux_sym_6440.aux_sym_181, aux_sym_3844.AuxStruct334.aux_eq_lem_9047, aux_sym_6440.aux_sym_181]
    rw [hw, aux_sym_6440.aux_eq_lem_2289, (c.aux_sym_2786.smul _).aux_sym_181, law]
    ring
  have le := aux_le_lem_6930 (k := fun x => aux_sym_6129 (aux_sym_6440.aux_sym_294 (F x)) w) (bot y) (bot z)
    (by rw [hF.aux_decl_417, aux_sym_6440.aux_eq_zero_lem_892, aux_eq_zero_lem_1076]) (by rw [top, top, hF.top, aux_sym_6440.aux_eq_lem_4633, aux_sym_5298, add_sub_cancel_left])
    (hF.aux_le_lem_1022 y) hξ
  rw [aux_sym_876, aux_sym_6440.aux_eq_lem_15238]
  simpa only [AuxNs4528.aux_sym_281, aux_sym_6440.integralDef_6, aux_sym_6440.aux_sym_824, hF.top] using le
end AuxNs5311

end aux_sym_10033.AuxNs6303
end aux_sym_4249
