module

public import Proofs.Measure.MeasureFilterDist7

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs4126
open aux_sym_10020

variable {K : Type} [Field K] [Infinite K] {W : AuxStruct53 K} [W.IsDense] {L : AuxNs2646 W.M W.mass}
  {ι Γ Δ : Type} [Fintype ι] [Nonempty ι] [Fintype Γ] {ν : ι → K} {E : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ}

private theorem aux_le_lem_2177 {ϑ P d B : ℝ} (hP : 0 ≤ P) (aux_sym_4395 : 1 ≤ ϑ * P) (hd : 0 ≤ d) (h : ϑ * d ≤ B) :
    d ≤ B * P := by nlinarith [mul_le_mul_of_nonneg_right h hP, mul_le_mul_of_nonneg_right aux_sym_4395 hd]

private theorem aux_le_lem_6602 {a b m : ℝ} (hm : 0 ≤ m) (ha : a ^ 2 ≤ 8 * m + 20) (hb : b ^ 2 ≤ 12 * m + 1) :
    (a + b + 3) ^ 2 ≤ 100 * (m + 1) := by nlinarith [sq_nonneg (a - b), sq_nonneg (a - 3), sq_nonneg (b - 3)]

theorem dist_le_lem_259 {π P τ ϑ R m : ℝ} {N : ℕ} {x aux_sym_10735 z : ι → W.M.F} {x₀ : W.M.F} {c₀ : K} {χ h_step_30717 ξ : aux_sym_6440 L.S}
    (hν : AuxNs96 ν π) (hπ : 0 ≤ π) (hP : 1 ≤ P) (aux_sym_4395 : 1 ≤ ϑ * P) (h_step_33053 : R ≤ P) (hτ : P * τ ≤ 1 / 20) (hN : 0 < N)
    (hκ : P ^ 2 ≤ N * τ ^ 2) (hε : 16 * π * N ^ 2 * P ^ 4 ≤ τ ^ 2) (hE : AuxNs2909 E) (hi : Indep E Z)
    (hx : ∀ i, AuxNs3846 (x i) ∧ aux_sym_34 E (x i) ∧ aux_sym_740 (aux_sym_10735 i) R ∧ dist (aux_sym_10735 i) (x i) ≤ τ) (n₀ : AuxNs3846 x₀) (f₀ : aux_sym_34 E x₀)
    (hz : ∀ i, aux_sym_34 Z (z i) ∧ aux_sym_740 (z i) R ∧ aux_sym_2804 (z i) ≤ m) (hχ : aux_sym_740 χ R) (fin : L.integralEnnrealNnrealDef χ ≠ ∞)
    (h_step_53737 : ϑ * (L.integralEnnrealNnrealDef χ).toReal ≤ 1) (aux_sym_3679 : ∀ i, dist (L.aux_sym_7362 (ν i) χ) (x i) ≤ 3) (aux_sym_8290 : dist (L.aux_sym_7362 c₀ χ) x₀ ≤ 3)
    (h₀ : L.AuxNs83 ν ϑ z h_step_30717) (r₀ : aux_sym_740 h_step_30717 R) (h_step_10094 : ∀ c, aux_sym_34 Z (L.aux_sym_7362 c h_step_30717))
    (h : L.AuxNs83 ν ϑ (fun i => aux_sym_10735 i ⊞₂ z i) ξ) (r : aux_sym_740 ξ (2 * R)) :
    dist (L.aux_sym_7362 c₀ ξ) (x₀ ⊞₂ L.aux_sym_7362 c₀ h_step_30717) ^ 2 ≤ 100 * (m + 1) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hP₀ : 0 ≤ P := by linarith
  have h_step_46397 : 0 ≤ ϑ := by nlinarith
  have h_step_13602 : 0 ≤ τ := dist_nonneg.trans (hx i₀).2.2.2
  have hτ₁ : τ ≤ 1 / 20 := by nlinarith
  have hm : 0 ≤ m := (aux_sym_6881 _).trans (hz i₀).2.2
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have aux_sym_9791 : ∀ i, aux_sym_2804 (z i) ≤ P := fun i => ((hz i).2.1.aux_sym_9458 W.mass).1.trans h_step_33053
  have hR : 0 ≤ R := (aux_sym_6881 _).trans ((hz i₀).2.1.aux_sym_9458 W.mass).1
  have h_step_45147 : ∀ i, aux_sym_2804 (aux_sym_10735 i ⊞₂ z i) ≤ 2 * P := fun i => by
    linarith [aux_le_lem_3726 (aux_sym_10735 i) (z i), ((hx i).2.2.1.aux_sym_9458 W.mass).1, aux_sym_9791 i]
  have h_step_31668 := aux_le_lem_2177 hP₀ aux_sym_4395 ENNReal.toReal_nonneg h_step_53737
  have d₀ := aux_le_lem_2177 hP₀ aux_sym_4395 ENNReal.toReal_nonneg (aux_le_lem_67 h₀ h_step_46397 aux_sym_9791).2
  have d := aux_le_lem_2177 hP₀ aux_sym_4395 ENNReal.toReal_nonneg (aux_le_lem_67 h h_step_46397 h_step_45147).2
  have drop : 2 * (π * (2 * R * ((L.integralEnnrealNnrealDef χ).toReal + (L.integralEnnrealNnrealDef h_step_30717).toReal))) ≤ (1 / 2) ^ 2 :=
    calc _ ≤ 2 * (π * (2 * P * (P ^ 3 + P ^ 3))) := by
          have : P ≤ P ^ 3 := le_self_pow₀ hP (by norm_num)
          gcongr <;> nlinarith
      _ ≤ 16 * π * 1 ^ 2 * P ^ 4 := by nlinarith [show 0 ≤ π * P ^ 4 by positivity]
      _ ≤ 16 * π * N ^ 2 * P ^ 4 := by gcongr
      _ ≤ (1 / 2) ^ 2 := by nlinarith
  have up := aux_sym_325 (β := 7 / 2) hν h_step_46397 hR (by norm_num) (fun i => (hz i).2.2) hχ fin (x := aux_sym_10735) (fun i => by
    linarith [dist_triangle_right (aux_sym_10735 i) (L.aux_sym_7362 (ν i) χ) (x i), (hx i).2.2.2, aux_sym_3679 i]) h₀ r₀ (by norm_num) drop
  obtain ⟨ζ, h_step_36337, low⟩ := aux_sym_277 L (κ := 3 * τ) (ε := τ) hν hπ h_step_46397 (by linarith) hE hi
    (fun i => ⟨(hx i).1, (hx i).2.1, (hx i).2.2.2⟩) (fun i => (hz i).1) h_step_45147 h r hN (by positivity)
    (by rw [div_le_iff₀ (by positivity)]; nlinarith) h_step_13602 <|
    calc _ ≤ 4 * π * N ^ 2 * (2 * P) * ((2 * P) ^ 2 / 2 * P) := by gcongr
      _ = 16 * π * N ^ 2 * P ^ 4 := by ring
      _ ≤ τ ^ 2 := hε
  have close : dist (χ ⊞₂ h_step_30717) ξ ^ 2 ≤ 8 * m + 20 := by
    have h₁ := h.2 _ (aux_le_lem_10511 hχ r₀ fin h₀.1).1
    have h₂ := h₀.2 ζ h_step_36337
    nlinarith [sq_nonneg (dist ζ h_step_30717)]
  have fib := dist_le_lem_68 hν hR hχ fin r₀ h₀.1 (aux_le_lem_8736 h₀ h_step_46397 fun i => (hz i).2.2) aux_sym_3679 aux_sym_8290
    (fun i => (aux_sym_876 _ _).trans (aux_eq_zero_lem_338 hi (hx i).1 (hx i).2.1 (h_step_10094 _)))
    ((aux_sym_876 _ _).trans (aux_eq_zero_lem_338 hi n₀ f₀ (h_step_10094 _))) drop
  refine le_trans (pow_le_pow_left₀ dist_nonneg ?_ 2) (aux_le_lem_6602 hm close (fib.trans (by linarith)))
  have last : dist (L.aux_sym_7362 c₀ χ ⊞₂ L.aux_sym_7362 c₀ h_step_30717) (x₀ ⊞₂ L.aux_sym_7362 c₀ h_step_30717) ≤ 3 :=
    (dist_lem_19 _ _ _ _).trans (by simpa using aux_sym_8290)
  linarith [dist_triangle4 (L.aux_sym_7362 c₀ ξ) (L.aux_sym_7362 c₀ (χ ⊞₂ h_step_30717)) (L.aux_sym_7362 c₀ χ ⊞₂ L.aux_sym_7362 c₀ h_step_30717) (x₀ ⊞₂ L.aux_sym_7362 c₀ h_step_30717),
    L.dist_le_lem_216 c₀ ξ (χ ⊞₂ h_step_30717), dist_comm ξ (χ ⊞₂ h_step_30717)]

end aux_sym_4249.aux_sym_1256.AuxNs4126
