module

public import Proofs.Measure.MeasureFilterDist27

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs4126
open aux_sym_10020
variable {K : Type} [Field K] [Infinite K] {W : AuxStruct53 K} [W.IsDense] {L : AuxNs2646 W.M W.mass}
  {ι Γ Δ : Type} [Fintype ι] [Nonempty ι] [Fintype Γ] {ν : ι → K} {E : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ}


private theorem aux_le_lem_2177 {ϑ P d B : ℝ} (hP : 0 ≤ P) (aux_sym_4395 : 1 ≤ ϑ * P) (hd : 0 ≤ d)
    (h : ϑ * d ≤ B) : d ≤ B * P :=
  (le_mul_of_one_le_right hd aux_sym_4395).trans (by nlinarith)
private theorem aux_le_lem_6602 {a b m : ℝ} (hm : 0 ≤ m) (ha : a ^ 2 ≤ 8 * m + 20)
    (hb : b ^ 2 ≤ 12 * m + 1) : (a + b + 3) ^ 2 ≤ 100 * (m + 1) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - 3), sq_nonneg (b - 3)]
theorem dist_le_lem_259 {π P τ ϑ R m : ℝ} {N : ℕ} {x aux_sym_10735 z : ι → W.M.F} {x₀ : W.M.F} {c₀ : K}
    {χ h_step_30717 ξ : aux_sym_6440 L.S} (hν : AuxNs96 ν π) (hπ : 0 ≤ π) (hP : 1 ≤ P) (aux_sym_4395 : 1 ≤ ϑ * P) (h_step_33053 : R ≤ P)
    (hτ : P * τ ≤ 1 / 20) (hN : 0 < N) (hκ : P ^ 2 ≤ N * τ ^ 2)
    (hε : 16 * π * N ^ 2 * P ^ 4 ≤ τ ^ 2) (hE : AuxNs2909 E) (hi : Indep E Z)
    (hx : ∀ i, AuxNs3846 (x i) ∧ aux_sym_34 E (x i) ∧ aux_sym_740 (aux_sym_10735 i) R ∧ dist (aux_sym_10735 i) (x i) ≤ τ) (n₀ : AuxNs3846 x₀)
    (f₀ : aux_sym_34 E x₀) (hz : ∀ i, aux_sym_34 Z (z i) ∧ aux_sym_740 (z i) R ∧ aux_sym_2804 (z i) ≤ m) (hχ : aux_sym_740 χ R)
    (fin : L.integralEnnrealNnrealDef χ ≠ ∞) (h_step_53737 : ϑ * (L.integralEnnrealNnrealDef χ).toReal ≤ 1)
    (aux_sym_3679 : ∀ i, dist (L.aux_sym_7362 (ν i) χ) (x i) ≤ 3) (aux_sym_8290 : dist (L.aux_sym_7362 c₀ χ) x₀ ≤ 3)
    (h₀ : L.AuxNs83 ν ϑ z h_step_30717) (r₀ : aux_sym_740 h_step_30717 R)
    (h_step_10094 : ∀ c, aux_sym_34 Z (L.aux_sym_7362 c h_step_30717)) (h : L.AuxNs83 ν ϑ (fun i => aux_sym_10735 i ⊞₂ z i) ξ)
    (r : aux_sym_740 ξ (2 * R)) :
    dist (L.aux_sym_7362 c₀ ξ) (x₀ ⊞₂ L.aux_sym_7362 c₀ h_step_30717) ^ 2 ≤ 100 * (m + 1) := by
  have hP₀ : 0 < P := by linarith
  have h_step_46397 : 0 ≤ ϑ := by by_contra! c; nlinarith
  have hR : 0 ≤ R := hχ.aux_le_lem_111 L.fld_826
  have h_step_13602 : 0 ≤ τ := dist_nonneg.trans (hx (Classical.arbitrary ι)).2.2.2
  have hm : 0 ≤ m := (aux_sym_6881 _).trans (hz (Classical.arbitrary ι)).2.2
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hτ₁ : τ ≤ 1 / 20 := by linarith [le_mul_of_one_le_left h_step_13602 hP]
  have nz : ∀ i, aux_sym_2804 (z i) ≤ P := fun i => (((hz i).2.1.aux_sym_9458 W.mass).1).trans h_step_33053
  have hA : ∀ i, aux_sym_2804 (aux_sym_10735 i ⊞₂ z i) ≤ 2 * P := fun i => (aux_le_lem_3726 _ _).trans <| by
    linarith [(((hx i).2.2.1.aux_sym_9458 W.mass).1).trans h_step_33053, nz i]
  have h_step_31668 := aux_le_lem_2177 hP₀.le aux_sym_4395 ENNReal.toReal_nonneg h_step_53737
  have d₀ := aux_le_lem_2177 hP₀.le aux_sym_4395 ENNReal.toReal_nonneg (aux_le_lem_67 h₀ h_step_46397 nz).2
  have d := aux_le_lem_2177 hP₀.le aux_sym_4395 ENNReal.toReal_nonneg (aux_le_lem_67 h h_step_46397 hA).2
  have h_step_7402 : 2 * R ≤ 2 * P := by linarith
  have hε' : 2 * (π * (2 * R * ((L.integralEnnrealNnrealDef χ).toReal + (L.integralEnnrealNnrealDef h_step_30717).toReal))) ≤ τ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul h_step_7402 (add_le_add h_step_31668 d₀) (by positivity)
      (by positivity)) hπ,
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP (by norm_num : 2 ≤ 4)) hπ,
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hN₁ (n := 2)) :
        P ^ 4 ≤ N ^ 2 * P ^ 4) hπ, mul_nonneg hπ (sq_nonneg ((N : ℝ) * P ^ 2))]
  have aux_sym_6833 : ∀ i, dist (aux_sym_10735 i) (L.aux_sym_7362 (ν i) χ) ≤ 3 + τ := fun i => by
    linarith [dist_triangle (aux_sym_10735 i) (x i) (L.aux_sym_7362 (ν i) χ), (hx i).2.2.2,
      dist_comm (x i) (L.aux_sym_7362 (ν i) χ), aux_sym_3679 i]
  have up := aux_sym_325 hν h_step_46397 hR (by linarith) (fun i => (hz i).2.2) hχ fin aux_sym_6833 h₀ r₀ h_step_13602 hε'
  have hκ' : (2 * P + τ) ^ 2 / N ≤ (3 * τ) ^ 2 := by
    rw [div_le_iff₀ (by exact_mod_cast hN)]
    linarith [pow_le_pow_left₀ (by linarith) (by linarith : 2 * P + τ ≤ 3 * P) 2]
  obtain ⟨ζ, h_step_36337, low⟩ := aux_sym_277 L hν hπ h_step_46397 (by linarith) hE hi (fun i => ⟨(hx i).1, (hx i).2.1,
    (hx i).2.2.2⟩) (fun i => (hz i).1) hA h r hN (by linarith) hκ' h_step_13602 <| by
      linarith [mul_le_mul_of_nonneg_left (mul_le_mul h_step_7402 d ENNReal.toReal_nonneg (by positivity))
        (mul_nonneg (mul_nonneg (by norm_num) hπ) (sq_nonneg (N : ℝ)) : 0 ≤ 4 * π * N ^ 2)]
  have hτ₂ := mul_le_mul_of_nonneg_left hτ₁ h_step_13602
  have aux_sym_3399 : dist (χ ⊞₂ h_step_30717) ξ ^ 2 ≤ 8 * m + 20 := by
    linarith [sq_nonneg (dist ζ h_step_30717), h.2 _ (aux_le_lem_10511 hχ r₀ fin h₀.1).1, h₀.2 ζ h_step_36337,
      mul_le_mul_of_nonneg_left hτ₁ hm]
  have a := pow_le_pow_left₀ dist_nonneg ((L.dist_le_lem_216 c₀ ξ (χ ⊞₂ h_step_30717)).trans_eq (dist_comm _ _)) 2
  have aux_sym_8686 : ∀ {y u : W.M.F}, AuxNs3846 y → aux_sym_34 E y → aux_sym_34 Z u → aux_sym_6129 u y = 0 := fun hy aux_sym_10730 aux_sym_4002 => by
    rw [aux_sym_876]
    simpa using (dist_eq_lem_155 hi hy (fun p _ => (aux_eq_zero_lem_1076 p).le) (by simpa using hy) aux_sym_10730
      (aux_lem_5172 E).1.zero (aux_lem_5172 Z).1.zero aux_sym_4002).2.1
  have b := dist_le_lem_68 hν hR hχ fin r₀ h₀.1 (aux_le_lem_8736 h₀ h_step_46397 fun i => (hz i).2.2) aux_sym_3679 aux_sym_8290
    (fun i => aux_sym_8686 (hx i).1 (hx i).2.1 (h_step_10094 _)) (aux_sym_8686 n₀ f₀ (h_step_10094 _)) hε'
  have c := dist_lem_19 (L.aux_sym_7362 c₀ χ) (L.aux_sym_7362 c₀ h_step_30717) x₀ (L.aux_sym_7362 c₀ h_step_30717)
  rw [dist_self, add_zero] at c
  have aux_sym_9805 := dist_triangle4 (L.aux_sym_7362 c₀ ξ) (L.aux_sym_7362 c₀ (χ ⊞₂ h_step_30717)) (L.aux_sym_7362 c₀ χ ⊞₂ L.aux_sym_7362 c₀ h_step_30717)
    (x₀ ⊞₂ L.aux_sym_7362 c₀ h_step_30717)
  exact (pow_le_pow_left₀ dist_nonneg (by linarith) 2).trans (aux_le_lem_6602 hm (a.trans aux_sym_3399)
    (b.trans (by linarith)))
end aux_sym_4249.aux_sym_1256.AuxNs4126
