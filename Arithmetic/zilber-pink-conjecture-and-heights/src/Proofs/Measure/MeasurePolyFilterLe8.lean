module
public import Proofs.Measure.MeasurePolyMatrixEq19
public import Proofs.Measure.MeasurePolyFilterEq5
public import Proofs.Measure.MeasurableMeasureIntegrableLe44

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
  rw [AuxNs6445.integral_le_of_integrable_lem_4 hf, AuxNs6445.integral_le_of_integrable_lem_4 hg,
    AuxNs6445.integral_le_of_integrable_lem_4 hk, ← integral_sub hf hg]
  refine integral_mono (hf.sub hg) hk fun a => ?_
  have := le (x.step a)
  dsimp only
  split_ifs <;> linarith
end h_step_50272

variable {K : Type} [Field K] [Infinite K] {Λ : AuxNs1460 K} {M : aux_sym_3844.{0} K}

namespace AuxNs5311
variable {j : ℕ} {s : OnePoint K} {c : AuxNs66 M} {F : aux_sym_8690 Λ M →o M.Sub Unit} (hF : AuxNs5311 j s c F)
include hF

private theorem aux_le_lem_5731 (y : M.F) (i : ℕ) (𝔟 : AuxNs4727 M) (h : 𝔟.AuxNs586) :
    aux_sym_8690.aux_sym_281 s y (aux_sym_8690.gen Λ (j + i) 𝔟 h) - aux_sym_8690.aux_sym_281 s ((Λ.Q j)⁻¹ • c.z) (aux_sym_8690.gen Λ (j + i) 𝔟 h) ≤
      aux_sym_6129 (aux_sym_6440.aux_sym_294 (F (aux_sym_8690.gen Λ (j + i) 𝔟 h))) (c.aux_sym_10573.aux_sym_4638 y ⊞₂ (Λ.Q j)⁻¹ • c.z') := by
  have hQ : Λ.Q (j + i) = ((Λ.q ^ i : ℕ) : ℝ≥0) * Λ.Q j := by simp only [AuxNs1460.Q, pow_add]; push_cast; ring
  have aux_sym_9897 : ∀ u : M.F, Λ.Q (j + i) • (Λ.Q j)⁻¹ • u = ((Λ.q ^ i : ℕ) : ℝ≥0) • u := fun u => by
    rw [smul_smul, hQ, mul_assoc, mul_inv_cancel₀ (Λ.aux_lt_lem_1298 j).ne', mul_one]
  have hd : ∀ u : M.F, (c.smul (Λ.q ^ i)).aux_sym_10573.aux_sym_4638 u = c.aux_sym_10573.aux_sym_4638 u := fun u =>
    aux_sym_6440.ext (funext fun a => hF.aux_eq_lem_10215 i (u.step a))
  have key := AuxNs4727.aux_le_lem_9143 (aux_sym_8781 (Λ.aux_sym_196 (j + i) s)) 𝔟 (c.smul (Λ.q ^ i)) (Λ.Q (j + i) • y)
  rw [nnreal_eq_lem_84, ← aux_sym_9897, nnreal_eq_lem_22, ← aux_sym_9897, hd, aux_sym_3844.AuxStruct334.eq_of_nnreal_lem_300, ← aux_sym_7451, eq_of_nnreal_lem_359] at key
  rw [aux_sym_8690.aux_eq_lem_3269, aux_sym_8690.aux_eq_lem_3269, AuxNs4727.auxDef_6051, AuxNs4727.auxDef_6051, hF.gen i 𝔟 h, ← sub_div,
    div_le_iff₀ (by exact_mod_cast Λ.aux_lt_lem_1298 (j + i)), aux_decl_576, mul_comm]
  exact key

theorem aux_le_lem_1022 (y : M.F) (x : aux_sym_8690 Λ M) : aux_sym_8690.aux_sym_281 s y x - aux_sym_8690.aux_sym_281 s ((Λ.Q j)⁻¹ • c.z) x ≤
    aux_sym_6129 (aux_sym_6440.aux_sym_294 (F x)) (c.aux_sym_10573.aux_sym_4638 y ⊞₂ (Λ.Q j)⁻¹ • c.z') := by
  set z := (Λ.Q j)⁻¹ • c.z with hz
  set w := c.aux_sym_10573.aux_sym_4638 y ⊞₂ (Λ.Q j)⁻¹ • c.z' with hw
  set C := aux_sym_2804 y + aux_sym_2804 z + aux_sym_2804 w
  have hC : 0 ≤ C := by have := aux_sym_6881 y; have := aux_sym_6881 z; have := aux_sym_6881 w; linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨b, ⟨i, 𝔟, h, rfl⟩, hb⟩ := aux_mem_lem_540 j x ((ε / (C + 1)) ^ 2) (by positivity)
  set t := √(AuxStruct315.aux_decl_247 x (aux_sym_8690.gen Λ (j + i) 𝔟 h))
  have ht : t ≤ ε / (C + 1) := by
    simpa [Real.sqrt_sq (by positivity : 0 ≤ ε / (C + 1))] using Real.sqrt_le_sqrt hb.le
  have h1 := aux_sym_8690.aux_le_lem_2807 s y x (aux_sym_8690.gen Λ (j + i) 𝔟 h)
  have h2 := aux_sym_8690.aux_le_lem_2807 s z (aux_sym_8690.gen Λ (j + i) 𝔟 h) x
  have h3 := aux_le_lem_5731 hF y i 𝔟 h
  rw [← hz, ← hw] at h3
  have h4 := (abs_le.1 (aux_sym_6440.aux_le_lem_3639 (F (aux_sym_8690.gen Λ (j + i) 𝔟 h)) (F x) w)).2
  have h5 : √(AuxStruct315.aux_decl_247 (F (aux_sym_8690.gen Λ (j + i) 𝔟 h)) (F x)) ≤ t := by
    exact (Real.sqrt_le_sqrt (hF.aux_le_lem_9037 _ _)).trans_eq (by rw [AuxStruct315.aux_eq_lem_10867])
  rw [AuxStruct315.aux_eq_lem_10867] at h2
  have aux_sym_10106 := mul_le_mul_of_nonneg_left h5 (aux_sym_6881 w)
  have h7 : C * t ≤ ε := by
    calc C * t ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left ht hC
      _ ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  nlinarith

theorem aux_le_lem_2807 (y : M.F) (ξ : AuxNs4528 Λ M) : AuxNs4528.aux_sym_281 s y ξ - AuxNs4528.aux_sym_281 s ((Λ.Q j)⁻¹ • c.z) ξ ≤
    aux_sym_6129 (c.aux_sym_10573.aux_sym_4638 y ⊞₂ (Λ.Q j)⁻¹ • c.z') (aux_sym_6440.aux_decl_211 F hF.val hF.top ξ) := by
  set z := (Λ.Q j)⁻¹ • c.z
  set w := c.aux_sym_10573.aux_sym_4638 y ⊞₂ (Λ.Q j)⁻¹ • c.z'
  have h_step_52807 : ∀ u : M.F, aux_sym_8690.aux_sym_281 s u (⊥ : aux_sym_8690 Λ M) = 0 := fun u => by
    rw [← aux_sym_8690.aux_eq_lem_16445 (Λ := Λ), aux_sym_8690.aux_eq_lem_1582, aux_sym_6440.aux_eq_zero_lem_892, aux_eq_zero_lem_1076]
  have ctop : ∀ u : M.F, aux_sym_8690.aux_sym_281 s u (⊤ : aux_sym_8690 Λ M) = u.aux_sym_181 := fun u => by
    rw [← aux_sym_8690.aux_eq_lem_1504 (Λ := Λ), aux_sym_8690.aux_eq_lem_1582, aux_sym_6440.aux_eq_lem_4633]
  have cont : ∀ u : M.F, Continuous fun η : AuxNs4528 Λ M => AuxNs4528.aux_sym_281 s u η := fun u =>
    (LipschitzWith.of_le_add_mul' (aux_sym_2804 u) fun η η' => by
      linarith [AuxNs4528.dist_le_lem_65 η η' s u]).continuous
  have aux_sym_446 : IsClosed {η : AuxNs4528 Λ M | AuxNs4528.aux_sym_281 s y η - AuxNs4528.aux_sym_281 s z η ≤ aux_sym_6129 w (aux_sym_6440.aux_decl_211 F hF.val hF.top η)} :=
    isClosed_le ((cont y).sub (cont z))
      (continuous_lem_125.comp (continuous_const.prodMk (aux_sym_6440.aux_lem_22837 F hF.val hF.top).continuous))
  refine aux_sym_446.closure_subset_iff.2 (fun η hη => ?_) (aux_sym_6440.aux_lem_30340 ξ)
  have e : aux_sym_6129 w (aux_sym_6440.aux_decl_211 F hF.val hF.top η) = aux_sym_6440.integralDef_6 (fun x => aux_sym_6129 (aux_sym_6440.aux_sym_294 (F x)) w) η := by
    rw [aux_sym_876, aux_sym_6440.aux_eq_lem_15238]; simp only [aux_sym_6440.integralDef_6, aux_sym_6440.aux_sym_824, hF.top]
  simp only [Set.mem_ofPred_eq, AuxNs4528.aux_sym_281, e]
  refine aux_le_lem_6930 (h_step_52807 y) (h_step_52807 z) (by rw [hF.aux_decl_417, aux_sym_6440.aux_eq_zero_lem_892, aux_eq_zero_lem_1076]) ?_ (hF.aux_le_lem_1022 y) hη
  rw [ctop, ctop, hF.top, aux_sym_6440.aux_eq_lem_4633, aux_sym_6440.aux_eq_lem_2289, aux_sym_3844.AuxStruct334.aux_eq_lem_485, aux_sym_6440.aux_sym_1080, aux_sym_6440.aux_sym_1080,
    c.aux_sym_2786.aux_sym_181]
  ring
end AuxNs5311

end aux_sym_10033.AuxNs6303
end aux_sym_4249
