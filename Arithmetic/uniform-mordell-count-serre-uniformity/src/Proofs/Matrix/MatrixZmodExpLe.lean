import Proofs.General.AuxLemmas296

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.aux_sym_96.aux_sym_8188.AuxStruct302
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E aux_sym_5167.E.aux_sym_96

theorem exp_le_lem_70 (n : ℕ) {aux_sym_8911 : ℝ} (P : Nat.Primes) (h : Real.log (P : ℕ) ≤ aux_sym_8911) :
    ((P : ℕ) : ℝ) ^ n ≤ Real.exp (n * aux_sym_8911) := by
  have hp : (0 : ℝ) < (P : ℕ) := by exact_mod_cast P.2.pos
  have h1 : ((P : ℕ) : ℝ) ≤ Real.exp aux_sym_8911 := by
    rw [← Real.exp_log hp]; exact Real.exp_le_exp.mpr h
  calc ((P : ℕ) : ℝ) ^ n ≤ Real.exp aux_sym_8911 ^ n := pow_le_pow_left₀ hp.le h1 n
    _ = Real.exp (n * aux_sym_8911) := by rw [← Real.exp_nat_mul]

theorem aux_lem_17307 : auxDef_5820 := by
  intro hV _
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_11635, h_step_9502, -, -, -, -, -, -, -, -, -, h_step_30786, -, -, -, -⟩ := hV
  intro A d n S σ _ _ Z z π hC
  unfold AuxStruct302
  refine ⟨∅, by simp, fun P hP _ => ?_⟩
  have hq : ∀ α : σ, 1 ≤ (fun _ : σ => (P : ℕ) ^ n) α := fun _ => Nat.one_le_pow _ _ P.2.pos
  have hR := h_step_11635 Z z π hC _ hq
  obtain ⟨E, hE⟩ := h_step_9502 ((P : ℕ) ^ n) Z _ hC.1 hR
  refine ⟨E, h_step_30786 _ Z E _ _ hE ?_⟩
  beta_reduce
  gcongr with α
  split_ifs
  · positivity
  · rw [Real.exp_sub, ← mul_div_assoc]
    gcongr
    push_cast
    exact exp_le_lem_70 n P (S.hP P hP).2

theorem aux_lem_23828 : auxDef_10297 := by
  intro hV hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_1034, -, -, -, -, -, -, -, -, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, h_step_24407, h_step_5088, -, -, -, -, h_step_22190, -, -, -⟩ := hW
  intro A d n S σ _ _ Z p m α γ β χ T hF hαγ hβ hT
  unfold AuxStruct302 at hF ⊢
  refine h_step_24407 S _ _ _ _ (h_step_5088 S _ _ _ _ hF (h_step_22190 S β T hβ hT)) le_rfl ?_
  rintro P - ⟨⟨E, hE⟩, -, hu⟩
  exact ⟨_, h_step_1034 _ Z E p α γ β χ hE hαγ hu⟩

theorem aux_lem_3593 : auxDef_3746 := by
  intro hV hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_40869, -, -, -, -, -, -, -, -, -, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, h_step_24407, h_step_5088, -, -, -, -, -, -, -, -⟩ := hW
  intro A d n S σ _ _ τ _ _ Z p m m' M hF hM
  unfold AuxStruct302 at hF ⊢
  refine h_step_24407 S _ _ _ _ (h_step_5088 S _ _ _ _ hF hM) le_rfl ?_
  rintro P - ⟨⟨E, hE⟩, hs⟩
  refine ⟨_, h_step_40869 _ Z E p _ (M.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n))).mulVecLin.toAddMonoidHom hE (by exact hs) ?_⟩
  intro ω
  funext β
  simp [Matrix.mulVec, dotProduct]

end aux_sym_5167.E.aux_sym_96.aux_sym_8188.AuxStruct302
