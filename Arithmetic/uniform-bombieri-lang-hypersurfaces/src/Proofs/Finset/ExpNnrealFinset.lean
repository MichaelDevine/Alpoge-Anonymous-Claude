import Proofs.General.LogNnrealCardDefs
import Proofs.General.CardLe6

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs124

variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ}

private theorem aux_lem_19299 (hM : zmodDef_97) (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → auxDef_263}
    {p p' m : ℝ} (h : AuxStruct302 S Z p m) (hp : p ≤ p') : AuxStruct302 S Z p' m := by
  obtain ⟨B, hB, hW⟩ := h
  refine ⟨B, hB, fun P hP h_step_55255 => ?_⟩
  obtain ⟨E, hE⟩ := hW P hP h_step_55255
  exact ⟨E, hM _ Z E p p' hE hp⟩

private theorem aux_lem_1912 (h_step_54861 : zmodDef_23) (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → auxDef_263}
    {p m : ℝ} (h : AuxStruct302 S Z p m) (hL : ∀ α, Loc (Z α)) (g : aux_sym_4202) : AuxStruct302 S (auxDef_1178 g Z) p m := by
  obtain ⟨B, hB, hW⟩ := h
  refine ⟨B, hB, fun P hP h_step_55255 => ?_⟩
  obtain ⟨E, hE⟩ := hW P hP h_step_55255
  exact ⟨_, h_step_54861 _ Z E p hE hL g⟩

private theorem aux_lem_8172 (hO : zmodDef_196) (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ] {Z Z' : σ → auxDef_263}
    {p m π : ℝ} (h : AuxStruct302 S Z p m) (aux_sym_5944 : aux_sym_10349 Z Z' π) : AuxStruct302 S Z' (p + π) m := by
  obtain ⟨B, hB, hW⟩ := h
  refine ⟨B, hB, fun P hP h_step_55255 => ?_⟩
  obtain ⟨E, hE⟩ := hW P hP h_step_55255
  exact ⟨E, hO _ Z Z' E p π hE aux_sym_5944⟩

theorem aux_lem_16933 : auxDef_4787 := by
  intro aux_sym_8572 A d n K hK σ _ _ Z Z' z g hC hz hcard
  obtain ⟨h_step_45528, -⟩ := aux_sym_8572.rep
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, aux_sym_5603, h_step_54861, -, -, -, -, -, -, h_step_30786, -, -, -, -⟩ := aux_sym_8572.var
  have hsum : ∑ α, 2 * Real.exp (n * K.S.aux_sym_8911 - z α) ≤ K.π := by
    calc ∑ α, 2 * Real.exp (n * K.S.aux_sym_8911 - z α) ≤ ∑ _α : σ, 2 * Real.exp (n * K.S.aux_sym_8911 - K.aux_sym_10236) :=
          Finset.sum_le_sum fun α _ => by
            have := hz α
            gcongr
      _ = (Fintype.card σ : ℝ) * (2 * Real.exp (n * K.S.aux_sym_8911 - K.aux_sym_10236)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K.Q : ℝ) ^ 15 * (2 * Real.exp (n * K.S.aux_sym_8911 - K.aux_sym_10236)) := by
          have hc : (Fintype.card σ : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast hcard
          have := Real.exp_pos (n * K.S.aux_sym_8911 - K.aux_sym_10236)
          gcongr
      _ = 2 * (K.Q : ℝ) ^ 15 * Real.exp (n * K.S.aux_sym_8911 - K.aux_sym_10236) := by ring
      _ ≤ (K.Q : ℝ) ^ 60 * Real.exp (n * K.S.aux_sym_8911 - K.aux_sym_10236) := by
          have h₁ := hK.aux_le_lem_2126 (i := 15) (j := 60) (by norm_num)
          have h₂ := hK.aux_lt_lem_883 15
          have h₃ := Real.exp_pos (n * K.S.aux_sym_8911 - K.aux_sym_10236)
          gcongr
          linarith
      _ ≤ K.π := hK.aux_sym_10912.2.2
  have hπ := hK.aux_sym_10912.1
  have h₀ := h_step_45528 K.S Z z 0 hC
  have h₁ : AuxStruct302 K.S Z K.π 0 := aux_lem_19299 h_step_30786 K.S h₀ (by linarith)
  refine ⟨h₁, aux_lem_19299 h_step_30786 K.S h₁ (by linarith), fun hZ' => ?_⟩
  exact aux_lem_19299 h_step_30786 K.S (aux_lem_8172 aux_sym_5603 K.S (aux_lem_1912 h_step_54861 K.S h₁ hC.1 g) hZ') (by linarith)

end aux_sym_5167.E.AuxStruct286
