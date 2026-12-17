module
public import Proofs.Matrix.MatrixZmodPrime46
public import Proofs.Measure.MeasureIntegrableIntegral115
public import Proofs.Measure.MeasureIntegralMatrixEq8
public import Proofs.Measure.MeasureLinIndepZmodEq3
public import Proofs.Measure.MeasureFilterDistEq13

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone.AuxNs933
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W}

def zmodNnrealFinsetDef_11 (D : AuxNs413 W) (n : ℕ) (a c : ℕ → ℝ → ℝ≥0) (E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    W.M.F :=
  aux_sym_4518 (Finset.range n) (fun i => D.aux_sym_2265 (aux_sym_9833.aux_sym_23 p (a i)) (aux_sym_4010 (aux_sym_1611 p i ∘ E₁) (aux_sym_1611 p i ∘ E₂) v)) ⊞₂
    aux_sym_4518 (Finset.range n) fun i => D.aux_sym_2265 (aux_sym_9833.aux_sym_23 p (c i)) (aux_sym_8286 (aux_sym_1611 p i ∘ E₁) (aux_sym_1611 p i ∘ E₂) v)

theorem aux_lem_31717 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (i : ℕ) : aux_sym_5666 p (aux_sym_9833.aux_sym_23 p (a i)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  refine ⟨(hm i).indicator measurableSet_Ioo, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  unfold aux_sym_9833.aux_sym_23
  by_cases h : μ ∈ aux_decl_165 p
  · rw [Set.indicator_of_mem h]; exact hB i μ
  · rw [Set.indicator_of_notMem h]; exact zero_le

variable [W.IsDense] (S : aux_sym_10109 D)

theorem eq_of_zmod_lem_193 {n : ℕ} (E : aux_sym_1797 → ZMod (p ^ n)) : aux_sym_27 p n ∘ E = E := by
  funext ω
  simp [aux_sym_27, ZMod.natCast_zmod_val]

theorem of_zmod_nnreal_lem_85 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) :
    aux_sym_34 E (zmodPrimeNnrealDef_6 S n a E) := by
  have h := (aux_eq_lem_12799 S ha le_rfl hE).1
  rwa [eq_of_zmod_lem_193] at h

theorem of_zmod_nnreal_lem_96 {n : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 (n + 1) a) (hc : AuxNs5949 (n + 1) c)
    {E₁ E₂ : aux_sym_1797 → ZMod (p ^ (n + 1))} (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (v : OnePoint (ZMod p)) :
    aux_sym_1256.aux_sym_7087 (zmodFinsetDef_2 W (n + 1) ![E₁, E₂]) (zmodNnrealDef_14 S (n + 1) a c E₁ E₂ v) (zmodNnrealFinsetDef_11 D (n + 1) a c E₁ E₂ v) := by
  have h_step_50981 : AuxNs2909 fun ω α => ![E₁, E₂] α ω := AuxNs2909.aux_sym_2781 hE
  have hl := (aux_lem_14401 (p := p) hE v).1
  have hp : 3 ≤ p := le_trans (by norm_num) S.aux_sym_9678
  let γ : Fin 2 → ℕ → ℝ → ℝ≥0 := ![fun i => aux_sym_9833.aux_sym_23 p (a i), fun i => aux_sym_9833.aux_sym_23 p (c i)]
  let x : Fin 2 → W.M.F := ![zmodPrimeNnrealDef_6 S (n + 1) a (aux_sym_4010 E₁ E₂ v), zmodPrimeNnrealDef_6 S (n + 1) c (aux_sym_8286 E₁ E₂ v)]
  have hγ : ∀ α i, aux_sym_5666 p (γ α i) := by
    intro α i
    fin_cases α
    · exact aux_lem_31717 ha i
    · exact aux_lem_31717 hc i
  have hx : ∀ α, aux_sym_34 (aux_sym_378 (matrixZmodDef_24 (n + 1) v α) ![E₁, E₂]) (x α) := by
    intro α
    fin_cases α
    · simpa [x, eq_of_zmod_lem_352] using of_zmod_nnreal_lem_85 S ha hl.aux_decl_90
    · simpa [x, eq_of_zmod_lem_120] using of_zmod_nnreal_lem_85 S hc hl.snd
  have h_step_42453 : ∀ α, aux_sym_1256.aux_sym_7087 (aux_sym_6141 W (n + 1) (aux_sym_378 (matrixZmodDef_24 (n + 1) v α) ![E₁, E₂])) (x α)
      (nnreal_aux_3 D (n + 1) (γ α) (aux_sym_378 (matrixZmodDef_24 (n + 1) v α) ![E₁, E₂])) := by
    intro α
    fin_cases α
    · simpa [x, γ, eq_of_zmod_lem_352] using aux_lem_26495 S ha hl.aux_decl_90
    · simpa [x, γ, eq_of_zmod_lem_120] using aux_lem_26495 S hc hl.snd
  have key := aux_sym_7565 h_step_50981 (matrixZmodDef_24 (n + 1) v) (of_zmod_lem_47 _ v) γ hγ x hx h_step_42453 hp
  rw [AuxNs2796.finset_eq_lem_94, AuxNs2796.finset_eq_lem_94] at key
  simpa [x, γ, zmodNnrealDef_14, aux_sym_5829, zmodNnrealFinsetDef_11, eq_of_zmod_lem_136 (Nat.succ_pos n),
    eq_of_zmod_lem_181 (Nat.succ_pos n)] using key

end aux_sym_9833.Cone.AuxNs933
