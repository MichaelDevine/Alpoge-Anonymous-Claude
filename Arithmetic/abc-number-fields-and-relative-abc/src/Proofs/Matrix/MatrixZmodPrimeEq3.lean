import Proofs.WittVector.MeasureWittZmod
import Proofs.Measure.MeasurableMeasureZmodEq3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs6222
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs4096 aux_sym_4249.AuxNs4096.AuxNs5507 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 zmodPrimeDef_17)

section Zero
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : zmodPrimeDef_17 p} {n : ℕ}

omit [Fintype ι] [DecidableEq ι] in
private theorem aux_eq_lem_12771 {A M : Type} [Semiring A] [AddCommMonoid M] [Module A M] (E : G.AuxStruct196 dep → M) :
    G.aux_sym_53 dep (0 : ι → A) E = E := by
  funext ⟨β, b⟩
  cases b <;> simp [G.aux_sym_53]

omit [Fintype ι] [NeZero p] in
private theorem matrix_eq_lem_158 : Matrix.of (aux_decl_863 dep p) = 1 := by
  ext α γ
  simp only [Matrix.of_apply, aux_decl_863, Pi.single_apply, Matrix.one_apply]
  by_cases h : α = γ
  · simp [h]
  · simp [h, Ne.symm h]

variable {ζ : AuxNs5297 W n} {ξ : matrixZmodNnrealDef_2 W n} {κ : ℝ} {E : G.AuxStruct196 dep → aux_sym_1797 → ZMod (p ^ n)}
  (hξ : MatrixZmodNnrealStruct ζ ξ κ) (hE : AuxNs2909 fun ω α => E α ω) (σ : ℝ)
include hξ hE

private theorem eq_of_nnreal_lem_18 (s t : G.aux_sym_788 dep → ℝ≥0) (c : ℝ) :
    auxDef_2123 ξ E (aux_decl_863 dep p) σ ⟨0, s, t, c⟩ = G.aux_sym_7011 ζ E σ ⟨0, s, t, c⟩ := by
  simp only [auxDef_2123, G.aux_sym_7011, aux_eq_lem_12771, matrix_eq_lem_158, hξ.base E _ hE]

private theorem zmod_eval_lem (hB : Nonempty (G.aux_sym_788 dep)) (s : AuxStruct286) :
    (G.AuxStruct286.M dep s (V := ι → AuxNs265 p)).eval (auxDef_2123 ξ E (aux_decl_863 dep p) σ) =
      (G.AuxStruct286.M dep s (V := ι → ZMod (p ^ n))).eval (G.aux_sym_7011 ζ E σ) := by
  refine eq_of_forall_le_iff fun S => ?_
  rw [G.MeasurableZmodNs.eval_iff_lem_7 s _ hB S, G.MeasurableZmodNs.eval_iff_lem_7 s _ hB S]
  simp only [G.AuxStruct286.aux_sym_1920, G.AuxStruct286.aux_sym_10069, aux_sym_7815.eval_eq_lem_21, aux_sym_7815.eval_eq_lem_46, eq_of_nnreal_lem_18 hξ hE]

private theorem zmod_eval_lem_3 (hB : Nonempty (G.aux_sym_788 dep)) (s : AuxStruct286) :
    (G.AuxStruct286.AuxStruct4 dep s (V := ι → AuxNs265 p)).eval (auxDef_2123 ξ E (aux_decl_863 dep p) σ) =
      (G.AuxStruct286.AuxStruct4 dep s (V := ι → ZMod (p ^ n))).eval (G.aux_sym_7011 ζ E σ) := by
  rw [G.AuxStruct286.AuxStruct4, G.AuxStruct286.AuxStruct4, aux_sym_7815.eval_eq_lem_21, aux_sym_7815.eval_eq_lem_21, zmod_eval_lem hξ hE σ hB s]
  refine congrArg _ (eq_of_forall_ge_iff fun S => ?_)
  simp only [aux_sym_7815.eval_iff_of_list_lem_2, List.forall_mem_map, aux_sym_7815.eval_eq_lem_46, G.AuxStruct286.aux_sym_23, G.AuxStruct286.aux_sym_10069, eq_of_nnreal_lem_18 hξ hE]
end Zero

theorem aux_lem_22765 : zmodPrimeNnrealDef_5 := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E d P s σ hC hB hA hN hΔ z T θ
  have weight : (fun β : G.aux_sym_788 dep => if G.aux_sym_788.aux_sym_73 β ∈ T then (1 : ℝ≥0) else 0) = aux_sym_4076 (aux_sym_325 dep T) := by
    funext β
    by_cases h : β.1.1 ∈ T <;> simp [aux_sym_4076, aux_sym_325, G.aux_sym_788.aux_sym_73, h]
  have scale : ((G.aux_sym_5 dep T : ℝ) * s.A - θ * s.N) * σ = ((aux_sym_325 dep T).card * P.A - θ * P.N) * 1 := by
    rw [G.MeasurableZmodNs.aux_eq_lem_13941, hA, hN]
    ring
  simp only [G.AuxStruct286.S, aux_sym_7815.eval_eq_lem_45, aux_sym_7815.eval_eq_lem_21, aux_sym_7815.eval_eq_lem_46, zmod_eval_lem hC.aux_sym_5969 d.aux_sym_4795 σ hB s,
    zmod_eval_lem_3 hC.aux_sym_5969 d.aux_sym_4795 σ hB s, G.aux_lem_25749.aux_sym_2783 d hB hA, G.aux_lem_25749.aux_sym_2056 d hB hA hN hΔ]
  simp only [zmodFinsetDef_25, auxDef_2123, G.AuxStruct286.aux_sym_3679, weight, scale]

end aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs6222
