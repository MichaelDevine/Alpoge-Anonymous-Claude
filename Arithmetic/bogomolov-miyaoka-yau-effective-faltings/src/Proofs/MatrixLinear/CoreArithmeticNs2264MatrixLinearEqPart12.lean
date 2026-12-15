import Proofs.MatrixLinear.CoreArithmeticNs2264FinrankLinIndep
import Proofs.MatrixLinear.CoreArithmeticNs3662LocalMatrixLinearEqPart2

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264

open Module Finset
open scoped NNReal Classical

theorem matrix_linear_eq_lem_1616 : ArtinGaloisNs1072 := by
  intro hA L Ω V _ _ _ _ _ t hb ν W f ψ hν hf hψ hle
  have matrixLinearDef_444 := hA.mean L Ω t hb
  have hon : ∀ b : ArtinGaloisDefsNs6 L t, MatrixLinearNs1310 b.1 (fun c : Ω => b.1 c) (fun _ : Fin 1 => (1 : Ω)) := fun b a => by simp
  have mvpoly_poly_submodule_exists_lem_6 : Submodule.span Ω (Set.range fun _ : Fin 1 => (1 : Ω)) = ⊤ := by simp
  have matrix_det_le_of_cont_lem : MatrixLinearLocalNs (fun (b : ArtinGaloisDefsNs6 L t) (c : Ω) => b.1 c) ⊤ :=
    ⟨fun b => ⟨1, _, mvpoly_poly_submodule_exists_lem_6, hon b⟩, CoreArithmeticNs172.IsWittSubspaceLePred2, 1, _, mvpoly_poly_submodule_exists_lem_6, fun γ b b' h a => by simpa using h (a 0),
      1, one_ne_zero, fun b _ => hon b⟩
  have hl : (fun b => matrixLinearDef_900 ⟨Real.exp (ψ b), (Real.exp_pos _).le⟩) = (-1 : ℝ) • ψ := by
    funext b
    change -Real.log (Real.exp (ψ b)) = -1 * ψ b
    rw [Real.log_exp, neg_one_mul]
  have h := (hA.degree L Ω t hb V Ω Ω).map_le ν (fun b c => b.1 c) f W
    (fun b => ⟨Real.exp (ψ b), (Real.exp_pos _).le⟩) hν (hf ▸ matrix_det_le_of_cont_lem) (fun b => Real.exp_pos _)
    (hl ▸ matrixLinearDef_444.map₂ (fun u _ => -1 * u) ψ ψ (by simp) hψ hψ) fun b v core_arithmetic_eq_lem_15176 => hle b v core_arithmetic_eq_lem_15176
  have h1 := ((hA.degree L Ω t hb Ω Ω Ω).line _ ⊤ 1 matrix_det_le_of_cont_lem trivial one_ne_zero).2
  have h2 : submoduleDef_186 (fun (b : ArtinGaloisDefsNs6 L t) (c : Ω) => b.1 c) 1 = 0 := (matrixLinearDef_444.product 1 one_ne_zero).2
  rw [show (Ω ∙ (1 : Ω)) = ⊤ by simp, h2] at h1
  rw [hf, h1, hl, matrixLinearDef_444.val_fld_2324.smul _ _ hψ] at h
  simp only [finrank_top, finrank_self, Nat.cast_one] at h
  linarith

end Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264
