module
public import Proofs.MatrixLinear.CoreArithmeticNs58MatrixMatrix152
public import Proofs.CombinatoricsGraph.AbelianHeightsExpNormEq

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs58

open Matrix Complex

variable {g M : ℕ}

private theorem core_arithmetic_prop_of_matrix_lem_146 (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) (σ : ℂ)
    (u : Fin g → ℂ) (v : ℂ) :
    Fin.snoc (α := fun _ => ℂ) u v ⬝ᵥ matrixMatrixDef_152 τ w σ *ᵥ Fin.snoc (α := fun _ => ℂ) u v =
      u ⬝ᵥ τ *ᵥ u + 2 * v * (u ⬝ᵥ w) + σ * v ^ 2 := by
  simp only [dotProduct, mulVec, Fin.sum_univ_castSucc, matrixMatrixDef_152, Matrix.of_apply, Fin.snoc_castSucc,
    Fin.snoc_last, Fin.lastCases_castSucc, Fin.lastCases_last, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have h1 : ∀ x, v * (w x * u x) = u x * (w x * v) := fun x => by ring
  have h2 : ∀ i, 2 * v * (u i * w i) = u i * (w i * v) + u i * (w i * v) := fun i => by ring
  simp only [h1, h2, Finset.sum_add_distrib]
  ring

private theorem core_arithmetic_prop_lem_1110 (u a : Fin g → ℂ) (v b : ℂ) :
    Fin.snoc (α := fun _ => ℂ) u v ⬝ᵥ Fin.snoc (α := fun _ => ℂ) a b = u ⬝ᵥ a + v * b := by
  simp [dotProduct, Fin.sum_univ_castSucc]

theorem core_arithmetic_prop_of_matrix_sum_lem (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ} {w : Fin g → ℂ} {σ : ℂ}
    (h : Siegel (matrixMatrixDef_152 τ w σ)) (c : CoreArithmeticNs3768 g M) (e e' : Fin M) :
    matrixDef_668 M (matrixMatrixDef_152 τ w σ) (matrixLinearDef_1260 c e e') =
      ∑' k : ℤ, cexp (Real.pi * I * σ * ((k : ℂ) + ((e : ℕ) : ℂ) / M) ^ 2 +
          2 * Real.pi * I * ((k : ℂ) + ((e : ℕ) : ℂ) / M) * ((e' : ℕ) : ℂ) / M) *
        matrixDef_362 M τ (((k : ℂ) + ((e : ℕ) : ℂ) / M) • w) c := by
  rw [matrixDef_668, matrixDef_362, ← (Fin.snocEquiv fun _ => ℤ).tsum_eq, Summable.tsum_prod]
  · refine tsum_congr fun k => ?_
    rw [matrixDef_362, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [← Complex.exp_add]
    congr 1
    set v : ℂ := (k : ℂ) + ((e : ℕ) : ℂ) / M
    set u : Fin g → ℂ := fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M
    have hu : (fun j => (((Fin.snocEquiv fun _ => ℤ) (k, n) j : ℤ) : ℂ) + (((matrixLinearDef_1260 c e e').1 j : ℕ) : ℂ) / M) =
        Fin.snoc (α := fun _ => ℂ) u v := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [Fin.snocEquiv, matrixLinearDef_1260, u, v]
    have hb : (fun j => (0 : Fin (g + 1) → ℂ) j + (((matrixLinearDef_1260 c e e').2 j : ℕ) : ℂ) / M) =
        Fin.snoc (α := fun _ => ℂ) (fun j => ((c.2 j : ℕ) : ℂ) / M) (((e' : ℕ) : ℂ) / M) := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [matrixLinearDef_1260]
    have hz : (fun j => (v • w) j + ((c.2 j : ℕ) : ℂ) / M) = v • w + fun j => ((c.2 j : ℕ) : ℂ) / M := rfl
    rw [hu, hb, hz, core_arithmetic_prop_of_matrix_lem_146, core_arithmetic_prop_lem_1110, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    ring
  · obtain hs := (Arithmetic2.AbelianHeights.norm_eq_of_matrix_lem_6 0 h (fun j => (((matrixLinearDef_1260 c e e').1 j : ℕ) : ℝ) / M)
      fun j => (((matrixLinearDef_1260 c e e').2 j : ℕ) : ℂ) / M).of_norm
    refine (hs.comp_injective (Fin.snocEquiv fun _ => ℤ).injective).congr fun p => ?_
    simp [Arithmetic2.AbelianHeights.matrixDef_272, Arithmetic2.AbelianHeights.matrixDef_738]

end Arithmetic2.AbelianHeights.CoreArithmeticNs58
