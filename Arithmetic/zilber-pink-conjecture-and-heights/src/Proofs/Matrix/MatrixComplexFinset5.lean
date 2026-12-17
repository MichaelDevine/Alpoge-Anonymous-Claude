module
public import Proofs.Matrix.MatrixComplexEventually4
public import Proofs.Matrix.MatrixComplexContinuous2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs110

open Matrix Complex

variable {g M : ℕ}

private theorem complex_of_matrix_lem_69 (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) (σ : ℂ)
    (u : Fin g → ℂ) (v : ℂ) :
    Fin.snoc (α := fun _ => ℂ) u v ⬝ᵥ matrixComplexDef_95 τ w σ *ᵥ Fin.snoc (α := fun _ => ℂ) u v =
      u ⬝ᵥ τ *ᵥ u + 2 * v * (u ⬝ᵥ w) + σ * v ^ 2 := by
  simp only [dotProduct, mulVec, Fin.sum_univ_castSucc, matrixComplexDef_95, Matrix.of_apply, Fin.snoc_castSucc,
    Fin.snoc_last, Fin.lastCases_castSucc, Fin.lastCases_last, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have h1 : ∀ x, v * (w x * u x) = u x * (w x * v) := fun x => by ring
  have h2 : ∀ i, 2 * v * (u i * w i) = u i * (w i * v) + u i * (w i * v) := fun i => by ring
  simp only [h1, h2, Finset.sum_add_distrib]
  ring

private theorem complex_eq_lem_228 (u a : Fin g → ℂ) (v b : ℂ) :
    Fin.snoc (α := fun _ => ℂ) u v ⬝ᵥ Fin.snoc (α := fun _ => ℂ) a b = u ⬝ᵥ a + v * b := by
  simp [dotProduct, Fin.sum_univ_castSucc]

theorem complex_sum_of_matrix_lem_3 (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ} {w : Fin g → ℂ} {σ : ℂ}
    (h : AuxNs1421 (matrixComplexDef_95 τ w σ)) (c : aux_sym_10374 g M) (e e' : Fin M) :
    matrixComplexDef_138 M (matrixComplexDef_95 τ w σ) (auxDef_10900 c e e') =
      ∑' k : ℤ, cexp (Real.pi * I * σ * ((k : ℂ) + ((e : ℕ) : ℂ) / M) ^ 2 +
          2 * Real.pi * I * ((k : ℂ) + ((e : ℕ) : ℂ) / M) * ((e' : ℕ) : ℂ) / M) *
        aux_sym_3667 M τ (((k : ℂ) + ((e : ℕ) : ℂ) / M) • w) c := by
  rw [matrixComplexDef_138, aux_sym_3667, ← (Fin.snocEquiv fun _ => ℤ).tsum_eq, Summable.tsum_prod]
  · refine tsum_congr fun k => ?_
    rw [aux_sym_3667, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [← Complex.exp_add]
    congr 1
    set v : ℂ := (k : ℂ) + ((e : ℕ) : ℂ) / M
    set u : Fin g → ℂ := fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M
    have hu : (fun j => (((Fin.snocEquiv fun _ => ℤ) (k, n) j : ℤ) : ℂ) + (((auxDef_10900 c e e').1 j : ℕ) : ℂ) / M) =
        Fin.snoc (α := fun _ => ℂ) u v := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [Fin.snocEquiv, auxDef_10900, u, v]
    have hb : (fun j => (0 : Fin (g + 1) → ℂ) j + (((auxDef_10900 c e e').2 j : ℕ) : ℂ) / M) =
        Fin.snoc (α := fun _ => ℂ) (fun j => ((c.2 j : ℕ) : ℂ) / M) (((e' : ℕ) : ℂ) / M) := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [auxDef_10900]
    have hz : (fun j => (v • w) j + ((c.2 j : ℕ) : ℂ) / M) = v • w + fun j => ((c.2 j : ℕ) : ℂ) / M := rfl
    rw [hu, hb, hz, complex_of_matrix_lem_69, complex_eq_lem_228, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    ring
  · obtain hs := (aux_sym_5167.aux_sym_6953.norm_of_matrix_complex_lem_3 0 h (fun j => (((auxDef_10900 c e e').1 j : ℕ) : ℝ) / M)
      fun j => (((auxDef_10900 c e e').2 j : ℕ) : ℂ) / M).of_norm
    refine (hs.comp_injective (Fin.snocEquiv fun _ => ℤ).injective).congr fun p => ?_
    simp [aux_sym_5167.aux_sym_6953.auxDef_3497, aux_sym_5167.aux_sym_6953.aux_sym_8395]

end aux_sym_5167.aux_sym_6953.AuxNs110
