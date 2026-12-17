module
public import Proofs.Galois.GaloisNumberFieldAlgHomEq30
public import Proofs.Matrix.MatrixDetDistLe3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : AuxNs1686 L} {ω : AuxNs26} {n : ℕ} {T aux_sym_1872 h_step_47293 τ h_step_25573 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {aux_sym_5829 : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → 𝓞 L}
  {cN : Fin k → ℤ} {D : aux_sym_10033.AuxStruct29 w.W.M k}

open Classical in
theorem alg_hom_dist_le_of_exp_lem (hI : AlgHomZmodDistStruct w ω n T aux_sym_1872 h_step_47293 τ h_step_25573 ε e₁ R B j aux_sym_5829 b k V cN D)
    (h3 : 3 * τ ≤ h_step_25573)
    {t : ℝ} (aux_sym_799 : 1 ≤ t) (ht : t ≤ aux_sym_1872) {Θ : Type} [Fintype Θ] (Z : aux_sym_1797 → Θ) (aux_sym_5944 : AuxNs2909 Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : aux_sym_297 (fun o => κ (Z o) ≠ V (some (.inr j)) o) ≤ h_step_25573 / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (h_step_14430 : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, auxDef_10189 (V (some γ)) Z) :
    ∃ y : w.W.M.F, AuxNs2652 y (auxDef_4286 aux_sym_1872 T) ∧ dist y (t.toNNReal • aux_sym_9505 w.W Z) ≤ 3 ∧
      k * integralAlgHomNnrealDef n b j aux_sym_5829 A₀ t - 2 * aux_sym_6032 aux_sym_1872 T h_step_25573 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
        D.aux_sym_228.matrixDef_241 (aux_sym_10033.aux_sym_439 (OnePoint.infty : OnePoint L)) y (auxDef_4286 aux_sym_1872 T) := by
  obtain ⟨y, hyI, h_step_33282, h_step_16070, h_step_9445⟩ := GaloisNumberFieldNs41.le_of_finset_lem hI h3 aux_sym_799 ht Z aux_sym_5944 hΘ κ hκ A₀ h_step_14430 hA
  refine ⟨y, hyI, h_step_33282, ?_⟩
  have hap : ∀ v, D.g v 0 0 * aux_sym_10033.aux_sym_439 (OnePoint.infty : OnePoint L) 0 1 ≠
      D.g v 0 1 * aux_sym_10033.aux_sym_439 (OnePoint.infty : OnePoint L) 0 0 := by
    intro v
    simp [hI.hg v, toF, auxDef_653, aux_sym_10033.aux_sym_439, Matrix.map_apply]
  let h_step_6667 : aux_sym_10033.AuxStruct29 w.W.M (k + 1) :=
    { g := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) L) D.g (aux_sym_10033.aux_sym_439 OnePoint.infty)
      det := fun v => by
        induction v using Fin.lastCases with
        | last => simp [aux_sym_10033.aux_sym_439, Matrix.det_fin_two]
        | cast v => simpa using D.det v
      aux_sym_6434 := fun v u hvu => by
        induction v using Fin.lastCases with
        | last =>
          induction u using Fin.lastCases with
          | last => exact absurd rfl hvu
          | cast u =>
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            intro h
            exact hap u (by linear_combination -h)
        | cast v =>
          induction u using Fin.lastCases with
          | last => simpa using hap v
          | cast u =>
            simp only [Fin.snoc_castSucc]
            exact D.aux_sym_6434 fun h => hvu (by rw [h])
      z := Fin.snoc (α := fun _ => w.W.M.F) D.z y
      R := Fin.snoc (α := fun _ => ℕ) D.R (auxDef_4286 aux_sym_1872 T)
      int := fun v => by
        induction v using Fin.lastCases with
        | last => simpa using hyI
        | cast v => simpa using D.int v }
  have hp : ((0 : L), (1 : L)) ≠ 0 := by simp
  have hci := aux_le_lem_9559 D h_step_6667 (fun v => by simp [h_step_6667]) (fun v => by simp [h_step_6667])
    (fun v => by simp [h_step_6667]) hp
  have hg := h_step_9445 h_step_6667 (fun v => by simp [h_step_6667]) (fun v => by simp [h_step_6667]) (fun v => by simp [h_step_6667])
    (by simp [h_step_6667]) (by simp [h_step_6667]) (by simp [h_step_6667])
  have hgl : h_step_6667.g (Fin.last k) = aux_sym_10033.aux_sym_439 OnePoint.infty := by simp [h_step_6667]
  have h_step_8231 : h_step_6667.z (Fin.last k) = y := by simp [h_step_6667]
  have h_step_24145 : h_step_6667.R (Fin.last k) = auxDef_4286 aux_sym_1872 T := by simp [h_step_6667]
  rw [hgl, h_step_8231, h_step_24145] at hci
  have hy0 : 0 ≤ aux_sym_2804 y ^ 2 := sq_nonneg _
  linarith

end aux_sym_9833.Field.AuxNs305
