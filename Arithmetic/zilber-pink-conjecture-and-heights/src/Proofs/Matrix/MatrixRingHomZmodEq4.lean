import Proofs.Matrix.MatrixZmodPrime
import Proofs.WittVector.WittMatrixZmod9

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058

namespace AuxNs5012

variable {p : ℕ} [Fact p.Prime] [NeZero p]

theorem eq_of_nnreal_lem_245 {n : ℕ} (κ : ℝ) {σ B : Type} [Fintype B] (top bot : B → σ) (a b : σ × Fin n → ℝ≥0) :
    aux_sym_2564 κ top bot (a + b) = aux_sym_2564 κ top bot a + aux_sym_2564 κ top bot b := by
  unfold aux_sym_2564
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [AuxNs1028.aux_sym_127, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]
  ring

theorem aux_eq_lem_6757 {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ξ : matrixZmodNnrealDef_2 W n} {κ : ℝ} {ζ : AuxNs5297 W n}
    (hR : MatrixZmodNnrealStruct ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    {Z : A → aux_sym_1797 → ZMod (p ^ n)} {w : Matrix σ A (AuxNs265 p)} (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω)) (hw : AuxNs564 w)
    (a b₁ b₂ : σ × Fin n → ℝ≥0) :
    aux_sym_6129 (ξ Z w a) (ξ Z w (b₁ + b₂)) = aux_sym_6129 (ξ Z w a) (ξ Z w b₁) + aux_sym_6129 (ξ Z w a) (ξ Z w b₂) := by
  rw [hR.gram Z w a _ aux_sym_5944 hw, hR.gram Z w a _ aux_sym_5944 hw, hR.gram Z w a _ aux_sym_5944 hw, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

theorem aux_sym_4277 {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ξ : matrixZmodNnrealDef_2 W n} {κ : ℝ} {ζ : AuxNs5297 W n}
    (hR : MatrixZmodNnrealStruct ζ ξ κ) {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    {Z : A → aux_sym_1797 → ZMod (p ^ n)} {w : Matrix σ A (AuxNs265 p)} {top bot : B → σ} {k : ℕ} {N : Fin k → ℤ} {s : AuxNs265 p}
    {a b₁ b₂ : σ × Fin n → ℝ≥0} {c₁ c₂ : aux_sym_10033.AuxNs4528 (aux_sym_10033.AuxNs1460.aux_decl_111 (aux_sym_1256.aux_sym_7932 p) p) W.M}
    (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω)) (hw : AuxNs564 w) (hinj : Function.Injective (Sum.elim top bot))
    (h₁ : WittMatrixZmodStruct ξ κ Z w top bot N s a b₁ c₁) (h₂ : WittMatrixZmodStruct ξ κ Z w top bot N s a b₂ c₂) :
    aux_sym_6129 c₁ c₂ = ∑ x, ∑ y, (b₁ x : ℝ) * AuxNs1028.aux_decl_156 σ n κ x y * b₂ y := by
  have hlim := (aux_sym_10033.AuxNs4528.tendsto_nhds_lem_252 c₁ c₂).comp
    (OnePoint.coe_injective (X := aux_sym_1256.aux_sym_7932 p)).tendsto_cofinite
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [h₁.aux_sym_7162, h₂.aux_sym_7162] with t e₁ e₂
  simp only [Function.comp_apply, e₁, e₂]
  exact (hR.gram _ _ _ _ aux_sym_5944 (AuxNs3577.of_matrix_lem_276 hinj _ hw)).symm

end AuxNs5012

theorem aux_lem_28089 : AuxNs5012 := by
  intro p _ _ W n ξ κ ζ hR A σ B _ _ _ _ _ Z w top bot k N s a b₁ b₂ c₁ c₂ aux_sym_5944 hw hinj hN h₁ h₂
  have hfr : ∀ x, AuxNs564 (matrixDef_287 top bot x w) := fun x => AuxNs3577.of_matrix_lem_276 hinj x hw
  have hip := AuxNs5012.aux_sym_4277 hR aux_sym_5944 hw hinj h₁ h₂
  have aux_sym_903 : ∀ t x, c₁.aux_sym_347 t = ξ Z (matrixDef_287 top bot x w) b₁ → c₂.aux_sym_347 t = ξ Z (matrixDef_287 top bot x w) b₂ →
      (c₁ ⊞₂ c₂).aux_sym_347 t = ξ Z (matrixDef_287 top bot x w) (b₁ + b₂) := by
    intro t x e₁ e₂
    rw [aux_sym_10033.AuxNs4528.aux_eq_lem_11007 c₁ c₂ t (le_of_eq (by rw [e₁, e₂, hip, hR.gram _ _ _ _ aux_sym_5944 (hfr x)])), e₁, e₂,
      hR.add _ _ _ _ aux_sym_5944 (hfr x)]
  refine ⟨h₁.fin.box h₂.fin, aux_sym_903 _ _ h₁.fib h₂.fib, ?_, ?_⟩
  · filter_upwards [h₁.aux_sym_7162, h₂.aux_sym_7162] with t e₁ e₂ using aux_sym_903 _ _ e₁ e₂
  · have aux_sym_2202 : Function.Injective fun v => algHomZmodDef_7 (N v : ZMod p) := fun u v h =>
      hN (RingHom.injective _ (OnePoint.coe_injective h))
    have hD : ∀ c : aux_sym_10033.AuxNs4528 (aux_sym_10033.AuxNs1460.aux_decl_111 (aux_sym_1256.aux_sym_7932 p) p) W.M,
        aux_sym_10033.AuxNs4528.AuxNs6552 (Finset.univ.map ⟨_, aux_sym_2202⟩)
          (Function.extend (fun v => algHomZmodDef_7 (N v : ZMod p))
            (fun v => ξ Z (matrixDef_287 top bot (N v : AuxNs265 p) w) a) fun _ => 0) c =
        ∑ v, c.aux_sym_281 (algHomZmodDef_7 (N v : ZMod p)) (ξ Z (matrixDef_287 top bot (N v : AuxNs265 p) w) a) - c.aux_sym_92 := by
      intro c
      rw [aux_sym_10033.AuxNs4528.AuxNs6552, Finset.sum_map]
      refine congrArg (· - c.aux_sym_92) (Finset.sum_congr rfl fun v _ => ?_)
      exact congrArg (fun y => aux_sym_10033.AuxNs4528.aux_sym_281 _ y c) (aux_sym_2202.extend_apply _ (fun _ => 0) v)
    have hsup := aux_sym_10033.AuxNs4528.aux_le_lem_7187 (Finset.univ.map ⟨_, aux_sym_2202⟩)
      (Function.extend (fun v => algHomZmodDef_7 (N v : ZMod p))
        (fun v => ξ Z (matrixDef_287 top bot (N v : AuxNs265 p) w) a) fun _ => 0) h₁.fin h₂.fin
    rw [hD, hD, hD] at hsup
    have e₁ := h₁.deg
    have e₂ := h₂.deg
    rw [AuxNs5012.eq_of_nnreal_lem_245, Finset.sum_congr rfl fun v _ => AuxNs5012.aux_eq_lem_6757 hR aux_sym_5944 (hfr _) a b₁ b₂,
      Finset.sum_add_distrib]
    linarith

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
