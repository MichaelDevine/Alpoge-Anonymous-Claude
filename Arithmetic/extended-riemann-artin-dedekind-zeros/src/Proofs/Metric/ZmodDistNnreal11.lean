module

public import Proofs.Measure.MeasureZmodFilter32
public import Proofs.Measure.MeasureMatrixDet16
import Proofs.Finset.FinsetEq15
import Proofs.Measure.MeasureFilterDistEqZero3
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Finset.NnrealFinsetCard19

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs3571

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

theorem nnreal_of_zmod_lem_8 (w : aux_sym_9833.AuxNs1686) {σ : Type} [Fintype σ] [DecidableEq σ] (r : ℕ) (hr : 1 ≤ r) {q' : ℕ} [NeZero q']
    (F : σ → Fin (r + 1) → AuxStruct302 w (ZMod q')) :
    aux_sym_7087 (AuxStruct302.smul (10 * r : ℝ≥0)⁻¹ (aux_sym_254 (aux_sym_86.auxDef_13167 fun _ : σ × Fin (r + 1) => q')
        (AuxNs207.aux_lem_18682 (aux_sym_86.auxDef_13167 fun _ : σ × Fin (r + 1) => q'))
        (AuxStruct302.aux_decl_151 fun φ => AuxStruct302.smul (10 * r : ℝ≥0) (AuxStruct302.aux_decl_151 fun β : Unit × Fin (r + 1) => F φ β.2))))
      (AuxStruct302.aux_decl_151 fun α : σ × Fin (r + 1) => F α.1 α.2) 0 := by
  classical
  intro X hX
  have hc : (10 * r : ℝ≥0) ≠ 0 :=
    mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (by omega))
  have h_step_37940 := (aux_iff_lem_1763 (E := fun α o => X o α)).1 hX
  have hN : ∀ α : σ × Fin (r + 1), AuxNs3846 ((F α.1 α.2).Y fun o => X o α) ∧
      aux_sym_34 (fun o => X o α) ((F α.1 α.2).Y fun o => X o α) := fun α =>
    ⟨aux_lem_25551 w.A.prod ((F α.1 α.2).mean _ (h_step_37940.1 α)), (F α.1 α.2).fix _ (h_step_37940.1 α)⟩
  obtain ⟨K, hK, h_step_38958, -⟩ := aux_mem_lem_1470 h_step_37940.2 hN
  show dist ((10 * r : ℝ≥0)⁻¹ • aux_sym_4518 Finset.univ fun φ : σ => (10 * r : ℝ≥0) •
      aux_sym_4518 Finset.univ fun β : Unit × Fin (r + 1) => (F φ β.2).Y fun o => X o (φ, β.2))
    (aux_sym_4518 Finset.univ fun α : σ × Fin (r + 1) => (F α.1 α.2).Y fun o => X o α) ≤ 0
  have e1 : (aux_sym_4518 Finset.univ fun φ : σ => (10 * r : ℝ≥0) •
      aux_sym_4518 Finset.univ fun β : Unit × Fin (r + 1) => (F φ β.2).Y fun o => X o (φ, β.2)) =
      (10 * r : ℝ≥0) • aux_sym_4518 Finset.univ fun φ : σ =>
        aux_sym_4518 Finset.univ fun β : Unit × Fin (r + 1) => (F φ β.2).Y fun o => X o (φ, β.2) :=
    (aux_sym_4366.aux_sym_670 _ _ _).symm
  have hs := aux_sym_10207.AuxNs404.AuxNs6828.finset_eq_lem_24 hK (σ := fun _ : σ => Unit × Fin (r + 1))
    (fun k => (F k.1 k.2.2).Y fun o => X o (k.1, k.2.2)) (fun k => h_step_38958 (k.1, k.2.2))
  let e : (Σ _ : σ, Unit × Fin (r + 1)) ≃ σ × Fin (r + 1) :=
    { toFun := fun k => (k.1, k.2.2)
      invFun := fun a => ⟨a.1, ((), a.2)⟩
      left_inv := fun ⟨_, ⟨⟨⟩, _⟩⟩ => rfl
      right_inv := fun _ => rfl }
  have e2 : (aux_sym_4518 Finset.univ fun α : σ × Fin (r + 1) => (F α.1 α.2).Y fun o => X o α) =
      aux_sym_4518 Finset.univ fun k : (Σ _ : σ, Unit × Fin (r + 1)) => (F k.1 k.2.2).Y fun o => X o (k.1, k.2.2) := by
    rw [← Finset.map_univ_equiv e, aux_sym_4366.eq_of_finset_lem_98 hK e.toEmbedding (fun i _ => h_step_38958 _)]
    rfl
  rw [e1, smul_smul, inv_mul_cancel₀ hc, one_smul, e2, hs, dist_self]

end aux_sym_10207.AuxNs259.AuxNs3571
