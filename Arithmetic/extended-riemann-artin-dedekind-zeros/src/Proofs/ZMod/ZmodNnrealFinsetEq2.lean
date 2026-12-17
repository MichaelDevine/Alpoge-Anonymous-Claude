module
public import Proofs.Measure.MeasureZmodFilter32
public import Proofs.Measure.MeasureZmodFilter22
public import Proofs.Measure.MeasureZmodDist14
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Metric.DistNnrealFinset19
public import Proofs.Metric.DistNnrealFinset16
public import Proofs.Metric.DistNnrealFinsetEq12
public import Proofs.Finset.NnrealFinsetCardEq5
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_142.AuxNs4769.ZmodNnrealNs7

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

private theorem finset_eq_lem_58 {w : aux_sym_9833.AuxNs1686} {κ : ℕ} {K : Set w.A.M.F} (hK : AuxNs938 K) (u : Fin κ → w.A.M.F)
    (hu : ∀ j, u j ∈ K) : aux_sym_4518 Finset.univ u = aux_sym_4518 Finset.univ fun φ : Unit × Fin κ => u φ.2 := by
  refine hK.eq_of_finset_sum_lem_3 (fun j _ => hu j) (fun φ _ => hu φ.2) fun z _ => ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_unique] <;> rfl

private theorem finset_lem_19 {w : aux_sym_9833.AuxNs1686} {κ m : ℕ} {K : Set w.A.M.F} (hK : AuxNs938 K)
    (u : (Unit × Fin κ) × Fin (m + 1) → w.A.M.F) (hu : ∀ α, u α ∈ K) :
    aux_sym_4518 Finset.univ u =
      aux_sym_4518 Finset.univ fun j : Fin κ => aux_sym_4518 Finset.univ fun β : Unit × Fin (m + 1) => u (((), j), β.2) := by
  refine hK.eq_of_finset_sum_lem_3 (fun α _ => hu α) (fun j _ => hK.aux_mem_lem_868 fun β _ => hu _) fun z hz => ?_
  rw [Finset.sum_congr rfl fun j _ => hK.sum_lem_175 hz fun β _ => hu _]
  simp only [Fintype.sum_prod_type, Fintype.sum_unique] <;> rfl

theorem zmod_of_nnreal_lem_28 {w : aux_sym_9833.AuxNs1686} {m κ q' N₁ : ℕ} [NeZero q'] [NeZero N₁]
    (ξ : AuxStruct302 w (Unit × Fin (m + 1) → ZMod q')) (ζ : Unit × Fin (m + 1) → AuxStruct302 w (ZMod N₁)) (c s : ℝ≥0) {δ : ℝ}
    (h : Le (zmodDef_292 (Q := fun _ : aux_sym_10207.AuxNs77.auxDef_993 Unit κ m => q') (q := fun _ : aux_sym_10207.AuxNs77.auxDef_993 Unit κ m => N₁))
      (AuxNs207.aux_sym_254 (aux_sym_86.auxDef_13167 fun _ : (Unit × Fin κ) × Fin (m + 1) => q')
        (AuxNs207.aux_lem_18682 (aux_sym_86.auxDef_13167 fun _ : (Unit × Fin κ) × Fin (m + 1) => q'))
        (AuxStruct302.aux_decl_151 fun _ : Unit × Fin κ => ξ))
      (AuxNs207.add (AuxStruct302.aux_sym_8746 c) (AuxStruct302.smul s (AuxStruct302.aux_decl_151 fun α : aux_sym_10207.AuxNs77.auxDef_993 Unit κ m => ζ ((), α.2)))) δ) :
    Le (fun (a : Fin κ → Unit × Fin (m + 1) → ZMod q') (d : Fin κ → Unit × Fin (m + 1) → ZMod N₁) j =>
        zmodDef_292 (a j) (d j))
      (AuxStruct302.aux_decl_151 fun _ : Fin κ => ξ)
      (AuxStruct302.aux_decl_151 fun _ : Fin κ => AuxStruct302.auxDef_12680 (AuxStruct302.aux_decl_151 fun _ : Unit × Fin (m + 1) => AuxStruct302.aux_sym_8746 c)
        (AuxStruct302.smul s (AuxStruct302.aux_decl_151 ζ))) δ := by
  obtain ⟨-, h2⟩ := h
  have hbij : ∀ d : Fin κ → Unit × Fin (m + 1) → ZMod N₁,
      Function.Bijective fun a : Fin κ → Unit × Fin (m + 1) → ZMod q' => fun j => zmodDef_292 (a j) (d j) := by
    intro d
    refine ⟨fun a b hab => ?_, fun b => ⟨fun j β => b j β - ((d j β).val : ZMod q'), ?_⟩⟩
    · funext j β
      have := congrFun (congrFun hab j) β
      simpa [zmodDef_292] using this
    · funext j β
      simp [zmodDef_292]
  refine ⟨hbij, fun A X h_step_34477 => ?_⟩
  beta_reduce
  obtain ⟨hA, hX, h_step_18699⟩ := aux_sym_3104.mp h_step_34477
  have hM : AuxNs2909 (fun o j => zmodDef_292 (A o j) (X o j)) :=
    (Indep.aux_sym_4519 hA h_step_18699 fun d => Equiv.ofBijective _ (hbij d)).1
  let aux_sym_3783 : ∀ R : Type, (Fin κ → Unit × Fin (m + 1) → R) ≃ ((Unit × Fin κ) × Fin (m + 1) → R) := fun R =>
    { toFun := fun a α => a α.1.2 ((), α.2), invFun := fun b j β => b (((), j), β.2),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  set A' : aux_sym_1797 → (Unit × Fin κ) × Fin (m + 1) → ZMod q' := fun o α => A o α.1.2 ((), α.2) with hA'
  set X' : aux_sym_1797 → (Unit × Fin κ) × Fin (m + 1) → ZMod N₁ := fun o α => X o α.1.2 ((), α.2) with hX'
  have hU' : AuxNs2909 (fun o => (A' o, X' o)) :=
    AuxNs207.aux_lem_24513 (AuxNs207.aux_lem_18682 ((aux_sym_3783 _).prodCongr (aux_sym_3783 _))) _ h_step_34477
  have h_step_13705 : AuxNs2909 X' := (aux_sym_3104.mp hU').2.1
  have key := h2 A' X' hU'
  have aux_sym_10280 : ∀ B : aux_sym_1797 → Fin κ → Unit × Fin (m + 1) → ZMod q', AuxNs2909 B →
      (AuxStruct302.aux_decl_151 fun _ : Fin κ => ξ).Y B =
        (AuxNs207.aux_sym_254 (aux_sym_86.auxDef_13167 fun _ : (Unit × Fin κ) × Fin (m + 1) => q')
          (AuxNs207.aux_lem_18682 (aux_sym_86.auxDef_13167 fun _ : (Unit × Fin κ) × Fin (m + 1) => q'))
          (AuxStruct302.aux_decl_151 fun _ : Unit × Fin κ => ξ)).Y (fun o α => B o α.1.2 ((), α.2)) := by
    intro B hB
    obtain ⟨hU, hI⟩ := (aux_iff_lem_1763 (E := fun j ω => B ω j)).mp hB
    obtain ⟨K, hK, hmem, -⟩ := aux_mem_lem_1470 hI (x := fun j => ξ.Y fun ω => B ω j)
      fun j => ⟨aux_lem_25551 w.A.prod (ξ.mean _ (hU j)), ξ.fix _ (hU j)⟩
    exact finset_eq_lem_58 hK _ hmem
  have E2 : (AuxStruct302.aux_decl_151 fun _ : Fin κ => AuxStruct302.auxDef_12680 (AuxStruct302.aux_decl_151 fun _ : Unit × Fin (m + 1) => AuxStruct302.aux_sym_8746 c)
        (AuxStruct302.smul s (AuxStruct302.aux_decl_151 ζ))).Y X =
      (AuxNs207.add (AuxStruct302.aux_sym_8746 c) (AuxStruct302.smul s (AuxStruct302.aux_decl_151 fun α : aux_sym_10207.AuxNs77.auxDef_993 Unit κ m => ζ ((), α.2)))).Y X' := by
    obtain ⟨hU', hI'⟩ := (aux_iff_lem_1763 (E := fun α ω => X' ω α)).mp h_step_13705
    obtain ⟨h_step_7917, h_step_14577⟩ := (aux_iff_lem_1763 (E := fun j ω => X ω j)).mp hX
    have h_step_39879 : aux_sym_9505 w.A.toAuxStruct53 X' = aux_sym_4518 Finset.univ fun α => aux_sym_9505 w.A.toAuxStruct53 fun o => X' o α :=
      (finset_eq_lem_162 w.A hI' hI'.1).symm
    obtain ⟨K₁, hK₁, hm₁, -⟩ := aux_mem_lem_1470 hI' (x := fun α => c • aux_sym_9505 w.A.toAuxStruct53 fun o => X' o α)
      fun α => ⟨aux_lem_25551 w.A.prod ((AuxStruct302.aux_sym_8746 (w := w) c).mean _ (hU' α)), (AuxStruct302.aux_sym_8746 (w := w) c).fix _ (hU' α)⟩
    obtain ⟨K₂, hK₂, hm₂, -⟩ := aux_mem_lem_1470 hI' (x := fun α => s • (ζ ((), α.2)).Y fun o => X' o α)
      fun α => ⟨aux_lem_25551 w.A.prod ((AuxStruct302.smul s (ζ ((), α.2))).mean _ (hU' α)),
        (AuxStruct302.smul s (ζ ((), α.2))).fix _ (hU' α)⟩
    have hP : ∀ j, (AuxStruct302.aux_decl_151 fun _ : Unit × Fin (m + 1) => AuxStruct302.aux_sym_8746 (w := w) c).Y (fun o => X o j) ∈
        auxDef_11741 w.A (fun o => X o j) :=
      fun j => ⟨(AuxStruct302.aux_decl_151 fun _ : Unit × Fin (m + 1) => AuxStruct302.aux_sym_8746 (w := w) c).fix _ (h_step_7917 j),
        (AuxStruct302.aux_decl_151 fun _ : Unit × Fin (m + 1) => AuxStruct302.aux_sym_8746 (w := w) c).mean _ (h_step_7917 j)⟩
    have hQ : ∀ j, (AuxStruct302.smul s (AuxStruct302.aux_decl_151 ζ)).Y (fun o => X o j) ∈ auxDef_11741 w.A (fun o => X o j) :=
      fun j => ⟨(AuxStruct302.smul s (AuxStruct302.aux_decl_151 ζ)).fix _ (h_step_7917 j), (AuxStruct302.smul s (AuxStruct302.aux_decl_151 ζ)).mean _ (h_step_7917 j)⟩
    have hsplit := (dist_finset_eq_lem_6 w.A h_step_14577 hP hQ).2
    have h_step_4334 : aux_sym_4518 Finset.univ (fun j => (AuxStruct302.aux_decl_151 fun _ : Unit × Fin (m + 1) => AuxStruct302.aux_sym_8746 (w := w) c).Y
        (fun o => X o j)) = c • aux_sym_9505 w.A.toAuxStruct53 X' := by
      rw [h_step_39879, aux_sym_4249.aux_sym_1256.aux_sym_670]
      exact (finset_lem_19 hK₁ _ hm₁).symm
    have h_step_40760 : aux_sym_4518 Finset.univ (fun j => (AuxStruct302.smul s (AuxStruct302.aux_decl_151 ζ)).Y (fun o => X o j)) =
        s • aux_sym_4518 Finset.univ (fun α : (Unit × Fin κ) × Fin (m + 1) => (ζ ((), α.2)).Y fun o => X' o α) := by
      rw [aux_sym_4249.aux_sym_1256.aux_sym_670, finset_lem_19 hK₂ _ hm₂]
      refine aux_eq_lem_11186 fun j _ => ?_
      show s • aux_sym_4518 Finset.univ (fun β => (ζ β).Y fun o => X o j β) = _
      exact aux_sym_4249.aux_sym_1256.aux_sym_670 _ _ _
    show aux_sym_4518 Finset.univ (fun j : Fin κ =>
        (AuxStruct302.aux_decl_151 fun _ : Unit × Fin (m + 1) => AuxStruct302.aux_sym_8746 (w := w) c).Y (fun o => X o j) ⊞₂
          (AuxStruct302.smul s (AuxStruct302.aux_decl_151 ζ)).Y (fun o => X o j)) =
      c • aux_sym_9505 w.A.toAuxStruct53 X' ⊞₂ s • aux_sym_4518 Finset.univ (fun α : (Unit × Fin κ) × Fin (m + 1) => (ζ ((), α.2)).Y fun o => X' o α)
    rw [← hsplit, h_step_4334, h_step_40760]
  rw [aux_sym_10280 A hA, aux_sym_10280 (fun o j => zmodDef_292 (A o j) (X o j)) hM, E2]
  exact key

end aux_sym_10207.aux_sym_142.AuxNs4769.ZmodNnrealNs7

end
