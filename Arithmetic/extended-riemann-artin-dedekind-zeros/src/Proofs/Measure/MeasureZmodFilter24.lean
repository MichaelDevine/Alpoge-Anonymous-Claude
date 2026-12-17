module
public import Proofs.Measure.MeasureZmodFilter7
import Proofs.Measure.MeasureDistSqrt2
import Proofs.Measure.MeasureFilterNnrealEq6
import Proofs.Measure.MeasureNnrealFinset6
import Proofs.Measure.MeasureFilterDistEqZero3
import Proofs.Metric.DistNnrealFinsetEq12
import Proofs.Measure.MeasureFilterDist32
import Proofs.Measure.MeasurableMeasureFinsetLe2
import Proofs.Measure.MeasurableMeasureEnnreal3
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Measure.MeasureZmodFinsetIff2
import Proofs.Measure.MeasureDistLogLe13

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.AuxNs3708

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

private def auxDef_8744 (G : Type) (κ m : ℕ) : G × AuxStruct196 κ m ≃ auxDef_993 G κ m where
  toFun p := ((p.1, p.2.1), p.2.2)
  invFun α := (α.1.1, (α.1.2, α.2))
  left_inv _ := rfl
  right_inv _ := rfl

private def zmodDef_50 (G : Type) (κ m N₁ : ℕ) : (auxDef_993 G κ m → ZMod N₁) ≃ (G → AuxStruct196 κ m → ZMod N₁) where
  toFun D g β := D ((g, β.1), β.2)
  invFun F α := F α.1.1 (α.1.2, α.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem of_nnreal_lem_78 {w : aux_sym_9833.AuxNs1686} {G Γ : Type} [Fintype G] [DecidableEq G] [Fintype Γ] (lam : ℝ≥0)
    (u : AuxStruct302 w Γ) (A : aux_sym_1797 → G → Γ) (hA : AuxNs2909 A) :
    (AuxStruct302.aux_decl_151 fun _ : G => AuxNs207.nnreal_aux lam id u).Y A =
      (AuxNs207.add (AuxStruct302.aux_sym_8746 lam) (AuxStruct302.aux_decl_151 fun _ : G => u)).Y A := by
  set Z : G → aux_sym_1797 → Γ := fun g o => A o g with h_step_28647
  obtain ⟨aux_sym_5944, h_step_23585⟩ := aux_iff_lem_1763.1 (show AuxNs2909 fun o g => Z g o from hA)
  have hI : Indep (fun ω g => Z g ω) (fun _ : aux_sym_1797 => ()) := AuxNs325.aux_lem_29309 (Loc.aux_decl_151 h_step_23585.1)
  have hC : ∀ g, AuxNs5943 (auxDef_11741 w.A (Z g)) := fun g => aux_lem_16178 w.A (Z g)
  have hN : ∀ g, ∀ y ∈ auxDef_11741 w.A (Z g), AuxNs3846 y ∧ aux_sym_34 (Z g) y := fun g y hy => ⟨aux_lem_17726 hy.2, hy.1⟩
  have hu : ∀ g, u.Y (Z g) ∈ auxDef_11741 w.A (Z g) := fun g => ⟨u.fix _ (aux_sym_5944 g), u.mean _ (aux_sym_5944 g)⟩
  have hp : ∀ g, (AuxStruct302.aux_sym_8746 (w := w) lam).Y (Z g) ∈ auxDef_11741 w.A (Z g) := fun g =>
    ⟨(AuxStruct302.aux_sym_8746 lam).fix _ (aux_sym_5944 g), (AuxStruct302.aux_sym_8746 lam).mean _ (aux_sym_5944 g)⟩
  have hr := (dist_finset_eq_lem_9 (W := w.A.toAuxStruct53) h_step_23585 hI hC hN hu hp (aux_sym_7357.aux_sym_7504.aux_sym_10174 (w := w) _)
    (aux_sym_7357.aux_sym_7504.aux_sym_10174 (w := w) _)).2.2.2
  have hF : aux_sym_4518 Finset.univ (fun g => lam • aux_sym_9505 w.A.toAuxStruct53 (Z g)) =
      lam • aux_sym_9505 w.A.toAuxStruct53 (fun ω g => Z g ω) := by
    rw [← aux_eq_lem_4154 w.A.toAuxStruct53 h_step_23585 h_step_23585.1, aux_sym_9833.aux_sym_4646, aux_sym_9833.aux_sym_670]
    simp only [Pi.one_apply, one_smul]
  show (aux_sym_4518 Finset.univ fun g => u.Y (Z g) ⊞₂ lam • aux_sym_9505 w.A.toAuxStruct53 fun o => id (Z g o)) =
    lam • aux_sym_9505 w.A.toAuxStruct53 A ⊞₂ aux_sym_4518 Finset.univ fun g => u.Y (Z g)
  have hr' : (aux_sym_4518 Finset.univ fun g => u.Y (Z g) ⊞₂ lam • aux_sym_9505 w.A.toAuxStruct53 fun o => id (Z g o)) =
      aux_sym_4518 Finset.univ (fun g => u.Y (Z g)) ⊞₂ aux_sym_4518 Finset.univ (fun g => lam • aux_sym_9505 w.A.toAuxStruct53 (Z g)) :=
    hr.symm
  rw [hr', hF, aux_sym_7494]

private theorem of_zmod_nnreal_lem_97 {w : aux_sym_9833.AuxNs1686} {G : Type} [Fintype G] [DecidableEq G] {κ m N₁ : ℕ} [NeZero N₁]
    (y : auxDef_993 G κ m → AuxStruct302 w (ZMod N₁)) (a : ℝ≥0) (X : aux_sym_1797 → auxDef_993 G κ m → ZMod N₁) (hX : AuxNs2909 X) :
    (AuxNs207.aux_sym_254 (zmodDef_50 G κ m N₁) (AuxNs207.aux_lem_18682 _)
        (AuxStruct302.aux_decl_151 fun g : G => AuxStruct302.smul a (AuxStruct302.aux_decl_151 fun β : AuxStruct196 κ m => y ((g, β.1), β.2)))).Y X =
      (AuxStruct302.smul a (AuxStruct302.aux_decl_151 y)).Y X := by
  set V : auxDef_993 G κ m → aux_sym_1797 → ZMod N₁ := fun α o => X o α with h_step_49860
  obtain ⟨hV, h_step_23585⟩ := aux_iff_lem_1763.1 (show AuxNs2909 fun o α => V α o from hX)
  obtain ⟨𝒦, hK, hmem, -⟩ := aux_mem_lem_1470 (W := w.A.toAuxStruct53) h_step_23585 (x := fun α => (y α).Y (V α))
    (fun α => ⟨aux_lem_17726 ((y α).mean _ (hV α)), (y α).fix _ (hV α)⟩)
  show (aux_sym_4518 Finset.univ fun g => a • aux_sym_4518 Finset.univ fun β : AuxStruct196 κ m => (y ((g, β.1), β.2)).Y (V ((g, β.1), β.2))) =
    a • aux_sym_4518 Finset.univ fun α => (y α).Y (V α)
  have e1 : aux_sym_4518 Finset.univ (fun α => (y α).Y (V α)) =
      aux_sym_4518 Finset.univ fun g : G => aux_sym_4518 Finset.univ fun β : AuxStruct196 κ m => (y ((g, β.1), β.2)).Y (V ((g, β.1), β.2)) := by
    rw [hK.finset_eq_lem_158 (auxDef_8744 G κ m).toEmbedding (fun α => hmem α)
      (fun α hα => absurd ⟨(auxDef_8744 G κ m).symm α, (auxDef_8744 G κ m).apply_symm_apply α⟩ hα)]
    exact hK.finset_eq_lem_2 (fun q => hmem _)
  rw [e1, aux_sym_4249.aux_sym_1256.aux_sym_670]

theorem card_of_zmod_nnreal_lem {w : aux_sym_9833.AuxNs1686} {G : Type} [Fintype G] [DecidableEq G] [Nonempty G] {κ m N N₁ : ℕ}
    [NeZero N] [NeZero N₁] (𝓔 : Finset (AuxStruct196 κ m → ℤ)) (u : AuxStruct302 w (aux_sym_8954 𝓔 N))
    (y : auxDef_993 G κ m → AuxStruct302 w (ZMod N₁)) (a lam : ℝ≥0) (δ : ℝ)
    (h : ∀ g : G, Le (zmodFinsetDef_5 (𝓔 := 𝓔) (N₁ := N₁)) u
      (AuxStruct302.smul a (AuxStruct302.aux_decl_151 fun β : AuxStruct196 κ m => y ((g, β.1), β.2))) δ) :
    Le (zmodFinsetDef_14 𝓔 N N₁) (AuxStruct302.aux_decl_151 fun _ : G => AuxNs207.nnreal_aux lam id u)
      (AuxNs207.add (AuxStruct302.aux_sym_8746 lam) (AuxStruct302.smul a (AuxStruct302.aux_decl_151 y))) (√(Fintype.card G) * δ) := by
  classical
  have hpi := AuxNs207.sqrt_sum_lem_2 (act := fun _ : G => zmodFinsetDef_5 (𝓔 := 𝓔) (N₁ := N₁)) (F := fun _ : G => u)
    (G := fun g => AuxStruct302.smul a (AuxStruct302.aux_decl_151 fun β : AuxStruct196 κ m => y ((g, β.1), β.2))) (δ := fun _ => δ) h
  have hc0 := AuxNs207.aux_lem_28672 hpi (AuxNs207.aux_lem_18682 (zmodDef_50 G κ m N₁))
  have hc : Le (zmodFinsetDef_14 𝓔 N N₁) (AuxStruct302.aux_decl_151 fun _ : G => u)
      (AuxNs207.aux_sym_254 (zmodDef_50 G κ m N₁) (AuxNs207.aux_lem_18682 _)
        (AuxStruct302.aux_decl_151 fun g : G => AuxStruct302.smul a (AuxStruct302.aux_decl_151 fun β : AuxStruct196 κ m => y ((g, β.1), β.2))))
      (√(∑ _ : G, δ ^ 2)) := hc0
  have hn : AuxNs207.aux_sym_7087 (AuxNs207.aux_sym_254 (zmodDef_50 G κ m N₁) (AuxNs207.aux_lem_18682 _)
        (AuxStruct302.aux_decl_151 fun g : G => AuxStruct302.smul a (AuxStruct302.aux_decl_151 fun β : AuxStruct196 κ m => y ((g, β.1), β.2))))
      (AuxStruct302.smul a (AuxStruct302.aux_decl_151 y)) 0 := fun X hX => by rw [of_zmod_nnreal_lem_97 y a X hX, dist_self]
  have hc' := AuxNs207.aux_lem_32163 hc hn
  have hb : ∀ d, Function.Bijective fun x => zmodFinsetDef_14 𝓔 N N₁ x d := hc.1
  have hp := AuxNs207.of_nnreal_lem_229 (w := w) hb lam id id (fun d x => zmodFinsetDef_14 𝓔 N N₁ x d) (fun d => (hb d).1)
    (fun _ _ => rfl)
  have hp' : Le (zmodFinsetDef_14 𝓔 N N₁) (AuxStruct302.aux_sym_8746 (w := w) (Γ := G → aux_sym_8954 𝓔 N) lam)
      (AuxStruct302.aux_sym_8746 (w := w) (Γ := auxDef_993 G κ m → ZMod N₁) lam) 0 := by
    rw [MeasureFilterNs11.eq_of_nnreal_lem_216 lam, MeasureFilterNs11.eq_of_nnreal_lem_216 lam]
    exact hp
  have ha := AuxNs207.aux_lem_398 hp' hc'
  have hn2 : AuxNs207.aux_sym_7087 (AuxNs207.add (AuxStruct302.aux_sym_8746 lam) (AuxStruct302.aux_decl_151 fun _ : G => u))
      (AuxStruct302.aux_decl_151 fun _ : G => AuxNs207.nnreal_aux lam id u) 0 := fun A hA => by rw [of_nnreal_lem_78 lam u A hA, dist_self]
  have hl := AuxNs207.aux_lem_9056 ha hn2
  refine ⟨hl.1, fun A X h_step_34477 => ?_⟩
  have hd := hl.2 A X h_step_34477
  obtain ⟨hA, -, -⟩ := aux_sym_3104.1 (show AuxNs2909 (aux_sym_352 A X) from h_step_34477)
  obtain ⟨hA', h_step_32590⟩ := aux_iff_lem_1763.1 (show AuxNs2909 fun o g => A o g from hA)
  obtain ⟨aux_sym_6713⟩ := ‹Nonempty G›
  obtain ⟨E, hE, h_step_7257⟩ := aux_lem_9289 (AuxStruct196 κ m → ZMod N₁) (h_step_32590.1 aux_sym_6713)
  have h0 := (h aux_sym_6713).2 (fun o => A o aux_sym_6713) E (aux_sym_3104.2 ⟨hA' aux_sym_6713, hE, h_step_7257.symm⟩)
  have hδ : 0 ≤ δ := dist_nonneg.trans h0
  refine hd.trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hδ]
  ring

end AuxNs3708

end aux_sym_10207.AuxNs77
