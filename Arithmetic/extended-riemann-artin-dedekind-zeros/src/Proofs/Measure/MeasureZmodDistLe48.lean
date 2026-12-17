module
public import Proofs.Measure.MeasureZmodDistDefs3
public import Proofs.Metric.DistNnrealFinset19
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureZmodNnreal17
public import Proofs.Measure.MeasureZmodDist14
public import Proofs.Measure.MeasureFilterDistEq13
public import Proofs.Measure.MeasureFilterDist32
public import Proofs.Measure.MeasurePrimeFilterLe12
public import Proofs.Measure.MeasurableMeasureIntegrableEq41
public import Proofs.Topology.FilterContinuousDistMem2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs6849

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem zmod_sqrt_le_of_log_lem {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : ℕ} [NeZero Q]
    [NeZero q] {a : ℕ → ℝ → ℝ≥0} (hq : (q : ℝ) * sc.T ^ 10 ≤ Q) (hQ : Real.log Q ≤ sc.T / 2)
    (J : σ → w.AuxNs3805 sc Q a) (ζ : ZmodDistLogStruct2 w sc q a) {B : aux_sym_1797 → σ → ZMod Q} {Z : aux_sym_1797 → σ → ZMod q}
    (h_step_10233 : AuxNs2909 fun o => (B o, Z o)) :
    aux_sym_6129 (w.nnrealFinsetDef (q := fun _ => Q) (a := fun _ => a) J (fun α o => B o α + ((Z o α).val : ZMod Q)))
             (aux_sym_9505 w.A.toAuxStruct53 B) ≤
      Real.sqrt (Fintype.card σ) / sc.T * aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 B) := by
  classical
  set F := aux_sym_9505 w.A.toAuxStruct53 B with hF
  have hpi : AuxNs2909 (fun o α => (B o α, Z o α)) := by
    exact AuxNs207.aux_lem_24513
      (AuxNs207.aux_lem_18682 (Equiv.arrowProdEquivProdArrow σ (fun _ => ZMod Q) (fun _ => ZMod q)).symm) _ h_step_10233
  obtain ⟨h_step_51652, hind⟩ := (aux_iff_lem_1763 (E := fun α o => (B o α, Z o α))).1 hpi
  obtain ⟨hB, aux_sym_5944, h_step_15669⟩ := aux_sym_3104.1 h_step_10233
  obtain ⟨h_step_26539, h_step_34488⟩ := (aux_iff_lem_1763 (E := fun α o => B o α)).1 hB
  have hX : AuxNs2909 fun o => zmodDef_292 (B o) (Z o) :=
    AuxNs207.aux_lem_24513 AuxNs124.aux_lem_29417 _ h_step_10233
  obtain ⟨h_step_24904, -⟩ := (aux_iff_lem_1763 (E := fun α o => zmodDef_292 (B o) (Z o) α)).1 hX
  set a : σ → w.A.M.F := fun α => (J α).Y (fun o => B o α + ((Z o α).val : ZMod Q)) with ha
  set b : σ → w.A.M.F := fun α => ζ.Y (fun o => Z o α) with hb
  set f : σ → w.A.M.F := fun α => aux_sym_9505 w.A.toAuxStruct53 (fun o => B o α) with hf
  have aux_sym_8343 : ∀ α, aux_sym_34 (fun o => (B o α, Z o α)) (a α) ∧ (a α).aux_sym_181 = 0 := fun α =>
    ⟨((J α).fix _ (h_step_24904 α)).mono (aux_sym_1069.aux_lem_24822 (fun o => (B o α, Z o α)) fun p => p.1 + (p.2.val : ZMod Q)),
      (J α).mean _ (h_step_24904 α)⟩
  have hfb : ∀ α, aux_sym_34 (fun o => (B o α, Z o α)) (b α) ∧ (b α).aux_sym_181 = 0 := fun α =>
    ⟨(ζ.fix _ (aux_sym_1069.aux_sym_10511 (h_step_51652 α))).mono (aux_sym_1069.aux_lem_24822 (fun o => (B o α, Z o α)) Prod.snd),
      ζ.mean _ (aux_sym_1069.aux_sym_10511 (h_step_51652 α))⟩
  have hff : ∀ α, aux_sym_34 (fun o => (B o α, Z o α)) (f α) ∧ (f α).aux_sym_181 = 0 := fun α =>
    ⟨(aux_sym_9660 (h_step_26539 α).1).mono (aux_sym_1069.aux_lem_24822 (fun o => (B o α, Z o α)) Prod.fst),
      AuxNs207.aux_eq_zero_lem_1193 _ (h_step_26539 α).1⟩
  have hFf : aux_sym_4518 Finset.univ f = F := aux_sym_9833.finset_eq_lem_162 w.A h_step_34488 fun α => (h_step_26539 α).1
  have h1 : (2 * (1 / 2 : ℝ≥0)) = 1 := by norm_num
  have hL := aux_sym_9833.finset_eq_of_nnreal_lem_4 w.A hind a f aux_sym_8343 hff (1 / 2)
  have hR := aux_sym_9833.finset_eq_of_nnreal_lem_4 w.A hind b f hfb hff (1 / 2)
  rw [h1, one_smul, hFf] at hL hR
  simp only [one_smul] at hL hR
  have hcell : ∀ α, dist (a α ⊞₂ f α) (b α ⊞₂ f α) ≤ 1 / sc.T := by
    intro α
    have h := ζ.cell Q hq hQ (J α) (fun o => B o α) (fun o => Z o α) (h_step_51652 α)
    have he : aux_sym_76 (fun o => B o α) (aux_sym_1850 fun o => Z o α) = fun o => B o α + ((Z o α).val : ZMod Q) := by
      funext o
      simp [aux_sym_76, aux_sym_1850]
    rw [he] at h
    exact h
  have hfix : ∀ k, aux_sym_34 (fun o => (B o k, Z o k)) (a k ⊞₂ f k) ∧ (a k ⊞₂ f k).aux_sym_181 = 0 := fun k =>
    ⟨AuxNs1721.aux_sym_459 (aux_sym_8343 k).1 (hff k).1, by rw [aux_sym_6440.aux_eq_lem_2289, (aux_sym_8343 k).2, (hff k).2, add_zero]⟩
  have h_step_43676 : ∀ k, aux_sym_34 (fun o => (B o k, Z o k)) (b k ⊞₂ f k) ∧ (b k ⊞₂ f k).aux_sym_181 = 0 := fun k =>
    ⟨AuxNs1721.aux_sym_459 (hfb k).1 (hff k).1, by rw [aux_sym_6440.aux_eq_lem_2289, (hfb k).2, (hff k).2, add_zero]⟩
  have aux_sym_5488 := aux_sym_9833.dist_finset_eq_lem_8 w.A hind _ _ hfix h_step_43676
  have hT : (0 : ℝ) < sc.T := by linarith [sc.aux_sym_5686]
  have h_step_40507 : dist (aux_sym_4518 Finset.univ fun k => a k ⊞₂ f k) (aux_sym_4518 Finset.univ fun k => b k ⊞₂ f k) ≤
      Real.sqrt (Fintype.card σ) / sc.T := by
    have hs : dist (aux_sym_4518 Finset.univ fun k => a k ⊞₂ f k) (aux_sym_4518 Finset.univ fun k => b k ⊞₂ f k) ^ 2 ≤
        (Real.sqrt (Fintype.card σ) / sc.T) ^ 2 := by
      rw [aux_sym_5488, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      calc ∑ k, dist (a k ⊞₂ f k) (b k ⊞₂ f k) ^ 2 ≤ ∑ _k : σ, (1 / sc.T) ^ 2 :=
            Finset.sum_le_sum fun k _ => pow_le_pow_left₀ dist_nonneg (hcell k) 2
        _ = (Fintype.card σ : ℝ) / sc.T ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_pow, one_pow]; ring
    exact (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 hs
  have hpz : aux_sym_34 Z (aux_sym_4518 Finset.univ b) ∧ (aux_sym_4518 Finset.univ b).aux_sym_181 = 0 :=
    ⟨(AuxStruct302.aux_decl_151 fun _ : σ => ζ.toAuxStruct302).fix Z aux_sym_5944, (AuxStruct302.aux_decl_151 fun _ : σ => ζ.toAuxStruct302).mean Z aux_sym_5944⟩
  have h_step_36465 : aux_sym_6129 (aux_sym_4518 Finset.univ b) F = 0 := by
    have h := AuxNs2796.aux_eq_lem_7479 h_step_15669.symm (aux_lem_17726 hpz.2) hpz.1 ((aux_lem_5172 B).1.zero) (aux_sym_9660 hB.1)
    rwa [aux_sym_4274, aux_eq_zero_lem_1076] at h
  have e1 := AuxNs3948.eq_of_nnreal_lem_143 F (aux_sym_4518 Finset.univ a) 1
  have e2 := AuxNs3948.eq_of_nnreal_lem_143 F (aux_sym_4518 Finset.univ b) 1
  rw [one_smul, hL] at e1
  rw [one_smul, hR] at e2
  have hq4 := dist_le_lem_38 (aux_sym_4518 Finset.univ fun k => a k ⊞₂ f k) (aux_sym_4518 Finset.univ fun k => b k ⊞₂ f k) F 0
  rw [aux_eq_zero_lem_235, aux_eq_zero_lem_235] at hq4
  have hn : dist F 0 = aux_sym_2804 F := rfl
  rw [hn] at hq4
  have h_step_27243 : 0 ≤ aux_sym_2804 F := dist_nonneg
  change aux_sym_6129 (aux_sym_4518 Finset.univ a) F ≤ _
  rw [aux_sym_876] at h_step_36465
  rw [aux_sym_876 (aux_sym_4518 Finset.univ fun k => a k ⊞₂ f k) F,
    aux_sym_876 (aux_sym_4518 Finset.univ fun k => b k ⊞₂ f k) F] at hq4
  have hm := mul_le_mul_of_nonneg_right h_step_40507 h_step_27243
  rw [aux_sym_876]
  linarith

end aux_sym_10207.AuxNs200.AuxNs6849
