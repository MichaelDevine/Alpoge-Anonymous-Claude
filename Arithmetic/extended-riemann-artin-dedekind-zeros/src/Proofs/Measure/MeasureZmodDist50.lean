module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureDistSqrt
public import Proofs.Metric.DistNnrealFinset19
public import Proofs.Metric.DistNnrealFinset16
public import Proofs.Metric.DistNnrealEq8
public import Proofs.Measure.MeasureZmodEventuallyDefs10
public import Proofs.Measure.MeasurePrimeFilterLe12

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem aux_lem_17303 {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)] [∀ α, Fintype (Δ α)]
    {A : aux_sym_1797 → ∀ α, Γ α} {X : aux_sym_1797 → ∀ α, Δ α} (h : AuxNs2909 (aux_sym_352 A X)) :
    (∀ α, AuxNs2909 fun o => (A o α, X o α)) ∧ AuxNs2970 fun α o => (A o α, X o α) := by
  have hu : AuxNs2909 (fun o (α : σ) => (A o α, X o α)) :=
    AuxNs207.aux_lem_24513 (f := fun p α => (p.1 α, p.2 α))
      (AuxNs207.aux_lem_18682
        { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }) _ h
  exact aux_iff_lem_1763.1 hu

theorem card_of_log_nnreal_lem_5 {qs Qs : σ → ℕ} [∀ α, NeZero (qs α)] [∀ α, NeZero (Qs α)]
    {as : σ → ℕ → ℝ → ℝ≥0} (hQ : ∀ α, (qs α : ℝ) * sc.T ^ 10 ≤ Qs α) (h_step_49029 : ∀ α, Real.log (Qs α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hT : auxDef_12108 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (J : ∀ α, w.AuxNs3805 sc (Qs α) (as α)) {ζ : ∀ α, ZmodDistLogStruct2 w sc (qs α) (as α)} (hζ : ∀ α, ZmodNnrealStruct (ζ α)) :
    aux_sym_7087 (aux_decl_105 1 qs (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302)) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)
      (aux_decl_302 sc 1 * √(Fintype.card σ)) := by
  intro X hX
  obtain ⟨A, hA, h_step_34477⟩ := aux_lem_9289 (∀ α, ZMod (Qs α)) hX.1
  have h_step_27813 : AuxNs2909 (aux_sym_352 X A) := aux_sym_3104.2 ⟨hX, hA, h_step_34477.symm⟩
  have h_step_50664 : AuxNs2909 (aux_sym_352 A X) := aux_sym_3104.2 ⟨hA, hX, h_step_34477⟩
  obtain ⟨hcu, hci⟩ := aux_lem_17303 h_step_50664
  have hXs := (aux_iff_lem_1763 (E := fun α o => X o α)).1 hX
  have hAs := (aux_iff_lem_1763 (E := fun α o => A o α)).1 hA
  have h_step_36046 : aux_sym_34 X ((AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302).Y X) := (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302).fix X hX
  have h_step_54789 : AuxNs3846 ((AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302).Y X) := aux_lem_17726 ((AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302).mean X hX)
  have h_step_36715 : aux_decl_921 X ((AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302).Y X ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 A) =
      (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302).Y X :=
    aux_sym_10207.AuxNs204.eq_of_nnreal_lem_279 w.A.toAuxStruct53 hX.1 hA.1 h_step_34477.symm h_step_54789 h_step_36046 1
  show dist ((push (zmodNnrealDef_24 1 qs (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302))).Y X) _ ≤ _
  rw [aux_eq_lem_14559 _ X A h_step_27813, ← h_step_36715]
  refine (AuxNs57.dist_le_lem_256 X _ _).trans ?_
  show dist (AuxStruct302.auxDef_6884 (fun α => (J α).toAuxStruct96.toAuxStruct302) (fun o => zmodDef_292 (A o) (X o)) ⊞₂
      (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 A)
    (AuxStruct302.auxDef_6884 (fun α => (ζ α).toAuxStruct302) X ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 A) ≤ _
  have hF : aux_sym_9505 w.A.toAuxStruct53 A = aux_sym_4518 Finset.univ fun α => aux_sym_9505 w.A.toAuxStruct53 fun o => A o α :=
    (finset_eq_lem_162 w.A hAs.2 fun α => (hAs.1 α).1).symm
  rw [one_smul, hF]
  set h_step_54834 : ∀ α, aux_sym_1797 → ZMod (Qs α) × ZMod (qs α) := fun α o => (A o α, X o α) with h_step_6856
  set x : σ → w.A.M.F := fun α => (J α).Y (aux_sym_76 (fun o => A o α) (aux_sym_1850 fun o => X o α)) with hx
  set x' : σ → w.A.M.F := fun α => (ζ α).Y fun o => X o α with hx'
  set f : σ → w.A.M.F := fun α => aux_sym_9505 w.A.toAuxStruct53 fun o => A o α with hf
  have hS : ∀ α, (fun o => zmodDef_292 (A o) (X o) α) = aux_sym_76 (fun o => A o α) (aux_sym_1850 fun o => X o α) := by
    intro α
    funext o
    simp [zmodDef_292, aux_sym_76, aux_sym_1850]
  have aux_sym_5952 : AuxStruct302.auxDef_6884 (fun α => (J α).toAuxStruct96.toAuxStruct302) (fun o => zmodDef_292 (A o) (X o)) = aux_sym_4518 Finset.univ x := by
    unfold AuxStruct302.auxDef_6884
    refine congrArg _ (funext fun α => ?_)
    show (J α).Y _ = _
    rw [hS α]
  have aux_sym_5944 : AuxStruct302.auxDef_6884 (fun α => (ζ α).toAuxStruct302) X = aux_sym_4518 Finset.univ x' := rfl
  rw [aux_sym_5952, aux_sym_5944]
  have hmem : ∀ α, x α ∈ auxDef_11741 w.A (h_step_54834 α) ∧ x' α ∈ auxDef_11741 w.A (h_step_54834 α) ∧
      f α ∈ auxDef_11741 w.A (h_step_54834 α) := by
    intro α
    have h_step_13381 : AuxNs2909 fun o => A o α := hAs.1 α
    have h_step_6166 : AuxNs2909 fun o => X o α := hXs.1 α
    have hind : Indep (fun o => A o α) (aux_sym_1850 fun o => X o α) :=
      ((aux_sym_3104 (E := fun o => A o α) (E' := fun o => X o α)).1 (hcu α)).2.2.mono
        (fun o o' h => h) (fun o o' h => by simp only [aux_sym_1850, h])
    have h_step_13458 : AuxNs2909 (aux_sym_76 (fun o => A o α) (aux_sym_1850 fun o => X o α)) := aux_sym_4249.aux_sym_1256.AuxNs423.of_zmod_lem_130 h_step_13381 hind
    have h_step_24276 : auxDef_10189 (aux_sym_76 (fun o => A o α) (aux_sym_1850 fun o => X o α)) (h_step_54834 α) := fun o o' h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      simp only [aux_sym_76, aux_sym_1850]
      rw [h1, h2]
    refine ⟨⟨((J α).fix _ h_step_13458).mono h_step_24276, (J α).mean _ h_step_13458⟩,
      ⟨((ζ α).fix _ h_step_6166).mono fun o o' h => (Prod.mk.inj h).2, (ζ α).mean _ h_step_6166⟩,
      ⟨(aux_sym_9660 h_step_13381.1).mono fun o o' h => (Prod.mk.inj h).1, ?_⟩⟩
    simpa using AuxStruct302.eq_zero_of_nnreal_lem_8 (w := w) (1 : ℝ≥0) _ h_step_13381
  have hxf : ∀ α, x α ⊞₂ f α ∈ auxDef_11741 w.A (h_step_54834 α) := fun α =>
    ⟨aux_sym_4249.aux_sym_1256.AuxNs1721.aux_sym_459 (hmem α).1.1 (hmem α).2.2.1, by
      rw [aux_sym_6440.aux_eq_lem_2289, (hmem α).1.2, (hmem α).2.2.2, add_zero]⟩
  have h_step_22000 : ∀ α, x' α ⊞₂ f α ∈ auxDef_11741 w.A (h_step_54834 α) := fun α =>
    ⟨aux_sym_4249.aux_sym_1256.AuxNs1721.aux_sym_459 (hmem α).2.1.1 (hmem α).2.2.1, by
      rw [aux_sym_6440.aux_eq_lem_2289, (hmem α).2.1.2, (hmem α).2.2.2, add_zero]⟩
  rw [(dist_finset_eq_lem_6 w.A hci (fun α => (hmem α).1) (fun α => (hmem α).2.2)).2,
    (dist_finset_eq_lem_6 w.A hci (fun α => (hmem α).2.1) (fun α => (hmem α).2.2)).2]
  have hsq := (dist_finset_eq_lem_6 w.A hci hxf h_step_22000).1
  have aux_sym_9572 : 1 ≤ sc.T := by linarith [sc.aux_sym_5686]
  have h_step_19614 : 0 < sc.T := by linarith
  have h_step_4604 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 2 := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    rw [← Real.sqrt_eq_rpow] at h1
    have h3 := Real.sq_sqrt h_step_19614.le
    have h2 : (2 : ℝ) ≤ √sc.T := by nlinarith [Real.sqrt_nonneg sc.T, sc.aux_sym_5686]
    nlinarith [Real.sqrt_nonneg sc.T]
  have hcell : ∀ α, dist (x α ⊞₂ f α) (x' α ⊞₂ f α) ≤ 1 / sc.T := fun α =>
    (ζ α).cell (Qs α) (hQ α) ((h_step_49029 α).trans h_step_4604) (J α) (fun o => A o α) (fun o => X o α) (hcu α)
  have hT : 1 ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4786 : 0 < sc.T := by linarith
  have aux_sym_5488 : dist (aux_sym_4518 Finset.univ fun α => x α ⊞₂ f α) (aux_sym_4518 Finset.univ fun α => x' α ⊞₂ f α) ^ 2 ≤
      (1 / sc.T * √(Fintype.card σ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hsq]
    calc ∑ α, dist (x α ⊞₂ f α) (x' α ⊞₂ f α) ^ 2 ≤ ∑ _α : σ, (1 / sc.T) ^ 2 :=
          Finset.sum_le_sum fun α _ => pow_le_pow_left₀ dist_nonneg (hcell α) 2
      _ = (1 / sc.T) ^ 2 * Fintype.card σ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have aux_sym_1538 : dist (aux_sym_4518 Finset.univ fun α => x α ⊞₂ f α) (aux_sym_4518 Finset.univ fun α => x' α ⊞₂ f α) ≤
      1 / sc.T * √(Fintype.card σ) := by
    have h := Real.sqrt_le_sqrt aux_sym_5488
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by positivity)] at h
  have h_step_1806 : 1 / sc.T ≤ aux_decl_302 sc 1 := by
    unfold aux_decl_302
    have h1 : sc.T ^ (-1 : ℝ) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
    rw [Real.rpow_neg_one] at h1
    rw [one_div]
    exact h1
  exact aux_sym_1538.trans (mul_le_mul_of_nonneg_right h_step_1806 (Real.sqrt_nonneg _))

end aux_sym_10207.aux_sym_7357
