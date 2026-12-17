module

public import Proofs.Measure.MeasureZmodNnreal17
public import Proofs.Measure.MeasureZmodDistDefs3
public import Proofs.Measure.MeasureZmodDistDefs2
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasurePrimeExpDefs
public import Proofs.Measure.MeasureZmodDistLe49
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

namespace aux_sym_10207.AuxNs124.AuxNs5405

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124 aux_sym_10207.AuxNs207

theorem aux_lem_5370 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
    [∀ α, Fintype (Δ α)] {A : aux_sym_1797 → ∀ α, Γ α} {X : aux_sym_1797 → ∀ α, Δ α} (h : AuxNs2909 (aux_sym_352 A X)) :
    (∀ α, AuxNs2909 fun o => (A o α, X o α)) ∧ AuxNs2970 fun α o => (A o α, X o α) := by
  have hu : AuxNs2909 (fun o (α : σ) => (A o α, X o α)) :=
    AuxNs207.aux_lem_24513 (f := fun p α => (p.1 α, p.2 α))
      (AuxNs207.aux_lem_18682
        { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }) _ h
  exact aux_iff_lem_1763.1 hu

theorem dist_nnreal_le_of_zmod_lem_4 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ] {N Q : σ → ℕ}
    [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0}
    (hQ : ∀ α, (N α : ℝ) * sc.T ^ 10 ≤ Q α) (h_step_49029 : ∀ α, Real.log (Q α) ≤ sc.T / 2)
    (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) (ζ : ∀ α, ZmodDistLogStruct2 w sc (N α) (st α))
    {B : aux_sym_1797 → ∀ α, ZMod (Q α)} {W : aux_sym_1797 → ∀ α, ZMod (N α)} (h_step_41714 : AuxNs2909 (aux_sym_352 B W)) :
    dist (AuxStruct302.auxDef_6884 (fun α => (J α).toAuxStruct96.toAuxStruct302) (fun o => zmodDef_292 (B o) (W o)) ⊞₂
        (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 B)
      (AuxStruct302.auxDef_6884 (fun α => (ζ α).toAuxStruct302) W ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 B) ≤
      1 / sc.T * √(Fintype.card σ) := by
  obtain ⟨hcu, hci⟩ := aux_lem_5370 h_step_41714
  have hB : AuxNs2909 B := (aux_sym_3104.1 h_step_41714).1
  have hW : AuxNs2909 W := (aux_sym_3104.1 h_step_41714).2.1
  have hWs := (aux_iff_lem_1763 (E := fun α o => W o α)).1 hW
  have hBs := (aux_iff_lem_1763 (E := fun α o => B o α)).1 hB
  have hF : aux_sym_9505 w.A.toAuxStruct53 B = aux_sym_4518 Finset.univ fun α => aux_sym_9505 w.A.toAuxStruct53 fun o => B o α :=
    (finset_eq_lem_162 w.A hBs.2 fun α => (hBs.1 α).1).symm
  rw [one_smul, hF]
  set h_step_54834 : ∀ α, aux_sym_1797 → ZMod (Q α) × ZMod (N α) := fun α o => (B o α, W o α) with h_step_6856
  set x : σ → w.A.M.F := fun α => (J α).Y (aux_sym_76 (fun o => B o α) (aux_sym_1850 fun o => W o α)) with hx
  set x' : σ → w.A.M.F := fun α => (ζ α).Y fun o => W o α with hx'
  set f : σ → w.A.M.F := fun α => aux_sym_9505 w.A.toAuxStruct53 fun o => B o α with hf
  have hS : ∀ α, (fun o => zmodDef_292 (B o) (W o) α) = aux_sym_76 (fun o => B o α) (aux_sym_1850 fun o => W o α) := by
    intro α
    funext o
    simp [zmodDef_292, aux_sym_76, aux_sym_1850]
  have aux_sym_5952 : AuxStruct302.auxDef_6884 (fun α => (J α).toAuxStruct96.toAuxStruct302) (fun o => zmodDef_292 (B o) (W o)) = aux_sym_4518 Finset.univ x := by
    unfold AuxStruct302.auxDef_6884
    refine congrArg _ (funext fun α => ?_)
    show (J α).Y _ = _
    rw [hS α]
  have aux_sym_5944 : AuxStruct302.auxDef_6884 (fun α => (ζ α).toAuxStruct302) W = aux_sym_4518 Finset.univ x' := rfl
  rw [aux_sym_5952, aux_sym_5944]
  have hmem : ∀ α, x α ∈ auxDef_11741 w.A (h_step_54834 α) ∧ x' α ∈ auxDef_11741 w.A (h_step_54834 α) ∧
      f α ∈ auxDef_11741 w.A (h_step_54834 α) := by
    intro α
    have h_step_8147 : AuxNs2909 fun o => B o α := hBs.1 α
    have h_step_47483 : AuxNs2909 fun o => W o α := hWs.1 α
    have hind : Indep (fun o => B o α) (aux_sym_1850 fun o => W o α) :=
      ((aux_sym_3104 (E := fun o => B o α) (E' := fun o => W o α)).1 (hcu α)).2.2.mono
        (fun o o' h => h) (fun o o' h => by simp only [aux_sym_1850, h])
    have h_step_13458 : AuxNs2909 (aux_sym_76 (fun o => B o α) (aux_sym_1850 fun o => W o α)) := aux_sym_4249.aux_sym_1256.AuxNs423.of_zmod_lem_130 h_step_8147 hind
    have h_step_24276 : auxDef_10189 (aux_sym_76 (fun o => B o α) (aux_sym_1850 fun o => W o α)) (h_step_54834 α) := fun o o' h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      simp only [aux_sym_76, aux_sym_1850]
      rw [h1, h2]
    refine ⟨⟨((J α).fix _ h_step_13458).mono h_step_24276, (J α).mean _ h_step_13458⟩,
      ⟨((ζ α).fix _ h_step_47483).mono fun o o' h => (Prod.mk.inj h).2, (ζ α).mean _ h_step_47483⟩,
      ⟨(aux_sym_9660 h_step_8147.1).mono fun o o' h => (Prod.mk.inj h).1, ?_⟩⟩
    simpa using AuxStruct302.eq_zero_of_nnreal_lem_8 (w := w) (1 : ℝ≥0) _ h_step_8147
  have hxf : ∀ α, x α ⊞₂ f α ∈ auxDef_11741 w.A (h_step_54834 α) := fun α =>
    ⟨aux_sym_4249.aux_sym_1256.AuxNs1721.aux_sym_459 (hmem α).1.1 (hmem α).2.2.1, by
      rw [aux_sym_6440.aux_eq_lem_2289, (hmem α).1.2, (hmem α).2.2.2, add_zero]⟩
  have h_step_22000 : ∀ α, x' α ⊞₂ f α ∈ auxDef_11741 w.A (h_step_54834 α) := fun α =>
    ⟨aux_sym_4249.aux_sym_1256.AuxNs1721.aux_sym_459 (hmem α).2.1.1 (hmem α).2.2.1, by
      rw [aux_sym_6440.aux_eq_lem_2289, (hmem α).2.1.2, (hmem α).2.2.2, add_zero]⟩
  rw [(dist_finset_eq_lem_6 w.A hci (fun α => (hmem α).1) (fun α => (hmem α).2.2)).2,
    (dist_finset_eq_lem_6 w.A hci (fun α => (hmem α).2.1) (fun α => (hmem α).2.2)).2]
  have hsq := (dist_finset_eq_lem_6 w.A hci hxf h_step_22000).1
  have hcell : ∀ α, dist (x α ⊞₂ f α) (x' α ⊞₂ f α) ≤ 1 / sc.T := fun α =>
    (ζ α).cell (Q α) (hQ α) (h_step_49029 α) (J α) (fun o => B o α) (fun o => W o α) (hcu α)
  have aux_sym_4786 : 0 < sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_5488 : dist (aux_sym_4518 Finset.univ fun α => x α ⊞₂ f α) (aux_sym_4518 Finset.univ fun α => x' α ⊞₂ f α) ^ 2 ≤
      (1 / sc.T * √(Fintype.card σ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hsq]
    calc ∑ α, dist (x α ⊞₂ f α) (x' α ⊞₂ f α) ^ 2 ≤ ∑ _α : σ, (1 / sc.T) ^ 2 :=
          Finset.sum_le_sum fun α _ => pow_le_pow_left₀ dist_nonneg (hcell α) 2
      _ = (1 / sc.T) ^ 2 * Fintype.card σ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have h := Real.sqrt_le_sqrt aux_sym_5488
  rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by positivity)] at h

theorem log_nnreal_le_lem_24 (hS : expNnrealDef_4) :
    ∃ c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (ζ : ∀ α, ZmodDistLogStruct2 w sc (N α) (st α)) (aux_sym_8064 : ℝ), 2 ≤ aux_sym_8064 →
      auxDef_2464 e N (|u| * aux_sym_8064) 1 →
      AuxNs207.aux_sym_7087 (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N) (zmodDef_145 e (fun α => (ζ α).toAuxStruct302) u)
        (√(Fintype.card σ) * (5 * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + 10 / sc.T)) := by
  refine ⟨10, ?_⟩
  intro w sc g _ _ Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ H h_step_10179 J u _ ζ aux_sym_8064 h_step_34109 aux_sym_3898 Z aux_sym_5944
  have hT : 100 ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : 1 ≤ sc.T := by linarith
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h_step_33051 : ∀ α, (N α : ℝ) * sc.T ^ 10 ≤ Q α := h_step_10179.fld_374
  have h_step_27082 : ∀ α, (N α : ℝ) * sc.T ^ 8 ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 (by norm_num)) (Nat.cast_nonneg _)) (h_step_33051 α)
  have h_step_49029 : ∀ α, Real.log (Q α) ≤ sc.T / 2 := fun α => (h_step_10179.log_fld_21 α).trans (by linarith)
  obtain ⟨B', hB', h_step_55531⟩ := aux_lem_9289 (∀ α, ZMod (Q α)) aux_sym_5944.1
  have h_step_10233 : AuxNs2909 (aux_sym_352 B' Z) := aux_sym_3104.2 ⟨hB', aux_sym_5944, h_step_55531⟩
  obtain ⟨B, h_step_41714, hrel, h_step_55963⟩ := MeasureZmodNs42.dist_log_le_lem_29 w e u h_step_34109 hT aux_sym_3898 h_step_27082 B' Z h_step_10233
  have hB : AuxNs2909 B := (aux_sym_3104.1 h_step_41714).1
  have h_step_50309 : Indep Z B :=
    ((aux_sym_3104.1 h_step_41714).2.2.mono (fun o o' h => h) (fun o o' h => (e.aux_sym_4519 u).injective h)).symm
  have hcell : (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y Z =
      aux_decl_921 Z (AuxStruct302.auxDef_6884 (fun α => (J α).toAuxStruct96.toAuxStruct302) (fun o => zmodDef_292 (B o) (e.aux_sym_4519 u (Z o))) ⊞₂
        (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 B') := by
    rw [auxDef_11928, AuxStruct302.aux_eq_lem_10801 _ B' Z h_step_10233]
    have aux_sym_2202 : (fun o => e.aux_sym_4519 u (zmodDef_292 (B' o) (Z o))) = fun o => zmodDef_292 (B o) (e.aux_sym_4519 u (Z o)) :=
      funext hrel
    show aux_decl_921 Z (AuxStruct302.auxDef_6884 (fun α => (J α).toAuxStruct96.toAuxStruct302) (fun o => e.aux_sym_4519 u (zmodDef_292 (B' o) (Z o))) ⊞₂
      (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 fun o => B' o) = _
    rw [aux_sym_2202]
  have h_step_19522 : AuxNs3846 ((zmodDef_145 e (fun α => (ζ α).toAuxStruct302) u).Y Z) :=
    aux_lem_17726 ((zmodDef_145 e (fun α => (ζ α).toAuxStruct302) u).mean Z aux_sym_5944)
  have h_step_36715 : aux_decl_921 Z (AuxStruct302.auxDef_6884 (fun α => (ζ α).toAuxStruct302) (fun o => e.aux_sym_4519 u (Z o)) ⊞₂
      (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 B) = AuxStruct302.auxDef_6884 (fun α => (ζ α).toAuxStruct302) (fun o => e.aux_sym_4519 u (Z o)) :=
    aux_sym_10207.AuxNs204.eq_of_nnreal_lem_279 w.A.toAuxStruct53 aux_sym_5944.1 hB.1 h_step_50309 h_step_19522 ((zmodDef_145 e (fun α => (ζ α).toAuxStruct302) u).fix Z aux_sym_5944) 1
  show dist ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y Z) ((zmodDef_145 e (fun α => (ζ α).toAuxStruct302) u).Y Z) ≤ _
  rw [hcell]
  change dist _ (AuxStruct302.auxDef_6884 (fun α => (ζ α).toAuxStruct302) (fun o => e.aux_sym_4519 u (Z o))) ≤ _
  rw [← h_step_36715]
  refine (AuxNs57.dist_le_lem_256 Z _ _).trans ?_
  have h1 : ∀ P : w.A.M.F, dist (P ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 B') (P ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 B) ≤
      dist (aux_sym_9505 w.A.toAuxStruct53 B') (aux_sym_9505 w.A.toAuxStruct53 B) := fun P => by
    rw [one_smul, one_smul]
    exact (dist_lem_19 _ _ _ _).trans (by rw [dist_self, zero_add])
  have h2 := dist_nnreal_le_of_zmod_lem_4 h_step_33051 h_step_49029 J ζ h_step_41714
  refine (dist_triangle _ (AuxStruct302.auxDef_6884 (fun α => (J α).toAuxStruct96.toAuxStruct302) (fun o => zmodDef_292 (B o) (e.aux_sym_4519 u (Z o))) ⊞₂
    (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 B) _).trans ?_
  refine (add_le_add (h1 _) h2).trans ?_
  have hM := Real.sqrt_nonneg (Fintype.card σ : ℝ)
  have hϖ := Real.sqrt_nonneg (10 * Real.log aux_sym_8064 / aux_sym_8064)
  have h5 : 5 / sc.T ≤ 10 / sc.T := div_le_div_of_nonneg_right (by norm_num) aux_sym_4786.le
  calc dist (aux_sym_9505 w.A.toAuxStruct53 B') (aux_sym_9505 w.A.toAuxStruct53 B) + 1 / sc.T * √(Fintype.card σ)
      ≤ √(Fintype.card σ) * (4 * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + 4 / sc.T) + 1 / sc.T * √(Fintype.card σ) := by
        linarith
    _ = √(Fintype.card σ) * (4 * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + 5 / sc.T) := by ring
    _ ≤ √(Fintype.card σ) * (5 * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + 10 / sc.T) :=
        mul_le_mul_of_nonneg_left (by linarith) hM

end aux_sym_10207.AuxNs124.AuxNs5405
