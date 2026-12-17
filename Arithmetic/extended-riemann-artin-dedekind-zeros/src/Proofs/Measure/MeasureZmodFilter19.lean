module
public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasureZmodCoprimeLe2
public import Proofs.Metric.DistNnrealFinset19
public import Proofs.Metric.DistNnrealFinset16
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.Measure.MeasurePrimeFilterLe12
public import Proofs.Measure.MeasureZmodEventuallyDefs10
public import Proofs.ZMod.ZmodFinsetCardLe5

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs1335

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.Filter

private theorem aux_lem_26801 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
    [∀ α, Fintype (Δ α)] {A : aux_sym_1797 → ∀ α, Γ α} {X : aux_sym_1797 → ∀ α, Δ α} (h : AuxNs2909 (aux_sym_352 A X)) :
    (∀ α, AuxNs2909 fun o => (A o α, X o α)) ∧ AuxNs2970 fun α o => (A o α, X o α) := by
  have hu : AuxNs2909 (fun o (α : σ) => (A o α, X o α)) :=
    AuxNs2909.comp h (f := fun p α => (p.1 α, p.2 α))
      (aux_lem_18682
        { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl })
  exact aux_iff_lem_1763.1 hu

theorem zmod_dist_le_of_exp_lem_3 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (AuxStruct196 κ m → ℤ)}
    {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] {a : AuxStruct196 κ m → ℕ → ℝ → ℝ≥0}
    (J : ∀ α : AuxStruct196 κ m, w.AuxNs3805 sc (Q α.2) (a α)) {Q₂ : AuxStruct196 κ m → ℕ} [∀ α, NeZero (Q₂ α)]
    (J₂ : ∀ α : AuxStruct196 κ m, w.AuxNs3805 sc (Q₂ α) (a α)) (h_step_45210 : ∀ α : AuxStruct196 κ m, 4 * (Q α.2 : ℝ) ≤ sc.τ * Q₂ α)
    (hcard : ∀ α : AuxStruct196 κ m, (Q₂ α : ℝ) ≤ Real.exp sc.T) {aux_sym_2776 t : ℝ}
    (h_step_15686 : ∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) (ht : ∀ i, aux_sym_2776 / Q i ≤ t) (aux_sym_4785 : t ≤ 1 / 4)
    (B' : aux_sym_1797 → aux_sym_2880 (κ := κ) Q) (X : aux_sym_1797 → aux_sym_8954 𝓔 N) (D : aux_sym_1797 → ∀ α : AuxStruct196 κ m, ZMod (Q₂ α))
    (hU : AuxNs2909 (aux_sym_352 D (aux_sym_352 B' X))) :
    dist ((AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y (fun o => zmodFinsetDef_12 1 (B' o) (X o)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 D)
      ((AuxStruct302.aux_decl_151 fun α => (J₂ α).toAuxStruct96.toAuxStruct302).Y (fun o α => D o α + (((B' o α).val : ℕ) : ZMod (Q₂ α)) +
          ((finsetDef_400 𝓔 N (X o) α : ℤ) : ZMod (Q₂ α))) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 D) ≤
      √(Fintype.card (AuxStruct196 κ m) : ℝ) * (50 * sc.e) +
        Fintype.card (AuxStruct196 κ m) * (20 * sc.e + 20 * aux_sym_2300 (2 * t + 2 * sc.τ) sc.T) := by
  classical
  set M : ℝ := (Fintype.card (AuxStruct196 κ m) : ℝ) with hM
  obtain ⟨hD, hBX, h_step_44711⟩ := (aux_sym_3104 (E := D) (E' := aux_sym_352 B' X)).1 hU
  obtain ⟨hB', hX, hB'X⟩ := (aux_sym_3104 (E := B') (E' := X)).1 hBX
  set V : aux_sym_1797 → aux_sym_2880 (κ := κ) Q := fun o => zmodFinsetDef_12 1 (B' o) (X o) with hV
  have h_step_22935 : AuxNs2909 V := AuxNs207.aux_lem_24513 of_finset_lem_362 _ hBX
  have h_step_41594 : auxDef_10189 V (aux_sym_352 B' X) := fun o o' h => by
    have h1 : B' o = B' o' := congrArg Prod.fst h
    have h2 : X o = X o' := congrArg Prod.snd h
    show zmodFinsetDef_12 1 (B' o) (X o) = zmodFinsetDef_12 1 (B' o') (X o')
    rw [h1, h2]
  have h_step_23407 : Indep V D := h_step_44711.symm.mono h_step_41594 (aux_sym_1069.aux_lem_22342 D)
  have h_step_8360 : AuxNs2909 (aux_sym_352 D V) := aux_sym_3104.2 ⟨hD, h_step_22935, h_step_23407.symm⟩
  obtain ⟨hcu, hci⟩ := aux_lem_26801 h_step_8360
  have hDs := (aux_iff_lem_1763 (E := fun α o => D o α)).1 hD
  have hVs := (aux_iff_lem_1763 (E := fun α o => V o α)).1 h_step_22935
  have h_step_27903 := (aux_iff_lem_1763 (E := fun α o => B' o α)).1 hB'
  have hF : aux_sym_9505 w.A.toAuxStruct53 D = aux_sym_4518 Finset.univ fun α => aux_sym_9505 w.A.toAuxStruct53 fun o => D o α :=
    (finset_eq_lem_162 w.A hDs.2 fun α => (hDs.1 α).1).symm
  set W : ∀ α : AuxStruct196 κ m, aux_sym_1797 → ZMod (Q₂ α) := fun α => aux_sym_76 (fun o => D o α) (aux_sym_1850 fun o => V o α) with hW
  have hDiv : ∀ α : AuxStruct196 κ m, Indep (fun o => D o α) (aux_sym_1850 fun o => V o α) := fun α =>
    ((aux_sym_3104 (E := fun o => D o α) (E' := fun o => V o α)).1 (hcu α)).2.2.mono
      (fun o o' h => h) (fun o o' h => by simp only [aux_sym_1850, h])
  have h_step_29740 : ∀ α, AuxNs2909 (W α) := fun α => aux_sym_4249.aux_sym_1256.AuxNs423.of_zmod_lem_130 (hDs.1 α) (hDiv α)
  set W₂ : ∀ α : AuxStruct196 κ m, aux_sym_1797 → ZMod (Q₂ α) := fun α o => D o α + (((B' o α).val : ℕ) : ZMod (Q₂ α)) +
    ((finsetDef_400 𝓔 N (X o) α : ℤ) : ZMod (Q₂ α)) with hW₂
  have h_step_35957 : ∀ α, AuxNs2909 (W₂ α) := fun α => by
    have hi : Indep (fun o => D o α) (fun o => ((B' o α).val : ℤ) + finsetDef_400 𝓔 N (X o) α) :=
      h_step_44711.mono (fun o o' h => by simp only [h]) (fun o o' h => by
        have h1 : B' o = B' o' := congrArg Prod.fst h
        have h2 : X o = X o' := congrArg Prod.snd h
        simp only [h1, h2])
    have h := aux_sym_4249.aux_sym_1256.AuxNs423.of_zmod_lem_130 (hDs.1 α) hi
    convert h using 1
    funext o
    simp only [hW₂, aux_sym_76]
    push_cast
    ring
  set x : AuxStruct196 κ m → w.A.M.F := fun α => (J α).Y fun o => V o α with hx
  set y : AuxStruct196 κ m → w.A.M.F := fun α => (J₂ α).Y (W α) with hy
  set z : AuxStruct196 κ m → w.A.M.F := fun α => (J₂ α).Y (W₂ α) with hz
  set aux_sym_5389 : AuxStruct196 κ m → w.A.M.F := fun α => aux_sym_9505 w.A.toAuxStruct53 fun o => D o α with h_step_20863
  have hgoal : dist ((AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y (fun o => zmodFinsetDef_12 1 (B' o) (X o)) ⊞₂
        aux_sym_9505 w.A.toAuxStruct53 D)
      ((AuxStruct302.aux_decl_151 fun α => (J₂ α).toAuxStruct96.toAuxStruct302).Y (fun o α => D o α + (((B' o α).val : ℕ) : ZMod (Q₂ α)) +
          ((finsetDef_400 𝓔 N (X o) α : ℤ) : ZMod (Q₂ α))) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 D) =
      dist (aux_sym_4518 Finset.univ x ⊞₂ aux_sym_4518 Finset.univ aux_sym_5389) (aux_sym_4518 Finset.univ z ⊞₂ aux_sym_4518 Finset.univ aux_sym_5389) := by
    rw [hF]; rfl
  rw [hgoal]
  set h_step_54834 : ∀ α : AuxStruct196 κ m, aux_sym_1797 → ZMod (Q₂ α) × ZMod (Q α.2) := fun α o => (D o α, V o α) with h_step_6856
  have hmem : ∀ α, x α ∈ auxDef_11741 w.A (h_step_54834 α) ∧ y α ∈ auxDef_11741 w.A (h_step_54834 α) ∧
      aux_sym_5389 α ∈ auxDef_11741 w.A (h_step_54834 α) := by
    intro α
    refine ⟨⟨((J α).fix _ (hVs.1 α)).mono fun o o' h => congrArg Prod.snd h, (J α).mean _ (hVs.1 α)⟩,
      ⟨((J₂ α).fix _ (h_step_29740 α)).mono fun o o' h => ?_, (J₂ α).mean _ (h_step_29740 α)⟩,
      ⟨(aux_sym_9660 (hDs.1 α).1).mono fun o o' h => congrArg Prod.fst h, ?_⟩⟩
    · have h1 : D o α = D o' α := congrArg Prod.fst h
      have h2 : V o α = V o' α := congrArg Prod.snd h
      simp only [hW, aux_sym_76, aux_sym_1850, h1, h2]
    · simpa using AuxStruct302.eq_zero_of_nnreal_lem_8 (w := w) (1 : ℝ≥0) _ (hDs.1 α)
  have hxf : ∀ α, x α ⊞₂ aux_sym_5389 α ∈ auxDef_11741 w.A (h_step_54834 α) := fun α =>
    ⟨aux_sym_4249.aux_sym_1256.AuxNs1721.aux_sym_459 (hmem α).1.1 (hmem α).2.2.1, by
      rw [aux_sym_6440.aux_eq_lem_2289, (hmem α).1.2, (hmem α).2.2.2, add_zero]⟩
  have hyf : ∀ α, y α ⊞₂ aux_sym_5389 α ∈ auxDef_11741 w.A (h_step_54834 α) := fun α =>
    ⟨aux_sym_4249.aux_sym_1256.AuxNs1721.aux_sym_459 (hmem α).2.1.1 (hmem α).2.2.1, by
      rw [aux_sym_6440.aux_eq_lem_2289, (hmem α).2.1.2, (hmem α).2.2.2, add_zero]⟩
  have hxy := (dist_finset_eq_lem_6 w.A hci hxf hyf).1
  rw [← (dist_finset_eq_lem_6 w.A hci (fun α => (hmem α).1) (fun α => (hmem α).2.2)).2,
    ← (dist_finset_eq_lem_6 w.A hci (fun α => (hmem α).2.1) (fun α => (hmem α).2.2)).2] at hxy
  have hA : ∀ α, dist (y α ⊞₂ aux_sym_5389 α) (x α ⊞₂ aux_sym_5389 α) ≤ 50 * sc.e := fun α => by
    have h_step_32891 : Indep (fun o => V o α) (fun o => D o α) :=
      ((aux_sym_3104 (E := fun o => D o α) (E' := fun o => V o α)).1 (hcu α)).2.2.symm
    have h_step_11263 : (0 : ℝ) < Q₂ α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q₂ α))
    have h_step_15800 : (Fintype.card (ZMod (Q₂ α)) : ℝ) ≤ Real.exp sc.T := by
      rw [ZMod.card]; exact hcard α
    refine aux_sym_10207.AuxNs204.dist_le_of_zmod_coprime_lem w (J₂ α) (J α) (aux_sym_9563 := 1) le_rfl (fun P _ => Nat.coprime_one_left P)
      (hDs.1 α).1 h_step_15800 (hVs.1 α) h_step_32891 (fun d => ((d.val : ℕ) : ℤ)) (h_step_29740 α) ?_
    have h_step_3873 := aux_le_lem_4354 (X := fun o => D o α) (V := aux_sym_1850 fun o => V o α) (hDs.1 α) (hDiv α) (m := Q α.2)
      (fun o => by
        have h1 : ((V o α).val : ℝ) < Q α.2 := by exact_mod_cast ZMod.val_lt (V o α)
        simp only [aux_sym_1850]
        rw [abs_of_nonneg (by positivity)]
        push_cast
        exact h1.le)
    have hle : (Q α.2 : ℝ) / Q₂ α ≤ sc.τ / 4 := by
      rw [div_le_div_iff₀ h_step_11263 (by norm_num)]
      linarith [h_step_45210 α]
    refine le_trans (le_of_eq ?_) (h_step_3873.trans hle)
    simp [aux_sym_1850, W]
  have hB : ∀ α, dist (y α) (z α) ≤ 20 * sc.e + 20 * aux_sym_2300 (2 * t + 2 * sc.τ) sc.T := fun α => by
    refine aux_sym_9833.AuxNs1686.AuxNs3805.dist_le_of_nnreal_lem_80 w (J₂ α) (J₂ α) (h_step_29740 α) (h_step_35957 α) aux_sym_4785 ?_
    have h_step_36524 : Indep (fun o => B' o α) (fun o => finsetDef_400 𝓔 N (X o) α) :=
      hB'X.mono (fun o o' h => by simp only [h]) (fun o o' h => by simp only [h])
    have h_step_3873 := aux_sym_4249.aux_sym_1256.AuxNs325.aux_le_lem_4354 (X := fun o => B' o α) (V := fun o => finsetDef_400 𝓔 N (X o) α) (h_step_27903.1 α) h_step_36524
      (b := aux_sym_2776) (fun o => h_step_15686 (X o) α)
    refine le_trans ?_ (h_step_3873.trans (ht α.2))
    unfold aux_sym_297
    refine measureReal_mono (fun o ho => ?_)
    simp only [Set.mem_ofPred_eq] at ho ⊢
    intro aux_sym_8036
    apply ho
    have hV' : ((V o α).val : ℤ) = ((B' o α).val : ℤ) + finsetDef_400 𝓔 N (X o) α := by
      have : V o α = B' o α + ((finsetDef_400 𝓔 N (X o) α : ℤ) : ZMod (Q α.2)) := by
        simp [hV, zmodFinsetDef_12]
      rw [this]; exact aux_sym_8036
    have h_step_698 : W α o = W₂ α o := by
      simp only [hW, hW₂, aux_sym_76, aux_sym_1850]
      rw [hV']
      push_cast
      ring
    simp only [aux_sym_1850, h_step_698]
  have hb₁ : 0 ≤ 50 * sc.e := by have := sc.aux_sym_1729; positivity
  have aux_sym_1538 : dist (aux_sym_4518 Finset.univ x ⊞₂ aux_sym_4518 Finset.univ aux_sym_5389) (aux_sym_4518 Finset.univ y ⊞₂ aux_sym_4518 Finset.univ aux_sym_5389) ≤
      √M * (50 * sc.e) := by
    have hsq : dist (aux_sym_4518 Finset.univ x ⊞₂ aux_sym_4518 Finset.univ aux_sym_5389) (aux_sym_4518 Finset.univ y ⊞₂ aux_sym_4518 Finset.univ aux_sym_5389) ^ 2 ≤
        (√M * (50 * sc.e)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hxy]
      calc ∑ α, dist (x α ⊞₂ aux_sym_5389 α) (y α ⊞₂ aux_sym_5389 α) ^ 2 ≤ ∑ _α : AuxStruct196 κ m, (50 * sc.e) ^ 2 :=
            Finset.sum_le_sum fun α _ => by
              refine pow_le_pow_left₀ dist_nonneg ?_ 2
              rw [dist_comm]
              exact hA α
        _ = M * (50 * sc.e) ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by positivity)] at h
  have aux_sym_5488 : dist (aux_sym_4518 Finset.univ y ⊞₂ aux_sym_4518 Finset.univ aux_sym_5389) (aux_sym_4518 Finset.univ z ⊞₂ aux_sym_4518 Finset.univ aux_sym_5389) ≤
      M * (20 * sc.e + 20 * aux_sym_2300 (2 * t + 2 * sc.τ) sc.T) := by
    refine (dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (dist_sum_le_of_finset_lem_2 _ _ _).trans ?_
    calc ∑ α, dist (y α) (z α) ≤ ∑ _α : AuxStruct196 κ m, (20 * sc.e + 20 * aux_sym_2300 (2 * t + 2 * sc.τ) sc.T) :=
          Finset.sum_le_sum fun α _ => hB α
      _ = M * (20 * sc.e + 20 * aux_sym_2300 (2 * t + 2 * sc.τ) sc.T) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc dist (aux_sym_4518 Finset.univ x ⊞₂ aux_sym_4518 Finset.univ aux_sym_5389) (aux_sym_4518 Finset.univ z ⊞₂ aux_sym_4518 Finset.univ aux_sym_5389)
      ≤ dist (aux_sym_4518 Finset.univ x ⊞₂ aux_sym_4518 Finset.univ aux_sym_5389) (aux_sym_4518 Finset.univ y ⊞₂ aux_sym_4518 Finset.univ aux_sym_5389) +
        dist (aux_sym_4518 Finset.univ y ⊞₂ aux_sym_4518 Finset.univ aux_sym_5389) (aux_sym_4518 Finset.univ z ⊞₂ aux_sym_4518 Finset.univ aux_sym_5389) :=
        dist_triangle _ _ _
    _ ≤ √M * (50 * sc.e) + M * (20 * sc.e + 20 * aux_sym_2300 (2 * t + 2 * sc.τ) sc.T) := add_le_add aux_sym_1538 aux_sym_5488

end aux_sym_10207.AuxNs1335
