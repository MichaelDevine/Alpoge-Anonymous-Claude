module

public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasureZmodPrime83
public import Proofs.Measure.MeasureExpLog19
public import Proofs.Measure.MeasureZmodPrimeNeZero6
public import Proofs.Measure.MeasureDistSqrtLe
public import Proofs.Measure.MeasureZmodCoprimeLe2
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.Metric.DistNnrealFinset19
public import Proofs.Metric.DistNnrealFinset16
public import Proofs.Measure.MeasureZmodPrimeEq51
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureFilterDistEq13
public import Proofs.General.LogLt4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs1335

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829


private theorem dist_sum_le_of_finset_lem_8 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (aux_sym_4518 s u) (aux_sym_4518 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold aux_sym_4518
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_lem_19 _ _ _ _).trans (add_le_add le_rfl ih)

private def auxDef_6550 {σ : Type} {Γ Δ : σ → Type} : ((∀ α, Γ α) × (∀ α, Δ α)) ≃ (∀ α, Γ α × Δ α) where
  toFun p α := (p.1 α, p.2 α)
  invFun f := (fun α => (f α).1, fun α => (f α).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem zmod_dist_le_of_exp_lem (w : aux_sym_9833.AuxNs1686) {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ] {Q Q₂ : σ → ℕ}
    [∀ α, NeZero (Q α)] [∀ α, NeZero (Q₂ α)] {s : σ → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.AuxNs3805 sc (Q α) (s α)) (J₂ : ∀ α, w.AuxNs3805 sc (Q₂ α) (s α))
    (hQ₂ : ∀ α, 4 * (Q α : ℝ) ≤ sc.τ * Q₂ α) (hcard : ∀ α, (Q₂ α : ℝ) ≤ Real.exp sc.T)
    {Γ : Type} [Fintype Γ] {B : aux_sym_1797 → ∀ α, ZMod (Q α)} {X : aux_sym_1797 → Γ} {D : aux_sym_1797 → ∀ α, ZMod (Q₂ α)}
    (hU : AuxNs2909 fun ω => (B ω, X ω, D ω)) (ν : Γ → σ → ℤ) {aux_sym_2776 : ℝ} (hR : ∀ x α, |(ν x α : ℝ)| ≤ aux_sym_2776)
    (aux_sym_6679 : ∀ α, aux_sym_2776 / Q α ≤ 1 / 8) :
    dist ((AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y (fun ω α => B ω α + ((ν (X ω) α : ℤ) : ZMod (Q α))) ⊞₂
        aux_sym_9505 w.A.toAuxStruct53 D)
      ((AuxStruct302.aux_decl_151 fun α => (J₂ α).toAuxStruct96.toAuxStruct302).Y
          (fun ω α => D ω α + ((((B ω α).val : ℤ) + ν (X ω) α : ℤ) : ZMod (Q₂ α))) ⊞₂
        aux_sym_9505 w.A.toAuxStruct53 D) ≤
      ∑ α, (70 * sc.e + 20 * aux_sym_2300 (2 * (aux_sym_2776 / Q α) + 2 * sc.τ) sc.T) := by
  classical
  set A := w.A with hA
  set V : aux_sym_1797 → ∀ α, ZMod (Q α) := fun ω α => B ω α + ((ν (X ω) α : ℤ) : ZMod (Q α)) with h_step_49860
  have h_step_43048 : AuxNs2909 (aux_sym_352 B (aux_sym_352 X D)) := hU
  have h_step_16131 : AuxNs2909 (aux_sym_352 V (aux_sym_352 X D)) := by
    have := AuxNs2909.aux_lem_5600 h_step_43048 (fun p : Γ × (∀ α, ZMod (Q₂ α)) => fun α => ((ν p.1 α : ℤ) : ZMod (Q α)))
    exact this
  obtain ⟨hV, hXD, h_step_10830⟩ := (aux_sym_3104).1 h_step_16131
  obtain ⟨hX, hD, h_step_4760⟩ := (aux_sym_3104).1 hXD
  have h_step_949 : Indep V D := h_step_10830.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [aux_sym_352, Prod.mk.injEq] at h; exact h.2)
  have h_step_23407 : AuxNs2909 (aux_sym_352 V D) := (aux_sym_3104).2 ⟨hV, hD, h_step_949⟩
  have h_step_26231 : AuxNs2909 fun ω α => (V ω α, D ω α) :=
    aux_sym_1069.aux_lem_17925 h_step_23407 (auxDef_6550 (Γ := fun α => ZMod (Q α)) (Δ := fun α => ZMod (Q₂ α)))
  obtain ⟨h_step_53683, h_step_17283⟩ := (aux_iff_lem_1763 (E := fun α ω => (V ω α, D ω α))).1 h_step_26231
  have h_step_47508 : ∀ α, AuxNs2909 fun ω => V ω α := fun α => ((aux_sym_3104).1 (h_step_53683 α)).1
  have h_step_11354 : ∀ α, AuxNs2909 fun ω => D ω α := fun α => ((aux_sym_3104).1 (h_step_53683 α)).2.1
  have h_step_32891 : ∀ α, Indep (fun ω => V ω α) (fun ω => D ω α) := fun α => ((aux_sym_3104).1 (h_step_53683 α)).2.2
  have h_step_32891 : ∀ α, Indep (fun ω => V ω α) (fun ω => D ω α) := fun α => ((aux_sym_3104).1 (h_step_53683 α)).2.2
  have h_step_26455 : AuxNs2970 fun α ω => D ω α := ((aux_iff_lem_1763 (E := fun α ω => D ω α)).1 hD).2
  have hB : AuxNs2909 B := ((aux_sym_3104).1 h_step_43048).1
  have h_step_8147 : ∀ α, AuxNs2909 fun ω => B ω α := fun α => ((aux_iff_lem_1763 (E := fun α ω => B ω α)).1 hB).1 α
  have h_step_5257 : Indep B (aux_sym_352 X D) := ((aux_sym_3104).1 h_step_43048).2.2
  set h_step_29812 : ∀ α, aux_sym_1797 → ZMod (Q₂ α) := fun α ω => D ω α + ((((V ω α).val : ℤ)) : ZMod (Q₂ α)) with h_step_18284
  set h_step_34696 : ∀ α, aux_sym_1797 → ZMod (Q₂ α) := fun α ω => D ω α + ((((B ω α).val : ℤ) + ν (X ω) α : ℤ) : ZMod (Q₂ α))
    with h_step_21597
  have h_step_47483 : ∀ α, AuxNs2909 (h_step_29812 α) := by
    intro α
    have hp : AuxNs2909 (aux_sym_352 (fun ω => D ω α) (fun ω => V ω α)) := (aux_sym_3104).2 ⟨h_step_11354 α, h_step_47508 α, (h_step_32891 α).symm⟩
    exact AuxNs2909.aux_decl_90 (AuxNs2909.aux_lem_5600 hp (fun v : ZMod (Q α) => (((v.val : ℤ)) : ZMod (Q₂ α))))
  have h_step_28652 : AuxNs2909 (aux_sym_352 D (aux_sym_352 B X)) := by
    exact aux_sym_1069.aux_lem_17925 h_step_43048
      (Equiv.mk (fun p => (p.2.2, (p.1, p.2.1))) (fun p => (p.2.1, (p.2.2, p.1))) (fun _ => rfl) (fun _ => rfl) :
        ((∀ α, ZMod (Q α)) × Γ × (∀ α, ZMod (Q₂ α))) ≃ ((∀ α, ZMod (Q₂ α)) × (∀ α, ZMod (Q α)) × Γ))
  have h_step_1504 : ∀ α, AuxNs2909 (h_step_34696 α) := by
    have h1 := AuxNs2909.aux_decl_90 (AuxNs2909.aux_lem_5600 h_step_28652 (fun p : (∀ α, ZMod (Q α)) × Γ =>
      fun α => ((((p.1 α).val : ℤ) + ν p.2 α : ℤ) : ZMod (Q₂ α))))
    exact fun α => ((aux_iff_lem_1763 (E := fun α ω => h_step_34696 α ω)).1 h1).1 α
  have hunit : ∀ α, dist ((J₂ α).Y (h_step_29812 α) ⊞₂ aux_sym_9505 A.toAuxStruct53 (fun ω => D ω α))
      ((J α).Y (fun ω => V ω α) ⊞₂ aux_sym_9505 A.toAuxStruct53 (fun ω => D ω α)) ≤ 50 * sc.e := by
    intro α
    have h_step_8360 : Indep (fun ω => D ω α) (fun ω => V ω α) := (h_step_32891 α).symm
    have h_step_5771 : Indep (fun ω => D ω α) (aux_sym_1850 fun ω => V ω α) :=
      h_step_8360.mono (fun _ _ h => h) (fun ω ω' h => by simp only [aux_sym_1850, h])
    have h_step_9729 : (0 : ℝ) < Q₂ α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    refine aux_sym_10207.AuxNs204.dist_le_of_zmod_coprime_lem w (J₂ α) (J α) (aux_sym_9563 := 1) le_rfl (fun P _ => Nat.coprime_one_left _)
      (h_step_11354 α).1 (by simpa [ZMod.card] using hcard α) (h_step_47508 α) (h_step_32891 α)
      (fun d : ZMod (Q₂ α) => ((d.val : ℕ) : ℤ)) (h_step_47483 α) ?_
    have h_step_3873 := aux_le_lem_4354 (X := fun ω => D ω α) (V := aux_sym_1850 fun ω => V ω α) (h_step_11354 α) h_step_5771 (m := Q α) (fun ω => by
      have h1 : (((V ω α).val : ℕ) : ℝ) < Q α := by exact_mod_cast ZMod.val_lt (V ω α)
      simp only [aux_sym_1850]
      rw [abs_of_nonneg (by positivity)]
      push_cast
      exact h1.le)
    have hle : (Q α : ℝ) / Q₂ α ≤ sc.τ / 4 := by
      rw [div_le_div_iff₀ h_step_9729 (by norm_num)]
      linarith [hQ₂ α]
    refine le_trans (le_of_eq ?_) (h_step_3873.trans hle)
    simp [aux_sym_1850, h_step_29812, aux_sym_76]
  have h_step_26612 : ∀ α, dist ((J₂ α).Y (h_step_29812 α)) ((J₂ α).Y (h_step_34696 α)) ≤
      20 * sc.e + 20 * aux_sym_2300 (2 * (aux_sym_2776 / Q α) + 2 * sc.τ) sc.T := by
    intro α
    refine AuxNs1686.AuxNs3805.dist_le_of_nnreal_lem_80 w (J₂ α) (J₂ α) (h_step_47483 α) (h_step_1504 α) (by linarith [aux_sym_6679 α]) ?_
    have h_step_31519 : Indep (fun ω => B ω α) (fun ω => ν (X ω) α) :=
      h_step_5257.mono (fun ω ω' h => by rw [h]) (fun ω ω' h => by
        simp only [aux_sym_352, Prod.mk.injEq] at h; rw [h.1])
    have h_step_3873 := aux_le_lem_4354 (X := fun ω => B ω α) (V := fun ω => ν (X ω) α) (h_step_8147 α) h_step_31519 (m := aux_sym_2776)
      (fun ω => hR (X ω) α)
    refine le_trans ?_ h_step_3873
    unfold aux_sym_297
    refine measureReal_mono (fun ω hω => ?_)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    intro aux_sym_8036
    apply hω
    have hne' : (((aux_sym_76 (fun ω => B ω α) (fun ω => ν (X ω) α) ω).val : ℤ)) = ((B ω α).val : ℤ) + ν (X ω) α := aux_sym_8036
    have h_step_698 : h_step_29812 α ω = h_step_34696 α ω := by
      show D ω α + ((((V ω α).val : ℤ)) : ZMod (Q₂ α)) =
        D ω α + ((((B ω α).val : ℤ) + ν (X ω) α : ℤ) : ZMod (Q₂ α))
      rw [← hne']
      rfl
    show (((h_step_29812 α ω).val : ℤ)) = ((h_step_34696 α ω).val : ℤ)
    rw [h_step_698]
  have h_step_23621 : ∀ α, (J α).Y (fun ω => V ω α) ∈ aux_sym_9833.auxDef_11741 A (fun ω => (V ω α, D ω α)) := fun α =>
    ⟨aux_sym_34.mono ((J α).fix _ (h_step_47508 α)) (fun ω ω' h => congrArg Prod.fst h), (J α).mean _ (h_step_47508 α)⟩
  have h_step_21395 : ∀ α, (J₂ α).Y (h_step_29812 α) ∈ aux_sym_9833.auxDef_11741 A (fun ω => (V ω α, D ω α)) := fun α =>
    ⟨aux_sym_34.mono ((J₂ α).fix _ (h_step_47483 α)) (fun ω ω' h => by
      have h1 : V ω α = V ω' α := congrArg Prod.fst h
      have h2 : D ω α = D ω' α := congrArg Prod.snd h
      simp only [h_step_29812, h1, h2]), (J₂ α).mean _ (h_step_47483 α)⟩
  have h_step_27477 : ∀ α, aux_sym_9505 A.toAuxStruct53 (fun ω => D ω α) ∈ aux_sym_9833.auxDef_11741 A (fun ω => (V ω α, D ω α)) := fun α =>
    ⟨aux_sym_34.mono (aux_sym_9660 (h_step_11354 α).1) (fun ω ω' h => congrArg Prod.snd h),
      aux_sym_10207.AuxNs207.aux_eq_zero_lem_1193 (w := w) _ (h_step_11354 α).1⟩
  have h_step_10328 : aux_sym_9505 A.toAuxStruct53 D = aux_sym_4518 Finset.univ fun α => aux_sym_9505 A.toAuxStruct53 fun ω => D ω α :=
    (aux_sym_9833.finset_eq_lem_162 A h_step_26455 (fun α => (h_step_11354 α).1)).symm
  have h_step_13377 := (aux_sym_9833.dist_finset_eq_lem_6 A h_step_17283 h_step_23621 h_step_27477).2
  have h_step_2846 := (aux_sym_9833.dist_finset_eq_lem_6 A h_step_17283 h_step_21395 h_step_27477).2
  change dist (aux_sym_4518 Finset.univ (fun α => (J α).Y fun ω => V ω α) ⊞₂ aux_sym_9505 A.toAuxStruct53 D)
    (aux_sym_4518 Finset.univ (fun α => (J₂ α).Y (h_step_34696 α)) ⊞₂ aux_sym_9505 A.toAuxStruct53 D) ≤ _
  have h1 : dist (aux_sym_4518 Finset.univ (fun α => (J α).Y fun ω => V ω α) ⊞₂ aux_sym_9505 A.toAuxStruct53 D)
      (aux_sym_4518 Finset.univ (fun α => (J₂ α).Y (h_step_29812 α)) ⊞₂ aux_sym_9505 A.toAuxStruct53 D) ≤ ∑ α : σ, 50 * sc.e := by
    rw [h_step_10328, h_step_13377, h_step_2846]
    refine (dist_sum_le_of_finset_lem_8 _ _ _).trans (Finset.sum_le_sum fun α _ => ?_)
    rw [dist_comm]
    exact hunit α
  have h2 : dist (aux_sym_4518 Finset.univ (fun α => (J₂ α).Y (h_step_29812 α)) ⊞₂ aux_sym_9505 A.toAuxStruct53 D)
      (aux_sym_4518 Finset.univ (fun α => (J₂ α).Y (h_step_34696 α)) ⊞₂ aux_sym_9505 A.toAuxStruct53 D) ≤
      ∑ α, (20 * sc.e + 20 * aux_sym_2300 (2 * (aux_sym_2776 / Q α) + 2 * sc.τ) sc.T) := by
    refine (dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact (dist_sum_le_of_finset_lem_8 _ _ _).trans (Finset.sum_le_sum fun α _ => h_step_26612 α)
  calc _ ≤ _ := dist_triangle _ _ _
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      ring


private theorem aux_eq_zero_lem_860 {K : Type} [Field K] {W : AuxStruct53 K} [W.IsDense] {Γ Δ : Type} {Z : aux_sym_1797 → Γ}
    {Z' : aux_sym_1797 → Δ} (h : Indep Z Z') {N u : W.M.F} (hN : AuxNs3846 N) (h_step_53245 : aux_sym_34 Z N) (hu : aux_sym_34 Z' u) : aux_sym_6129 N u = 0 := by
  have e := aux_sym_4366.aux_eq_lem_10659 h hN h_step_53245 (aux_sym_4249.aux_sym_1256.AuxNs423.aux_sym_10174 Z') hu
  rwa [aux_sym_4274, aux_eq_zero_lem_1076] at e

private theorem finset_sum_eq_lem_74 (A : aux_sym_279) {κ : Type} [Fintype κ] {Γ : κ → Type} {h_step_54834 : ∀ k, aux_sym_1797 → Γ k}
    (hX : AuxNs2970 h_step_54834) {x : κ → A.M.F} (hx : ∀ k, x k ∈ aux_sym_9833.auxDef_11741 A (h_step_54834 k)) :
    aux_sym_2804 (aux_sym_4518 Finset.univ x) ^ 2 = ∑ k, aux_sym_2804 (x k) ^ 2 := by
  have h0 : ∀ k, (0 : A.M.F) ∈ aux_sym_9833.auxDef_11741 A (h_step_54834 k) := fun k => ⟨aux_sym_4249.aux_sym_1256.AuxNs423.aux_sym_10174 _, aux_sym_6440.aux_sym_8397⟩
  have e := (aux_sym_9833.dist_finset_eq_lem_6 A hX hx h0).1
  rw [aux_sym_4249.aux_sym_1256.AuxNs2796.eq_zero_of_finset_lem_6 (fun _ _ => rfl)] at e
  exact e

private theorem sum_eq_lem_423 (A : aux_sym_279) {κ : Type} [Fintype κ] {Γ : κ → Type} {h_step_54834 : ∀ k, aux_sym_1797 → Γ k}
    (hX : AuxNs2970 h_step_54834) {x f : κ → A.M.F} (hx : ∀ k, x k ∈ aux_sym_9833.auxDef_11741 A (h_step_54834 k))
    (hf : ∀ k, f k ∈ aux_sym_9833.auxDef_11741 A (h_step_54834 k)) :
    aux_sym_6129 (aux_sym_4518 Finset.univ x) (aux_sym_4518 Finset.univ f) = ∑ k, aux_sym_6129 (x k) (f k) := by
  have hxf : ∀ k, x k ⊞₂ f k ∈ aux_sym_9833.auxDef_11741 A (h_step_54834 k) :=
    fun k => (aux_sym_9833.aux_lem_16178 A (h_step_54834 k)).box (x k) (hx k) (f k) (hf k)
  have e1 := aux_eq_lem_15214 (aux_sym_4518 Finset.univ x) (aux_sym_4518 Finset.univ f)
  rw [(aux_sym_9833.dist_finset_eq_lem_6 A hX hx hf).2, finset_sum_eq_lem_74 A hX hxf, finset_sum_eq_lem_74 A hX hx, finset_sum_eq_lem_74 A hX hf] at e1
  have e2 : ∀ k, aux_sym_2804 (x k ⊞₂ f k) ^ 2 = aux_sym_2804 (x k) ^ 2 + aux_sym_2804 (f k) ^ 2 + 2 * aux_sym_6129 (x k) (f k) :=
    fun k => aux_eq_lem_15214 _ _
  simp only [e2, Finset.sum_add_distrib, ← Finset.mul_sum] at e1
  linarith

theorem zmod_card_le_lem_7 (w : aux_sym_9833.AuxNs1686) {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {N : ℕ} [NeZero N] (F : ∀ α, AuxStruct302 w (ZMod (Q α))) {Γ : Type} [Fintype Γ]
    {B : aux_sym_1797 → ∀ α, ZMod (Q α)} {E : aux_sym_1797 → Γ} {Ξ : aux_sym_1797 → σ → ZMod N} (hU : AuxNs2909 (aux_sym_352 B (aux_sym_352 E Ξ)))
    (ν : Γ → σ → ℤ) {o : ℝ}
    (h_step_19489 : ∀ α (B₀ : aux_sym_1797 → ZMod (Q α)) (X₀ : aux_sym_1797 → ZMod N), AuxNs2909 (aux_sym_352 B₀ X₀) →
      aux_sym_6129 ((F α).Y (aux_sym_76 B₀ (aux_sym_1850 X₀))) (aux_sym_9505 w.A.toAuxStruct53 B₀) ≤ o) :
    aux_sym_6129 ((AuxStruct302.aux_decl_151 F).Y (fun ω α => B ω α + ((ν (E ω) α + ((Ξ ω α).val : ℤ) : ℤ) : ZMod (Q α))))
      (aux_sym_9505 w.A.toAuxStruct53 B) ≤ Fintype.card σ * o := by
  classical
  set aux_sym_9577 : aux_sym_1797 → ∀ α, ZMod (Q α) := fun ω α => B ω α + ((ν (E ω) α : ℤ) : ZMod (Q α)) with h_step_864
  have h_step_27264 : AuxNs2909 (aux_sym_352 aux_sym_9577 (aux_sym_352 E Ξ)) :=
    AuxNs2909.aux_lem_5600 hU (fun p : Γ × (σ → ZMod N) => fun α => ((ν p.1 α : ℤ) : ZMod (Q α)))
  obtain ⟨hB0, h_step_28438, h_step_41429⟩ := (aux_sym_3104).1 h_step_27264
  obtain ⟨hE, h_step_53136, h_step_13598⟩ := (aux_sym_3104).1 h_step_28438
  obtain ⟨hB, -, hBi⟩ := (aux_sym_3104).1 hU
  have h_step_31046 : Indep B E := hBi.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [aux_sym_352, Prod.mk.injEq] at h; exact h.1)
  have h_step_32185 : Indep aux_sym_9577 E := h_step_41429.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [aux_sym_352, Prod.mk.injEq] at h; exact h.1)
  have h_step_3872 : Indep E (aux_sym_352 aux_sym_9577 Ξ) := (Indep.aux_lem_58 h_step_41429 h_step_13598).2
  have h_step_2471 : AuxNs2909 (aux_sym_352 aux_sym_9577 Ξ) := (aux_sym_3104).2 ⟨hB0, h_step_53136, h_step_41429.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [aux_sym_352, Prod.mk.injEq] at h; exact h.2)⟩
  let e : (∀ α, ZMod (Q α)) × (σ → ZMod N) ≃ ∀ α, ZMod (Q α) × ZMod N :=
    { toFun := fun p α => (p.1 α, p.2 α)
      invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hZU : AuxNs2909 (fun ω α => ((fun α ω => (aux_sym_9577 ω α, Ξ ω α)) : ∀ α, aux_sym_1797 → ZMod (Q α) × ZMod N) α ω) :=
    aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_17925 h_step_2471 e
  obtain ⟨h_step_23105, h_step_42346⟩ := aux_iff_lem_1763.1 hZU
  obtain ⟨h_step_35132, h_step_45929⟩ := aux_iff_lem_1763.1 (show AuxNs2909 (fun ω α => ((fun α ω => aux_sym_9577 ω α) : ∀ α, aux_sym_1797 → ZMod (Q α)) α ω)
    from hB0)
  set V : aux_sym_1797 → ∀ α, ZMod (Q α) := fun ω α => B ω α + ((ν (E ω) α + ((Ξ ω α).val : ℤ) : ℤ) : ZMod (Q α)) with h_step_49860
  set x : σ → w.A.M.F := fun α => (F α).Y (aux_sym_76 (fun ω => aux_sym_9577 ω α) (aux_sym_1850 (fun ω => Ξ ω α))) with h_step_5469
  set f : σ → w.A.M.F := fun α => aux_sym_9505 w.A.toAuxStruct53 (fun ω => aux_sym_9577 ω α) with h_step_21895
  have h_step_46993 : V = fun ω => aux_sym_9577 ω + (fun α => (((Ξ ω α).val : ℤ) : ZMod (Q α))) := by
    funext ω α
    simp only [h_step_49860, h_step_864, Pi.add_apply]
    push_cast
    ring
  have hVU : AuxNs2909 V := by
    rw [h_step_46993]
    exact AuxNs2909.aux_decl_90 (AuxNs2909.aux_lem_5600 h_step_2471 (fun ξ : σ → ZMod N => fun α => (((ξ α).val : ℤ) : ZMod (Q α))))
  have aux_sym_2202 : (AuxStruct302.aux_decl_151 F).Y V = aux_sym_4518 Finset.univ x := by
    show AuxStruct302.auxDef_6884 F V = _
    unfold AuxStruct302.auxDef_6884
    refine aux_eq_lem_11186 (fun α _ => ?_)
    simp only [h_step_5469]
    congr 1
    funext ω
    simp only [h_step_49860, h_step_864, aux_sym_76, aux_sym_1850]
    push_cast
    ring
  have h_step_45126 : ∀ α, AuxNs2909 (aux_sym_76 (fun ω => aux_sym_9577 ω α) (aux_sym_1850 (fun ω => Ξ ω α))) := fun α =>
    AuxNs2909.aux_decl_90 (AuxNs2909.aux_lem_5600 (h_step_23105 α) (fun ξ : ZMod N => ((ξ.val : ℤ) : ZMod (Q α))))
  have hx : ∀ α, x α ∈ aux_sym_9833.auxDef_11741 w.A (fun ω => (aux_sym_9577 ω α, Ξ ω α)) := fun α =>
    ⟨aux_sym_34.mono ((F α).fix _ (h_step_45126 α)) (fun ω ω' h => by
      simp only [Prod.mk.injEq] at h
      simp only [aux_sym_76, aux_sym_1850, h.1, h.2]), (F α).mean _ (h_step_45126 α)⟩
  have hf : ∀ α, f α ∈ aux_sym_9833.auxDef_11741 w.A (fun ω => (aux_sym_9577 ω α, Ξ ω α)) := fun α =>
    ⟨aux_sym_34.mono (aux_sym_9660 (h_step_35132 α).1) (fun ω ω' h => by
      simp only [Prod.mk.injEq] at h
      exact h.1), aux_sym_10207.AuxNs207.aux_eq_zero_lem_1193 _ (h_step_35132 α).1⟩
  have h_step_16914 : aux_sym_9505 w.A.toAuxStruct53 aux_sym_9577 = aux_sym_4518 Finset.univ f :=
    (aux_sym_9833.finset_eq_lem_162 w.A h_step_45929 (fun α => (h_step_35132 α).1)).symm
  have h_step_54231 : aux_sym_34 (aux_sym_352 aux_sym_9577 Ξ) ((AuxStruct302.aux_decl_151 F).Y V) := aux_sym_34.mono ((AuxStruct302.aux_decl_151 F).fix V hVU) (fun ω ω' h => by
    simp only [aux_sym_352, Prod.mk.injEq] at h
    simp only [h_step_46993, h.1, h.2])
  have h1 : aux_sym_6129 ((AuxStruct302.aux_decl_151 F).Y V) (aux_sym_9505 w.A.toAuxStruct53 B) + aux_sym_6129 ((AuxStruct302.aux_decl_151 F).Y V) (aux_sym_9505 w.A.toAuxStruct53 E) ≤
      aux_sym_6129 ((AuxStruct302.aux_decl_151 F).Y V) (aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 B E)) := by
    rw [(aux_sym_9780 h_step_31046).1]
    exact aux_sym_10020.aux_lem_27896 _ _ _
  have h2 : aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 B E) = aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 aux_sym_9577 E) := by
    refine aux_eq_lem_12077 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · simp only [aux_sym_352, Prod.mk.injEq] at h ⊢
      refine ⟨?_, h.2⟩
      funext α
      have h' := congrFun h.1 α
      simp only [h_step_864, h.2] at h'
      exact add_right_cancel h'
    · simp only [aux_sym_352, Prod.mk.injEq] at h ⊢
      refine ⟨?_, h.2⟩
      funext α
      simp only [h_step_864, h.1, h.2]
  have h3 : aux_sym_6129 ((AuxStruct302.aux_decl_151 F).Y V) (aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 aux_sym_9577 E)) =
      aux_sym_6129 ((AuxStruct302.aux_decl_151 F).Y V) (aux_sym_9505 w.A.toAuxStruct53 aux_sym_9577) := by
    rw [(aux_sym_9780 h_step_32185).1, aux_sym_876, aux_sym_7494, aux_sym_876 ((AuxStruct302.aux_decl_151 F).Y V)]
    exact aux_sym_4366.aux_eq_lem_10659 h_step_3872 (aux_lem_13361 hE.1) (aux_sym_9660 hE.1)
      (aux_sym_34.mono (aux_sym_9660 hB0.1) (fun ω ω' h => by simp only [aux_sym_352, Prod.mk.injEq] at h; exact h.1)) h_step_54231
  have h4 : aux_sym_6129 ((AuxStruct302.aux_decl_151 F).Y V) (aux_sym_9505 w.A.toAuxStruct53 E) = 0 := by
    rw [aux_sym_876]
    exact aux_eq_zero_lem_860 h_step_3872 (aux_lem_13361 hE.1) (aux_sym_9660 hE.1) h_step_54231
  have h5 : aux_sym_6129 ((AuxStruct302.aux_decl_151 F).Y V) (aux_sym_9505 w.A.toAuxStruct53 aux_sym_9577) = ∑ α, aux_sym_6129 (x α) (f α) := by
    rw [aux_sym_2202, h_step_16914]
    exact sum_eq_lem_423 w.A h_step_42346 hx hf
  have aux_sym_10106 : ∑ α, aux_sym_6129 (x α) (f α) ≤ ∑ _α : σ, o :=
    Finset.sum_le_sum fun α _ => h_step_19489 α (fun ω => aux_sym_9577 ω α) (fun ω => Ξ ω α) (h_step_23105 α)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at aux_sym_10106
  show aux_sym_6129 ((AuxStruct302.aux_decl_151 F).Y V) (aux_sym_9505 w.A.toAuxStruct53 B) ≤ _
  rw [h2, h3, h4] at h1
  linarith

end aux_sym_10207.AuxNs1335
