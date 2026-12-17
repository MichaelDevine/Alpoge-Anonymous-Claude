module

public import Proofs.Measure.MeasureZmodLog4
public import Proofs.General.AuxModule151
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureDistNnrealLe5
public import Proofs.Measure.MeasureDistNnreal3
public import Proofs.Measure.MeasureZmodDistLe61
public import Proofs.Measure.MeasureZmodLog10
public import Proofs.Metric.ZmodDistLogLe10
public import Proofs.Measure.MeasureZmodDistLe30
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.Measure.MeasureZmodLog11
public import Proofs.Measure.MeasureZmodDistDefs2
public import Proofs.Measure.MeasureZmodDistLe16
public import Proofs.Metric.ZmodDistLog2
public import Proofs.Measure.MeasureZmodDistLe10

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs6586.AuxNs2022

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable (w : aux_sym_9833.AuxNs1686)

private theorem dist_le_of_zmod_exp_lem_2 {sc : AuxStruct286} {q q' : ℕ} [NeZero q] [NeZero q'] {a : ℕ → ℝ → ℝ≥0}
    (J : w.AuxNs3805 sc q a) (J' : w.AuxNs3805 sc q' a) {Δ : Type} [Fintype Δ] {c : aux_sym_1797 → Δ} (hc : Loc c)
    (hcard : (Fintype.card Δ : ℝ) ≤ Real.exp sc.T) {X' : aux_sym_1797 → ZMod q'} (hX' : AuxNs2909 X')
    (h_step_37113 : Indep X' c) (κ : Δ → ℤ) {X : aux_sym_1797 → ZMod q} (hX : AuxNs2909 X) {τ₀ : ℝ} (h_step_13602 : τ₀ + sc.τ ≤ 1 / 2)
    (hpr : aux_sym_297 (fun o => aux_sym_1850 X o ≠ κ (c o) + aux_sym_1850 X' o) ≤ τ₀) :
    dist (J.Y X ⊞₂ aux_sym_9505 w.A.toAuxStruct53 c) (J'.Y X' ⊞₂ aux_sym_9505 w.A.toAuxStruct53 c) ≤
      50 * sc.e + 4 * aux_sym_2300 (τ₀ + sc.τ) sc.T := by
  have hτ : 0 < sc.τ := sc.aux_sym_3445
  have h_step_20504 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have h_step_50292 : sc.ω.AuxNs6603 (1 / 2) fun P =>
      dist (w.A.auxDef_6224 P (J.Y X) ⊞₂ w.A.auxDef_6224 P (aux_sym_9505 w.A.toAuxStruct53 c))
        (w.A.auxDef_6224 P (J'.Y X') ⊞₂ w.A.auxDef_6224 P (aux_sym_9505 w.A.toAuxStruct53 c)) ≤ 2 * sc.e + 4 * aux_sym_2300 (τ₀ + sc.τ) sc.T := by
    have n₁ : sc.ω.AuxNs6603 sc.e _ := J.names X hX
    have n₂ : sc.ω.AuxNs6603 sc.e _ := J'.names X' hX'
    refine AuxNs26.AuxNs6603.mono sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω n₁ n₂)
      (by linarith [le_trans sc.aux_sym_2272 (one_div_le_one_div_of_le (by norm_num) sc.aux_sym_5686)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have h_step_43370 : (P : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.aux_sym_9979 P hP
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have h_step_38524 : sc.n * Real.log P ≤ sc.T :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 h_step_43370) (Nat.cast_nonneg _)).trans sc.log_fld_46
    obtain ⟨E', h_step_44198, h_step_13330, h_step_42058, -⟩ := zmod_le_lem_22 hX' h_step_37113 (fun _ => (0 : ℤ)) (b := 0)
      (fun _ => by simp) ((P : ℕ) ^ sc.n)
    have h_step_5074 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q' ≤ sc.τ / 10 := by
      rw [div_le_iff₀ h_step_20504]
      push_cast
      have h_step_43576 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_step_43370 _
      linarith only [h_step_43576, J'.hat]
    obtain ⟨E, h_step_41183⟩ : ∃ E : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n),
        E = fun ω => E' ω + ((κ (c ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) := ⟨_, rfl⟩
    have h_step_45126 := Indep.aux_sym_4519 h_step_44198 h_step_13330 (fun d => Equiv.addRight ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n)))
    have h_step_50981 : AuxNs2909 E := by rw [h_step_41183]; exact h_step_45126.1
    have h_step_29080 : AuxNs2068 (sc.τ / 10) E (fun o => κ (c o) + aux_sym_1850 X' o) := by
      refine ⟨h_step_50981, ?_⟩
      refine le_trans (aux_sym_4249.aux_sym_1256.AuxNs325.aux_le_lem_3747 (A := fun ω => E ω ≠ aux_sym_4713 ((P : ℕ) ^ sc.n) (fun o => κ (c o) + aux_sym_1850 X' o) ω)
        (B := fun ω => E' ω ≠ aux_sym_4713 ((P : ℕ) ^ sc.n) (aux_sym_1850 X') ω) fun ω hA hB => hA ?_) (by linarith)
      simp only [aux_sym_4713] at hB ⊢
      rw [h_step_41183]
      beta_reduce
      rw [hB]
      push_cast
      ring
    obtain ⟨E₀, h_step_35869⟩ := J.zmod_exists_of_nnreal_lem_2 w hX P hP
    have h_step_4528 : AuxNs2068 (sc.τ / 10 + τ₀) E₀ (fun o => κ (c o) + aux_sym_1850 X' o) := AuxNs2068.of_zmod_lem_13 h_step_35869 hpr
    have aux_sym_8036 : aux_sym_297 (fun ω => E₀ ω ≠ E ω) ≤ τ₀ + sc.τ := (AuxNs2068.aux_lem_22193 h_step_4528 h_step_29080).trans (by linarith)
    have hcf := w.dist_le_of_zmod_log_lem_10 P J.aux_sym_3831 J.le_one (AuxNs2068.aux_sym_4795 h_step_35869) h_step_50981 aux_sym_8036 h_step_13602 h_step_38524
    have h_step_4168 : AuxNs2068 sc.τ E' (aux_sym_1850 X') := ⟨h_step_44198, by linarith⟩
    have d₁ := h₁ E₀ (AuxNs2068.mono h_step_35869 (by linarith))
    have d₂ := h₂ E' h_step_4168
    have hcone : w.aux_decl_194 P sc.n a E ⊞₂ aux_sym_9505 (w.A.res P) c = w.aux_decl_194 P sc.n a E' ⊞₂ aux_sym_9505 (w.A.res P) c := by
      simp only [AuxNs1686.aux_decl_194, h7, ↓reduceDIte]
      rw [← (w.core P).aux_eq_lem_12468 hc, ← (w.core P).aux_eq_lem_1073, ← (w.core P).aux_eq_lem_1073]
      congr 1
      have hs := aux_sym_9833.Cone.eq_of_zmod_nnreal_lem_49 (w.sys P h7) (fun d => ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n))) J.aux_sym_3831
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) h_step_44198 h_step_13330
      simp only [one_smul] at hs
      rw [h_step_41183]
      exact hs
    rw [aux_eq_lem_6944 P hc]
    calc dist (w.A.auxDef_6224 P (J.Y X) ⊞₂ aux_sym_9505 (w.A.res P) c) (w.A.auxDef_6224 P (J'.Y X') ⊞₂ aux_sym_9505 (w.A.res P) c)
        ≤ dist (w.A.auxDef_6224 P (J.Y X) ⊞₂ aux_sym_9505 (w.A.res P) c) (w.aux_decl_194 P sc.n a E₀ ⊞₂ aux_sym_9505 (w.A.res P) c) +
          dist (w.aux_decl_194 P sc.n a E₀ ⊞₂ aux_sym_9505 (w.A.res P) c) (w.aux_decl_194 P sc.n a E ⊞₂ aux_sym_9505 (w.A.res P) c) +
          dist (w.aux_decl_194 P sc.n a E ⊞₂ aux_sym_9505 (w.A.res P) c) (w.A.auxDef_6224 P (J'.Y X') ⊞₂ aux_sym_9505 (w.A.res P) c) :=
          dist_triangle4 _ _ _ _
      _ ≤ (sc.e + 0) + (4 * aux_sym_2300 (τ₀ + sc.τ) sc.T + 0) + (sc.e + 0) := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · refine le_trans (dist_lem_19 _ _ _ _) ?_
            rw [dist_self]; exact add_le_add d₁ le_rfl
          · refine le_trans (dist_lem_19 _ _ _ _) ?_
            rw [dist_self]; exact add_le_add hcf le_rfl
          · rw [hcone]
            refine le_trans (dist_lem_19 _ _ _ _) ?_
            rw [dist_self, dist_comm]; exact add_le_add d₂ le_rfl
      _ = 2 * sc.e + 4 * aux_sym_2300 (τ₀ + sc.τ) sc.T := by ring
  have hH : H c ≤ sc.G := by
    have h1 := log_card_le_lem_38 hc
    have h2 : Real.log (Fintype.card Δ) ≤ sc.T := by
      rcases Nat.eq_zero_or_pos (Fintype.card Δ) with h0 | h0
      · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]; linarith [sc.aux_sym_5686]
      · calc Real.log (Fintype.card Δ) ≤ Real.log (Real.exp sc.T) :=
              Real.log_le_log (by exact_mod_cast h0) hcard
          _ = sc.T := Real.log_exp _
    linarith [sc.aux_sym_10381]
  have hG : 100 ≤ sc.G := le_trans sc.aux_sym_5686 sc.aux_sym_10381
  have he : 0 < sc.e := sc.aux_sym_1729
  have he1 : sc.e ≤ 1 := le_trans sc.aux_sym_2272 (by rw [div_le_one (by linarith [sc.aux_sym_5686])]; linarith [sc.aux_sym_5686])
  have hF0 : (aux_sym_9505 w.A.toAuxStruct53 c).aux_sym_181 = 0 := (w.A.toAuxStruct53.aux_eq_zero_lem_665 (aux_lem_15041 hc)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have h_step_51979 : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := aux_lem_15272 w hc hsq he he1 (by rw [h_step_51979]; exact hH)
  rw [h_step_51979] at hFa
  have hsG : √sc.G ≤ sc.G :=
    calc √sc.G = √sc.G * 1 := by ring
      _ ≤ √sc.G * √sc.G := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = sc.G := Real.mul_self_sqrt (by linarith)
  have key := w.dist_le_lem_228 sc (J.approx X hX) (J'.approx X' hX') hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _)) (by positivity)
    (by linarith only [hsG, hG]) h_step_50292
  linarith


end aux_sym_10207.AuxNs6586.AuxNs2022

namespace aux_sym_10207.AuxNs6586

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_7357

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem dist_sum_le_of_list_lem_2 {A : aux_sym_279} {ι : Type} (l : List ι) (u v : ι → A.M.F) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (v i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_lem_19 _ _ _ _).trans (add_le_add le_rfl ih)

private theorem dist_sum_le_of_finset_lem {A : aux_sym_279} {ι : Type} (s : Finset ι) (u v : ι → A.M.F) :
    dist (aux_sym_4518 s u) (aux_sym_4518 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold aux_sym_4518
  rw [← Finset.sum_map_toList]
  exact dist_sum_le_of_list_lem_2 _ _ _

theorem zmod_lem_119 {Q₀ Q : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)] :
    AuxNs234 (fun z : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) => zmodDef_292 z.1 z.2) := by
  intro c
  have e : {z : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) // zmodDef_292 z.1 z.2 = c} ≃ (∀ α, ZMod (Q α)) :=
    { toFun := fun z => z.1.2
      invFun := fun b => ⟨(fun α => c α - ((b α).val : ZMod (Q₀ α)), b), by
        funext α; simp [zmodDef_292]⟩
      left_inv := by
        rintro ⟨⟨W, b⟩, h⟩
        subst h
        ext α <;> simp [zmodDef_292]
      right_inv := fun b => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]
  ring

private theorem zmod_lem_6 (M m : ℕ) [NeZero M] [NeZero m] :
    AuxNs234 (fun z : ZMod M × ZMod m => z.1 + ((z.2.val : ℕ) : ZMod M)) := by
  intro c
  have e : {z : ZMod M × ZMod m // z.1 + ((z.2.val : ℕ) : ZMod M) = c} ≃ ZMod m :=
    { toFun := fun z => z.1.2
      invFun := fun d => ⟨(c - ((d.val : ℕ) : ZMod M), d), by simp⟩
      left_inv := by
        rintro ⟨⟨x, d⟩, h⟩
        subst h
        simp
      right_inv := fun d => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]
  ring

private def zmodDef_299 (Q₀ Q : σ → ℕ) : (∀ α, ZMod (Q₀ α) × ZMod (Q α)) ≃ (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) where
  toFun f := (fun α => (f α).1, fun α => (f α).2)
  invFun p := fun α => (p.1 α, p.2 α)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem le_of_zmod_lem_30 {M m : ℕ} [NeZero M] (hmM : m ≤ M) {W : aux_sym_1797 → ZMod M} (hW : AuxNs2909 W) :
    aux_sym_297 (fun o => M - m ≤ (W o).val) ≤ (m : ℝ) / M := by
  classical
  have h := aux_sym_4249.AuxNs1028.AuxNs1232.card_le_of_finset_lem_64 hW (Finset.univ.filter fun c : ZMod M => M - m ≤ c.val)
  have hc : (Finset.univ.filter fun c : ZMod M => M - m ≤ c.val).card ≤ m := by
    have := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun c : ZMod M => M - m ≤ c.val)
      (t := Finset.Ico (M - m) M) ZMod.val (fun c hc => by
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc
        simp only [Finset.coe_Ico, Set.mem_Ico]
        exact ⟨hc, ZMod.val_lt c⟩) (ZMod.val_injective M).injOn
    simpa [Nat.card_Ico, Nat.sub_sub_self hmM] using this
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.card] at h
  refine h.trans ?_
  gcongr

theorem card_of_log_nnreal_lem_7 (_hT : auxDef_12108 sc) (h_step_6917 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {Q₀ Q : σ → ℕ}
    [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)] {a : σ → ℕ → ℝ → ℝ≥0} (hQ : ∀ α, (Q α : ℝ) * sc.T ^ 4 ≤ Q₀ α)
    (h_step_183 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ)) (J₀ : ∀ α, w.AuxNs3805 sc (Q₀ α) (a α))
    (J : ∀ α, w.AuxNs3805 sc (Q α) (a α)) :
    aux_sym_7087 (nnreal_aux 1 Prod.fst (aux_sym_254 _ (zmod_lem_119 (Q₀ := Q₀) (Q := Q)) (AuxStruct302.aux_decl_151 fun α => (J₀ α).toAuxStruct96.toAuxStruct302)))
      (nnreal_aux 1 Prod.fst (aux_sym_254 Prod.snd aux_lem_22134 (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302)))
      (Fintype.card σ * (50 * sc.e + 4 * aux_sym_2300 (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T)) := by
  intro Z aux_sym_5944
  have one : ∀ x : w.A.M.F, (1 : ℝ≥0) • x = x := fun x => by simp
  have h_step_23329 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_2708 : (0 : ℝ) < sc.T ^ 4 := by positivity
  have hU : AuxNs2909 fun ω α => ((Z ω).1 α, (Z ω).2 α) :=
    AuxNs2909.comp aux_sym_5944 (aux_sym_1256.aux_lem_18682 (zmodDef_299 Q₀ Q).symm)
  obtain ⟨hV1, h_step_51990⟩ := aux_iff_lem_1763.1 hU
  have h_step_29740 : ∀ α, AuxNs2909 fun ω => (Z ω).1 α := fun α => (aux_sym_3104.1 (hV1 α)).1
  have hbu : ∀ α, AuxNs2909 fun ω => (Z ω).2 α := fun α => (aux_sym_3104.1 (hV1 α)).2.1
  have h_step_39649 : ∀ α, Indep (fun ω => (Z ω).1 α) (fun ω => (Z ω).2 α) := fun α => (aux_sym_3104.1 (hV1 α)).2.2
  have h_step_45997 : ∀ α, AuxNs2909 fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α)) := fun α =>
    AuxNs2909.comp (hV1 α) (zmod_lem_6 (Q₀ α) (Q α))
  have h_step_2166 : ∀ α, Q α ≤ Q₀ α := fun α => by
    have h1 : (Q α : ℝ) ≤ Q α * sc.T ^ 4 := le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by linarith))
    exact_mod_cast h1.trans (hQ α)
  have h_step_43767 : ∀ α, dist ((J₀ α).Y (fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α))) ⊞₂
        aux_sym_9505 w.A.toAuxStruct53 (fun ω => (Z ω).1 α))
      ((J α).Y (fun ω => (Z ω).2 α) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 (fun ω => (Z ω).1 α)) ≤
      50 * sc.e + 4 * aux_sym_2300 (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T := fun α => by
    have hcard : (Fintype.card (ZMod (Q₀ α)) : ℝ) ≤ Real.exp sc.T := by
      rw [ZMod.card]
      have h_step_17208 : (0 : ℝ) < Q₀ α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      rw [← Real.exp_log h_step_17208]
      refine Real.exp_le_exp.2 ((h_step_183 α).trans ?_)
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = sc.T := Real.rpow_one _
    have h_step_13602 : 2 * (sc.T ^ 4)⁻¹ + sc.τ ≤ 1 / 2 := by
      have he := sc.aux_sym_1729
      have he1 := sc.aux_le_lem_4608
      have hτ := sc.fld_2523
      have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have h2 : (sc.e / sc.T) ^ 4 ≤ 1 / 100 := by
        have h3 : sc.e / sc.T ≤ 1 / 100 := by
          rw [div_le_iff₀ (by linarith)]; nlinarith
        calc (sc.e / sc.T) ^ 4 ≤ (sc.e / sc.T) ^ 1 :=
              pow_le_pow_of_le_one (by positivity) h1 (by norm_num)
          _ ≤ 1 / 100 := by rw [pow_one]; exact h3
      have h4 : (sc.T ^ 4)⁻¹ ≤ 1 / 100 := by
        rw [inv_le_comm₀ aux_sym_2708 (by norm_num)]
        nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) h_step_23329 4]
      linarith
    have hpr : aux_sym_297 (fun o => aux_sym_1850 (fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α))) o ≠
        (fun c : ZMod (Q₀ α) => (c.val : ℤ)) ((Z o).1 α) + aux_sym_1850 (fun ω => (Z ω).2 α) o) ≤ 2 * (sc.T ^ 4)⁻¹ := by
      refine (aux_sym_4249.aux_sym_1256.AuxNs325.aux_le_lem_3747 (B := fun o => Q₀ α - Q α ≤ ((Z o).1 α).val) fun o h => ?_).trans
        ((le_of_zmod_lem_30 (h_step_2166 α) (h_step_29740 α)).trans ?_)
      · by_contra hlt
        push Not at hlt
        apply h
        have hb : (((Z o).2 α).val : ℕ) < Q α := ZMod.val_lt _
        have hb' : ((((((Z o).2 α).val : ℕ) : ZMod (Q₀ α))).val) = ((Z o).2 α).val :=
          ZMod.val_cast_of_lt (lt_of_lt_of_le hb (h_step_2166 α))
        simp only [aux_sym_1850]
        rw [ZMod.val_add_of_lt (by rw [hb']; omega), hb']
        push_cast
        ring
      · have h_step_17208 : (0 : ℝ) < Q₀ α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
        rw [div_le_iff₀ h_step_17208]
        have h5 : (Q α : ℝ) ≤ (sc.T ^ 4)⁻¹   * Q₀ α := by
          rw [inv_mul_eq_div, le_div_iff₀    aux_sym_2708]; exact hQ α
        nlinarith [inv_nonneg.2 aux_sym_2708.le]
    exact AuxNs2022.dist_le_of_zmod_exp_lem_2 w (J₀ α) (J α) (h_step_29740 α).1 hcard (hbu α) (h_step_39649 α).symm
      (fun c : ZMod (Q₀ α) => (c.val : ℤ)) (h_step_45997 α) h_step_13602 hpr
  have h_step_39144 : AuxNs2970 fun α ω => (Z ω).1 α := aux_lem_30452 h_step_51990 fun α => Prod.fst
  have h_step_5656 : aux_sym_9505 w.A.toAuxStruct53 (fun ω => (Z ω).1) =
      aux_sym_4518 Finset.univ fun α => aux_sym_9505 w.A.toAuxStruct53 (fun ω => (Z ω).1 α) := by
    have h := sum_eq_lem_546 w.A.toAuxStruct53 ⟨(2 : ℚ), by norm_num, by norm_num⟩ h_step_39144 (fun α => (h_step_29740 α).1)
      (e := id) Function.injective_id
    refine h.trans ?_
    unfold aux_sym_9833.aux_sym_4646
    refine aux_eq_lem_11186 fun α _ => ?_
    simp [Finset.sum_apply, Pi.single_apply]
  have hF : ∀ α, (aux_sym_9505 w.A.toAuxStruct53 (fun ω => (Z ω).1 α)).aux_sym_181 = 0 ∧
      aux_sym_34 (fun ω => ((Z ω).1 α, (Z ω).2 α)) (aux_sym_9505 w.A.toAuxStruct53 (fun ω => (Z ω).1 α)) := fun α =>
    ⟨aux_eq_zero_lem_1234 _ (h_step_29740 α).1, (aux_sym_9660 (h_step_29740 α).1).mono fun ω ω' h => congrArg Prod.fst h⟩
  have hJ₀ : ∀ α, ((J₀ α).Y (fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α)))).aux_sym_181 = 0 ∧
      aux_sym_34 (fun ω => ((Z ω).1 α, (Z ω).2 α))
        ((J₀ α).Y (fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α)))) := fun α =>
    ⟨(J₀ α).toAuxStruct96.mean _ (h_step_45997 α), ((J₀ α).toAuxStruct96.fix _ (h_step_45997 α)).mono fun ω ω' h => by
      simp only [Prod.mk.injEq] at h
      simp only [h.1, h.2]⟩
  have aux_sym_5952 : ∀ α, ((J α).Y (fun ω => (Z ω).2 α)).aux_sym_181 = 0 ∧
      aux_sym_34 (fun ω => ((Z ω).1 α, (Z ω).2 α)) ((J α).Y (fun ω => (Z ω).2 α)) := fun α =>
    ⟨(J α).toAuxStruct96.mean _ (hbu α), ((J α).toAuxStruct96.fix _ (hbu α)).mono fun ω ω' h => congrArg Prod.snd h⟩
  have aux_sym_6612 := aux_sym_2044 h_step_51990 hJ₀ hF
  have r1 := aux_sym_2044 h_step_51990 aux_sym_5952 hF
  change dist (aux_sym_4518 Finset.univ (fun α => (J₀ α).Y (fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α)))) ⊞₂
      (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (fun ω => (Z ω).1))
    (aux_sym_4518 Finset.univ (fun α => (J α).Y (fun ω => (Z ω).2 α)) ⊞₂
      (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (fun ω => (Z ω).1)) ≤ _
  rw [one, h_step_5656, aux_sym_6612.1, r1.1]
  refine (dist_sum_le_of_finset_lem _ _ _).trans ?_
  calc ∑ α ∈ Finset.univ, dist ((J₀ α).Y (fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α))) ⊞₂
          aux_sym_9505 w.A.toAuxStruct53 (fun ω => (Z ω).1 α))
        ((J α).Y (fun ω => (Z ω).2 α) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 (fun ω => (Z ω).1 α))
      ≤ ∑ _α : σ, (50 * sc.e + 4 * aux_sym_2300 (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T) :=
        Finset.sum_le_sum fun α _ => h_step_43767 α
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end aux_sym_10207.AuxNs6586
