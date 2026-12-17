module
public import Proofs.Measure.MeasureZmodFilter11
public import Proofs.Measure.MeasureZmodDistLe61
public import Proofs.General.LogNnrealLe6
public import Proofs.Measure.MeasureZmodDistLe34
public import Proofs.Measure.MeasureZmodDistLe
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.ZMod.ZmodFinsetSum
public import Proofs.Measure.MeasureZmodPrime68
public import Proofs.Metric.ZmodDistLogEq5
public import Proofs.Measure.MeasureZmodDist62
public import Proofs.Measure.MeasureZmodPrime101

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142.AuxNs2784
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

open aux_sym_10207.aux_sym_7357 aux_sym_10207.aux_sym_7357.MeasureZmodNs75 in
set_option maxHeartbeats 800000 in
private theorem card_of_log_nnreal_lem_10 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} (hT : aux_sym_7357.auxDef_12108 sc) {σ : Type} [Fintype σ]
    [DecidableEq σ] (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    (h_step_8713 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3805 sc (Q α) (a α))
    (c : σ → ℝ≥0) (h_step_19795 : ∀ α, c α ≤ 1) {S : ℝ} (hS : ∑ α, Real.log (Q α) ≤ S) :
    AuxNs462 (AuxStruct302.aux_decl_151 fun α => AuxStruct302.smul (c α) (J α).toAuxStruct96.toAuxStruct302) S 8 (aux_sym_7357.aux_decl_302 sc 1 * √(Fintype.card σ)) := by
  classical
  intro X X' hX hX' τ h_step_31128 hτ1 hpr
  have aux_sym_6142 : 0 ≤ aux_sym_406 τ S := Real.sqrt_nonneg _
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_41466 : 0 < sc.T := by linarith
  have h_step_45179 : 0 ≤ aux_decl_302 sc 1 := Real.rpow_nonneg h_step_41466.le _
  show dist (aux_sym_4518 Finset.univ fun α => c α • (J α).Y fun o => X o α)
    (aux_sym_4518 Finset.univ fun α => c α • (J α).Y fun o => X' o α) ≤ aux_decl_302 sc 1 * √(Fintype.card σ) + 8 * aux_sym_406 τ S
  rcases isEmpty_or_nonempty σ with h_step_44511 | h_step_11397
  · have h_step_55675 : (fun α => c α • (J α).Y fun o => X o α) = fun α => c α • (J α).Y fun o => X' o α :=
      funext fun α => isEmptyElim α
    rw [h_step_55675, dist_self]; positivity
  obtain ⟨N, h_step_50861⟩ : ∃ N : ℕ, N = Fintype.card σ := ⟨_, rfl⟩
  rw [← h_step_50861] at hσ ⊢
  have h_step_7190 : 0 < N := h_step_50861 ▸ Fintype.card_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast h_step_7190
  have he0 : 0 < sc.e := sc.aux_sym_1729
  have he1 : sc.e ≤ 1 / 100 := sc.aux_le_lem_4608
  have hG : 100 ≤ sc.G := h_step_49552.trans sc.aux_sym_10381
  have h_step_42554 := LogNnrealNs4.aux_le_lem_3718 hT
  have h_step_54507 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg h_step_41466.le _
  have h_step_38920 : (N : ℝ) ≤ sc.T := by linarith
  have h_step_41074 : 10 * (N : ℝ) ≤ sc.G := by linarith [sc.aux_sym_10381]
  have h_step_30769 := sc.aux_sym_3445
  have h_step_13612 := LogNnrealNs4.aux_le_lem_5866 (sc := sc)
  have aux_sym_9278 : sc.T ≤ sc.T ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have h_step_53543 : sc.τ * sc.T ≤ sc.e ^ 4 := le_trans (mul_le_mul_of_nonneg_left aux_sym_9278 h_step_30769.le) h_step_13612
  have h_step_51153 : sc.e ^ 4 ≤ 1 := pow_le_one₀ he0.le (by linarith)
  have h_step_52148 : sc.τ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ sc.T) h_step_30769.le
    linarith
  have h_step_1013 := LogNnrealNs4.aux_le_lem_9221 hT
  have h_step_2075 : aux_decl_302 sc 1 ≤ 1 := by
    unfold aux_decl_302; exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have h_step_1378 : (N : ℝ) * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right h_step_38920 he0.le
  have hNe : (N : ℝ) * sc.e ≤ 1 / 10 := by linarith
  have h_step_6166 : ∀ α, AuxNs2909 fun o => X o α := fun α => of_zmod_lem_169 (X := fun α o => X o α) hX α
  have h_step_13646 : ∀ α, AuxNs2909 fun o => X' o α := fun α => of_zmod_lem_169 (X := fun α o => X' o α) hX' α
  have hΛ := log_le_lem_64 hG he0 he1 hN1 h_step_41074 sc.fld_1990
  obtain ⟨hA, hC⟩ := w.dist_log_le_of_nnreal_lem_2 Finset.univ (N := N) (h_step_50861 ▸ le_rfl) h_step_7190
    (fun α => (J α).Y fun o => X o α) c sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e)
    (e₁ := sc.e / 4) (S := N * (sc.G + 2)) (fun α _ => (J α).mean _ (h_step_6166 α))
    (fun α _ => (J α).approx _ (h_step_6166 α)) (fun α _ => h_step_19795 α) (by linarith) (by linarith) he0 (by linarith)
    (by positivity) rfl hΛ
  obtain ⟨hA', hC'⟩ := w.dist_log_le_of_nnreal_lem_2 Finset.univ (N := N) (h_step_50861 ▸ le_rfl) h_step_7190
    (fun α => (J α).Y fun o => X' o α) c sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e)
    (e₁ := sc.e / 4) (S := N * (sc.G + 2)) (fun α _ => (J α).mean _ (h_step_13646 α))
    (fun α _ => (J α).approx _ (h_step_13646 α)) (fun α _ => h_step_19795 α) (by linarith) (by linarith) he0 (by linarith)
    (by positivity) rfl hΛ
  have hM := AuxNs26.mem_of_finset_lem_74 sc.ω Finset.univ (fun _ => sc.e) _ fun α _ => (J α).names _ (h_step_6166 α)
  have hM' := AuxNs26.mem_of_finset_lem_74 sc.ω Finset.univ (fun _ => sc.e) _ fun α _ => (J α).names _ (h_step_13646 α)
  obtain ⟨β, h_step_28129⟩ : ∃ β : aux_sym_1797 → Option ((∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α))),
      β = fun o => if X o = X' o then none else some (X o, X' o) := ⟨_, rfl⟩
  have hβ : Loc β := by
    rw [h_step_28129]
    exact (hX.1.aux_sym_352 hX'.1).comp fun x : (∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α)) =>
      if x.1 = x.2 then none else some (x.1, x.2)
  have h_step_20094 : √(H β) ≤ 2 * aux_sym_406 τ S := by
    rw [h_step_28129]; exact le_of_zmod_log_lem_11 hX.1 hX'.1 h_step_31128 hτ1 hpr hS
  have h_step_49001 : sc.ω.AuxNs6603 (((∑ _α : σ, sc.e) + sc.e / 4) + ((∑ _α : σ, sc.e) + sc.e / 4))
      fun P => dist (w.A.auxDef_6224 P (aux_sym_4518 Finset.univ fun α => c α • (J α).Y fun o => X o α))
        (w.A.auxDef_6224 P (aux_sym_4518 Finset.univ fun α => c α • (J α).Y fun o => X' o α)) ≤
        2 * (20 * N * sc.e + sc.e / 4) + 2 * (N * sc.e) + 4 * (2 * aux_sym_406 τ S + 2 * sc.e) := by
    refine AuxNs26.AuxNs6603.mono sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω hM hC)
      (AuxNs26.AuxNs6603.aux_decl_400 sc.ω hM' hC')) le_rfl ?_
    rintro P hP ⟨⟨hn, hc⟩, ⟨hn', hc'⟩⟩
    have h_step_7542 : 7 ≤ (P : ℕ) := sc.ω.aux_sym_9979 P hP
    have h_step_43370 : (P : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
    have aux_sym_2439 : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
    have h_step_43576 : ∀ α, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.τ * Q α / 10 := fun α => by
      have h1 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_step_43370 _
      have h2 := (J α).hat
      linarith
    have hm : ∀ α, (P : ℕ) ^ sc.n ≤ Q α := fun α => by
      have h' : ((P : ℕ) : ℝ) ^ sc.n ≤ Q α := by nlinarith [h_step_43576 α, aux_sym_2439 α]
      exact_mod_cast h'
    have h_step_40079 : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / (Q α : ℝ) ≤ sc.τ / 10 := fun α => by
      rw [div_le_iff₀ (aux_sym_2439 α)]; push_cast; nlinarith [h_step_43576 α]
    obtain ⟨E, h_step_50981, h_step_25703⟩ := zmod_le_lem_6 (X := fun α o => X o α) hX (m := (P : ℕ) ^ sc.n) hm
    obtain ⟨E', h_step_44198, h_step_46314⟩ := zmod_le_lem_6 (X := fun α o => X' o α) hX' (m := (P : ℕ) ^ sc.n) hm
    have h_step_24262 : ∀ α, aux_sym_297 (fun o => E α o ≠ aux_sym_4713 _ (aux_sym_1850 fun o => X o α) o) ≤ sc.τ / 10 :=
      fun α => (h_step_25703 α).trans (h_step_40079 α)
    have h_step_51119 : ∀ α, aux_sym_297 (fun o => E' α o ≠ aux_sym_4713 _ (aux_sym_1850 fun o => X' o α) o) ≤ sc.τ / 10 :=
      fun α => (h_step_46314 α).trans (h_step_40079 α)
    have h3 : dist (aux_sym_4518 Finset.univ fun α => c α • w.A.auxDef_6224 P ((J α).Y fun o => X o α))
        (aux_sym_4518 Finset.univ fun α => c α • w.aux_decl_194 P sc.n (a α) (E α)) ≤ N * sc.e := by
      calc _ ≤ ∑ α ∈ Finset.univ, dist (c α • w.A.auxDef_6224 P ((J α).Y fun o => X o α)) (c α • w.aux_decl_194 P sc.n (a α) (E α)) :=
            dist_sum_le_of_finset_lem_2 _ _ _
        _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), sc.e := Finset.sum_le_sum fun α _ => by
            rw [aux_sym_10020.dist_eq_of_nnreal_lem]
            exact (mul_le_of_le_one_left dist_nonneg (h_step_19795 α)).trans
              (hn α (Finset.mem_univ α) (E α) ⟨of_zmod_lem_169 h_step_50981 α, (h_step_24262 α).trans (by linarith)⟩)
        _ = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_step_50861]
    have h_step_54981 : dist (aux_sym_4518 Finset.univ fun α => c α • w.A.auxDef_6224 P ((J α).Y fun o => X' o α))
        (aux_sym_4518 Finset.univ fun α => c α • w.aux_decl_194 P sc.n (a α) (E' α)) ≤ N * sc.e := by
      calc _ ≤ ∑ α ∈ Finset.univ, dist (c α • w.A.auxDef_6224 P ((J α).Y fun o => X' o α)) (c α • w.aux_decl_194 P sc.n (a α) (E' α)) :=
            dist_sum_le_of_finset_lem_2 _ _ _
        _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), sc.e := Finset.sum_le_sum fun α _ => by
            rw [aux_sym_10020.dist_eq_of_nnreal_lem]
            exact (mul_le_of_le_one_left dist_nonneg (h_step_19795 α)).trans
              (hn' α (Finset.mem_univ α) (E' α) ⟨of_zmod_lem_169 h_step_44198 α, (h_step_51119 α).trans (by linarith)⟩)
        _ = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_step_50861]
    obtain ⟨f, hf⟩ : ∃ f : Option ((∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α))) → (σ → ZMod ((P : ℕ) ^ sc.n)),
        f = fun c => c.elim 0 fun x α => (((x.1 α).val : ℤ) : ZMod ((P : ℕ) ^ sc.n)) -
          (((x.2 α).val : ℤ) : ZMod ((P : ℕ) ^ sc.n)) := ⟨_, rfl⟩
    have h_step_43093 : ∀ o, (∀ α, E α o = aux_sym_4713 ((P : ℕ) ^ sc.n) (aux_sym_1850 fun o => X o α) o) →
        (∀ α, E' α o = aux_sym_4713 ((P : ℕ) ^ sc.n) (aux_sym_1850 fun o => X' o α) o) → ((fun α => E α o) - fun α => E' α o) = f (β o) := by
      intro o h1 h2
      funext α
      simp only [Pi.sub_apply, h1 α, h2 α, h_step_28129, hf]
      split_ifs with h
      · simp [aux_sym_4713, aux_sym_1850, h]
      · simp [aux_sym_4713, aux_sym_1850]
    have hπ : aux_sym_297 (fun o => ((fun α => E α o) - fun α => E' α o) ≠ f (β o)) ≤ N * (sc.τ / 5) := by
      calc _ ≤ aux_sym_297 fun o => ∃ α ∈ (Finset.univ : Finset σ),
              E α o ≠ aux_sym_4713 ((P : ℕ) ^ sc.n) (aux_sym_1850 fun o => X o α) o ∨ E' α o ≠ aux_sym_4713 ((P : ℕ) ^ sc.n) (aux_sym_1850 fun o => X' o α) o :=
            AuxNs325.aux_le_lem_3747 fun o ho => by
              by_contra hcon
              push Not at hcon
              exact ho (h_step_43093 o (fun α => (hcon α (Finset.mem_univ α)).1)
                fun α => (hcon α (Finset.mem_univ α)).2)
        _ ≤ ∑ α ∈ (Finset.univ : Finset σ), aux_sym_297 fun o =>
              E α o ≠ aux_sym_4713 ((P : ℕ) ^ sc.n) (aux_sym_1850 fun o => X o α) o ∨ E' α o ≠ aux_sym_4713 ((P : ℕ) ^ sc.n) (aux_sym_1850 fun o => X' o α) o :=
            aux_sym_9833.sum_le_lem_174 _ _
        _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), (sc.τ / 10 + sc.τ / 10) := Finset.sum_le_sum fun α _ =>
            (AuxNs325.aux_le_lem_2945 fun o h1 h2 h3 => h3.elim h1 h2).trans (add_le_add (h_step_24262 α) (h_step_51119 α))
        _ = N * (sc.τ / 5) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_step_50861]; ring
    have hD : Loc fun o => (fun α => E α o) - fun α => E' α o :=
      (h_step_50981.1.aux_sym_352 h_step_44198.1).comp fun x : (σ → ZMod ((P : ℕ) ^ sc.n)) × (σ → ZMod ((P : ℕ) ^ sc.n)) => x.1 - x.2
    have h_step_1308 := log_card_le_lem_24 hD hβ f
    have aux_sym_5293 := aux_sym_1069.aux_sym_9130 fun o => ((fun α => E α o) - fun α => E' α o) ≠ f (β o)
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have h_step_38524 : sc.n * Real.log P ≤ sc.T :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 (sc.aux_sym_7862 P hP).2) (Nat.cast_nonneg _)).trans sc.log_fld_46
    have h_step_46413 : 0 ≤ (sc.n : ℝ) * Real.log P :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    have hcard : Real.log (Fintype.card (σ → ZMod ((P : ℕ) ^ sc.n))) = N * (sc.n * Real.log P) := by
      rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow, Nat.cast_pow, Real.log_pow, h_step_50861]
    have h_step_33904 : N * (sc.τ / 5) ≤ sc.e ^ 4 := by
      have := mul_le_mul_of_nonneg_right h_step_38920 h_step_30769.le
      have : 0 ≤ sc.e ^ 4 := by positivity
      linarith
    have h_step_10879 : (aux_sym_297 fun o => ((fun α => E α o) - fun α => E' α o) ≠ f (β o)) *
        Real.log (Fintype.card (σ → ZMod ((P : ℕ) ^ sc.n))) ≤ sc.e ^ 4 := by
      rw [hcard]
      have h1 : (N : ℝ) * (sc.n * Real.log P) ≤ N * sc.T := mul_le_mul_of_nonneg_left h_step_38524 (by positivity)
      have h2 := mul_le_mul hπ h1 (by positivity) (by positivity)
      have h3 : N * (sc.τ / 5) * (N * sc.T) ≤ sc.τ * sc.T ^ 3 := by
        have hNN : (N : ℝ) * N ≤ sc.T * sc.T := mul_le_mul h_step_38920 h_step_38920 (by positivity) (by positivity)
        have := mul_le_mul_of_nonneg_left hNN (by positivity : 0 ≤ sc.τ * sc.T)
        have e1 : (N : ℝ) * (sc.τ / 5) * (N * sc.T) = sc.τ * sc.T * (N * N) / 5 := by ring
        have e2 : sc.τ * sc.T ^ 3 = sc.τ * sc.T * (sc.T * sc.T) := by ring
        have : 0 ≤ sc.τ * sc.T * (N * N) := by positivity
        rw [e1, e2]; linarith
      linarith
    have h_step_41736 := LogNnrealNs4.aux_le_lem_3951 (sc := sc) aux_sym_5293 (hπ.trans h_step_33904) h_step_10879
    have h_step_8519 : 0 ≤ H β := aux_le_lem_8290 β
    have hsq : √(H fun o => (fun α => E α o) - fun α => E' α o) ≤ 2 * aux_sym_406 τ S + 2 * sc.e := by
      calc √(H fun o => (fun α => E α o) - fun α => E' α o) ≤ √((√(H β) + 2 * sc.e) ^ 2) := by
            apply Real.sqrt_le_sqrt
            nlinarith [Real.sq_sqrt h_step_8519, Real.sqrt_nonneg (H β)]
        _ = √(H β) + 2 * sc.e := Real.sqrt_sq (by positivity)
        _ ≤ 2 * aux_sym_406 τ S + 2 * sc.e := by linarith
    have hcone : ∀ F : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), (AuxNs2909 fun o α => F α o) →
        (aux_sym_4518 Finset.univ fun α => c α • w.aux_decl_194 P sc.n (a α) (F α)) =
          aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P sc.n (fun m μ => c α * a α m μ) (F α) := fun F hF => by
      congr 1; funext α
      exact (w.eq_of_zmod_nnreal_lem_55 P (J α).aux_sym_3831 (c α) (of_zmod_lem_169 (X := F) hF α)).symm
    have aux_sym_3024 := dist_finset_le_of_zmod_lem (w := w) P h_step_7542 (a := fun α m μ => c α * a α m μ)
      (fun α => (J α).aux_sym_3831.smul (c α)) (fun α m μ => mul_le_one' (h_step_19795 α) ((J α).le_one m μ)) h_step_50981 h_step_44198
    rw [← hcone E h_step_50981, ← hcone E' h_step_44198] at aux_sym_3024
    rw [dist_comm] at h_step_54981 hc'
    have t1 := dist_triangle4 (w.A.auxDef_6224 P (aux_sym_4518 Finset.univ fun α => c α • (J α).Y fun o => X o α))
      (aux_sym_4518 Finset.univ fun α => c α • w.A.auxDef_6224 P ((J α).Y fun o => X o α))
      (aux_sym_4518 Finset.univ fun α => c α • w.aux_decl_194 P sc.n (a α) (E α))
      (aux_sym_4518 Finset.univ fun α => c α • w.aux_decl_194 P sc.n (a α) (E' α))
    have t2 := dist_triangle4 (w.A.auxDef_6224 P (aux_sym_4518 Finset.univ fun α => c α • (J α).Y fun o => X o α))
      (aux_sym_4518 Finset.univ fun α => c α • w.aux_decl_194 P sc.n (a α) (E' α))
      (aux_sym_4518 Finset.univ fun α => c α • w.A.auxDef_6224 P ((J α).Y fun o => X' o α))
      (w.A.auxDef_6224 P (aux_sym_4518 Finset.univ fun α => c α • (J α).Y fun o => X' o α))
    linarith
  have hsum : ∑ _α : σ, sc.e = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_step_50861]
  have h_step_44554 := LogNnrealNs4.log_le_lem_62 hG he0 he1 hN1 h_step_41074 sc.fld_1990
  have h_step_43002 := log_le_lem_795 hG he0 he1 hN1 h_step_41074 sc.fld_1990 h_step_44554
  have aux_sym_6639 : 2 * ((N : ℝ) * (sc.G + 2)) + 2 * (sc.e / 64) ≤ 2 * (N * (sc.G + 2)) + 1 := by linarith
  have hK : 0 < sc.e ^ 2 / (512 * (2 * ((N : ℝ) * (sc.G + 2)) + 1)) := by positivity
  have key := w.dist_sqrt_le_lem_4 hA hA' (by positivity : (0 : ℝ) < sc.e / 64) aux_sym_6639 aux_sym_6639 hK sc.ω h_step_49001
    (by rw [hsum]; linarith)
  have h_step_26957 : Real.sqrt (8 * (2 * ((N : ℝ) * (sc.G + 2)) + 1) *
      (sc.e ^ 2 / (512 * (2 * ((N : ℝ) * (sc.G + 2)) + 1)))) = sc.e / 8 := by
    have hpos : (0 : ℝ) < 2 * (N * (sc.G + 2)) + 1 := by positivity
    rw [show 8 * (2 * ((N : ℝ) * (sc.G + 2)) + 1) * (sc.e ^ 2 / (512 * (2 * ((N : ℝ) * (sc.G + 2)) + 1))) =
      (sc.e / 8) ^ 2 by field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  rw [h_step_26957] at key
  have h_step_46703 : 1 ≤ √(N : ℝ) := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hN1
  have h_step_5495 : aux_decl_302 sc 1 ≤ aux_decl_302 sc 1 * √(N : ℝ) := le_mul_of_one_le_right h_step_45179 h_step_46703
  have heN : sc.e ≤ N * sc.e := le_mul_of_one_le_left he0.le hN1
  linarith


theorem card_of_log_nnreal_lem_4 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} (hT : aux_sym_7357.auxDef_12108 sc) {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}
    (ρ₀ : ℝ≥0) (hσ : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {Q : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (Q α)] (h_step_49029 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3805 sc (Q α) (g α)) {S : ℝ}
    (hS : ∑ α, Real.log (Q α) ≤ S) :
    AuxNs462 (aux_sym_86.zmodNnrealDef_29 ρ₀ J) S (8 * (r + ρ₀)) ((r + ρ₀) * aux_sym_7357.aux_decl_302 sc 1 * √(Fintype.card (Φ × Fin (r + 1)))) := by
  classical
  set K : ℝ≥0 := (r : ℝ≥0) + ρ₀ with hK
  have h_step_32698 : ∀ α : Φ × Fin (r + 1), (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀) ≤ K := fun α => by
    rw [hK]; gcongr; exact_mod_cast Nat.sub_le _ _
  set c : Φ × Fin (r + 1) → ℝ≥0 := fun α => (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀) / K with hc
  have hc1 : ∀ α, c α ≤ 1 := fun α => div_le_one_of_le₀ (h_step_32698 α) bot_le
  have h_step_55273 : ∀ α, K * c α = (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀) := fun α => by
    rcases eq_or_ne K 0 with h0 | h0
    · have h := h_step_32698 α
      rw [h0] at h ⊢
      rw [zero_mul]; exact (le_antisymm h bot_le).symm
    · exact mul_div_cancel₀ _ h0
  have hM := AuxNs207.of_nnreal_lem_76 K (card_of_log_nnreal_lem_10 hT hσ h_step_49029 J c hc1 hS)
  have hY : ∀ Z, (aux_sym_86.zmodNnrealDef_29 ρ₀ J).Y Z =
      ((AuxStruct302.aux_decl_151 fun α => AuxStruct302.smul (c α) (J α).toAuxStruct96.toAuxStruct302).smul K).Y Z := by
    intro Z
    show (aux_sym_4518 Finset.univ fun α => _) = K • aux_sym_4518 Finset.univ fun α => c α • _
    rw [aux_sym_4249.aux_sym_1256.aux_sym_670]
    congr 1; funext α
    rw [smul_smul, h_step_55273]
    rfl
  have hKr : (K : ℝ) = r + ρ₀ := by rw [hK]; push_cast; ring
  intro X X' hX hX' τ h0 h1 hpr
  rw [hY, hY]
  have key := hM X X' hX hX' τ h0 h1 hpr
  rw [hKr] at key
  linarith

end aux_sym_10207.aux_sym_142.AuxNs2784
