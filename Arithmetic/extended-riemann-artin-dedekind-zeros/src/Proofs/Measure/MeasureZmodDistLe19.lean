module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.General.LogNnrealLe6
public import Proofs.Measure.MeasureZmodDistLe34
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.ZMod.ZmodFinsetSum
public import Proofs.Measure.MeasureZmodDist62
public import Proofs.Measure.MeasureZmodPrime101

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357.MeasureZmodNs27

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 MeasureZmodNs75

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286}


theorem dist_le_of_zmod_log_lem_12 (hT : auxDef_12108 sc) {Q : ℕ} [NeZero Q] (h_step_49029 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    {a : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc Q a) {B B' : aux_sym_1797 → ZMod Q} {Δ : Type} [Fintype Δ] {β : aux_sym_1797 → Δ}
    (κ : Δ → ℤ) (hB : AuxNs2909 B) (hB' : AuxNs2909 B') (hβ : Loc β) (hH : H β ≤ sc.T ^ (1 / 1000 : ℝ))
    (hκ : ∀ o, aux_sym_1850 B o - aux_sym_1850 B' o = κ (β o)) : dist (J.Y B) (J.Y B') ≤ 4 * √(H β) + aux_decl_302 sc 1 := by
  have he := sc.aux_sym_1729
  have he1 := sc.aux_le_lem_4608
  have h_step_31128 := sc.aux_sym_3445
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_13612 := LogNnrealNs4.aux_le_lem_5866 (sc := sc)
  have aux_sym_9278 : sc.T ≤ sc.T ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have h_step_53543 : sc.τ * sc.T ≤ sc.e ^ 4 := le_trans (mul_le_mul_of_nonneg_left aux_sym_9278 h_step_31128.le) h_step_13612
  have h_step_51153 : sc.e ^ 4 ≤ 1 := pow_le_one₀ he.le (by linarith)
  have hτ1 : sc.τ ≤ 1 / 100 := by nlinarith
  have h_step_26612 := LogNnrealNs4.aux_le_lem_9267 (sc := sc)
  have h_step_1806 := LogNnrealNs4.aux_le_lem_9221 hT
  have h_step_39840 : 1000 * sc.e ≤ 1000 * sc.T * sc.e := by nlinarith
  have h_step_8519 : 0 ≤ H β := aux_le_lem_8290 β
  have hcone : ∀ P ∈ sc.ω.S, ∀ E E' : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs2068 (sc.τ / 10) E (aux_sym_1850 B) →
      AuxNs2068 (sc.τ / 10) E' (aux_sym_1850 B') →
      dist (w.aux_decl_194 P sc.n a E) (w.aux_decl_194 P sc.n a E') ≤ 4 * √(H β) + 4 * aux_sym_2300 (sc.τ / 5) sc.T := by
    intro P hP E E' hE h_step_42058
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have h_step_38524 : sc.n * Real.log P ≤ sc.T :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 (sc.aux_sym_7862 P hP).2) (Nat.cast_nonneg _)).trans sc.log_fld_46
    set f : Δ → ZMod ((P : ℕ) ^ sc.n) := fun c => ((κ c : ℤ) : ZMod ((P : ℕ) ^ sc.n)) with hf
    have hD : Loc fun o => E o - E' o :=
      (hE.aux_sym_4795.1.aux_sym_352 h_step_42058.aux_sym_4795.1).comp fun x : ZMod ((P : ℕ) ^ sc.n) × ZMod ((P : ℕ) ^ sc.n) => x.1 - x.2
    have hpr : aux_sym_297 (fun o => E o - E' o ≠ f (β o)) ≤ sc.τ / 5 := by
      refine (AuxNs325.aux_le_lem_2945 (B := fun o => E o ≠ aux_sym_4713 _ (aux_sym_1850 B) o)
        (C := fun o => E' o ≠ aux_sym_4713 _ (aux_sym_1850 B') o) ?_).trans ?_
      · intro o h1 h2 h3
        push_neg at h1 h2
        apply h3
        rw [h1, h2]
        simp only [aux_sym_4713, hf]
        rw [← Int.cast_sub, hκ o]
      · linarith [hE.2, h_step_42058.2]
    have aux_sym_5293 : 0 ≤ aux_sym_297 (fun o => E o - E' o ≠ f (β o)) := aux_sym_1069.aux_sym_9130 _
    have h_step_1308 := log_card_le_lem_24 hD hβ f
    have hb : Real.binEntropy (aux_sym_297 fun o => E o - E' o ≠ f (β o)) ≤ Real.binEntropy (sc.τ / 5) :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨aux_sym_5293, by linarith⟩ ⟨by positivity, by linarith⟩ hpr
    have h_step_46413 : 0 ≤ (sc.n : ℝ) * Real.log P :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    have hmul : (aux_sym_297 fun o => E o - E' o ≠ f (β o)) * Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) ≤
        sc.τ / 5 * sc.T := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]; exact mul_le_mul hpr h_step_38524 h_step_46413 (by positivity)
    have h_step_15644 : aux_sym_2300 (sc.τ / 5) sc.T ^ 2 = Real.binEntropy (sc.τ / 5) + sc.τ / 5 * sc.T := by
      unfold aux_sym_2300
      have := Real.binEntropy_nonneg (p := sc.τ / 5) (by positivity) (by linarith)
      rw [Real.sq_sqrt (by positivity)]
    have h_step_21151 : H (fun o => E o - E' o) ≤ H β + aux_sym_2300 (sc.τ / 5) sc.T ^ 2 := by rw [h_step_15644]; linarith
    have aux_sym_706 : 0 ≤ aux_sym_2300 (sc.τ / 5) sc.T := Real.sqrt_nonneg _
    have hsq : √(H fun o => E o - E' o) ≤ √(H β) + aux_sym_2300 (sc.τ / 5) sc.T := by
      calc √(H fun o => E o - E' o) ≤ √((√(H β) + aux_sym_2300 (sc.τ / 5) sc.T) ^ 2) := by
            apply Real.sqrt_le_sqrt
            nlinarith [Real.sq_sqrt h_step_8519, Real.sqrt_nonneg (H β)]
        _ = √(H β) + aux_sym_2300 (sc.τ / 5) sc.T := Real.sqrt_sq (by positivity)
    have hm := dist_le_of_zmod_nnreal_lem_28 (w := w) P J.aux_sym_3831 J.le_one hE.aux_sym_4795 h_step_42058.aux_sym_4795
    linarith
  have hM := AuxNs26.AuxNs6603.aux_decl_400 sc.ω (J.names B hB) (J.names B' hB')
  have hQ : sc.ω.AuxNs6603 (sc.e + sc.e) fun P => dist (w.A.auxDef_6224 P (J.Y B)) (w.A.auxDef_6224 P (J.Y B')) ≤
      2 * sc.e + (4 * √(H β) + 4 * aux_sym_2300 (sc.τ / 5) sc.T) := by
    refine AuxNs26.AuxNs6603.mono sc.ω hM le_rfl fun P hP hPQ => ?_
    obtain ⟨E, hE⟩ := J.zmod_exists_of_nnreal_lem_2 w hB P hP
    obtain ⟨E', h_step_42058⟩ := J.zmod_exists_of_nnreal_lem_2 w hB' P hP
    have d1 := hPQ.1 E (AuxNs2068.mono hE (by linarith))
    have d2 := hPQ.2 E' (AuxNs2068.mono h_step_42058 (by linarith))
    rw [dist_comm] at d2
    have := dist_triangle4 (w.A.auxDef_6224 P (J.Y B)) (w.aux_decl_194 P sc.n a E) (w.aux_decl_194 P sc.n a E')
      (w.A.auxDef_6224 P (J.Y B'))
    linarith [hcone P hP E E' hE h_step_42058]
  have := w.dist_le_lem_295 sc (J.approx B hB) (J.approx B' hB') (by linarith) hQ
  linarith

theorem aux_le_lem_2709 (hT : auxDef_12108 sc) : 10 * (2 * sc.T ^ (1 / 1000 : ℝ)) ≤ sc.T := by
  have h_step_47979 : (10 : ℝ) ^ 1000 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have h_step_41466 : 0 < sc.T := lt_of_lt_of_le (by positivity) h_step_47979
  obtain ⟨u, hu⟩ : ∃ u, u = sc.T ^ (1 / 1000 : ℝ) := ⟨_, rfl⟩
  rw [← hu]
  have hu0 : 0 ≤ u := by rw [hu]; exact Real.rpow_nonneg h_step_41466.le _
  have h_step_73 : sc.T = u ^ 1000 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul h_step_41466.le]; norm_num
  have h_step_6040 : 10 ≤ u := by
    by_contra h
    push_neg at h
    have hlt : u ^ 1000 < 10 ^ 1000 := pow_lt_pow_left₀ h hu0 (by norm_num)
    rw [h_step_73] at h_step_47979
    exact (not_le.2 hlt) h_step_47979
  have hu3 : u ^ 3 ≤ u ^ 1000 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h1 : 10 * u ≤ u ^ 2 := by nlinarith
  have h2 : 100 * u ≤ u ^ 3 := by nlinarith
  rw [h_step_73]
  calc 10 * (2 * u) ≤ 100 * u := by linarith
    _ ≤ u ^ 3 := h2
    _ ≤ u ^ 1000 := hu3

set_option maxHeartbeats 800000 in
theorem card_of_log_nnreal_lem_13 (hT : auxDef_12108 sc) {σ : Type} [Fintype σ] [DecidableEq σ]
    (hσ : (Fintype.card σ : ℝ) ≤ 2 * sc.T ^ (1 / 1000 : ℝ)) {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    (h_step_49029 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3805 sc (Q α) (a α))
    {S : ℝ} (hS : ∑ α, Real.log (Q α) ≤ S) :
    AuxNs462 (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302) S 8 (aux_decl_302 sc 1 * √(Fintype.card σ)) := by
  classical
  intro X X' hX hX' τ h_step_31128 hτ1 hpr
  have aux_sym_6142 : 0 ≤ aux_sym_406 τ S := Real.sqrt_nonneg _
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_41466 : 0 < sc.T := by linarith
  have h_step_45179 : 0 ≤ aux_decl_302 sc 1 := Real.rpow_nonneg h_step_41466.le _
  show dist (aux_sym_4518 Finset.univ fun α => (J α).Y fun o => X o α)
    (aux_sym_4518 Finset.univ fun α => (J α).Y fun o => X' o α) ≤ aux_decl_302 sc 1 * √(Fintype.card σ) + 8 * aux_sym_406 τ S
  rcases isEmpty_or_nonempty σ with h_step_44511 | h_step_11397
  · have h_step_55675 : (fun α => (J α).Y fun o => X o α) = fun α => (J α).Y fun o => X' o α :=
      funext fun α => isEmptyElim α
    rw [h_step_55675, dist_self]; positivity
  obtain ⟨N, h_step_50861⟩ : ∃ N : ℕ, N = Fintype.card σ := ⟨_, rfl⟩
  rw [← h_step_50861] at hσ ⊢
  have h_step_7190 : 0 < N := h_step_50861 ▸ Fintype.card_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast h_step_7190
  have he0 : 0 < sc.e := sc.aux_sym_1729
  have he1 : sc.e ≤ 1 / 100 := sc.aux_le_lem_4608
  have hG : 100 ≤ sc.G := h_step_49552.trans sc.aux_sym_10381
  have h_step_42554 : 10 * (2 * sc.T ^ (1 / 1000 : ℝ)) ≤ sc.T := aux_le_lem_2709 hT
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
    (fun α => (J α).Y fun o => X o α) (fun _ => 1) sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e)
    (e₁ := sc.e / 4) (S := N * (sc.G + 2)) (fun α _ => (J α).mean _ (h_step_6166 α))
    (fun α _ => (J α).approx _ (h_step_6166 α)) (fun _ _ => le_rfl) (by linarith) (by linarith) he0 (by linarith)
    (by positivity) rfl hΛ
  obtain ⟨hA', hC'⟩ := w.dist_log_le_of_nnreal_lem_2 Finset.univ (N := N) (h_step_50861 ▸ le_rfl) h_step_7190
    (fun α => (J α).Y fun o => X' o α) (fun _ => 1) sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e)
    (e₁ := sc.e / 4) (S := N * (sc.G + 2)) (fun α _ => (J α).mean _ (h_step_13646 α))
    (fun α _ => (J α).approx _ (h_step_13646 α)) (fun _ _ => le_rfl) (by linarith) (by linarith) he0 (by linarith)
    (by positivity) rfl hΛ
  simp only [one_smul] at hA hC hA' hC'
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
      fun P => dist (w.A.auxDef_6224 P (aux_sym_4518 Finset.univ fun α => (J α).Y fun o => X o α))
        (w.A.auxDef_6224 P (aux_sym_4518 Finset.univ fun α => (J α).Y fun o => X' o α)) ≤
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
    have h3 : dist (aux_sym_4518 Finset.univ fun α => w.A.auxDef_6224 P ((J α).Y fun o => X o α))
        (aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P sc.n (a α) (E α)) ≤ N * sc.e := by
      calc _ ≤ ∑ α ∈ Finset.univ, dist (w.A.auxDef_6224 P ((J α).Y fun o => X o α)) (w.aux_decl_194 P sc.n (a α) (E α)) :=
            dist_sum_le_of_finset_lem_2 _ _ _
        _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), sc.e := Finset.sum_le_sum fun α _ =>
            hn α (Finset.mem_univ α) (E α) ⟨of_zmod_lem_169 h_step_50981 α, (h_step_24262 α).trans (by linarith)⟩
        _ = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_step_50861]
    have h_step_54981 : dist (aux_sym_4518 Finset.univ fun α => w.A.auxDef_6224 P ((J α).Y fun o => X' o α))
        (aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P sc.n (a α) (E' α)) ≤ N * sc.e := by
      calc _ ≤ ∑ α ∈ Finset.univ, dist (w.A.auxDef_6224 P ((J α).Y fun o => X' o α)) (w.aux_decl_194 P sc.n (a α) (E' α)) :=
            dist_sum_le_of_finset_lem_2 _ _ _
        _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), sc.e := Finset.sum_le_sum fun α _ =>
            hn' α (Finset.mem_univ α) (E' α) ⟨of_zmod_lem_169 h_step_44198 α, (h_step_51119 α).trans (by linarith)⟩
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
              push_neg at hcon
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
    have aux_sym_3024 := dist_finset_le_of_zmod_lem (w := w) P h_step_7542 (fun α => (J α).aux_sym_3831) (fun α => (J α).le_one) h_step_50981 h_step_44198
    rw [dist_comm] at h_step_54981 hc'
    have t1 := dist_triangle4 (w.A.auxDef_6224 P (aux_sym_4518 Finset.univ fun α => (J α).Y fun o => X o α))
      (aux_sym_4518 Finset.univ fun α => w.A.auxDef_6224 P ((J α).Y fun o => X o α))
      (aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P sc.n (a α) (E α))
      (aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P sc.n (a α) (E' α))
    have t2 := dist_triangle4 (w.A.auxDef_6224 P (aux_sym_4518 Finset.univ fun α => (J α).Y fun o => X o α))
      (aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P sc.n (a α) (E' α))
      (aux_sym_4518 Finset.univ fun α => w.A.auxDef_6224 P ((J α).Y fun o => X' o α))
      (w.A.auxDef_6224 P (aux_sym_4518 Finset.univ fun α => (J α).Y fun o => X' o α))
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

end aux_sym_10207.aux_sym_7357.MeasureZmodNs27
