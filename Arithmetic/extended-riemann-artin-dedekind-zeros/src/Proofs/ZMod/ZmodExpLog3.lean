module

public import Proofs.ZMod.ZmodLogSqrtLe2
public import Proofs.Matrix.MatrixDetZmod19
public import Proofs.Metric.DistLogNnreal9
public import Proofs.Metric.ZmodDistExpLe5
public import Proofs.Finset.NnrealFinsetListMem
public import Proofs.Metric.DistNnrealEq6
public import Proofs.ZMod.ZmodNnreal9
public import Proofs.ZMod.ZmodFinsetCard20
public import Proofs.Finset.LogNnrealFinsetEq2
public import Proofs.Measure.MeasureZmodNnrealLe
public import Proofs.Metric.DistNnrealEqZero2
public import Proofs.Metric.DistNnrealFinsetEqZero
public import Proofs.Topology.PrimeFilterDistEqZero2

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256

private theorem aux_lem_30348 (w : AuxNs1686) : distDef_18 w.A :=
  fun ℓ _ _ hx hx' => dist_eq_lem_26 w.exact ℓ hx hx'

private def auxDef_10805 {σ : Type} (Γ Δ : σ → Type) : ((∀ α, Γ α) × (∀ α, Δ α)) ≃ (∀ α, Γ α × Δ α) where
  toFun p α := (p.1 α, p.2 α)
  invFun f := (fun α => (f α).1, fun α => (f α).2)
  left_inv _ := rfl
  right_inv _ := rfl

private def aux_sym_2394 {σ : Type} {q v : σ → ℕ} (Ω : σ → ℕ) (P : ℕ) (α : σ)
    (p : (∀ α, ZMod (q α)) × (∀ α, Fin (v α))) : ZMod P × ℕ × Fin (v α) :=
  (((p.1 α).val : ZMod P), (p.1 α).val / Ω α, p.2 α)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q v : σ → ℕ} [∀ α, NeZero (q α)]

private theorem aux_lem_16777 (Ω : σ → ℕ) (P : ℕ) {E : aux_sym_1797 → (∀ α, ZMod (q α)) × (∀ α, Fin (v α))}
    (hE : AuxNs2909 E) : AuxNs2970 fun α ω => aux_sym_2394 Ω P α (E ω) := by
  have h1 : AuxNs2909 fun ω α => ((E ω).1 α, (E ω).2 α) := aux_sym_1069.aux_lem_17925 hE (auxDef_10805 _ _)
  have h2 : AuxNs2970 fun α ω => ((E ω).1 α, (E ω).2 α) :=
    ((aux_iff_lem_1763 (E := fun α ω => ((E ω).1 α, (E ω).2 α))).mp h1).2
  exact aux_lem_30452 h2 fun α (p : ZMod (q α) × Fin (v α)) => (((p.1).val : ZMod P), p.1.val / Ω α, p.2)

private theorem of_nnreal_lem_82 (A : aux_sym_279) (Ω : σ → ℕ) (P : ℕ) (s : σ → ℝ≥0) :
    AuxStruct273 (fun E : aux_sym_1797 → (∀ α, ZMod (q α)) × (∀ α, Fin (v α)) =>
      aux_sym_4646 A.toAuxStruct53 (fun α ω => aux_sym_2394 Ω P α (E ω)) s) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · have hL : ∀ α, Loc fun ω => aux_sym_2394 Ω P α (E ω) := fun α => hE.1.comp (aux_sym_2394 Ω P α)
    unfold aux_sym_4646
    rw [eq_of_finset_lem_52]
    congr 1
    funext α
    rw [smul_comm g (s α), aux_sym_7913 g (hL α)]
    rfl
  · exact aux_lem_25551 A.prod (eq_zero_of_nnreal_lem_7 (fun α => hE.1.comp (aux_sym_2394 Ω P α)) s)

private theorem of_nnreal_lem_318 (A : aux_sym_279) (Ω : σ → ℕ) (P : ℕ) (s : σ → ℝ≥0)
    {E : aux_sym_1797 → (∀ α, ZMod (q α)) × (∀ α, Fin (v α))} (hE : AuxNs2909 E) :
    AuxNs6591 A (aux_sym_4646 A.toAuxStruct53 (fun α ω => aux_sym_2394 Ω P α (E ω)) s) :=
  DistNnrealNs6.of_nnreal_lem_165 _ (aux_lem_16777 Ω P hE) s

private theorem finset_lem_19 (w : AuxNs1686) {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : σ × ι → Type}
    {Z : ∀ k, aux_sym_1797 → Γ k} (aux_sym_5944 : AuxNs2970 Z) (u : σ × ι → w.A.M.F) (hu : ∀ k, (u k).aux_sym_181 = 0 ∧ aux_sym_34 (Z k) (u k)) :
    aux_sym_4518 Finset.univ u = aux_sym_4518 Finset.univ fun i => aux_sym_4518 Finset.univ fun α => u (α, i) := by
  obtain ⟨K, hK, hmem, -⟩ := aux_mem_lem_1470 aux_sym_5944 (x := u) fun k => ⟨aux_lem_25551 w.A.prod (hu k).1, (hu k).2⟩
  exact finset_eq_lem_45 hK u hmem

theorem aux_lem_21055 (h : expNnrealDef_4) : distLogSqrtDef_2 := by
  obtain ⟨c₀, h_step_5293⟩ := log_sqrt_lem h (aux_sym_4519 h)
  refine ⟨max c₀ 12, ?_⟩
  intro w sc g h_step_4520 σ _ _ h_step_52940 S h_step_24276 hi h_step_26655 q _ z hq hqz h_step_36618 J R D ε h_step_48060 hR1 h_step_50127 h_step_30293 hε0 aux_sym_3785 Ω h_step_12600 h_step_50877 h_step_27604
    Ps h_step_54952 s aux_sym_3442 hs h_step_35520 h_step_35554 N h_step_38920 h_step_11470 v _ h_step_27208 X Rx hU ν hνs h_step_47822
  have hc0 : c₀ ≤ max c₀ 12 := le_max_left _ _
  have h_step_19645 : 12 ≤ max c₀ 12 := le_max_right _ _
  have h_step_49552 : 100 ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : 1 ≤ sc.T := by linarith
  have h_step_39800 : 1 ≤ sc.T ^ max c₀ 12 := one_le_pow₀ aux_sym_9572
  have h_step_49283 : sc.T ^ max c₀ 12 ≤ g.β := h_step_4520.2.2.2.1
  have h_step_10953 : 1 ≤ g.β := le_trans h_step_39800 h_step_49283
  have h_step_17974 : 1 ≤ g.β * sc.T := by nlinarith
  have hN1 : (1 : ℝ) ≤ N := le_trans h_step_39800 h_step_38920
  have h_step_3412 : 1 ≤ N := by exact_mod_cast hN1
  have h_step_20228 : AuxNs1240 c₀ sc g := AuxNs1240.mono hc0 h_step_4520
  have h_step_3134 : sc.T ^ c₀ ≤ sc.T ^ max c₀ 12 := pow_le_pow_right₀ aux_sym_9572 hc0
  have h_step_36626 : (g.β * sc.T) ^ c₀ ≤ (g.β * sc.T) ^ max c₀ 12 := pow_le_pow_right₀ h_step_17974 hc0
  have aux_sym_2439 : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ q α := by
    intro α
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · exact le_trans (mul_le_mul_of_nonneg_left h_step_36626 hY) (hq α)
    · have h0 : sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hY.le (by positivity)
      exact le_trans h0 (Nat.cast_nonneg _)
  have h_step_48692 : ∀ α, sc.T ^ c₀ ≤ Ω α := fun α => le_trans h_step_3134 (h_step_50877 α)
  have h_step_54680 : ∀ α, (Ω α : ℝ) * sc.T ^ c₀ ≤ q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left h_step_3134 (Nat.cast_nonneg _)) (h_step_27604 α)
  have h_step_16183 : 1 ≤ (N : ℝ) * R * sc.T := by
    have h1 : 1 ≤ (N : ℝ) * R := one_le_mul_of_one_le_of_one_le hN1 hR1
    exact one_le_mul_of_one_le_of_one_le h1 aux_sym_9572
  have h_step_26254 : Real.exp 1 ≤ g.β * sc.G := by
    have hG : 100 ≤ sc.G := le_trans h_step_49552 sc.aux_sym_10381
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    nlinarith
  have aux_sym_9303 : 1 ≤ Real.log (g.β * sc.G) := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) h_step_26254)]
    exact h_step_26254
  have h_step_18551 : 1 ≤ (N : ℝ) * R * sc.T * Real.log (g.β * sc.G) := one_le_mul_of_one_le_of_one_le h_step_16183 aux_sym_9303
  rcases isEmpty_or_nonempty σ with hσ | hσ
  ·
    have hD : 0 ≤ D := AuxNs5885.aux_sym_189 w h_step_48060
    refine ⟨0, ?_, ?_, ?_⟩
    · exact (IsRat.aux_sym_256 w.aux_sym_8186).mono (pow_nonneg (by linarith) _)
        (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hD) (pow_nonneg (by linarith) _))
    · have h0 : w.nnrealFinsetDef (fun k : σ × Fin N => J k.1) X = 0 := by
        unfold AuxNs1686.nnrealFinsetDef
        rw [Finset.univ_eq_empty, finset_eq_zero_lem_4]
      rw [h0, dist_self]
      positivity
    · have h0 : w.d.aux_sym_7532 ν 0 = 0 := by
        unfold AuxNs273.aux_sym_7532
        rw [AuxNs273.aux_lem_13119, Finset.sum_eq_zero fun ℓ _ => by rw [aux_sym_9762.aux_sym_4556, mul_zero], sub_zero]
      rw [h0]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Finset.sum_const_zero, sub_zero]
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hD) (pow_nonneg (by linarith) _)
  set k : ℝ := (Fintype.card σ : ℝ) with hk
  have aux_sym_6640 : 1 ≤ k := by
    rw [hk]
    exact_mod_cast Fintype.card_pos
  have h_step_18726 : 0 ≤ z := by
    obtain ⟨α⟩ := hσ
    have aux_sym_1386 : (1 : ℝ) ≤ q α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    exact le_trans (Real.log_nonneg aux_sym_1386) (hqz α)
  have h_step_2909 : sc.T ^ 9 ≤ N := le_trans (pow_le_pow_right₀ aux_sym_9572 (by omega)) h_step_38920
  set sM : Nat.Primes → ℝ := fun P => min (aux_sym_3442 P) (g.β * sc.T) with h_step_17561
  have h_step_44186 : ∀ P, 0 ≤ sM P := fun P => le_min (h_step_35554 P) (by positivity)
  have h_step_17475 : ∀ P, sM P ≤ g.β * sc.T := fun P => min_le_right _ _
  have h_step_8774 : ∀ α P, s α P ≤ sM P := by
    intro α P
    refine le_min (h_step_35520 α P) ?_
    rcases hs α P with h0 | h0
    · rw [h0]; positivity
    · exact h0.2
  let aux_sym_7616 : (aux_sym_1797 → ∀ α, ZMod (q α)) → w.A.M.F := fun E => w.nnrealFinsetDef J fun α ω => E ω α
  let tt : Nat.Primes → (aux_sym_1797 → (∀ α, ZMod (q α)) × (∀ α, Fin (v α))) → w.A.M.F := fun P E =>
    aux_sym_4646 w.A.toAuxStruct53 (fun α ω => aux_sym_2394 Ω (P : ℕ) α (E ω)) fun α => (s α P).toNNReal
  let γ : Nat.Primes → ℝ := fun P => ∑ α, ((S α).aux_sym_5421 (hi α) (s α P) P - g.β / (2 * sc.T))
  let ϱ : Nat.Primes → ℝ := fun P => 10 * sM P * Real.sqrt (k * z)
  have h_step_2030 : ∀ P : Nat.Primes, ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (r : (aux_sym_1797 → Θ) → w.A.M.F),
      Eqv r ∧ (∀ G, AuxNs2909 G → (r G).aux_sym_181 = 0) ∧ (P ∈ Ps → ∀ (E : aux_sym_1797 → ∀ α, ZMod (q α))
        (E' : aux_sym_1797 → ∀ α, Fin (v α)) (G : aux_sym_1797 → Θ), AuxNs2909 (aux_sym_352 (aux_sym_352 E E') G) →
        γ P ≤ (w.A.pl P).b (aux_sym_7616 E) ((w.A.pl P).aux_sym_344 (tt P (aux_sym_352 E E') ⊞₂ r G)) ∧
        aux_sym_2804 (tt P (aux_sym_352 E E') ⊞₂ r G) ≤ ϱ P ∧ aux_sym_2804 (r G) ≤ ϱ P) := by
    intro P
    by_cases hP : P ∈ Ps
    · obtain ⟨Θ, aux_sym_7635, aux_sym_4725, r, hr, hr0, hm⟩ := h_step_5293 w sc g h_step_20228 σ h_step_52940 S h_step_24276 hi h_step_26655 q z aux_sym_2439 hqz h_step_36618 J Ω h_step_12600
        h_step_48692 h_step_54680 P (h_step_54952 P hP) (fun α => s α P) (sM P) (fun α => hs α P) (fun α => h_step_8774 α P) (h_step_44186 P)
        (h_step_17475 P) v h_step_27208
      exact ⟨Θ, aux_sym_7635, aux_sym_4725, r, hr, hr0, fun _ E E' G hG => hm (fun α ω => E ω α) (fun α ω => E' ω α) G hG⟩
    · have hP2 : ((⟨2, Nat.prime_two⟩ : Nat.Primes) : ℝ) ≤ sc.T := by
        show ((2 : ℕ) : ℝ) ≤ sc.T
        norm_num
        linarith
      obtain ⟨Θ, aux_sym_7635, aux_sym_4725, r, hr, hr0, -⟩ := h_step_5293 w sc g h_step_20228 σ h_step_52940 S h_step_24276 hi h_step_26655 q z aux_sym_2439 hqz h_step_36618 J Ω h_step_12600
        h_step_48692 h_step_54680 ⟨2, Nat.prime_two⟩ hP2 (fun α => s α P) (sM P) (fun α => hs α P) (fun α => h_step_8774 α P)
        (h_step_44186 P) (h_step_17475 P) v h_step_27208
      exact ⟨Θ, aux_sym_7635, aux_sym_4725, r, hr, hr0, fun h => absurd h hP⟩
  choose Θ h_step_43354 iN r hr hr0 hm using h_step_2030
  let _ : ∀ P, Fintype (Θ P) := h_step_43354
  have _ : ∀ P, Nonempty (Θ P) := iN
  let aux_sym_2741 : Fin N → aux_sym_1797 → ∀ α, ZMod (q α) := fun i ω α => X (α, i) ω
  let h_step_16142 : Fin N → aux_sym_1797 → ∀ α, Fin (v α) := fun i ω α => Rx (α, i) ω
  let aux_sym_2971 : (∀ k : σ × Fin N, ZMod (q k.1) × Fin (v k.1)) ≃ (Fin N → (∀ α, ZMod (q α)) × (∀ α, Fin (v α))) :=
    { toFun := fun f i => (fun α => (f (α, i)).1, fun α => (f (α, i)).2)
      invFun := fun f k => ((f k.2).1 k.1, (f k.2).2 k.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hUs : AuxNs2909 fun ω i => (aux_sym_2741 i ω, h_step_16142 i ω) := aux_sym_1069.aux_lem_17925 hU aux_sym_2971
  have h_step_22528 := (aux_iff_lem_1763 (E := fun k ω => (X k ω, Rx k ω))).mp hU
  have h_step_6856 : ∀ k, AuxNs2909 (X k) := fun k => ((aux_sym_3104 (E := X k) (E' := Rx k)).1 (h_step_22528.1 k)).1
  have h_step_13830 : ∀ P ∈ Ps, ν.n P = (w.A.pl P).aux_sym_344 (aux_sym_4518 Finset.univ fun i => tt P (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i))) := by
    intro P hP
    rw [h_step_47822 P hP]
    congr 1
    refine finset_lem_19 w h_step_22528.2 _ fun k => ⟨?_, ?_⟩
    · exact ((aux_lem_23461 (A := w.A) ((h_step_22528.1 k).1.comp
        fun p : ZMod (q k.1) × Fin (v k.1) => (((p.1).val : ZMod (P : ℕ)), p.1.val / Ω k.1, p.2))).smul _).aux_sym_8397
    · refine (aux_lem_5172 _).1.smul _ _ ((aux_sym_9660 ((h_step_22528.1 k).1.comp
        fun p : ZMod (q k.1) × Fin (v k.1) => (((p.1).val : ZMod (P : ℕ)), p.1.val / Ω k.1, p.2))).mono ?_)
      intro ω ω' e
      simp only [Function.comp, Prod.mk.injEq] at e ⊢
      rw [e.1, e.2]
      exact ⟨rfl, rfl, rfl⟩
  have h_step_20499 : w.nnrealFinsetDef (fun k : σ × Fin N => J k.1) X = aux_sym_4518 Finset.univ fun i => aux_sym_7616 (aux_sym_2741 i) := by
    refine finset_lem_19 w h_step_22528.2 _ fun k => ⟨(J k.1).mean (X k) (h_step_6856 k), ?_⟩
    exact ((J k.1).fix (X k) (h_step_6856 k)).mono fun ω ω' e => congrArg Prod.fst e
  have h_step_51467 : Eqv aux_sym_7616 := by
    intro g' E hE
    show g' • aux_sym_4518 Finset.univ _ = aux_sym_4518 Finset.univ _
    rw [eq_of_finset_lem_52]
    congr 1
    funext α
    rw [(J α).eqv g' (fun ω => E ω α) ((aux_iff_lem_1763 (E := fun α ω => E ω α)).mp hE |>.1 α)]
    rfl
  have h_step_34274 : ∀ E, AuxNs2909 E → (aux_sym_7616 E).aux_sym_181 = 0 := fun E hE =>
    w.eq_zero_of_finset_lem_37 Finset.univ _ fun α _ => (J α).mean _ ((aux_iff_lem_1763 (E := fun α ω => E ω α)).mp hE |>.1 α)
  have hδ : (0 : ℝ) < 1 / (N * sc.T ^ 5) := by positivity
  have hδ1 : 1 / ((N : ℝ) * sc.T ^ 5) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ sc.T ^ 5 := one_le_pow₀ aux_sym_9572
    nlinarith
  obtain ⟨y, hy1, hy2, h_step_40754⟩ := aux_sym_182 w (aux_lem_30348 w) Θ Ps aux_sym_7616 h_step_51467 h_step_34274 (R := R) (D := D) (ε' := ε * √k)
    (ζ := 2 * √sc.T * k) (δ := 1 / (N * sc.T ^ 5)) hR1 hδ hδ1 (fun E hE => h_step_48060 (fun α ω => E ω α) hE)
    (fun E hE => card_le_of_nnreal_lem_2 w sc J (fun α ω => E ω α) hE) tt (fun P => of_nnreal_lem_82 w.A Ω P _)
    (fun P E hE => of_nnreal_lem_318 w.A Ω P _ hE) r hr hr0 γ ϱ (fun P hP E E' G hG => (hm P hP E E' G hG).1)
    (fun P hP E E' G hG => (hm P hP E E' G hG).2) h_step_3412 aux_sym_2741 h_step_16142 hUs ν hνs h_step_13830
  obtain ⟨m1, aux_sym_1112, aux_sym_9946, aux_sym_3185⟩ := log_le_of_exp_lem_6 (N := N) (R := R) (T := sc.T) (β := g.β) (G := sc.G) (k := k)
    (ε := ε) (δ := 1 / (N * sc.T ^ 5)) hN1 hR1 h_step_49552 h_step_26254 aux_sym_6640 hε0 rfl
  have h_step_10907 : ((N : ℝ) * R * sc.T) ^ 12 ≤ ((N : ℝ) * R * sc.T) ^ max c₀ 12 := pow_le_pow_right₀ h_step_16183 h_step_19645
  have hpow2 : ((N : ℝ) * R * sc.T * Real.log (g.β * sc.G)) ^ 12 ≤
      ((N : ℝ) * R * sc.T * Real.log (g.β * sc.G)) ^ max c₀ 12 := pow_le_pow_right₀ h_step_18551 h_step_19645
  have h_step_46625 : 0 ≤ ((N : ℝ) * R * sc.T) ^ max c₀ 12 := pow_nonneg (by linarith) _
  have hper : ∀ P ∈ Ps, (N : ℝ) * (Real.log P * ∑ α, ((S α).aux_sym_5421 (hi α) (s α P) P - g.β / sc.T -
      100 * ε * aux_sym_3442 P * Real.sqrt z)) ≤ Real.log P * (N * (γ P - ε * √k * ϱ P) -
        (√N * (2 * √sc.T * k + ε * √k) + 16 * N ^ 2 * (1 / (N * sc.T ^ 5))) * ϱ P) := by
    intro P _
    have aux_sym_5417 : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
    have hnum := aux_le_lem_5640 (T := sc.T) (N := N) (k := k) (z := z) (ε := ε) (β := g.β)
      (ζ := 2 * √sc.T * k) (aux_sym_3442 := aux_sym_3442 P) (δ := 1 / (N * sc.T ^ 5)) h_step_49552 aux_sym_6640 h_step_52940 h_step_18726 h_step_36618 hε0 aux_sym_3785 h_step_2909 h_step_11470
      (by positivity) le_rfl (h_step_35554 P) rfl
    have e1 : ∑ α, ((S α).aux_sym_5421 (hi α) (s α P) P - g.β / sc.T - 100 * ε * aux_sym_3442 P * Real.sqrt z) =
        ∑ α, (S α).aux_sym_5421 (hi α) (s α P) P - k * (g.β / sc.T) - k * (100 * ε * aux_sym_3442 P * Real.sqrt z) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk]
    have e2 : γ P = ∑ α, (S α).aux_sym_5421 (hi α) (s α P) P - k * (g.β / (2 * sc.T)) := by
      simp only [γ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk]
    have aux_sym_7858 : ϱ P = 10 * min (aux_sym_3442 P) (g.β * sc.T) * √(k * z) := rfl
    rw [e1, e2, aux_sym_7858]
    have aux_sym_7472 : (N : ℝ) * (∑ α, (S α).aux_sym_5421 (hi α) (s α P) P - k * (g.β / sc.T) -
        k * (100 * ε * aux_sym_3442 P * Real.sqrt z)) ≤ N * (∑ α, (S α).aux_sym_5421 (hi α) (s α P) P -
          k * (g.β / (2 * sc.T)) - ε * √k * (10 * min (aux_sym_3442 P) (g.β * sc.T) * √(k * z))) -
        (√N * (2 * √sc.T * k + ε * √k) + 16 * N ^ 2 * (1 / (N * sc.T ^ 5))) *
          (10 * min (aux_sym_3442 P) (g.β * sc.T) * √(k * z)) := by
      have aux_sym_755 : (N : ℝ) * k * g.β / (2 * sc.T) = N * (k * (g.β / (2 * sc.T))) := by ring
      have aux_sym_6595 : (N : ℝ) * k * (g.β / sc.T + 100 * ε * aux_sym_3442 P * √z) =
          N * (k * (g.β / sc.T)) + N * (k * (100 * ε * aux_sym_3442 P * √z)) := by ring
      have aux_sym_8197 : (N : ℝ) * (ε * √k) * (10 * min (aux_sym_3442 P) (g.β * sc.T) * √(k * z)) =
          N * (ε * √k * (10 * min (aux_sym_3442 P) (g.β * sc.T) * √(k * z))) := by ring
      linarith
    calc (N : ℝ) * (Real.log P * (∑ α, (S α).aux_sym_5421 (hi α) (s α P) P - k * (g.β / sc.T) -
          k * (100 * ε * aux_sym_3442 P * Real.sqrt z)))
        = Real.log P * ((N : ℝ) * (∑ α, (S α).aux_sym_5421 (hi α) (s α P) P - k * (g.β / sc.T) -
          k * (100 * ε * aux_sym_3442 P * Real.sqrt z))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left aux_sym_7472 aux_sym_5417
  have hsum := Finset.sum_le_sum hper
  rw [← Finset.mul_sum] at hsum
  refine ⟨y, hy1.mono (m1.trans h_step_10907) (by linarith), ?_, ?_⟩
  · rw [h_step_20499]
    exact hy2.trans aux_sym_3185
  · linarith

end aux_sym_9833
