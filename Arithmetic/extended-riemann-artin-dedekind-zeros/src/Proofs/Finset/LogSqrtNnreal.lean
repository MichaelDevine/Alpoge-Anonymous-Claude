module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.General.ExpLogNnrealDefs4
public import Proofs.General.ExpLogNnrealLe6
public import Proofs.General.ExpLogNnrealNeZero
public import Proofs.Measure.MeasureZmodLogLe6
public import Proofs.Measure.MeasureZmodLogLe3
public import Proofs.Measure.MeasureExpLogEq4
public import Proofs.Measure.MeasureExpLogLe8
public import Proofs.General.Nnreal43

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs3492.AuxNs1891

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

theorem of_nnreal_lem_316 {P : aux_sym_2427} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.AuxNs149 m k₀ k₁) (f : ℝ≥0 → ℝ≥0) (hf : Monotone f)
    (aux_sym_706 : f 0 = 0) (hf1 : ∀ z, z ≤ 1 → f z ≤ 1) : aux_sym_2427.AuxNs149 (fun j k => f (P j k)) m k₀ k₁ := by
  obtain ⟨hanti, hle, aux_sym_6647, hsupp⟩ := hP
  refine ⟨fun k i j hij => hf (hanti k hij), fun j k => hf1 _ (hle j k),
    fun j k hj => by simp only [aux_sym_6647 j k hj, aux_sym_706], fun j k aux_sym_8036 => hsupp j k ?_⟩
  intro h0
  apply aux_sym_8036
  simp only [h0, aux_sym_706]

theorem eq_of_nnreal_lem_412 (P : aux_sym_2427) (f : ℝ≥0 → ℝ≥0) (aux_sym_706 : f 0 = 0) (h η : ℝ) :
    aux_sym_2427.aux_sym_3831 (fun j k => f (P j k)) h η = fun j μ => f (P.aux_sym_3831 h η j μ) := by
  funext j μ
  unfold aux_sym_2427.aux_sym_3831
  split_ifs <;> simp [aux_sym_706]

theorem log_lem_66 {S : ℝ} (hS : (10 : ℝ) ^ 20 ≤ S) : 1000000 * Real.log S ≤ S := by
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hS
  have ht := Real.sqrt_nonneg S
  have hsq : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS0.le
  have h_step_6817 : (10000000000 : ℝ) ≤ Real.sqrt S := by
    have := Real.sqrt_le_sqrt hS
    rwa [show ((10 : ℝ) ^ 20) = (10000000000 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have aux_sym_5417 : Real.log S = 2 * Real.log (Real.sqrt S) := by
    rw [Real.log_sqrt hS0.le]; ring
  have hl := Real.log_le_sub_one_of_pos (lt_of_lt_of_le (by norm_num) h_step_6817)
  have hm : (10000000000 : ℝ) * Real.sqrt S ≤ Real.sqrt S * Real.sqrt S :=
    mul_le_mul_of_nonneg_right h_step_6817 ht
  linarith

theorem nnreal_le_lem_71 {z : ℝ≥0} (hz : z ≤ 2) : (1 / 2 : ℝ≥0) * z ≤ 1 := by
  rw [← NNReal.coe_le_coe] at hz ⊢
  push_cast at hz ⊢
  linarith

theorem aux_le_lem_10374 {sc : AuxStruct286} (aux_sym_9572 : 1 ≤ sc.T) (hS : (21 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    10 * aux_sym_7357.aux_decl_302 sc 4 + 11 * aux_sym_7357.aux_decl_302 sc 1 ≤ aux_sym_7357.aux_decl_302 sc 9 := by
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h_step_24143 : aux_sym_7357.aux_decl_302 sc 1 ≤ aux_sym_7357.aux_decl_302 sc 4 := by
    unfold aux_sym_7357.aux_decl_302
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have aux_sym_755 : aux_sym_7357.aux_decl_302 sc 4 = aux_sym_7357.aux_decl_302 sc 9 * (sc.T ^ (242 / 19683 : ℝ))⁻¹ := by
    unfold aux_sym_7357.aux_decl_302
    rw [← Real.rpow_neg aux_sym_4786.le, ← Real.rpow_add aux_sym_4786]
    norm_num
  have hE : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (242 / 19683 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have hpos : 0 < sc.T ^ (242 / 19683 : ℝ) := Real.rpow_pos_of_pos aux_sym_4786 _
  have hinv : 21 * (sc.T ^ (242 / 19683 : ℝ))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hpos]
    linarith
  have h_step_256 : 0 ≤ aux_sym_7357.aux_decl_302 sc 9 := by
    unfold aux_sym_7357.aux_decl_302
    exact Real.rpow_nonneg aux_sym_4786.le _
  have h21 : 21 * aux_sym_7357.aux_decl_302 sc 4 ≤ aux_sym_7357.aux_decl_302 sc 9 := by
    rw [aux_sym_755]
    calc 21 * (aux_sym_7357.aux_decl_302 sc 9 * (sc.T ^ (242 / 19683 : ℝ))⁻¹)
        = aux_sym_7357.aux_decl_302 sc 9 * (21 * (sc.T ^ (242 / 19683 : ℝ))⁻¹) := by ring
      _ ≤ aux_sym_7357.aux_decl_302 sc 9 * 1 := mul_le_mul_of_nonneg_left hinv h_step_256
      _ = aux_sym_7357.aux_decl_302 sc 9 := mul_one _
  linarith

end aux_sym_10207.AuxNs259.AuxNs3492.AuxNs1891

namespace aux_sym_10207.AuxNs259.AuxNs3492

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

open Classical

theorem log_le_lem_398 (hH : expNnrealDef_4) : ∃ (h_step_15061 : ℕ) (C : ℝ), ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em : ℝ),
    AuxNs327 ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ aux_sym_10453 h_step_45206 em →
    ∀ Y : SqrtNnrealCardStruct w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => nnrealDef_143 (nnrealDef_104 r (g α.1) α.2) (1 / 2))
      (fun α => logNnrealDef_4 r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ aux_sym_10453 h_step_45206 em,
    aux_sym_7357.AuxNs6750 sc (fun α => (aux_sym_5972 r (g α.1) α.2).aux_sym_3831 h η) (auxDef_4646 q₁ Y.y) (3 * sc.n * Real.log sc.Y)
      (U - C * r - c * Real.log sc.T) (10 * δ + aux_sym_7357.aux_decl_302 sc 9) := by
  obtain ⟨aux_sym_6769, hC⟩ := aux_sym_6797.AuxNs1891.log_le_lem_811 hH
  refine ⟨max aux_sym_6769 20, 0, fun ce hce => ?_⟩
  have h_step_39654 : aux_sym_6769 ≤ ce := le_trans (le_max_left _ _) hce
  have h_step_12304 : 20 ≤ ce := le_trans (le_max_right _ _) hce
  obtain ⟨c₁, hc₁⟩ := hC ce h_step_39654
  refine ⟨c₁ + 10000, fun c hc => ?_⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em H Y
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_14704 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have hΘ : (100 : ℝ) ≤ Θ := H.step.ge
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_41210 : Θ ^ 10000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_step_36657 (by omega)) H.step.pow_le
  have h_step_11765 : Θ ^ 10 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have e1 : ((Θ ^ 10) ^ 1000) ^ ((1000 : ℕ) : ℝ)⁻¹ = Θ ^ 10 :=
      Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    have e2 : (Θ ^ 10) ^ 1000 = Θ ^ 10000 := by rw [← pow_mul]
    rw [e2] at e1
    rw [← e1, show (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_le_rpow (by positivity) h_step_41210 (by positivity)
  have h_step_14798 : (10 : ℝ) ^ 20 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (100 : ℝ) ^ 10 ≤ Θ ^ 10 := pow_le_pow_left₀ (by norm_num) hΘ 10
    have e : (10 : ℝ) ^ 20 = 100 ^ 10 := by norm_num
    linarith
  have h_step_39578 := AuxNs1891.log_lem_66 h_step_14798
  have h_step_8625 : Real.log sc.T = 1000 * Real.log (sc.T ^ (1 / 1000 : ℝ)) := by
    rw [Real.log_rpow aux_sym_4786]; ring
  have h_step_16562 : (100 : ℝ) ≤ Θ ^ 9 := le_trans hΘ (le_self_pow₀ h_step_36657 (by norm_num))
  have h_step_30238 : 100 * Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have e : Θ ^ 10 = Θ ^ 9 * Θ := by ring
    have := mul_le_mul_of_nonneg_right h_step_16562 (by linarith : (0 : ℝ) ≤ Θ)
    linarith
  have hST : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    have := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have h_step_50137 : aux_sym_7357.auxDef_12108 sc := by
    refine ⟨?_, by linarith [H.step.aux_sym_4386], ?_⟩
    · have h1 : (100 : ℝ) ^ c ≤ Θ ^ c := pow_le_pow_left₀ (by norm_num) hΘ c
      have h2 : (100 : ℝ) ^ 2500 ≤ 100 ^ c := pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : (10 : ℝ) ^ 5000 = 100 ^ 2500 := by
        rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
      calc (10 : ℝ) ^ 5000 = 100 ^ 2500 := h3
        _ ≤ 100 ^ c := h2
        _ ≤ Θ ^ c := h1
        _ ≤ sc.T := H.step.pow_le
    · rw [H.aux_sym_4392.aux_sym_3761, show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg aux_sym_4786.le, Real.rpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 h_step_12304)
  have hσ : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith [H.step.names]
  have hU' : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith [H.aux_sym_2393]
  have hθ : (1 / 10 : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]; push_cast; norm_num
  have h_step_54337 : (sc.T)⁻¹ ≤ ((1 / 10 : ℝ≥0) : ℝ) := by
    have h1 : (sc.T)⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h_step_49552
    have e : ((1 / 10 : ℝ≥0) : ℝ) = 1 / 10 := by push_cast; ring
    rw [e]; linarith
  have hsupp := AuxNs1498.aux_ne_zero_lem_378 H.fld_2681 H.depth
  have aux_sym_2448 : ∀ α : σ₀ × Fin (r + 1), (nnrealDef_143 (nnrealDef_104 r (g α.1) α.2) (1 / 2)).AuxNs149 m 0 (logDef_54 η) :=
    fun α => aux_sym_6797.AuxNs1891.of_nnreal_lem_169 (AuxNs1498.aux_lem_24343 H.fld_2639 (H.depth.1 α.1) (hsupp α.1) α.2) _
  have hp : ∀ (α : σ₀ × Fin (r + 1)) j μ, (nnrealDef_143 (nnrealDef_104 r (g α.1) α.2) (1 / 2)).aux_sym_3831 h η j μ ≤ 1 := fun α j μ => by
    unfold aux_sym_2427.aux_sym_3831
    split_ifs
    exacts [(aux_sym_2448 α).2.1 _ _, zero_le_one]
  have hq4 : (q₁ : ℝ) * sc.T ^ 4 ≤ q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 (by norm_num)) (Nat.cast_nonneg _)) H.fld_1934
  have h_step_51167 : Real.log q + 30 * Real.log sc.T ≤ U := by linarith [H.log_fld_15, H.aux_sym_9825]
  have h_step_25893 : ∀ z : ℝ, 0 ≤ z → z ≤ z * sc.T ^ 10 := fun z hz => le_mul_of_one_le_right hz (one_le_pow₀ aux_sym_9572)
  have c1 : (q₁ : ℝ) ≤ q := (h_step_25893 _ (Nat.cast_nonneg _)).trans H.fld_1934
  have hη : 0 < η := H.fld_2681
  have aux_sym_600 : η ≤ 1 / 50 := by linarith [H.fld_1681]
  have h_step_39700 : η⁻¹ ≤ sc.T - 1 := by linarith [H.step.eta]
  have hmn : m ≤ sc.n := by exact_mod_cast H.aux_sym_2600
  have aux_sym_10492 : ∀ (f : ℝ≥0 → ℝ≥0), Monotone f → f 0 = 0 → (∀ z, z ≤ 1 → f z ≤ 1) →
      ∀ (gg : ℕ → ℝ → ℝ≥0) (α : σ₀ × Fin (r + 1)),
      (∀ j μ, gg j μ = f ((nnrealDef_143 (nnrealDef_104 r (g α.1) α.2) (1 / 2)).aux_sym_3831 h η j μ)) →
      ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ U + 30 * Real.log sc.T →
      Nonempty (w.AuxNs3805 sc Q gg) := by
    intro f hf aux_sym_706 hf1 gg α hg Q _ hQ h_step_28002
    have aux_sym_1561 : gg = fun j μ => f ((nnrealDef_143 (nnrealDef_104 r (g α.1) α.2) (1 / 2)).aux_sym_3831 h η j μ) :=
      funext fun j => funext fun μ => hg j μ
    subst aux_sym_1561
    have key := (hc₁ c (by omega) B x w sc h η m (fun j k => f (nnrealDef_143 (nnrealDef_104 r (g α.1) α.2) (1 / 2) j k))
      H.aux_sym_4392 hη aux_sym_600 h_step_39700 hmn (AuxNs1891.of_nnreal_lem_316 (aux_sym_2448 α) f hf aux_sym_706 hf1)).1 Q ?_ (by linarith)
    · rwa [AuxNs1891.eq_of_nnreal_lem_412 _ _ aux_sym_706] at key
    · calc sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₁ := H.fld_1625
        _ ≤ q := c1
        _ ≤ q * sc.T ^ 10 := h_step_25893 _ (Nat.cast_nonneg _)
        _ ≤ Q := hQ
  have hex : ∀ (Q : σ₀ × Fin (r + 1) → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, 3 * sc.n * Real.log sc.Y ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.AuxNs3805 sc (Q α) ((nnrealDef_143 (nnrealDef_104 r (g α.1) α.2) (1 / 2)).aux_sym_3831 h η)) ∧
        Nonempty (w.AuxNs3805 sc (Q α)
          (fun j μ => min ((nnrealDef_143 (nnrealDef_104 r (g α.1) α.2) (1 / 2)).aux_sym_3831 h η j μ) (1 / 10))) ∧
        Nonempty (w.AuxNs3805 sc (Q α)
          (fun j μ => (nnrealDef_143 (nnrealDef_104 r (g α.1) α.2) (1 / 2)).aux_sym_3831 h η j μ - 1 / 10)) ∧
        Nonempty (w.AuxNs3805 sc (Q α) ((1 / 2 : ℝ≥0) • (nnrealDef_143 (nnrealDef_104 r (g α.1) α.2) (1 / 2)).aux_sym_3831 h η)) ∧
        Nonempty (w.AuxNs3805 sc (Q α) ((1 / 2 : ℝ≥0) • ((nnrealDef_143 (nnrealDef_104 r (g α.1) α.2) (1 / 2)).aux_sym_3831 h η +
          fun j μ => min ((nnrealDef_143 (nnrealDef_104 r (g α.1) α.2) (1 / 2)).aux_sym_3831 h η j μ) (1 / 10)))) ∧
        Nonempty (w.AuxNs3805 sc (Q α) ((1 / 2 : ℝ≥0) • ((nnrealDef_143 (nnrealDef_104 r (g α.1) α.2) (1 / 2)).aux_sym_3831 h η +
          fun j μ => (nnrealDef_143 (nnrealDef_104 r (g α.1) α.2) (1 / 2)).aux_sym_3831 h η j μ - 1 / 10))) := by
    intro Q _ hQ h_step_28002 α
    have h_step_17494 := hQ α
    have h_step_31693 := (h_step_28002 α).2
    refine ⟨aux_sym_10492 (fun z => z) monotone_id rfl (fun z hz => hz) _ α (fun _ _ => rfl) (Q α) h_step_17494 h_step_31693,
      aux_sym_10492 (fun z => min z (1 / 10)) (fun _ _ h_step_45611 => min_le_min_right _ h_step_45611) (min_eq_left (by positivity))
        (fun z hz => (min_le_left _ _).trans hz) _ α (fun _ _ => rfl) (Q α) h_step_17494 h_step_31693,
      aux_sym_10492 (fun z => z - 1 / 10) (fun _ _ h_step_45611 => tsub_le_tsub_right h_step_45611 _) (zero_tsub _)
        (fun z hz => tsub_le_self.trans hz) _ α (fun _ _ => rfl) (Q α) h_step_17494 h_step_31693,
      aux_sym_10492 (fun z => (1 / 2 : ℝ≥0) * z) (fun _ _ h_step_45611 => by dsimp only; gcongr) (mul_zero _)
        (fun z hz => AuxNs1891.nnreal_le_lem_71 (hz.trans one_le_two)) _ α (fun _ _ => rfl) (Q α) h_step_17494 h_step_31693,
      aux_sym_10492 (fun z => (1 / 2 : ℝ≥0) * (z + min z (1 / 10)))
        (fun _ _ h_step_45611 => by dsimp only; gcongr) (by simp)
        (fun z hz => AuxNs1891.nnreal_le_lem_71 ((add_le_add hz ((min_le_left _ _).trans hz)).trans_eq one_add_one_eq_two))
        _ α (fun _ _ => rfl) (Q α) h_step_17494 h_step_31693,
      aux_sym_10492 (fun z => (1 / 2 : ℝ≥0) * (z + (z - 1 / 10)))
        (fun _ _ h_step_45611 => by dsimp only; gcongr) (by simp)
        (fun z hz => AuxNs1891.nnreal_le_lem_71 ((add_le_add hz (tsub_le_self.trans hz)).trans_eq one_add_one_eq_two))
        _ α (fun _ _ => rfl) (Q α) h_step_17494 h_step_31693⟩
  have h_step_40926 : sc.lo ≤ sc.Y := by
    obtain ⟨aux_sym_7730, h_step_50477⟩ :=
      Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.aux_sym_7409]; norm_num)
    exact ((sc.aux_sym_7862 aux_sym_7730 h_step_50477).1).trans (sc.aux_sym_7862 aux_sym_7730 h_step_50477).2
  have h_step_23650 : 1 ≤ h := le_trans (one_le_pow₀ aux_sym_9572) H.aux_sym_4392.fld_2143
  have h_step_36435 : sc.T ≤ h * sc.T := le_mul_of_one_le_left aux_sym_4786.le h_step_23650
  have h_step_21643 : (5 : ℝ) ≤ sc.Y := by
    have : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ (by linarith) (by omega)
    linarith [H.aux_sym_4392.aux_sym_4805]
  have hcell : ∀ α : σ₀ × Fin (r + 1), ∃ ζ : ZmodDistLogStruct2 w sc q₁
      (fun j μ => (nnrealDef_143 (nnrealDef_104 r (g α.1) α.2) (1 / 2)).aux_sym_3831 h η j μ - 1 / 10), aux_sym_7357.ZmodNnrealStruct ζ := by
    intro α
    have key := (hc₁ c (by omega) B x w sc h η m (nnrealDef_143 (nnrealDef_143 (nnrealDef_104 r (g α.1) α.2) (1 / 2)) (1 / 10))
      H.aux_sym_4392 hη aux_sym_600 h_step_39700 hmn (aux_sym_6797.AuxNs1891.of_nnreal_lem_169 (aux_sym_2448 α) _)).2 q₁ ?_ ?_
    · rwa [aux_sym_6797.AuxNs1891.eq_of_nnreal_lem_312] at key
    · calc (5 : ℝ) ^ m * sc.T ^ c ≤ sc.Y ^ sc.n * (h * sc.T) ^ c := by
            refine mul_le_mul ?_ (pow_le_pow_left₀ aux_sym_4786.le h_step_36435 c) (pow_nonneg aux_sym_4786.le _)
              (pow_nonneg (by linarith) _)
            exact (pow_le_pow_right₀ (by norm_num) hmn).trans (pow_le_pow_left₀ (by norm_num) h_step_21643 _)
        _ ≤ q₁ := H.fld_1625
    · have h_step_50074 : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
      have := Real.log_le_log h_step_50074 c1
      linarith [H.log_fld_15]
  have aux_sym_6793 := aux_sym_7357.log_of_zmod_nnreal_lem_10 (p := fun α => (nnrealDef_143 (nnrealDef_104 r (g α.1) α.2) (1 / 2)).aux_sym_3831 h η)
    (θ := (1 / 10 : ℝ≥0)) (q' := fun _ : σ₀ × Fin (r + 1) => q₁)
    h_step_50137 hσ hU' hθ h_step_54337 hp (fun _ => hq4) (fun _ => h_step_51167) Y.y hex hcell Y.abv
  have aux_sym_3777 : U - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_step_3240 : ∀ (Q : σ₀ × Fin (r + 1) → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, 3 * sc.n * Real.log sc.Y ≤ Real.log (Q α) ∧
        Real.log (Q α) ≤ U - 10 * Real.log sc.T + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.AuxNs3805 sc (Q α)
        (fun j μ => min ((nnrealDef_143 (nnrealDef_104 r (g α.1) α.2) (1 / 2)).aux_sym_3831 h η j μ) (1 / 10))) := by
    intro Q _ hQ h_step_28002 α
    exact (hex Q hQ (fun α' => ⟨(h_step_28002 α').1, by linarith [(h_step_28002 α').2]⟩) α).2.1
  have aux_sym_4295 := aux_sym_7357.of_zmod_log_lem_16 h_step_50137 hσ aux_sym_3777 10 _ h_step_3240 aux_sym_6793
  have h_step_55675 : (fun α : σ₀ × Fin (r + 1) => (aux_sym_5972 r (g α.1) α.2).aux_sym_3831 h η) =
      fun α => (10 : ℝ≥0) • fun j μ => min ((nnrealDef_143 (nnrealDef_104 r (g α.1) α.2) (1 / 2)).aux_sym_3831 h η j μ) (1 / 10) := by
    funext α
    rw [aux_eq_lem_5806 r H.fld_2639 (g α.1) α.2 (Fin.is_le α.2), eq_of_nnreal_lem_200]
    funext j μ
    simp [Pi.smul_apply, smul_eq_mul]
  have hy : auxDef_4646 q₁ Y.y = AuxStruct302.smul 10 (zmod_nnreal_aux_2 (1 / 10) (fun _ : σ₀ × Fin (r + 1) => q₁) Y.y) := rfl
  rw [h_step_55675, hy]
  refine aux_sym_5838.of_nnreal_lem_6 ?_ ?_ aux_sym_4295
  · have h_step_42554 : (10 : ℝ) ≤ c := by exact_mod_cast (show 10 ≤ c by omega)
    have := mul_le_mul_of_nonneg_right h_step_42554 h_step_14704
    linarith
  · have hb := AuxNs1891.aux_le_lem_10374 aux_sym_9572 (by linarith : (21 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    have aux_sym_10327 : ((10 : ℝ≥0) : ℝ) = 10 := by norm_num
    rw [aux_sym_10327]
    linarith

end aux_sym_10207.AuxNs259.AuxNs3492
