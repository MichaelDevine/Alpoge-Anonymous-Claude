module

public import Proofs.Topology.ZmodFilterLog6
public import Proofs.Finset.LogNnrealFinset7
public import Proofs.General.ExpLogNnrealLe17
public import Proofs.Measure.MeasureFilterExpLe3
public import Proofs.Measure.MeasureZmodFilter11
public import Proofs.Measure.MeasureFilterNnreal11
public import Proofs.Measure.MeasureFilterDist23
public import Proofs.Measure.MeasureZmodFilterMem
public import Proofs.Measure.MeasureDistNnreal4
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.General.AuxLemmas1411
public import Proofs.Measure.MeasurableMeasureIntegrableEq29
public import Proofs.Measure.MeasureExpNnreal
public import Proofs.Finset.LogNnrealFinsetLe10

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base.AuxNs1530

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.Filter aux_sym_10207.AuxNs77 aux_sym_10207.AuxNs259

section Helpers

variable {w : aux_sym_9833.AuxNs1686}

private theorem aux_lem_30807 {Γ : Type} [Fintype Γ] {y y' y'' : AuxStruct302 w Γ} {e e' : ℝ} (h : aux_sym_7087 y y' e)
    (h' : aux_sym_7087 y' y'' e') : aux_sym_7087 y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

private theorem aux_lem_12792 {Γ : Type} [Fintype Γ] {y y' : AuxStruct302 w Γ} {e e' : ℝ} (h : aux_sym_7087 y y' e) (he : e ≤ e') :
    aux_sym_7087 y y' e' := fun X hX => (h X hX).trans he

private theorem aux_lem_20100 {Γ : Type} [Fintype Γ] {y y' : AuxStruct302 w Γ} {e : ℝ} (h : aux_sym_7087 y y' e) : aux_sym_7087 y' y e :=
  fun X hX => by rw [dist_comm]; exact h X hX

private theorem aux_eq_lem_9118 {g : aux_sym_6503} {i i' : ℕ} {μ : ℝ} (h : μ ∈ g.aux_sym_2084 i) (h' : μ ∈ g.aux_sym_2084 i') : i = i' := by
  unfold aux_sym_6503.aux_sym_2084 at h h'
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h_step_48525, h2'⟩ := h'
  by_contra aux_sym_8036
  have key : ∀ a b : ℕ, a < b → g.β * Real.exp ((a + 1) * g.η) ≤ g.β * Real.exp (b * g.η) := by
    intro a b hab
    apply mul_le_mul_of_nonneg_left _ g.fld_2271.le
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ g.fld_2681.le
    exact_mod_cast Nat.succ_le_of_lt hab
  rcases Nat.lt_or_gt_of_ne aux_sym_8036 with hlt | hlt
  · linarith [key i i' hlt]
  · linarith [key i' i hlt]

private theorem aux_le_lem_4506 (g : aux_sym_6503) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) : aux_sym_142.nnrealFinsetIndicatorDef_6 g f j μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.aux_sym_2084 i
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    unfold aux_sym_142.nnrealFinsetIndicatorDef_6
    rw [Finset.sum_eq_single i₀]
    · split_ifs <;> simp [hμ]
    · intro i _ aux_sym_8036
      have hn : μ ∉ g.aux_sym_2084 i := fun h => aux_sym_8036 (aux_eq_lem_9118 h hμ)
      split_ifs <;> simp [hn]
    · intro h
      exact absurd (Finset.mem_range.mpr hi₀) h
  · push Not at h
    unfold aux_sym_142.nnrealFinsetIndicatorDef_6
    rw [Finset.sum_eq_zero]
    · exact zero_le_one
    intro i hi
    have hn := h i (Finset.mem_range.mp hi)
    split_ifs <;> simp [hn]

private theorem aux_lem_17521 (g : aux_sym_6503) {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i, f i ≤ n) :
    AuxNs5949 n (aux_sym_142.nnrealFinsetIndicatorDef_6 g f) := by
  refine ⟨fun j => ?_, ⟨1, aux_le_lem_4506 g f⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold aux_sym_142.nnrealFinsetIndicatorDef_6
    refine Finset.measurable_sum _ fun i _ => ?_
    split_ifs
    · exact measurable_const.indicator (show MeasurableSet (g.aux_sym_2084 i) from measurableSet_Ioc)
    · exact measurable_const
  · unfold aux_sym_142.nnrealFinsetIndicatorDef_6
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h1 h2 <;> first | exact le_rfl | positivity | (exfalso; omega)
  · funext μ
    unfold aux_sym_142.nnrealFinsetIndicatorDef_6
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ¬ j < f i := by have := hf i; omega
    simp [this]

private theorem nnreal_eq_lem_71 {h : ℝ} (hh : 0 < h) : ((nnrealDef_219 h : ℝ≥0) : ℝ) = 2 / 5 * h := by
  unfold nnrealDef_219
  rw [Real.coe_toNNReal _ (by positivity)]

private theorem nnreal_lt_lem_17 {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 50) (i₀ aux_sym_2565 i : ℕ)
    (hi : i ∈ finsetDef_351 η i₀ aux_sym_2565) :
    i < (expDef_50 h η hh hη aux_sym_600 i₀ aux_sym_2565).K ∧
      (expDef_50 h η hh hη aux_sym_600 i₀ aux_sym_2565).aux_sym_2084 i ⊆ Set.Icc (3 * ((nnrealDef_219 h : ℝ≥0) : ℝ)) (4 * ((nnrealDef_219 h : ℝ≥0) : ℝ)) := by
  simp only [finsetDef_351, Finset.mem_filter, Finset.mem_range] at hi
  obtain ⟨hlt, hb⟩ := hi
  unfold AuxNs259.expDef_75 at hb
  obtain ⟨hb1, hb2⟩ := hb
  push_cast at hb1 hb2
  refine ⟨hlt, ?_⟩
  intro μ hμ
  unfold aux_sym_6503.aux_sym_2084 at hμ
  obtain ⟨h1, h2⟩ := hμ
  have e1 : (expDef_50 h η hh hη aux_sym_600 i₀ aux_sym_2565).β * Real.exp (i * (expDef_50 h η hh hη aux_sym_600 i₀ aux_sym_2565).η) =
      h * Real.exp (((i : ℝ) - i₀) * η) := by
    show h * Real.exp (-(i₀ * η)) * Real.exp (i * η) = _
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  have e2 : (expDef_50 h η hh hη aux_sym_600 i₀ aux_sym_2565).β * Real.exp ((i + 1) * (expDef_50 h η hh hη aux_sym_600 i₀ aux_sym_2565).η) =
      h * Real.exp (((i : ℝ) - i₀ + 1) * η) := by
    show h * Real.exp (-(i₀ * η)) * Real.exp ((i + 1) * η) = _
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  rw [e1] at h1
  rw [e2] at h2
  rw [nnreal_eq_lem_71 hh]
  have l1 := mul_le_mul_of_nonneg_left hb1 hh.le
  have aux_sym_1247 := mul_le_mul_of_nonneg_left hb2 hh.le
  constructor <;> linarith

private theorem aux_eq_zero_lem_939 (v : aux_sym_10207.AuxNs829.AuxNs269) : aux_sym_142.aux_sym_8906 0 v = 0 := by
  cases v <;> simp [aux_sym_142.aux_sym_8906]

private theorem eq_of_nnreal_lem_481 {sc : AuxStruct286} {Q : ℕ} [NeZero Q] {a b : ℕ → ℝ → ℝ≥0} (hab : a = b)
    (J : w.AuxNs3805 sc Q a) : ∃ J' : w.AuxNs3805 sc Q b, J'.toAuxStruct96.toAuxStruct302 = J.toAuxStruct96.toAuxStruct302 := by
  subst hab
  exact ⟨J, rfl⟩

private theorem of_nnreal_lem_462 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {Γ' : Type} [Fintype Γ'] (θ : ℝ≥0) (f : Γ' → ∀ α, Γ α) (hf : AuxNs234 f) (F : ∀ α, AuxStruct302 w (Γ α)) :
    aux_sym_7087 (aux_sym_1960 θ (aux_sym_254 f hf (AuxStruct302.aux_decl_151 F))) (aux_sym_254 f hf (AuxStruct302.aux_decl_151 fun α => aux_sym_1960 θ (F α))) 0 := by
  intro X hX
  have hU := aux_lem_24513 hf X hX
  have key := eq_of_nnreal_lem_236 θ F (fun o => f (X o)) hU
  show dist ((aux_sym_1960 θ (AuxStruct302.aux_decl_151 F)).Y fun o => f (X o)) ((AuxStruct302.aux_decl_151 fun α => aux_sym_1960 θ (F α)).Y fun o => f (X o)) ≤ 0
  rw [key, dist_self]

private theorem of_zmod_nnreal_lem_26 {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q : Φ × Fin (r + 1) → ℕ}
    [∀ α, NeZero (q α)] (c : ℝ≥0) (F : ∀ α : Φ × Fin (r + 1), AuxStruct302 w (ZMod (q α))) :
    aux_sym_7087 (aux_sym_254 (aux_sym_86.auxDef_13167 q) (AuxNs207.aux_lem_18682 (aux_sym_86.auxDef_13167 q))
        (AuxStruct302.aux_decl_151 fun φ => AuxStruct302.smul c (AuxStruct302.aux_decl_151 fun β : Unit × Fin (r + 1) => F (φ, β.2))))
      (AuxStruct302.smul c (AuxStruct302.aux_decl_151 F)) 0 := by
  intro X hX
  have h0 := (aux_sym_7087.smul c (aux_sym_142.AuxNs1618.of_zmod_lem_51 F)) X hX
  rw [mul_zero] at h0
  rw [dist_comm]
  refine le_of_eq_of_le ?_ h0
  congr 1
  exact (aux_sym_7357.MeasurableMeasureNs120.aux_sym_670 _ _ c).symm

end Helpers

theorem log_sqrt_le_lem_76 (hH : aux_sym_9833.expNnrealDef_4) (hT : zmodExpLogDef_2) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∀ A : ℝ, ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∃ c : ℕ,
    ∀ (B x : ℝ) (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (h η ε Θ : ℝ) (m κ kl aux_sym_2565 N R : ℕ) [NeZero N],
    ∀ hS : AuxNs3334 ce C c B x sc h η ε Θ m κ kl aux_sym_2565 N R,
    ∀ i₀ : ℕ, ⌈C * Real.log Θ / η⌉₊ ≤ i₀ → (i₀ : ℝ) * η ≤ C * Real.log Θ + 1 →
    ∀ (e q : ℕ) [NeZero q], 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
      e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) → (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q →
      Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ J₀ : Fin κ → w.AuxNs3805 sc q (aux_sym_142.nnrealFinsetIndicatorDef_6 (expDef_50 h η hS.hh hS.hη hS.aux_sym_600 i₀ aux_sym_2565)
      fun i => if i ∈ finsetDef_351 η i₀ aux_sym_2565 then m else 0),
    ∀ J : ∀ α : AuxStruct196 κ m, w.AuxNs3805 sc (2 ^ e) ((auxDef_12788 η m α.2).aux_sym_3831 h η),
      aux_sym_7087 (aux_sym_1960 (5 * m : ℝ≥0) (nnrealDef_221 (nnrealDef_219 h) (κ * ⌈(nnrealDef_219 h : ℝ) * sc.G ^ 2⌉₊) fun v =>
          aux_sym_86.aux_sym_201 (fun _ : AuxStruct196 κ m => 2 ^ e) v 0 (aux_sym_86.zmodNnrealDef_29 (Q := fun _ : AuxStruct196 κ m => q) 0 fun α => J₀ α.1)))
        (AuxStruct302.smul (m : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302))
        (Θ ^ (-A) * Real.sqrt (Fintype.card (AuxStruct196 κ m))) := by
  obtain ⟨c₀, aux_sym_2099⟩ := aux_sym_142.aux_sym_14 hT hH
  refine ⟨c₀, fun ce hce A => ?_⟩
  obtain ⟨aux_sym_2554, cf, hM⟩ := aux_sym_2099 ce hce (⌈A⌉₊ + 1)
  refine ⟨aux_sym_2554, fun C hC => ?_⟩
  obtain ⟨c', aux_sym_4448⟩ := AuxNs259.log_le_lem_412 c₀ (max C cf)
  refine ⟨max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))), ?_⟩
  intro B x w sc h η ε Θ m κ kl aux_sym_2565 N R _ hS i₀ hi₀ hi₀' e q _ he1 aux_sym_5187 hq hlq J₀ J
  have h_step_35289 : c' ≤ max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))) := le_max_left _ _
  have h_step_55965 : cf ≤ max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hc3 : 3000 ≤ max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))) :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have h_step_54585 : 729 * (⌈A⌉₊ + 2) ≤ max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))) :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have aux_sym_4939 : (1 : ℝ) ≤ sc.G := aux_sym_9572.trans sc.aux_sym_10381
  have h_step_36657 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hS.aux_sym_1209
  have h_step_23845 : 0 < Θ := by linarith
  have h_step_15033 : 0 ≤ Real.log Θ := Real.log_nonneg h_step_36657
  have h_step_41210 : ∀ k : ℕ, k ≤ max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))) → Θ ^ k ≤ sc.T :=
    fun k hk => (pow_le_pow_right₀ h_step_36657 hk).trans hS.fld_2450
  have hx : 1 ≤ x := by
    have h1 : 1 < ⌈x⌉₊ := lt_of_lt_of_le (by have := hS.fld_220; omega) hS.aux_sym_4392.aux_sym_9024
    have := Nat.lt_ceil.mp h1
    push_cast at this
    linarith
  obtain ⟨aux_sym_6640, aux_sym_1068, hnm, hq', h_step_3930, h_step_27148, h_step_14650, hCf⟩ := LogNnrealNs3.le_of_log_lem_22 hS hc3 e he1
  haveI : Nonempty (Fin κ) := ⟨⟨0, aux_sym_6640⟩⟩
  have h_step_3748 : (i₀ : ℝ) * η ≤ ((max C cf : ℕ) : ℝ) * Real.log Θ + 1 := by
    have : (C : ℝ) * Real.log Θ ≤ ((max C cf : ℕ) : ℝ) * Real.log Θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left C cf) h_step_15033
    linarith
  obtain ⟨h_step_5876, h_step_36235, h_step_26254⟩ := aux_sym_4448 ce B x sc h η Θ hS.hh hS.hη hS.aux_sym_600 i₀ aux_sym_2565
    (AuxNs200.AuxStruct21.aux_lem_30996 hx h_step_35289 hS.aux_sym_4392) hce hS.aux_sym_4140 hS.aux_sym_1209 (h_step_41210 c' h_step_35289) hS.fld_144 h_step_3748 hS.log_fld_28
  have h_step_10953 : 1 ≤ (expDef_50 h η hS.hh hS.hη hS.aux_sym_600 i₀ aux_sym_2565).β := (one_le_pow₀ aux_sym_9572).trans h_step_36235.2.2.1
  have h_step_17974 : 1 ≤ (expDef_50 h η hS.hh hS.hη hS.aux_sym_600 i₀ aux_sym_2565).β * sc.T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  have h_step_40416 : aux_sym_4585 cf sc (expDef_50 h η hS.hh hS.hη hS.aux_sym_600 i₀ aux_sym_2565) sc.T := aux_sym_9833.aux_sym_4585.aux_lem_21635 h_step_36235 aux_sym_9572 (le_max_right _ _)
  have h_step_34417 : ((expDef_50 h η hS.hh hS.hη hS.aux_sym_600 i₀ aux_sym_2565).β * sc.T) ^ cf ≤ sc.G := (pow_le_pow_right₀ h_step_17974 (le_max_right C cf)).trans h_step_26254
  have h_step_29810 : sc.G ^ cf ≤ sc.ω.Λ := (pow_le_pow_right₀ aux_sym_4939 h_step_55965).trans hS.aux_sym_4392.fld_1383
  have h_step_45916 : 0 < (expDef_50 h η hS.hh hS.hη hS.aux_sym_600 i₀ aux_sym_2565).β := (expDef_50 h η hS.hh hS.hη hS.aux_sym_600 i₀ aux_sym_2565).fld_2271
  have h_step_51269 : (expDef_50 h η hS.hh hS.hη hS.aux_sym_600 i₀ aux_sym_2565).β ≤ h := by
    show h * Real.exp (-((i₀ : ℝ) * η)) ≤ h
    have : Real.exp (-((i₀ : ℝ) * η)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) hS.hη.le))
    exact (mul_le_mul_of_nonneg_left this hS.hh.le).trans (mul_one h).le
  have h_step_56032 : Real.log ((expDef_50 h η hS.hh hS.hη hS.aux_sym_600 i₀ aux_sym_2565).β * sc.T) ≤ Θ :=
    (Real.log_le_log (mul_pos h_step_45916 (by linarith)) (mul_le_mul_of_nonneg_right h_step_51269 (by linarith))).trans hS.log_fld_11
  have h_step_50669 : (expDef_50 h η hS.hh hS.hη hS.aux_sym_600 i₀ aux_sym_2565).η ≤ 1 / 10 := by
    show η ≤ 1 / 10
    linarith [hS.aux_sym_600]
  have h_step_15568 : ⌈(aux_sym_2554 : ℝ) * Real.log Θ / (expDef_50 h η hS.hh hS.hη hS.aux_sym_600 i₀ aux_sym_2565).η⌉₊ ≤ i₀ := by
    refine le_trans (Nat.ceil_mono ?_) hi₀
    show (aux_sym_2554 : ℝ) * Real.log Θ / η ≤ C * Real.log Θ / η
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hC) h_step_15033) hS.hη.le
  have hK : i₀ + ⌈Real.log 2 / (expDef_50 h η hS.hh hS.hη hS.aux_sym_600 i₀ aux_sym_2565).η⌉₊ ≤ (expDef_50 h η hS.hh hS.hη hS.aux_sym_600 i₀ aux_sym_2565).K := by
    show i₀ + ⌈Real.log 2 / η⌉₊ ≤ i₀ + aux_sym_2565
    rw [hS.log_fld_28]
  have h_step_21664 : ((nnrealDef_219 h : ℝ≥0) : ℝ) = 2 / 5 * ((expDef_50 h η hS.hh hS.hη hS.aux_sym_600 i₀ aux_sym_2565).β * Real.exp (i₀ * (expDef_50 h η hS.hh hS.hη hS.aux_sym_600 i₀ aux_sym_2565).η)) := by
    show _ = 2 / 5 * (h * Real.exp (-((i₀ : ℝ) * η)) * Real.exp (i₀ * η))
    rw [nnreal_eq_lem_71 hS.hh, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have h_step_4626 : ((⌈(nnrealDef_219 h : ℝ) * sc.G ^ 2⌉₊ : ℕ) : ℝ) ≤ sc.G ^ 4 :=
    le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast aux_sym_6640)) h_step_14650
  have h_step_11388 : Real.log q + Real.log ((2 ^ e : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    linarith
  have aux_sym_5010 : ((2 ^ e : ℕ) : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q := by
    push_cast
    exact hq
  have h_step_43659 : (aux_sym_2554 : ℝ) ^ m * sc.Y ^ sc.n * ((expDef_50 h η hS.hh hS.hη hS.aux_sym_600 i₀ aux_sym_2565).β * sc.T) ^ cf ≤ ((2 ^ e : ℕ) : ℝ) := by
    push_cast
    exact hCf aux_sym_2554 cf (expDef_50 h η hS.hh hS.hη hS.aux_sym_600 i₀ aux_sym_2565).β hC h_step_55965 h_step_45916 h_step_51269
  have hJt : ∀ α : AuxStruct196 κ m, ∃ aux_sym_2506 : w.AuxNs3805 sc (2 ^ e) (aux_sym_142.nnrealFinsetIndicatorDef_2 (expDef_50 h η hS.hh hS.hη hS.aux_sym_600 i₀ aux_sym_2565) (finsetDef_351 η i₀ aux_sym_2565) m α.2),
      aux_sym_2506.toAuxStruct96.toAuxStruct302 = (J α).toAuxStruct96.toAuxStruct302 := fun α =>
    eq_of_nnreal_lem_481 (eq_of_log_lem_3 hS.hh hS.hη hS.aux_sym_600 hS.m_pos i₀ aux_sym_2565 hS.log_fld_28 α.2) (J α)
  choose J' hJ' using hJt
  have aux_sym_4336 : ∀ φ : Fin κ, aux_sym_7087 (aux_sym_1960 (5 * m : ℝ≥0)
      (aux_sym_142.zmodNnrealDef m 0 (J₀ φ) (2 ^ e) (nnrealDef_219 h) ⌈(nnrealDef_219 h : ℝ) * sc.G ^ 2⌉₊))
      (AuxStruct302.smul (m : ℝ≥0) (AuxStruct302.aux_decl_151 fun β : Unit × Fin (m + 1) => (J (φ, β.2)).toAuxStruct96.toAuxStruct302))
      (Θ ^ (-((⌈A⌉₊ + 1 : ℕ) : ℝ))) := by
    intro φ
    have key := hM w sc (expDef_50 h η hS.hh hS.hη hS.aux_sym_600 i₀ aux_sym_2565) h_step_5876 h_step_40416 h_step_34417 hS.aux_sym_4140 h_step_29810 hS.aux_sym_4392.aux_sym_3761 Θ m hS.m_pos hS.aux_sym_2600 hS.fld_2815 hS.aux_sym_1209
      (h_step_41210 cf h_step_55965) hS.log_fld_32 h_step_56032 h_step_50669 (nnrealDef_219 h) i₀ h_step_15568 hK h_step_21664 (finsetDef_351 η i₀ aux_sym_2565) m le_rfl hS.aux_sym_2600
      (fun i hi => nnreal_lt_lem_17 hS.hh hS.hη hS.aux_sym_600 i₀ aux_sym_2565 i hi) ⌈(nnrealDef_219 h : ℝ) * sc.G ^ 2⌉₊ (Nat.le_ceil _) h_step_4626
      q (2 ^ e) ⟨e, rfl⟩ aux_sym_5010 h_step_11388 h_step_43659 (J₀ φ) (fun l => J' (φ, l))
    simpa only [hJ'] using key
  have h_step_30410 := (aux_sym_142.le_of_log_nnreal_lem_2 (w := w) (Φ := Fin κ) (m := m) (k := 0) (q := q) (q' := 2 ^ e)
    (a := fun _ => aux_sym_142.nnrealFinsetIndicatorDef_6 (expDef_50 h η hS.hh hS.hη hS.aux_sym_600 i₀ aux_sym_2565) fun i => if i ∈ finsetDef_351 η i₀ aux_sym_2565 then m else 0) hS.aux_sym_4140
    (fun _ => aux_lem_17521 (expDef_50 h η hS.hh hS.hη hS.aux_sym_600 i₀ aux_sym_2565) fun i => by split_ifs <;> [exact hS.aux_sym_2600; exact Nat.zero_le _])
    (fun _ => aux_le_lem_4506 (expDef_50 h η hS.hh hS.hη hS.aux_sym_600 i₀ aux_sym_2565) _) J₀ (by push_cast; linarith)
    (by simpa [Fintype.card_prod, Fintype.card_fin] using hnm) (by push_cast; linarith [hq]) h_step_11388
    (by push_cast; exact hq') (ϖ := nnrealDef_219 h) h_step_3930 h_step_27148 (R' := ⌈(nnrealDef_219 h : ℝ) * sc.G ^ 2⌉₊)
    (R₁ := κ * ⌈(nnrealDef_219 h : ℝ) * sc.G ^ 2⌉₊) (Nat.le_ceil _) (by simp)).1
  simp only [aux_eq_zero_lem_939] at h_step_30410
  have h2 := aux_sym_7087.aux_sym_1960 (5 * m : ℝ≥0) h_step_30410
  have h3 := of_nnreal_lem_462 (5 * m : ℝ≥0) (aux_sym_86.auxDef_13167 fun _ : Fin κ × Fin (m + 1) => 2 ^ e)
    (AuxNs207.aux_lem_18682 (aux_sym_86.auxDef_13167 fun _ : Fin κ × Fin (m + 1) => 2 ^ e))
    (fun φ => aux_sym_142.zmodNnrealDef m 0 (J₀ φ) (2 ^ e) (nnrealDef_219 h) ⌈(nnrealDef_219 h : ℝ) * sc.G ^ 2⌉₊)
  have h4 := aux_sym_7087.aux_sym_254 (AuxNs207.aux_lem_18682 (aux_sym_86.auxDef_13167 fun _ : Fin κ × Fin (m + 1) => 2 ^ e)) (aux_sym_7087.aux_decl_151 aux_sym_4336)
  have h5 := of_zmod_nnreal_lem_26 (q := fun _ : Fin κ × Fin (m + 1) => 2 ^ e) (m : ℝ≥0)
    (fun α => (J α).toAuxStruct96.toAuxStruct302)
  refine aux_lem_12792 (aux_lem_30807 (aux_lem_30807 (aux_lem_30807 h2 h3) h4) h5) ?_
  show aux_sym_7357.aux_decl_302 sc 6 + 0 + Real.sqrt (∑ _φ : Fin κ, (Θ ^ (-((⌈A⌉₊ + 1 : ℕ) : ℝ))) ^ 2) + 0 ≤ _
  have hy0 : 0 < Θ ^ (-A) := Real.rpow_pos_of_pos h_step_23845 _
  have hz : Θ ^ (-(A + 1)) = Θ ^ (-A) / Θ := by
    rw [neg_add, Real.rpow_add h_step_23845, Real.rpow_neg_one, div_eq_mul_inv]
  have h_step_39864 : Θ ^ (-A) / Θ ≤ Θ ^ (-A) / 100 :=
    div_le_div_of_nonneg_left hy0.le (by norm_num) hS.aux_sym_1209
  have h_step_18726 : 0 ≤ Θ ^ (-A) / Θ := div_nonneg hy0.le h_step_23845.le
  have hx1 : Θ ^ (-((⌈A⌉₊ + 1 : ℕ) : ℝ)) ≤ Θ ^ (-A) / Θ := by
    rw [← hz]
    apply Real.rpow_le_rpow_of_exponent_le h_step_36657
    push_cast
    linarith [Nat.le_ceil A]
  have hx0 : 0 ≤ Θ ^ (-((⌈A⌉₊ + 1 : ℕ) : ℝ)) := (Real.rpow_pos_of_pos h_step_23845 _).le
  have h_step_1806 : aux_sym_7357.aux_decl_302 sc 6 ≤ Θ ^ (-A) / Θ := by
    rw [← hz]
    unfold aux_sym_7357.aux_decl_302
    have ha : (1 / 3 : ℝ) ^ 6 = 1 / 729 := by norm_num
    rw [ha]
    have h_step_48454 : (729 : ℝ) * (⌈A⌉₊ + 2) ≤ (max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))) : ℕ) := by
      exact_mod_cast h_step_54585
    have h_step_34425 : 0 < Θ ^ (max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2))))) := pow_pos h_step_23845 _
    calc sc.T ^ (-(1 / 729 : ℝ)) = (sc.T ^ (1 / 729 : ℝ))⁻¹ := Real.rpow_neg (by linarith) _
      _ ≤ ((Θ ^ (max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))))) ^ (1 / 729 : ℝ))⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos h_step_34425 _) (Real.rpow_le_rpow h_step_34425.le hS.fld_2450 (by norm_num))
      _ = Θ ^ (-(((max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2))))) : ℕ) * (1 / 729 : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h_step_23845.le, Real.rpow_neg h_step_23845.le]
      _ ≤ Θ ^ (-(A + 1)) := by
          apply Real.rpow_le_rpow_of_exponent_le h_step_36657
          have := Nat.le_ceil A
          linarith
  have hsum : ∑ _φ : Fin κ, (Θ ^ (-((⌈A⌉₊ + 1 : ℕ) : ℝ))) ^ 2 = κ * (Θ ^ (-((⌈A⌉₊ + 1 : ℕ) : ℝ))) ^ 2 := by
    simp
  have hcard : (Fintype.card (AuxStruct196 κ m) : ℝ) = κ * (m + 1) := by
    simp [AuxStruct196, Fintype.card_prod]
  have hs1 : 1 ≤ Real.sqrt κ := Real.one_le_sqrt.mpr (by exact_mod_cast aux_sym_6640)
  have hss : Real.sqrt κ ≤ Real.sqrt (Fintype.card (AuxStruct196 κ m)) := by
    apply Real.sqrt_le_sqrt
    rw [hcard]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  rw [hsum, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hx0]
  have p1 := mul_le_mul_of_nonneg_left hx1 (Real.sqrt_nonneg (κ : ℝ))
  have p2 : Θ ^ (-A) / Θ ≤ Real.sqrt κ * (Θ ^ (-A) / Θ) := le_mul_of_one_le_left h_step_18726 hs1
  have aux_sym_838 := mul_le_mul_of_nonneg_left h_step_39864 (Real.sqrt_nonneg (κ : ℝ))
  have aux_sym_2364 := mul_le_mul_of_nonneg_left hss hy0.le
  have aux_sym_7726 : 0 ≤ Real.sqrt κ * Θ ^ (-A) := mul_nonneg (Real.sqrt_nonneg _) hy0.le
  have aux_sym_8279 : Real.sqrt κ * (Θ ^ (-A) / 100) = Real.sqrt κ * Θ ^ (-A) / 100 := by ring
  linarith

end aux_sym_10207.Base.AuxNs1530
