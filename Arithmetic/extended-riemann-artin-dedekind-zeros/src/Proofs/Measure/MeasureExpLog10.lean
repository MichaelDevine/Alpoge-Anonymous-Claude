module

public import Proofs.Measure.MeasureZmodNnreal19
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureZmodDist23
public import Proofs.Measure.MeasureZmodLogLe6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

private def nnrealDef_198 (f : ℝ≥0 → ℝ≥0) : Prop := f 0 = 0 ∧ Monotone f ∧ ∀ x ≤ 1, f x ≤ 1

private def nnrealDef_180 (f : ℝ≥0 → ℝ≥0) (P : aux_sym_2427) : aux_sym_2427 := fun j k => f (P j k)

private theorem eq_of_nnreal_lem_467 {f : ℝ≥0 → ℝ≥0} (hf : f 0 = 0) (P : aux_sym_2427) (h η : ℝ) :
    (nnrealDef_180 f P).aux_sym_3831 h η = fun j μ => f (P.aux_sym_3831 h η j μ) := by
  funext j μ
  simp only [aux_sym_2427.aux_sym_3831, nnrealDef_180]; split_ifs <;> simp [hf]

private theorem of_nnreal_lem_152 {f : ℝ≥0 → ℝ≥0} (hf : nnrealDef_198 f) {P : aux_sym_2427} {m : ℕ} {k₀ k₁ : ℤ}
    (hP : P.AuxNs149 m k₀ k₁) : (nnrealDef_180 f P).AuxNs149 m k₀ k₁ := by
  obtain ⟨aux_sym_706, hfm, hf1⟩ := hf
  obtain ⟨ha, hl, hz, hs⟩ := hP
  refine ⟨fun k => hfm.comp_antitone (ha k), fun j k => hf1 _ (hl j k), fun j k hj => ?_,
    fun j k aux_sym_8036 => hs j k fun h0 => aux_sym_8036 ?_⟩
  · simp [nnrealDef_180, hz j k hj, aux_sym_706]
  · simp [nnrealDef_180, h0, aux_sym_706]

private theorem of_nnreal_lem_103 (θ : ℝ≥0) : nnrealDef_198 fun x => min x θ :=
  ⟨by simp, fun _ _ h => min_le_min_right θ h, fun x hx => (min_le_left x θ).trans hx⟩

private theorem of_nnreal_lem_362 (θ : ℝ≥0) : nnrealDef_198 fun x => x - θ :=
  ⟨by simp, fun _ _ h => tsub_le_tsub_right h θ, fun x hx => tsub_le_self.trans hx⟩

private theorem nnreal_lem_10 : nnrealDef_198 fun x => (1 / 2 : ℝ≥0) * x := by
  refine ⟨by simp, fun a b hab => mul_le_mul_of_nonneg_left hab zero_le, fun x hx => ?_⟩
  calc (1 / 2 : ℝ≥0) * x ≤ (1 / 2) * 1 := mul_le_mul_of_nonneg_left hx zero_le
    _ ≤ 1 := by norm_num

private theorem nnreal_lem_47 {g : ℝ≥0 → ℝ≥0} (hg : nnrealDef_198 g) :
    nnrealDef_198 fun x => (1 / 2 : ℝ≥0) * (x + g x) := by
  obtain ⟨h0, hm, h1⟩ := hg
  refine ⟨by simp [h0], fun a b hab => mul_le_mul_of_nonneg_left (add_le_add hab (hm hab)) zero_le, fun x hx => ?_⟩
  calc (1 / 2 : ℝ≥0) * (x + g x) ≤ (1 / 2) * (1 + 1) := mul_le_mul_of_nonneg_left (add_le_add hx (h1 x hx)) zero_le
    _ = 1 := by norm_num

private def expDef_25 (x : ℝ) : ℕ := ⌈Real.exp x⌉₊

private theorem aux_lt_lem_1286 (x : ℝ) : 0 < expDef_25 x := Nat.ceil_pos.mpr (Real.exp_pos x)

private theorem exp_le_lem_299 (x : ℝ) : Real.exp x ≤ expDef_25 x := Nat.le_ceil _

private theorem log_le_lem_498 (x : ℝ) : x ≤ Real.log (expDef_25 x) := by
  rw [Real.le_log_iff_exp_le (by exact_mod_cast aux_lt_lem_1286 x)]
  exact exp_le_lem_299 x

private theorem exp_le_lem_311 {x : ℝ} (hx : 0 ≤ x) : (expDef_25 x : ℝ) ≤ Real.exp (x + 1) := by
  rw [Real.exp_add]
  have h1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have h3 : ((expDef_25 x : ℕ) : ℝ) < Real.exp x + 1 := Nat.ceil_lt_add_one (Real.exp_pos x).le
  nlinarith

private theorem log_le_lem_262 {x : ℝ} (hx : 0 ≤ x) : Real.log (expDef_25 x) ≤ x + 1 := by
  rw [Real.log_le_iff_le_exp (by exact_mod_cast aux_lt_lem_1286 x)]
  exact exp_le_lem_311 hx

private theorem log_le_lem_834 {S₁ : ℝ} (h : 10 ^ 9 ≤ S₁) : 3 ≤ Real.log S₁ := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have : Real.exp 1 ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he 3
  rw [h3]; linarith

private theorem log_le_lem_578 : Real.log 31622 ≤ 10.4 := by
  have h1 : Real.log 31622 ≤ Real.log (2 ^ 15) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h1
  push_cast at h1; linarith [Real.log_two_lt_d9]

private theorem aux_le_lem_8691 {c z S₁ h_step_27043 θ : ℝ} (hcz : 1 ≤ c * z) (h_step_32146 : c * z ≤ S₁)
    (hS₁ : 10 ^ 9 ≤ S₁) (hδ : 1 / S₁ ≤ h_step_27043) (h_step_54337 : 0 ≤ θ) (hθ : θ ≤ 1) :
    100 * (θ + 2) * √(2 * (c * z)) * (1 + Real.log (√(2 * (c * z)) / h_step_27043)) + 10 ≤
        1000 * √(c * z) * Real.log S₁ ∧
      100 * (θ + 2) * √(2 * (c * z)) * (1 + Real.log (√(2 * (c * z)) / h_step_27043)) + 10 ≤ S₁ / 2 := by
  have hS0 : 0 < S₁ := by linarith
  have aux_sym_6035 : 0 < h_step_27043 := lt_of_lt_of_le (by positivity) hδ
  have aux_sym_7299 : 3 ≤ Real.log S₁ := log_le_lem_834 hS₁
  set L := Real.log S₁ with hL
  set t := √(c * z) with ht
  have aux_sym_799 : 1 ≤ t := by
    rw [ht, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hcz
  have aux_sym_9449 : 0 < t := by linarith
  have hs0 : √(2 * (c * z)) = √2 * t := by rw [ht, Real.sqrt_mul (by norm_num)]
  have h_step_49918 : √2 ≤ 1.5 := by
    calc √2 ≤ √(1.5 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 1.5 := Real.sqrt_sq (by norm_num)
  have h_step_40715 : 0 < √2 := by positivity
  have h_step_11388 : Real.log √2 ≤ 0.35 := by
    rw [Real.log_sqrt (by norm_num)]; have := Real.log_two_lt_d9; linarith
  have hu : √S₁ ^ 2 = S₁ := Real.sq_sqrt hS0.le
  have htu : t ≤ √S₁ := Real.sqrt_le_sqrt h_step_32146
  have h_step_15171 : Real.log t ≤ L / 2 := by
    calc Real.log t ≤ Real.log √S₁ := Real.log_le_log aux_sym_9449 htu
      _ = L / 2 := by rw [Real.log_sqrt hS0.le]
  have hinv : 1 / h_step_27043 ≤ S₁ := by
    rw [div_le_iff₀ aux_sym_6035]; rw [div_le_iff₀ hS0] at hδ; linarith
  have hB : 1 + Real.log (√(2 * (c * z)) / h_step_27043) ≤ 1.35 + 1.5 * L := by
    have h1 : √(2 * (c * z)) / h_step_27043 ≤ √2 * t * S₁ := by
      rw [hs0, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinv (by positivity)
    have h2 : Real.log (√(2 * (c * z)) / h_step_27043) ≤ Real.log (√2 * t * S₁) :=
      Real.log_le_log (by rw [hs0]; positivity) h1
    rw [Real.log_mul (by positivity) hS0.ne', Real.log_mul h_step_40715.ne' aux_sym_9449.ne'] at h2
    linarith
  have hK : 100 * (θ + 2) * √(2 * (c * z)) ≤ 450 * t := by
    rw [hs0]
    have : (θ + 2) * √2 ≤ 3 * 1.5 := mul_le_mul (by linarith) h_step_49918 h_step_40715.le (by norm_num)
    nlinarith
  have hK0 : 0 ≤ 100 * (θ + 2) * √(2 * (c * z)) := by positivity
  have h_step_7688 : 100 * (θ + 2) * √(2 * (c * z)) * (1 + Real.log (√(2 * (c * z)) / h_step_27043)) + 10 ≤
      617.5 * t + 675 * t * L := by
    have e1 := mul_le_mul_of_nonneg_left hB hK0
    have e2 := mul_le_mul_of_nonneg_right hK (by linarith : (0 : ℝ) ≤ 1.35 + 1.5 * L)
    nlinarith
  refine ⟨?_, ?_⟩
  · have : 0 ≤ t * (L - 3) := mul_nonneg aux_sym_9449.le (by linarith)
    nlinarith
  · set u := √S₁ with hu'
    have hu0 : 31622 ≤ u := by
      rw [hu']
      calc (31622 : ℝ) = √(31622 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ √S₁ := Real.sqrt_le_sqrt (by linarith)
    have h_step_8996 : L = 2 * Real.log u := by
      rw [hL, hu', Real.log_sqrt hS0.le]; ring
    have h_step_12595 : Real.log u ≤ 9.4 + u / 31622 := by
      have h1 : Real.log u = Real.log 31622 + Real.log (u / 31622) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; field_simp
      have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < u / 31622)
      have h3 := log_le_lem_578
      linarith
    have h_step_14704 : 0 ≤ L := by linarith
    have e1 : 617.5 * t + 675 * t * L ≤ 617.5 * u + 675 * u * L := by
      have := mul_le_mul_of_nonneg_right htu h_step_14704
      nlinarith
    have e2 : 675 * u * L ≤ 1350 * u * (9.4 + u / 31622) := by
      rw [h_step_8996]; have := mul_le_mul_of_nonneg_left h_step_12595 (by linarith : (0 : ℝ) ≤ 1350 * u); nlinarith
    have aux_sym_7858 : 0 ≤ u * (0.4573 * u - 13307.5) := mul_nonneg (by linarith) (by linarith)
    have aux_sym_755 : S₁ = u ^ 2 := hu.symm
    nlinarith

private theorem eq_of_nnreal_lem_529 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {n : ℕ} [NeZero n] {a b : ℕ → ℝ → ℝ≥0}
    (e : a = b) (ζ : ZmodDistLogStruct2 w sc n a) : (cast (congrArg (ZmodDistLogStruct2 w sc n) e) ζ).toAuxStruct302 = ζ.toAuxStruct302 := by
  subst e; rfl

private theorem of_nnreal_lem_125 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {n : ℕ} [NeZero n] {a b : ℕ → ℝ → ℝ≥0}
    (e : a = b) (ζ : ZmodDistLogStruct2 w sc n a) (hζ : aux_sym_7357.ZmodNnrealStruct ζ) :
    aux_sym_7357.ZmodNnrealStruct (cast (congrArg (ZmodDistLogStruct2 w sc n) e) ζ) := by
  subst e; exact hζ

theorem log_sqrt_le_lem_52 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → aux_sym_2427} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ h_step_27043 : ℝ}
    (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
    aux_sym_7357.auxDef_12108 sc → sc.e ≤ (sc.T ^ c)⁻¹ → AuxNs2680 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).AuxNs149 m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → AuxNs207.AuxStruct74 S S₁ h_step_27043 → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (sc.T)⁻¹ ≤ θ → θ ≤ 1 → (∀ α, q' α ∣ q α) →
    (∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α ∧ (q α : ℝ) ≤ 2 * sc.T ^ 10 * q' α) → (∀ α, zc ≤ Real.log (q' α)) → 1 ≤ Fintype.card σ →
    R + 1000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁ →
    ∀ s : AuxStruct23 w sc h η P q D R o ε,
      ∃ s' : AuxStruct23 w sc h η (nnrealDef_87 θ P) q (D + 10 * S₁ ^ 6 * Real.log S)
          (R + 1000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁) (o + 20 * h_step_27043) (ε + o₁ sc),
        s'.y = zmod_nnreal_aux_2 θ q' s.y ∧ ∀ δ : ℝ, aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η P) s.y lo U δ →
          aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η (nnrealDef_87 θ P)) s'.y lo (U - 10 * Real.log sc.T) (δ + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ h_step_27043 θ q' _ hT _ hS hP aux_sym_1439 hz aux_sym_10234 hcz hr hR
    h_step_32146 hD h_step_51167 aux_sym_9839 _ h_step_832 h_step_25729 h_step_37396 _ h_step_55426 h_step_21401 _ _ s
  have hlo : lo + 30 * Real.log sc.T ≤ U := by norm_num at aux_sym_9839; linarith
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have aux_sym_9572 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h_step_8625 : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le aux_sym_4786]; have := Real.exp_one_lt_d9
    have h_step_42554 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
    have h_step_42131 : (10 : ℝ) ≤ sc.T := h_step_42554.trans hT.1
    linarith
  have h_step_19380 : (θ : ℝ) ≤ 1 := by exact_mod_cast h_step_37396
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (by positivity) aux_sym_10234) hcz
  have aux_sym_1386 : ∀ α, (1 : ℝ) ≤ q α := fun α => by exact_mod_cast NeZero.one_le
  have h_step_39069 : ∀ α, (1 : ℝ) ≤ q' α := fun α => by exact_mod_cast NeZero.one_le
  have h_step_7959 : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [h_step_51167 α]
  have h_step_22689 : ∀ α, (q' α : ℝ) ≤ q α := fun α => by
    have h4 : 1 ≤ sc.T ^ 4 := one_le_pow₀ aux_sym_9572; have := (h_step_55426 α).1
    nlinarith [h_step_39069 α]
  have h_step_30448 : ∀ α, Real.log (q' α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (by linarith [h_step_39069 α]) (h_step_22689 α)).trans (h_step_7959 α)
  have h_step_13910 : ∀ f, nnrealDef_198 f → ∀ α (n : ℕ) [NeZero n], lo ≤ Real.log n →
      Real.log n ≤ U + 30 * Real.log sc.T → Nonempty (w.AuxNs3805 sc n fun j μ => f ((P α).aux_sym_3831 h η j μ)) := by
    intro f hf α n _ h1 h2
    rw [← eq_of_nnreal_lem_467 hf.1 (P α) h η]; exact (hS _ (of_nnreal_lem_152 hf (hP α))).1 n h1 h2
  have aux_sym_935 : ∀ f, nnrealDef_198 f → ∀ α (n : ℕ) [NeZero n], zc ≤ Real.log n →
      Real.log n ≤ U + 30 * Real.log sc.T →
      ∃ ζ : ZmodDistLogStruct2 w sc n (fun j μ => f ((P α).aux_sym_3831 h η j μ)), aux_sym_7357.ZmodNnrealStruct ζ := by
    intro f hf α n _ h1 h2
    rw [← eq_of_nnreal_lem_467 hf.1 (P α) h η]; exact (hS _ (of_nnreal_lem_152 hf (hP α))).2 n h1 h2
  have hc' : ∀ α, ∃ ζ : ZmodDistLogStruct2 w sc (q α) ((nnrealDef_87 θ P α).aux_sym_3831 h η), aux_sym_7357.ZmodNnrealStruct ζ :=
    fun α => (hS _ (of_nnreal_lem_152 (of_nnreal_lem_103 θ) (hP α))).2 (q α) (aux_sym_1439 α) (h_step_7959 α)
  choose ζ' hζ' using hc'
  have h_step_18904 : ∀ α, (nnrealDef_87 θ P α).aux_sym_3831 h η = fun j μ => min ((P α).aux_sym_3831 h η j μ) θ :=
    fun α => eq_of_nnreal_lem_467 (f := fun x => min x θ) (by simp) (P α) h η
  choose h_step_44586 h_step_25168 using fun α => aux_sym_935 _ (of_nnreal_lem_362 θ) α (q' α) (h_step_21401 α) (h_step_30448 α)
  choose h_step_33576 h_step_38405 using fun α => aux_sym_935 _ (of_nnreal_lem_362 θ) α (q α) (aux_sym_1439 α) (h_step_7959 α)
  choose h_step_39718 h_step_22581 using fun α => aux_sym_935 _ nnreal_lem_10 α (q α) (aux_sym_1439 α) (h_step_7959 α)
  choose h_step_14729 h_step_43173 using fun α =>
    aux_sym_935 _ (nnreal_lem_47 (of_nnreal_lem_103 θ)) α (q α) (aux_sym_1439 α) (h_step_7959 α)
  choose h_step_43552 h_step_45621 using fun α =>
    aux_sym_935 _ (nnreal_lem_47 (of_nnreal_lem_362 θ)) α (q α) (aux_sym_1439 α) (h_step_7959 α)
  obtain ⟨M, hM⟩ : ∃ M : σ → ℝ, ∀ α, M α = max lo (Real.log (q α) + 10 * Real.log sc.T) :=
    ⟨_, fun _ => rfl⟩
  have aux_sym_7333 : ∀ α, 0 ≤ M α := fun α => by
    rw [hM]; exact le_max_of_le_right (add_nonneg (Real.log_nonneg (aux_sym_1386 α)) (by linarith))
  have h_step_52204 : ∀ α, lo ≤ M α := fun α => by rw [hM]; exact le_max_left _ _
  have hMU : ∀ α, M α + 10 * Real.log sc.T + 2 ≤ U + 30 * Real.log sc.T := fun α => by
    rw [hM]
    rcases le_total lo (Real.log (q α) + 10 * Real.log sc.T) with hle | hle
    · rw [max_eq_right hle]; linarith [h_step_51167 α]
    · rw [max_eq_left hle]; linarith
  obtain ⟨aux_sym_6353, hQf⟩ : ∃ aux_sym_6353 : σ → ℕ, ∀ α, aux_sym_6353 α = expDef_25 (M α) := ⟨_, fun _ => rfl⟩
  obtain ⟨h_step_5057, h_step_23377⟩ : ∃ h_step_5057 : σ → ℕ, ∀ α, h_step_5057 α = expDef_25 (M α + 10 * Real.log sc.T + 1) :=
    ⟨_, fun _ => rfl⟩
  have : ∀ α, NeZero (aux_sym_6353 α) := fun α => ⟨by rw [hQf]; exact (aux_lt_lem_1286 _).ne'⟩
  have : ∀ α, NeZero (h_step_5057 α) := fun α => ⟨by rw [h_step_23377]; exact (aux_lt_lem_1286 _).ne'⟩
  have h_step_53901 : Real.exp (10 * Real.log sc.T) = sc.T ^ 10 := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log aux_sym_4786]
  have hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ aux_sym_6353 α := fun α => by
    rw [hQf]
    calc (q α : ℝ) * sc.T ^ 10 = Real.exp (Real.log (q α) + 10 * Real.log sc.T) := by
          rw [Real.exp_add, Real.exp_log (by linarith [aux_sym_1386 α]), h_step_53901]
      _ ≤ Real.exp (M α) := Real.exp_le_exp.mpr (by rw [hM]; exact le_max_right _ _)
      _ ≤ expDef_25 (M α) := exp_le_lem_299 _
  have h_step_36827 : ∀ α, M α ≤ Real.log (aux_sym_6353 α) := fun α => by rw [hQf]; exact log_le_lem_498 _
  have h_step_52235 : ∀ α, Real.log (aux_sym_6353 α) ≤ M α + 1 := fun α => by rw [hQf]; exact log_le_lem_262 (aux_sym_7333 α)
  have hQ₂ : ∀ α, (aux_sym_6353 α : ℝ) * sc.T ^ 10 ≤ h_step_5057 α := fun α => by
    rw [hQf, h_step_23377]
    calc (expDef_25 (M α) : ℝ) * sc.T ^ 10 ≤ Real.exp (M α + 1) * Real.exp (10 * Real.log sc.T) := by
          rw [h_step_53901]; exact mul_le_mul_of_nonneg_right (exp_le_lem_311 (aux_sym_7333 α)) (by positivity)
      _ = Real.exp (M α + 10 * Real.log sc.T + 1) := by rw [← Real.exp_add]; ring_nf
      _ ≤ expDef_25 (M α + 10 * Real.log sc.T + 1) := exp_le_lem_299 _
  have h_step_22900 : ∀ α, M α + 10 * Real.log sc.T + 1 ≤ Real.log (h_step_5057 α) := fun α => by
    rw [h_step_23377]; exact log_le_lem_498 _
  have h_step_46124 : ∀ α, Real.log (h_step_5057 α) ≤ M α + 10 * Real.log sc.T + 2 := fun α => by
    rw [h_step_23377]; have := log_le_lem_262 (x := M α + 10 * Real.log sc.T + 1) (by linarith [aux_sym_7333 α])
    linarith
  have h_step_18382 : ∀ α, lo ≤ Real.log (aux_sym_6353 α) := fun α => (h_step_52204 α).trans (h_step_36827 α)
  have h_step_6071 : ∀ α, Real.log (aux_sym_6353 α) ≤ U + 30 * Real.log sc.T := fun α => by
    linarith [h_step_52235 α, hMU α]
  have h_step_50756 : ∀ α, lo ≤ Real.log (h_step_5057 α) := fun α => by linarith [h_step_52204 α, h_step_22900 α]
  have h_step_52998 : ∀ α, Real.log (h_step_5057 α) ≤ U + 30 * Real.log sc.T := fun α => by
    linarith [h_step_46124 α, hMU α]
  have h_step_1806 : aux_sym_7357.auxDef_10536 sc ≤ o₁ sc := by
    unfold aux_sym_7357.auxDef_10536 o₁ aux_sym_7357.aux_decl_302; exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_13672 : aux_sym_7357.aux_decl_302 sc 3 ≤ o₁ sc := h_step_1806
  have hn2 := aux_sym_7357.log_nnreal_le_lem_21 (q := q) (q' := q') (Q := aux_sym_6353) h_step_25729 h_step_37396 hT hcard s.ζ
    (fun α => cast (congrArg (ZmodDistLogStruct2 w sc (q α)) (h_step_18904 α)) (ζ' α)) h_step_44586 h_step_33576 s.good
    (fun α => of_nnreal_lem_125 (h_step_18904 α) (ζ' α) (hζ' α)) h_step_25168 h_step_38405 h_step_39718 h_step_14729 h_step_43552 h_step_22581 h_step_43173 h_step_45621
    (fun α => (h_step_55426 α).1) hQ (fun α => (h_step_6071 α).trans h_step_832)
    (fun α => ⟨(hS _ (hP α)).1 (aux_sym_6353 α) (h_step_18382 α) (h_step_6071 α),
      h_step_13910 _ (of_nnreal_lem_103 θ) α (aux_sym_6353 α) (h_step_18382 α) (h_step_6071 α),
      h_step_13910 _ (of_nnreal_lem_362 θ) α (aux_sym_6353 α) (h_step_18382 α) (h_step_6071 α)⟩)
    (fun α => ⟨h_step_13910 _ nnreal_lem_10 α (aux_sym_6353 α) (h_step_18382 α) (h_step_6071 α),
      h_step_13910 _ (nnreal_lem_47 (of_nnreal_lem_103 θ)) α (aux_sym_6353 α) (h_step_18382 α) (h_step_6071 α),
      h_step_13910 _ (nnreal_lem_47 (of_nnreal_lem_362 θ)) α (aux_sym_6353 α) (h_step_18382 α) (h_step_6071 α)⟩)
    h_step_5057 hQ₂ (fun α => (h_step_52998 α).trans h_step_832)
    (fun α => h_step_13910 _ (of_nnreal_lem_103 θ) α (h_step_5057 α) (h_step_50756 α) (h_step_52998 α))
  refine ⟨⟨ζ', hζ', zmod_nnreal_aux_2 θ q' s.y, ?_, ?_⟩, rfl, ?_⟩
  · rcases isEmpty_or_nonempty σ with hσ | hσ
    · intro X hX
      have e0 : √(Fintype.card σ : ℝ) = 0 := by simp [Fintype.card_eq_zero]
      have a1 := aux_sym_7087.zmod_nnreal_aux_2 θ q' s.aux_sym_3679 X hX; have a2 := hn2 X hX
      have a3 := s.aux_sym_3679 X hX
      have hpi : (AuxStruct302.aux_decl_151 fun α => (cast (congrArg (ZmodDistLogStruct2 w sc (q α)) (h_step_18904 α)) (ζ' α)).toAuxStruct302) =
          AuxStruct302.aux_decl_151 fun α => (s.ζ α).toAuxStruct302 := congrArg AuxStruct302.aux_decl_151 (funext fun α => isEmptyElim α)
      rw [hpi] at a2; rw [e0, mul_zero] at a1 a2 a3
      have hxy : (zmod_nnreal_aux_2 θ q' s.y).Y X = s.y.Y X := by
        apply dist_le_zero.mp
        have t1 := dist_triangle ((zmod_nnreal_aux_2 θ q' s.y).Y X)
          ((zmod_nnreal_aux_2 θ q' (AuxStruct302.aux_decl_151 fun α => (s.ζ α).toAuxStruct302)).Y X) ((AuxStruct302.aux_decl_151 fun α => (s.ζ α).toAuxStruct302).Y X)
        have t2 := dist_triangle ((zmod_nnreal_aux_2 θ q' s.y).Y X) ((AuxStruct302.aux_decl_151 fun α => (s.ζ α).toAuxStruct302).Y X) (s.y.Y X)
        rw [dist_comm ((AuxStruct302.aux_decl_151 fun α => (s.ζ α).toAuxStruct302).Y X)] at t2
        linarith
      rw [hxy]
      have hS1 : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith [hr.fld_2679])
      have hS0 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.fld_1307])
      have aux_sym_6035 : 0 ≤ h_step_27043 := le_trans (div_nonneg zero_le_one (by linarith [hr.fld_2679])) hr.fld_1423
      exact AuxNs207.aux_lem_32701 s.rat
        (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hS1))
        (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hS0))
        (le_add_of_nonneg_right (mul_nonneg (by norm_num) aux_sym_6035)) X hX
    have h_step_32069 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
    have h_step_42472 : 1 ≤ (Fintype.card σ : ℝ) * z := by nlinarith
    obtain ⟨hb1, hb2⟩ := aux_le_lem_8691 h_step_42472 h_step_32146 hr.fld_2679 hr.fld_1423 θ.coe_nonneg h_step_19380
    have h_step_45509 : 0 < S₁ := by linarith [hr.fld_2679]
    have aux_sym_6035 : 0 < h_step_27043 := lt_of_lt_of_le (by positivity) hr.fld_1423
    set s0 := √(2 * ((Fintype.card σ : ℝ) * z)) with hs0
    have h_step_23173 : 1 ≤ s0 := by
      rw [hs0, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have h_step_976 : s0 ≤ S₁ := by
      rw [hs0]
      calc √(2 * ((Fintype.card σ : ℝ) * z)) ≤ √(S₁ ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [hr.fld_2679])
        _ = S₁ := Real.sqrt_sq h_step_45509.le
    have hH : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) ≤ s0 ^ 2 := by
      have aux_sym_2439 : ∀ α, (q α : ℝ) ≠ 0 := fun α => (by linarith [aux_sym_1386 α] : (0 : ℝ) < q α).ne'
      have h_step_53183 : ∀ α, (q' α : ℝ) ≠ 0 := fun α => (by linarith [h_step_39069 α] : (0 : ℝ) < q' α).ne'
      rw [hs0, Real.sq_sqrt (by linarith),
        Real.log_mul (Finset.prod_ne_zero_iff.mpr fun α _ => aux_sym_2439 α)
          (Finset.prod_ne_zero_iff.mpr fun α _ => h_step_53183 α),
        Real.log_prod (fun α _ => aux_sym_2439 α), Real.log_prod (fun α _ => h_step_53183 α)]
      have e1 : ∑ α, Real.log (q α) ≤ ∑ _α : σ, z := Finset.sum_le_sum fun α _ => hz α
      have e2 : ∑ α, Real.log (q' α) ≤ ∑ _α : σ, z := Finset.sum_le_sum fun α _ =>
        (Real.log_le_log (by linarith [h_step_39069 α]) (h_step_22689 α)).trans (hz α)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at e1 e2; linarith
    have h_step_2492 : D ≤ S / 10 ^ 9 := by have := hr.fld_1307; linarith
    have aux_sym_8683 := AuxNs207.log_of_zmod_nnreal_lem_7 hr θ (by linarith [hr.fld_2679] : (θ : ℝ) ≤ S₁) q' h_step_23173 h_step_976 hH
      (by linarith : R ≤ S₁)
      (by linarith : R + 100 * ((θ : ℝ) + 2) * s0 * (1 + Real.log (s0 / h_step_27043)) + 10 ≤ S₁) h_step_2492 s.rat
    exact AuxNs207.aux_lem_32701 aux_sym_8683 (by linarith) le_rfl
      (by nlinarith [mul_le_mul_of_nonneg_right h_step_19380 aux_sym_6035.le])
  · intro X hX
    have a1 := aux_sym_7087.zmod_nnreal_aux_2 θ q' s.aux_sym_3679 X hX; have a2 := hn2 X hX
    rw [show (AuxStruct302.aux_decl_151 fun α => (cast (congrArg (ZmodDistLogStruct2 w sc (q α)) (h_step_18904 α)) (ζ' α)).toAuxStruct302) =
      AuxStruct302.aux_decl_151 fun α => (ζ' α).toAuxStruct302 from congrArg AuxStruct302.aux_decl_151 (funext fun α => eq_of_nnreal_lem_529 (h_step_18904 α) (ζ' α))] at a2
    have hsq : 0 ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
    have := dist_triangle ((zmod_nnreal_aux_2 θ q' s.y).Y X)
      ((zmod_nnreal_aux_2 θ q' (AuxStruct302.aux_decl_151 fun α => (s.ζ α).toAuxStruct302)).Y X) ((AuxStruct302.aux_decl_151 fun α => (ζ' α).toAuxStruct302).Y X)
    nlinarith [mul_le_mul_of_nonneg_right h_step_13672 hsq]
  · intro δ hA
    have hp : ∀ α m μ, aux_sym_9581 h η P α m μ ≤ 1 := by
      intro α j μ; simp only [aux_sym_9581, aux_sym_2427.aux_sym_3831]; split_ifs; exacts [(hP α).2.1 _ _, zero_le_one]
    have hA' := aux_sym_7357.log_of_zmod_nnreal_lem_10 hT hcard h_step_832 h_step_37396 h_step_25729 hp (fun α => (h_step_55426 α).1) h_step_51167 s.y
      (fun Q _ _ hl α => ⟨(hS _ (hP α)).1 (Q α) (hl α).1 (hl α).2,
        h_step_13910 _ (of_nnreal_lem_103 θ) α (Q α) (hl α).1 (hl α).2,
        h_step_13910 _ (of_nnreal_lem_362 θ) α (Q α) (hl α).1 (hl α).2,
        h_step_13910 _ nnreal_lem_10 α (Q α) (hl α).1 (hl α).2,
        h_step_13910 _ (nnreal_lem_47 (of_nnreal_lem_103 θ)) α (Q α) (hl α).1 (hl α).2,
        h_step_13910 _ (nnreal_lem_47 (of_nnreal_lem_362 θ)) α (Q α) (hl α).1 (hl α).2⟩)
      (fun α => aux_sym_935 _ (of_nnreal_lem_362 θ) α (q' α) (h_step_21401 α) (h_step_30448 α)) hA
    have heq : aux_sym_9581 h η (nnrealDef_87 θ P) = fun α m μ => min (aux_sym_9581 h η P α m μ) θ := funext h_step_18904
    have h_step_1806 : aux_sym_7357.aux_decl_302 sc 4 ≤ o₁ sc := by
      unfold o₁ aux_sym_7357.aux_decl_302; exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    rw [heq]
    intro Q _ hQ' hl J
    exact AuxNs207.aux_lem_29511 (hA' Q hQ' hl J)
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

end aux_sym_10207.aux_sym_5838
