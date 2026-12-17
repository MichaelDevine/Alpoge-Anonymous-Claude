module

public import Proofs.Measure.MeasureZmodNnreal19
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureZmodLog9
import Proofs.Measure.MeasureZmodDist39
import Proofs.Measure.MeasureDistSqrt2
import Proofs.Measure.MeasureFilterDistEqZero3
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Measure.MeasureNnrealFinsetEq2
import Proofs.Measure.MeasureZmodExpLe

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

private theorem eq_of_nnreal_lem_529 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {n : ℕ} [NeZero n] {a b : ℕ → ℝ → ℝ≥0}
    (e : a = b) (ζ : ZmodDistLogStruct2 w sc n a) : (cast (congrArg (ZmodDistLogStruct2 w sc n) e) ζ).toAuxStruct302 = ζ.toAuxStruct302 := by
  subst e; rfl

private theorem of_nnreal_lem_125 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {n : ℕ} [NeZero n] {a b : ℕ → ℝ → ℝ≥0}
    (e : a = b) (ζ : ZmodDistLogStruct2 w sc n a) (hζ : aux_sym_7357.ZmodNnrealStruct ζ) :
    aux_sym_7357.ZmodNnrealStruct (cast (congrArg (ZmodDistLogStruct2 w sc n) e) ζ) := by
  subst e; exact hζ

private theorem zmod_lem_28 {w : aux_sym_9833.AuxNs1686} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (F : ∀ s : σ ⊕ σ, AuxStruct302 w (ZMod (Sum.elim q q' s)))
    (X : aux_sym_1797 → ∀ s : σ ⊕ σ, ZMod (Sum.elim q q' s)) (hX : AuxNs2909 X) :
    (aux_sym_254 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (aux_sym_1256.aux_lem_18682 _)
      (AuxStruct302.box (AuxStruct302.aux_decl_151 fun α => F (Sum.inl α)) (AuxStruct302.aux_decl_151 fun α => F (Sum.inr α)))).Y X =
        (AuxStruct302.aux_decl_151 F).Y X := by
  obtain ⟨aux_sym_5944, h_step_23585⟩ := aux_iff_lem_1763.1 (show AuxNs2909 fun ω s => X ω s from hX)
  have h_step_14239 : ∀ s, AuxNs3846 ((F s).Y fun o => X o s) ∧ aux_sym_34 (fun o => X o s) ((F s).Y fun o => X o s) :=
    fun s => ⟨aux_lem_25551 w.A.prod ((F s).mean _ (aux_sym_5944 s)), (F s).fix _ (aux_sym_5944 s)⟩
  obtain ⟨K, hK, hxK, -⟩ := aux_mem_lem_1470 h_step_23585 h_step_14239
  exact (finset_eq_lem_92 hK hxK).symm

theorem log_sqrt_le_lem_32 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → aux_sym_2427} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ h_step_27043 : ℝ}
    (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
    aux_sym_7357.auxDef_12108 sc → sc.e ≤ (sc.T ^ c)⁻¹ → AuxNs2680 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).AuxNs149 m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → AuxNs207.AuxStruct74 S S₁ h_step_27043 → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (sc.T)⁻¹ ≤ θ → θ ≤ 1 → (∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) → (∀ α, zc ≤ Real.log (q' α)) → 1 ≤ Fintype.card σ →
    R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁ →
    ∀ s : AuxStruct23 w sc h η P q D R o ε,
      ∃ s' : AuxStruct23 w sc h η (Sum.elim (nnrealDef_87 θ P) (nnrealDef_34 θ P)) (Sum.elim q q')
          (D + 20 * S₁ ^ 6 * Real.log S) (R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁)
          (o + 30 * h_step_27043) (ε + o₁ sc),
        s'.y = aux_sym_7357.auxDef_6047 θ q' s.y ∧ ∀ δ : ℝ, aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η P) s.y lo U δ →
          aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η (Sum.elim (nnrealDef_87 θ P) (nnrealDef_34 θ P))) s'.y lo (U - 10 * Real.log sc.T)
            (δ + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ h_step_27043 θ q' _ hT _ hS hP aux_sym_1439 hz aux_sym_10234 hcz hr hR
    h_step_32146 hD h_step_51167 h_step_54627 _ h_step_832 h_step_25729 h_step_37396 h_step_55426 h_step_21401 hσ1 hRS s
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have aux_sym_9572 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h_step_8625 : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le aux_sym_4786]
    have := Real.exp_one_lt_d9
    have h_step_42554 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
    have h_step_42131 : (10 : ℝ) ≤ sc.T := h_step_42554.trans hT.1
    linarith
  have hlo : lo + 30 * Real.log sc.T ≤ U := by have := h_step_54627; push_cast at this; linarith
  have h_step_19380 : (θ : ℝ) ≤ 1 := by exact_mod_cast h_step_37396
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (by positivity) aux_sym_10234) hcz
  have aux_sym_1386 : ∀ α, (1 : ℝ) ≤ q α := fun α => by exact_mod_cast NeZero.one_le
  have h_step_39069 : ∀ α, (1 : ℝ) ≤ q' α := fun α => by exact_mod_cast NeZero.one_le
  have h_step_7959 : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [h_step_51167 α]
  have h_step_22689 : ∀ α, (q' α : ℝ) ≤ q α := fun α => by
    have h4 : 1 ≤ sc.T ^ 4 := one_le_pow₀ aux_sym_9572
    have := h_step_55426 α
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
  have aux_sym_7610 : ∀ α, ∃ ζ : ZmodDistLogStruct2 w sc (q α) ((nnrealDef_87 θ P α).aux_sym_3831 h η), aux_sym_7357.ZmodNnrealStruct ζ :=
    fun α => (hS _ (of_nnreal_lem_152 (of_nnreal_lem_103 θ) (hP α))).2 (q α) (aux_sym_1439 α) (h_step_7959 α)
  have hcc : ∀ α, ∃ ζ : ZmodDistLogStruct2 w sc (q' α) ((nnrealDef_34 θ P α).aux_sym_3831 h η), aux_sym_7357.ZmodNnrealStruct ζ :=
    fun α => (hS _ (of_nnreal_lem_152 (of_nnreal_lem_362 θ) (hP α))).2 (q' α) (h_step_21401 α) (h_step_30448 α)
  choose h_step_49150 h_step_6966 using aux_sym_7610
  choose h_step_38300 h_step_42071 using hcc
  have h_step_18904 : ∀ α, (nnrealDef_87 θ P α).aux_sym_3831 h η = fun j μ => min ((P α).aux_sym_3831 h η j μ) θ :=
    fun α => eq_of_nnreal_lem_467 (f := fun x => min x θ) (by simp) (P α) h η
  have h_step_27236 : ∀ α, (nnrealDef_34 θ P α).aux_sym_3831 h η = fun j μ => (P α).aux_sym_3831 h η j μ - θ :=
    fun α => eq_of_nnreal_lem_467 (f := fun x => x - θ) (by simp) (P α) h η
  let h_step_40858 : ∀ s : σ ⊕ σ, ZmodDistLogStruct2 w sc (Sum.elim q q' s) ((Sum.elim (nnrealDef_87 θ P) (nnrealDef_34 θ P) s).aux_sym_3831 h η) :=
    fun s => Sum.rec (motive := fun s =>
      ZmodDistLogStruct2 w sc (Sum.elim q q' s) ((Sum.elim (nnrealDef_87 θ P) (nnrealDef_34 θ P) s).aux_sym_3831 h η)) h_step_49150 h_step_38300 s
  have h_step_40534 : ∀ s, aux_sym_7357.ZmodNnrealStruct (h_step_40858 s) := fun s =>
    Sum.rec (motive := fun s => aux_sym_7357.ZmodNnrealStruct (h_step_40858 s)) h_step_6966 h_step_42071 s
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
    rw [h_step_23377]
    have := log_le_lem_262 (x := M α + 10 * Real.log sc.T + 1) (by linarith [aux_sym_7333 α])
    linarith
  have h_step_18382 : ∀ α, lo ≤ Real.log (aux_sym_6353 α) := fun α => (h_step_52204 α).trans (h_step_36827 α)
  have h_step_6071 : ∀ α, Real.log (aux_sym_6353 α) ≤ U + 30 * Real.log sc.T := fun α => by
    linarith [h_step_52235 α, hMU α]
  have h_step_50756 : ∀ α, lo ≤ Real.log (h_step_5057 α) := fun α => by linarith [h_step_52204 α, h_step_22900 α]
  have h_step_52998 : ∀ α, Real.log (h_step_5057 α) ≤ U + 30 * Real.log sc.T := fun α => by
    linarith [h_step_46124 α, hMU α]
  have h_step_1806 : aux_sym_7357.auxDef_10536 sc ≤ o₁ sc := by
    unfold aux_sym_7357.auxDef_10536 o₁ aux_sym_7357.aux_decl_302; exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have ho₁ : 0 ≤ o₁ sc := by unfold o₁ aux_sym_7357.aux_decl_302; positivity
  choose h_step_33576 h_step_38405 using fun α => aux_sym_935 _ (of_nnreal_lem_362 θ) α (q α) (aux_sym_1439 α) (h_step_7959 α)
  choose h_step_39718 h_step_22581 using fun α => aux_sym_935 _ nnreal_lem_10 α (q α) (aux_sym_1439 α) (h_step_7959 α)
  choose h_step_14729 h_step_43173 using fun α =>
    aux_sym_935 _ (nnreal_lem_47 (of_nnreal_lem_103 θ)) α (q α) (aux_sym_1439 α) (h_step_7959 α)
  choose h_step_43552 h_step_45621 using fun α =>
    aux_sym_935 _ (nnreal_lem_47 (of_nnreal_lem_362 θ)) α (q α) (aux_sym_1439 α) (h_step_7959 α)
  have hn2 := aux_sym_7357.log_nnreal_le_lem_13 (q := q) (q' := q') (Q := aux_sym_6353) h_step_25729 h_step_37396 hT hcard s.ζ
    (fun α => cast (congrArg (ZmodDistLogStruct2 w sc (q α)) (h_step_18904 α)) (h_step_49150 α))
    (fun α => cast (congrArg (ZmodDistLogStruct2 w sc (q' α)) (h_step_27236 α)) (h_step_38300 α)) h_step_33576 s.good
    (fun α => of_nnreal_lem_125 (h_step_18904 α) (h_step_49150 α) (h_step_6966 α)) (fun α => of_nnreal_lem_125 (h_step_27236 α) (h_step_38300 α) (h_step_42071 α)) h_step_38405
    h_step_39718 h_step_14729 h_step_43552 h_step_22581 h_step_43173 h_step_45621 h_step_55426 hQ (fun α => (h_step_6071 α).trans h_step_832)
    (fun α => ⟨(hS _ (hP α)).1 (aux_sym_6353 α) (h_step_18382 α) (h_step_6071 α),
      h_step_13910 _ (of_nnreal_lem_103 θ) α (aux_sym_6353 α) (h_step_18382 α) (h_step_6071 α),
      h_step_13910 _ (of_nnreal_lem_362 θ) α (aux_sym_6353 α) (h_step_18382 α) (h_step_6071 α)⟩)
    (fun α => ⟨h_step_13910 _ nnreal_lem_10 α (aux_sym_6353 α) (h_step_18382 α) (h_step_6071 α),
      h_step_13910 _ (nnreal_lem_47 (of_nnreal_lem_103 θ)) α (aux_sym_6353 α) (h_step_18382 α) (h_step_6071 α),
      h_step_13910 _ (nnreal_lem_47 (of_nnreal_lem_362 θ)) α (aux_sym_6353 α) (h_step_18382 α) (h_step_6071 α)⟩)
    h_step_5057 hQ₂ (fun α => (h_step_52998 α).trans h_step_832)
    (fun α => h_step_13910 _ (of_nnreal_lem_103 θ) α (h_step_5057 α) (h_step_50756 α) (h_step_52998 α))
  rw [show (AuxStruct302.aux_decl_151 fun α => (cast (congrArg (ZmodDistLogStruct2 w sc (q α)) (h_step_18904 α)) (h_step_49150 α)).toAuxStruct302) =
      AuxStruct302.aux_decl_151 fun α => (h_step_49150 α).toAuxStruct302 from congrArg AuxStruct302.aux_decl_151 (funext fun α => eq_of_nnreal_lem_529 (h_step_18904 α) (h_step_49150 α)),
    show (AuxStruct302.aux_decl_151 fun α => (cast (congrArg (ZmodDistLogStruct2 w sc (q' α)) (h_step_27236 α)) (h_step_38300 α)).toAuxStruct302) =
      AuxStruct302.aux_decl_151 fun α => (h_step_38300 α).toAuxStruct302 from congrArg AuxStruct302.aux_decl_151 (funext fun α => eq_of_nnreal_lem_529 (h_step_27236 α) (h_step_38300 α))] at hn2
  have aux_sym_514 : √(Fintype.card (σ ⊕ σ) : ℝ) = √2 * √(Fintype.card σ : ℝ) := by
    rw [Fintype.card_sum, Nat.cast_add, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
  have h_step_49918 : (1 : ℝ) ≤ √2 := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt (by norm_num)
  have h_step_42453 : aux_sym_7087 (aux_sym_7357.auxDef_6047 θ q' s.y) (AuxStruct302.aux_decl_151 fun s => (h_step_40858 s).toAuxStruct302)
      ((ε + o₁ sc) * √(Fintype.card (σ ⊕ σ) : ℝ)) := by
    intro X hX
    have heX : AuxNs2909 fun o => (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (X o) :=
      aux_lem_24513 (aux_sym_1256.aux_lem_18682 _) X hX
    have a1 := aux_sym_7357.aux_sym_7087.zmod_nnreal_aux θ (q' := q') s.aux_sym_3679 _ heX
    have a2 := hn2 _ heX
    rw [← zmod_lem_28 (q := q) (q' := q') (fun s => (h_step_40858 s).toAuxStruct302) X hX]
    change dist ((aux_sym_7357.zmod_nnreal_aux θ q' s.y).Y _)
      ((AuxStruct302.box (AuxStruct302.aux_decl_151 fun α => (h_step_49150 α).toAuxStruct302) (AuxStruct302.aux_decl_151 fun α => (h_step_38300 α).toAuxStruct302)).Y _) ≤ _
    refine (dist_triangle _ ((aux_sym_7357.zmod_nnreal_aux θ q' (AuxStruct302.aux_decl_151 fun α => (s.ζ α).toAuxStruct302)).Y
      fun o => (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (X o)) _).trans ?_
    have h_step_40268 : 0 ≤ ε * √(Fintype.card σ : ℝ) := le_trans dist_nonneg a1
    have aux_sym_9897 := Real.sqrt_nonneg (Fintype.card σ : ℝ)
    rw [aux_sym_514]
    nlinarith [mul_le_mul_of_nonneg_right h_step_1806 aux_sym_9897, mul_nonneg (sub_nonneg.2 h_step_49918) h_step_40268,
      mul_nonneg (sub_nonneg.2 h_step_49918) (mul_nonneg ho₁ aux_sym_9897)]
  refine ⟨⟨h_step_40858, h_step_40534, aux_sym_7357.auxDef_6047 θ q' s.y, ?_, h_step_42453⟩, rfl, ?_⟩
  · have : Nonempty σ := Fintype.card_pos_iff.1 hσ1
    exact AuxNs3428.log_sqrt_of_zmod_lem_4 hr h_step_37396 aux_sym_10234 hz h_step_22689 h_step_32146 hRS hD s.rat
  · intro δ hA
    have hp : ∀ α m μ, aux_sym_9581 h η P α m μ ≤ 1 := by
      intro α j μ; simp only [aux_sym_9581, aux_sym_2427.aux_sym_3831]; split_ifs; exacts [(hP α).2.1 _ _, zero_le_one]
    have hA' := aux_sym_7357.log_of_zmod_nnreal_lem hT hcard h_step_832 h_step_37396 h_step_25729 hp h_step_55426 h_step_51167 s.y
      (fun Q _ _ hl α => ⟨(hS _ (hP α)).1 (Q α) (hl α).1 (hl α).2,
        h_step_13910 _ (of_nnreal_lem_103 θ) α (Q α) (hl α).1 (hl α).2,
        h_step_13910 _ (of_nnreal_lem_362 θ) α (Q α) (hl α).1 (hl α).2,
        h_step_13910 _ nnreal_lem_10 α (Q α) (hl α).1 (hl α).2,
        h_step_13910 _ (nnreal_lem_47 (of_nnreal_lem_103 θ)) α (Q α) (hl α).1 (hl α).2,
        h_step_13910 _ (nnreal_lem_47 (of_nnreal_lem_362 θ)) α (Q α) (hl α).1 (hl α).2⟩)
      (fun α => aux_sym_935 _ (of_nnreal_lem_362 θ) α (q' α) (h_step_21401 α) (h_step_30448 α)) hA
    have heq : aux_sym_9581 h η (Sum.elim (nnrealDef_87 θ P) (nnrealDef_34 θ P)) =
        Sum.elim (fun α m μ => min (aux_sym_9581 h η P α m μ) θ) fun α m μ => aux_sym_9581 h η P α m μ - θ := by
      funext x
      cases x with
      | inl α => exact h_step_18904 α
      | inr α => exact h_step_27236 α
    have h_step_12180 : aux_sym_7357.aux_decl_302 sc 4 ≤ o₁ sc := by
      unfold o₁ aux_sym_7357.aux_decl_302; exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    rw [heq]
    intro Q _ hQ' hl J
    exact AuxNs207.aux_lem_29511 (hA' Q hQ' hl J)
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

end aux_sym_10207.aux_sym_5838
