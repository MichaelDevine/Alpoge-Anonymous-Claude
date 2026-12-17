module

public import Proofs.Measure.MeasureZmodNnreal19
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureExpLogEq4
public import Proofs.Measure.MeasureDistLogLe10
public import Proofs.Measure.MeasureZmodLogLe3
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasureDistNnreal4
public import Proofs.ZMod.ZmodExpLogLe3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.ZmodExpNs

theorem aux_le_lem_8888 {sc : AuxStruct286} (hT : aux_sym_7357.auxDef_12108 sc) : 3 * aux_sym_7357.aux_decl_302 sc 4 ≤ aux_sym_7357.aux_decl_302 sc 5 := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  set x := sc.T ^ ((2 : ℝ) / 243) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx3 : 3 ≤ x := by
    have hx2 : x ^ (243 : ℕ) = sc.T ^ (2 : ℕ) := by
      rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]; norm_num
    by_contra h_step_14694
    have hlt : x < 3 := lt_of_not_ge h_step_14694
    have h1 : x ^ (243 : ℕ) < 3 ^ (243 : ℕ) := pow_lt_pow_left₀ hlt hx0 (by norm_num)
    have h2 : sc.T ≤ sc.T ^ (2 : ℕ) := le_self_pow₀ aux_sym_9572 (by norm_num)
    have h3 : (3 : ℝ) ^ (243 : ℕ) ≤ 10 ^ 5000 :=
      calc (3 : ℝ) ^ (243 : ℕ) ≤ 10 ^ (243 : ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h5 : sc.T ^ (2 : ℕ) < sc.T ^ (2 : ℕ) :=
      calc sc.T ^ (2 : ℕ) = x ^ (243 : ℕ) := hx2.symm
        _ < 3 ^ (243 : ℕ) := h1
        _ ≤ 10 ^ 5000 := h3
        _ ≤ sc.T := hT.1
        _ ≤ sc.T ^ (2 : ℕ) := h2
    exact lt_irrefl _ h5
  have aux_sym_6595 : aux_sym_7357.aux_decl_302 sc 5 = x * aux_sym_7357.aux_decl_302 sc 4 := by
    unfold aux_sym_7357.aux_decl_302
    rw [hx, ← Real.rpow_add aux_sym_4786]
    norm_num
  have h4 : 0 ≤ aux_sym_7357.aux_decl_302 sc 4 := by unfold aux_sym_7357.aux_decl_302; positivity
  rw [aux_sym_6595]
  nlinarith

theorem log_sqrt_le_lem_92 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → aux_sym_2427} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ h_step_27043 : ℝ}
    (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
    aux_sym_7357.auxDef_12108 sc → sc.e ≤ (sc.T ^ c)⁻¹ → AuxNs2680 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).AuxNs149 m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → AuxNs207.AuxStruct74 S S₁ h_step_27043 → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    θ ≤ 1 → (∀ α, q' α ∣ q α ∧ (q' α : ℝ) * sc.T ^ c ≤ q α ∧ zc ≤ Real.log (q' α)) → 1 ≤ Fintype.card σ → 0 ≤ zc →
    ∀ s : AuxStruct23 w sc h η P q D R o ε,
      ∃ s' : AuxStruct23 w sc h η (nnrealDef_34 θ P) q (D + S₁ ^ 6 * Real.log S) (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁)
          (o + 5 * h_step_27043) (ε + o₁ sc),
        s'.y = aux_sym_1960 θ s.y ∧ ∀ δ : ℝ, aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η P) s.y lo U δ →
          aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η (nnrealDef_34 θ P)) s'.y lo (U - 10 * Real.log sc.T) (δ + o₁ sc) := by
  obtain ⟨cc, hcc⟩ := aux_sym_7357.log_nnreal_le_lem_50
  obtain ⟨aux_sym_741, hca⟩ := aux_sym_7357.zmod_log_le_lem_6
  refine ⟨max cc aux_sym_741, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ h_step_27043 θ q' _ hT _ hsup h_step_19603 aux_sym_1439 hqz aux_sym_10234 h_step_12873
    h_step_4520 hRS aux_sym_3059 h_step_48966 h_step_51167 h_step_15378 h_step_15469 hU hθ hq' hM1 h_step_55400 s
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have aux_sym_10464 : (2 : ℝ) ≤ sc.T :=
    le_trans (by norm_num) (le_trans (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0)) hT.1)
  have h_step_8625 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have h_step_34751 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) aux_sym_10464
  have h_step_17555 : ∀ n : ℕ, (1 : ℝ) ≤ sc.T ^ n := fun n => one_le_pow₀ aux_sym_9572
  have hpos : ∀ (n : ℕ) [NeZero n], (0 : ℝ) < n := fun n _ => by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h_step_12118 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hM1
  have h_step_39000 : ((cc : ℕ) : ℝ) ≤ ((max cc aux_sym_741 : ℕ) : ℝ) := by exact_mod_cast le_max_left cc aux_sym_741
  have h_step_14882 : ((aux_sym_741 : ℕ) : ℝ) ≤ ((max cc aux_sym_741 : ℕ) : ℝ) := by exact_mod_cast le_max_right cc aux_sym_741
  have eL : (((max cc aux_sym_741 : ℕ) : ℝ) + 30) * Real.log sc.T = ((max cc aux_sym_741 : ℕ) : ℝ) * Real.log sc.T + 30 * Real.log sc.T := by ring
  have h_step_49257 : 0 ≤ ((max cc aux_sym_741 : ℕ) : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) h_step_8625
  have h_step_46570 : lo + 30 * Real.log sc.T ≤ U := by linarith
  have h_step_5536 : lo + ((aux_sym_741 : ℕ) + 30) * Real.log sc.T ≤ U := by
    have := mul_le_mul_of_nonneg_right (add_le_add_right h_step_14882 30) h_step_8625
    linarith
  have h_step_47580 : ((aux_sym_741 : ℝ) + 30) * Real.log sc.T ≤ U := by linarith
  have h_step_13799 : ∀ α, (q' α : ℝ) * sc.T ^ cc ≤ q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 (le_max_left cc aux_sym_741)) (Nat.cast_nonneg _)) (hq' α).2.1
  have h_step_52940 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (by linarith) aux_sym_10234) h_step_12873
  have hlq : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [h_step_51167 α]
  have h_step_22689 : ∀ α, (q' α : ℝ) ≤ q α := fun α =>
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (h_step_17555 cc)) (h_step_13799 α)
  have h_step_12648 : ∀ α, Real.log (q' α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (hpos (q' α)) (h_step_22689 α)).trans (hlq α)
  have h_step_46458 : ∀ α, (nnrealDef_34 θ P α).AuxNs149 m k₀ k₁ := of_nnreal_lem_263 θ h_step_19603
  have h_step_17171 : ∀ α, (nnrealDef_87 θ P α).AuxNs149 m k₀ k₁ := fun α => of_nnreal_lem_382 θ (h_step_19603 α)
  have h_step_23388 : ∀ α, aux_sym_2427.AuxNs149 (fun j k => (1 / 2 : ℝ≥0) * (P α j k + min (P α j k) θ)) m k₀ k₁ :=
    fun α => nnreal_lem_20 θ (h_step_19603 α)
  have h_step_33980 : ∀ α, (nnrealDef_34 θ P α).aux_sym_3831 h η = fun j μ => (P α).aux_sym_3831 h η j μ - θ := fun α =>
    eq_of_nnreal_lem_530 (P α) h η θ
  have h_step_19071 : ∀ α, (nnrealDef_87 θ P α).aux_sym_3831 h η = fun j μ => min ((P α).aux_sym_3831 h η j μ) θ := fun α =>
    eq_of_nnreal_lem_362 (P α) h η θ
  have h_step_4025 := fun α => nnreal_lem_54 (P α) h η θ
  have h_step_33686 : ∀ α, ∃ ζ : ZmodDistLogStruct2 w sc (q α) ((nnrealDef_34 θ P α).aux_sym_3831 h η), aux_sym_7357.ZmodNnrealStruct ζ := fun α =>
    (hsup _ (h_step_46458 α)).2 (q α) (aux_sym_1439 α) (hlq α)
  choose h_step_37653 h_step_27554 using h_step_33686
  have h_step_34798 : ∀ α, aux_sym_7087 (aux_sym_1960 θ (s.ζ α).toAuxStruct302) (h_step_37653 α).toAuxStruct302 (aux_sym_7357.aux_decl_302 sc 4) := by
    intro α
    have aux_sym_1386 : (1 : ℝ) ≤ q α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q α))
    have hx1 : (1 : ℝ) ≤ (q α : ℝ) * sc.T ^ 10 := one_le_mul_of_one_le_of_one_le aux_sym_1386 (h_step_17555 10)
    obtain ⟨Q, h_step_17208, hQx, h_step_18382, h_step_7095⟩ := log_le_lem_510 (lo := lo) hx1
    have : NeZero Q := ⟨h_step_17208.ne'⟩
    have h_step_37700 : (0 : ℝ) < Q := by exact_mod_cast h_step_17208
    have hx2 : (1 : ℝ) ≤ (Q : ℝ) * sc.T ^ 10 :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast h_step_17208) (h_step_17555 10)
    obtain ⟨Q₂, h_step_11263, h_step_24595, h_step_50756, h_step_375⟩ := log_le_lem_510 (lo := lo) hx2
    have : NeZero Q₂ := ⟨h_step_11263.ne'⟩
    have h_step_34870 : Real.log ((q α : ℝ) * sc.T ^ 10) = Real.log (q α) + 10 * Real.log sc.T := by
      rw [Real.log_mul (hpos (q α)).ne' (pow_pos aux_sym_4786 10).ne', Real.log_pow]; push_cast; ring
    have h_step_9103 : Real.log ((Q : ℝ) * sc.T ^ 10) = Real.log Q + 10 * Real.log sc.T := by
      rw [Real.log_mul h_step_37700.ne' (pow_pos aux_sym_4786 10).ne', Real.log_pow]; push_cast; ring
    rw [h_step_34870] at h_step_7095
    rw [h_step_9103] at h_step_375
    have h_step_16223 : Real.log Q ≤ U - 19 * Real.log sc.T := by
      have hm : max (Real.log (q α) + 10 * Real.log sc.T) lo ≤ U - 20 * Real.log sc.T :=
        max_le (by linarith [h_step_51167 α]) (by linarith)
      linarith
    have h_step_52452 : Real.log Q ≤ U + 30 * Real.log sc.T := by linarith
    have h_step_42059 : Real.log Q₂ ≤ U + 30 * Real.log sc.T := by
      have hm : max (Real.log Q + 10 * Real.log sc.T) lo ≤ U + 20 * Real.log sc.T :=
        max_le (by linarith) (by linarith)
      linarith
    have h_step_6634 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := h_step_52452.trans hU
    have h_step_44939 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := h_step_42059.trans hU
    have fa : Nonempty (w.AuxNs3805 sc Q ((P α).aux_sym_3831 h η)) := (hsup _ (h_step_19603 α)).1 Q h_step_18382 h_step_52452
    have aux_sym_4243 : Nonempty (w.AuxNs3805 sc Q fun j μ => min ((P α).aux_sym_3831 h η j μ) θ) := by
      rw [← h_step_19071 α]; exact (hsup _ (h_step_17171 α)).1 Q h_step_18382 h_step_52452
    have fr : Nonempty (w.AuxNs3805 sc Q fun j μ => (P α).aux_sym_3831 h η j μ - θ) := by
      rw [← h_step_33980 α]; exact (hsup _ (h_step_46458 α)).1 Q h_step_18382 h_step_52452
    have aux_sym_3027 : Nonempty (w.AuxNs3805 sc Q₂ ((P α).aux_sym_3831 h η)) := (hsup _ (h_step_19603 α)).1 Q₂ h_step_50756 h_step_42059
    have aux_sym_5351 : Nonempty (w.AuxNs3805 sc Q₂ fun j μ => min ((P α).aux_sym_3831 h η j μ) θ) := by
      rw [← h_step_19071 α]; exact (hsup _ (h_step_17171 α)).1 Q₂ h_step_50756 h_step_42059
    have aux_sym_10434 : Nonempty (w.AuxNs3805 sc Q
        ((1 / 2 : ℝ≥0) • ((P α).aux_sym_3831 h η + fun j μ => min ((P α).aux_sym_3831 h η j μ) θ))) := by
      rw [← h_step_4025 α]; exact (hsup _ (h_step_23388 α)).1 Q h_step_18382 h_step_52452
    have ch : ∃ h_step_2587 : ZmodDistLogStruct2 w sc (q α)
        ((1 / 2 : ℝ≥0) • ((P α).aux_sym_3831 h η + fun j μ => min ((P α).aux_sym_3831 h η j μ) θ)), aux_sym_7357.ZmodNnrealStruct h_step_2587 := by
      rw [← h_step_4025 α]; exact (hsup _ (h_step_23388 α)).2 (q α) (aux_sym_1439 α) (hlq α)
    have aux_sym_8320 : ∃ ζ' : ZmodDistLogStruct2 w sc (q' α) (fun j μ => min ((P α).aux_sym_3831 h η j μ) θ), aux_sym_7357.ZmodNnrealStruct ζ' := by
      rw [← h_step_19071 α]; exact (hsup _ (h_step_17171 α)).2 (q' α) (hq' α).2.2 (h_step_12648 α)
    obtain ⟨h_step_8617, h_step_30632⟩ : ∃ h_step_8617 : ZmodDistLogStruct2 w sc (q α) (fun j μ => min ((P α).aux_sym_3831 h η j μ) θ), aux_sym_7357.ZmodNnrealStruct h_step_8617 := by
      rw [← h_step_19071 α]; exact (hsup _ (h_step_17171 α)).2 (q α) (aux_sym_1439 α) (hlq α)
    have key : ∀ (b : ℕ → ℝ → ℝ≥0), (fun j μ => (P α).aux_sym_3831 h η j μ - θ) = b →
        ∀ h_step_44586 : ZmodDistLogStruct2 w sc (q α) b, aux_sym_7357.ZmodNnrealStruct h_step_44586 →
          aux_sym_7087 (aux_sym_1960 θ (s.ζ α).toAuxStruct302) h_step_44586.toAuxStruct302 (aux_sym_7357.aux_decl_302 sc 4) := by
      intro b hb h_step_44586 h_step_25168
      subst hb
      exact hcc (w := w) (sc := sc) (q := q α) (q' := q' α) (Q := Q) (a := (P α).aux_sym_3831 h η) (θ := θ)
        hT hθ (hq' α).1 (h_step_13799 α) hQx h_step_6634 fa aux_sym_4243 fr aux_sym_8320 (Q₂ := Q₂) h_step_24595 h_step_44939 aux_sym_3027 aux_sym_5351 aux_sym_10434 ch
        (s.good α) h_step_30632 h_step_25168
    exact key _ (h_step_33980 α).symm (h_step_37653 α) (h_step_27554 α)
  have h_step_15648 : 0 < aux_sym_7357.aux_decl_302 sc 4 := by
    unfold aux_sym_7357.aux_decl_302; exact Real.rpow_pos_of_pos aux_sym_4786 _
  have h_step_54948 : Real.sqrt (∑ _α : σ, aux_sym_7357.aux_decl_302 sc 4 ^ 2) = aux_sym_7357.aux_decl_302 sc 4 * Real.sqrt (Fintype.card σ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq h_step_15648.le, mul_comm]
  have aux_sym_8282 : aux_sym_7357.aux_decl_302 sc 4 ≤ o₁ sc := by
    show aux_sym_7357.aux_decl_302 sc 4 ≤ aux_sym_7357.aux_decl_302 sc 5
    exact aux_le_lem_3757 aux_sym_9572 (by norm_num)
  have aux_sym_4030 : 3 * aux_sym_7357.aux_decl_302 sc 4 ≤ o₁ sc := aux_le_lem_8888 hT
  have h_step_42453 : aux_sym_7087 (aux_sym_1960 θ s.y) (AuxStruct302.aux_decl_151 fun α => (h_step_37653 α).toAuxStruct302)
      ((ε + o₁ sc) * Real.sqrt (Fintype.card σ)) := by
    intro X hX
    have h1 := aux_sym_7087.aux_sym_1960 θ s.aux_sym_3679 X hX
    have h2 : dist ((aux_sym_1960 θ (AuxStruct302.aux_decl_151 fun α => (s.ζ α).toAuxStruct302)).Y X) ((AuxStruct302.aux_decl_151 fun α => (h_step_37653 α).toAuxStruct302).Y X) ≤
        aux_sym_7357.aux_decl_302 sc 4 * Real.sqrt (Fintype.card σ) := by
      rw [eq_of_nnreal_lem_236 θ (fun α => (s.ζ α).toAuxStruct302) X hX, ← h_step_54948]
      exact (aux_sym_7087.aux_decl_151 (e := fun _ => aux_sym_7357.aux_decl_302 sc 4) fun α => h_step_34798 α) X hX
    have h3 := dist_triangle ((aux_sym_1960 θ s.y).Y X) ((aux_sym_1960 θ (AuxStruct302.aux_decl_151 fun α => (s.ζ α).toAuxStruct302)).Y X)
      ((AuxStruct302.aux_decl_151 fun α => (h_step_37653 α).toAuxStruct302).Y X)
    have h4 : aux_sym_7357.aux_decl_302 sc 4 * Real.sqrt (Fintype.card σ) ≤ o₁ sc * Real.sqrt (Fintype.card σ) :=
      mul_le_mul_of_nonneg_right aux_sym_8282 (Real.sqrt_nonneg _)
    have e : (ε + o₁ sc) * Real.sqrt (Fintype.card σ) =
        ε * Real.sqrt (Fintype.card σ) + o₁ sc * Real.sqrt (Fintype.card σ) := by ring
    rw [e]
    linarith
  have h_step_2315 : 1 ≤ (Fintype.card σ : ℝ) * z := one_le_mul_of_one_le_of_one_le h_step_12118 aux_sym_10234
  have h_step_37343 : 1 ≤ Real.sqrt (Fintype.card σ * z) := Real.one_le_sqrt.mpr h_step_2315
  have h_step_2389 : Real.sqrt (Fintype.card σ * z) ^ 2 = Fintype.card σ * z := Real.sq_sqrt (by linarith)
  have h_step_37056 : Real.sqrt (Fintype.card σ * z) ≤ S₁ := by nlinarith
  have hH : Real.log (Fintype.card (Box q)) ≤ Real.sqrt (Fintype.card σ * z) ^ 2 := by
    rw [h_step_2389]; exact log_card_le_lem_48 hqz
  have hS₁ := h_step_4520.fld_2679
  have aux_sym_6035 : 0 < h_step_27043 := lt_of_lt_of_le (by positivity) h_step_4520.fld_1423
  have h_step_37396 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  have h_step_29691 := log_le_lem_777 hS₁ h_step_4520.fld_1423 h_step_4520.fld_2776 h_step_37343 h_step_37056 h_step_37396
  have h_step_40367 := log_le_lem_105 hS₁ (by linarith) (le_of_eq_of_le h_step_2389 aux_sym_3059)
  have hR : R ≤ S₁ := by linarith
  have hR' : R + 20 * θ * Real.sqrt (Fintype.card σ * z) * (1 + Real.log (Real.sqrt (Fintype.card σ * z) / h_step_27043)) + 1
      ≤ S₁ := by linarith
  have hD : D ≤ S / 10 ^ 9 := by linarith [h_step_4520.fld_1307]
  have aux_sym_8683 := log_of_nnreal_card_lem_2 h_step_4520 θ (h_step_37396.trans (by linarith)) h_step_37343 h_step_37056 hH hR hR' hD s.rat
  have h_step_32952 : AuxNs243 (aux_sym_1960 θ s.y) (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁)
      (D + S₁ ^ 6 * Real.log S) (o + 5 * h_step_27043) :=
    aux_lem_32701 aux_sym_8683 (by linarith) le_rfl (by nlinarith)
  have h_step_51525 : ∀ (Q' : σ → ℕ) [∀ α, NeZero (Q' α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q' α) →
      (∀ α, lo ≤ Real.log (Q' α) ∧ Real.log (Q' α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.AuxNs3805 sc (Q' α) (aux_sym_9581 h η P α)) ∧
        Nonempty (w.AuxNs3805 sc (Q' α) (fun m μ => min (aux_sym_9581 h η P α m μ) θ)) ∧
        Nonempty (w.AuxNs3805 sc (Q' α) (fun m μ => aux_sym_9581 h η P α m μ - θ)) ∧
        Nonempty (w.AuxNs3805 sc (Q' α) ((1 / 2 : ℝ≥0) • (aux_sym_9581 h η P α + fun m μ => min (aux_sym_9581 h η P α m μ) θ))) := by
    intro Q' _ _ hQ' α
    have h1 := (hQ' α).1
    have h2 := (hQ' α).2
    show Nonempty (w.AuxNs3805 sc (Q' α) ((P α).aux_sym_3831 h η)) ∧
      Nonempty (w.AuxNs3805 sc (Q' α) (fun m μ => min ((P α).aux_sym_3831 h η m μ) θ)) ∧
      Nonempty (w.AuxNs3805 sc (Q' α) (fun m μ => (P α).aux_sym_3831 h η m μ - θ)) ∧
      Nonempty (w.AuxNs3805 sc (Q' α) ((1 / 2 : ℝ≥0) • ((P α).aux_sym_3831 h η + fun m μ => min ((P α).aux_sym_3831 h η m μ) θ)))
    refine ⟨(hsup _ (h_step_19603 α)).1 (Q' α) h1 h2, ?_, ?_, ?_⟩
    · rw [← h_step_19071 α]; exact (hsup _ (h_step_17171 α)).1 (Q' α) h1 h2
    · rw [← h_step_33980 α]; exact (hsup _ (h_step_46458 α)).1 (Q' α) h1 h2
    · rw [← h_step_4025 α]; exact (hsup _ (h_step_23388 α)).1 (Q' α) h1 h2
  have hfc : ∀ (n : ℕ) [NeZero n], lo ≤ Real.log n → Real.log n ≤ U + 30 * Real.log sc.T →
      ∀ α, ∃ ζ : ZmodDistLogStruct2 w sc n (fun m μ => min (aux_sym_9581 h η P α m μ) θ), aux_sym_7357.ZmodNnrealStruct ζ := by
    intro n _ h1 h2 α
    show ∃ ζ : ZmodDistLogStruct2 w sc n (fun m μ => min ((P α).aux_sym_3831 h η m μ) θ), aux_sym_7357.ZmodNnrealStruct ζ
    rw [← h_step_19071 α]
    exact (hsup _ (h_step_17171 α)).2 n (h_step_15469.trans h1) h2
  have h_step_36610 : (fun α j μ => aux_sym_9581 h η P α j μ - θ) = aux_sym_9581 h η (nnrealDef_34 θ P) := by
    funext α
    exact (h_step_33980 α).symm
  have h_step_40959 : ∀ δ : ℝ, aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η P) s.y lo U δ →
      aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η (nnrealDef_34 θ P)) (aux_sym_1960 θ s.y) lo (U - 10 * Real.log sc.T) (δ + o₁ sc) := by
    intro δ hδ
    have h1 := hca (w := w) (sc := sc) (σ := σ) (q := q) (p := aux_sym_9581 h η P) (lo := lo) (U := U) (δ := δ) (θ := θ)
      hT h_step_52940 hU hθ h_step_5536 h_step_47580 s.y h_step_51525 hfc hδ
    rw [h_step_36610] at h1
    exact of_nnreal_lem_6 le_rfl (by linarith) h1
  exact ⟨{ ζ := h_step_37653, good := h_step_27554, y := aux_sym_1960 θ s.y, rat := h_step_32952, aux_sym_3679 := h_step_42453 }, rfl, h_step_40959⟩

end aux_sym_10207.aux_sym_5838
