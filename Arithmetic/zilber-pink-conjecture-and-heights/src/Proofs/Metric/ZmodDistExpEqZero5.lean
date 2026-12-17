module
public import Proofs.Measure.MeasurableExpNnreal2
public import Proofs.General.AuxLeLemmas199
public import Proofs.Metric.ZmodDistExpEqZero6
public import Proofs.Metric.DistLogNnrealLe22
public import Proofs.Metric.ZmodDistSqrtLe6
public import Proofs.Metric.ZmodDistLog15
public import Proofs.Finset.LogFinsetCardNonempty2
public import Proofs.ZMod.ZmodNnreal15
public import Proofs.Metric.ZmodDistLogLe17
public import Proofs.ZMod.ZmodLogSqrtLe5
public import Proofs.Finset.LogSqrtFinsetLe7
public import Proofs.Finset.LogFinsetCardLe28

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020

theorem exp_card_eq_zero_lem (hH : expNnrealDef_4) (hC : distLogSqrtDef_2) (hR : zmodDistExpDef) :
    ∃ c : ℕ, ∀ (w : AuxNs1686) (sc sc₁ : AuxStruct286) (g : aux_sym_6503),
      sc₁.n = 1 → sc₁.ω = sc.ω → sc₁.T = sc.T → sc₁.e = sc.e → sc₁.τ = sc.τ → sc₁.G = sc.G →
      sc₁.lo = sc.lo → sc₁.Y = sc.Y → AuxNs1240 c sc g →
    ∀ (q₀ : Nat.Primes), (q₀ : ℝ) ≤ sc.T →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (L : ℕ) (aux_sym_8806 : σ → AuxStruct14 g L) (iA aux_sym_6470 : σ → ℕ), g.K ≤ 2 * L →
      Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
      (∀ α, L ≤ iA α ∧ iA α ≤ aux_sym_6470 α ∧ aux_sym_6470 α ≤ g.K) →
      (∀ α i, iA α ≤ i → i < aux_sym_6470 α → (aux_sym_8806 α).aux_sym_8806 i = 1) → (∀ α i, aux_sym_6470 α ≤ i → (aux_sym_8806 α).aux_sym_8806 i = 0) →
      (∀ α, (aux_sym_8806 α).n ≤ sc.n) →
    ∀ (n' : σ → ℕ) (b k : ℕ) (z : ℝ), (∀ α, (aux_sym_8806 α).n ≤ n' α) → (∀ α, n' α + b ≤ k) →
      (g.β * sc.T) ^ c ≤ (q₀ : ℝ) ^ b → (∀ α, sc.Y * (g.β * sc.T) ^ c ≤ (q₀ : ℝ) ^ n' α) →
      k * Real.log q₀ ≤ z → z ≤ sc.T →
    ∀ (aux_sym_3147 : σ → ℕ) [∀ α, NeZero (aux_sym_3147 α)] (aux_sym_9753 : ℕ) [NeZero aux_sym_9753],
      (∀ α, aux_sym_3147 α = (q₀ : ℕ) ^ (n' α + b)) → aux_sym_9753 = (q₀ : ℕ) ^ k →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ aux_sym_9753 →
    ∀ (aux_sym_4873 : ∀ α, w.AuxNs3805 sc₁ (aux_sym_3147 α) (g.nnrealFinsetIndicatorDef_9 (iA α) (aux_sym_6470 α)))
      (JB : ∀ α, w.AuxNs3805 sc aux_sym_9753 ((aux_sym_8806 α).nnrealFinsetIndicatorDef (iA α))) (R aux_sym_2868 aux_sym_2374 ε : ℝ),
      w.AuxNs5885 aux_sym_4873 R aux_sym_2868 ε → w.AuxNs5885 JB R aux_sym_2374 ε → 1 ≤ R → R ^ c ≤ g.β → aux_sym_2868 ≤ sc.G → aux_sym_2374 ≤ sc.G →
      0 ≤ ε → ε ≤ 1 →
    ∀ (Ps : Finset Nat.Primes), (∀ P ∈ Ps, (P : ℝ) ≤ sc.T) →
    ∀ (s : σ → Nat.Primes → ℝ) (aux_sym_3442 : Nat.Primes → ℝ),
      (∀ α P, s α P = 0 ∨ g.β / sc.T ≤ s α P ∧ s α P ≤ g.β * sc.T) → (∀ α P, s α P ≤ aux_sym_3442 P) →
      (∀ P, 0 ≤ aux_sym_3442 P) →
      ∑ P ∈ Ps, Real.log P * ∑ α,
          ((g.aux_sym_4361 (iA α) (aux_sym_6470 α)).aux_sym_5421 (g.β * Real.exp (aux_sym_6470 α * g.η)) (s α P) P +
            ((aux_sym_8806 α).auxDef_13255 (iA α)).aux_sym_5421 (g.β * Real.exp (iA α * g.η)) (s α P) P - s α P * Real.log P) ≤
        aux_sym_2868 + aux_sym_2374 + Fintype.card σ * ∑ P ∈ Ps, Real.log P *
          (g.β / sc.T + 300 * ε * aux_sym_3442 P * Real.sqrt z + aux_sym_3442 P / sc.T) + Fintype.card σ * g.β := by
  obtain ⟨aux_sym_6769, h_step_23767⟩ := hC
  obtain ⟨cN, hName⟩ := zmod_dist_eq_zero_lem_4 hH hR
  obtain ⟨aux_sym_2016, h_step_292⟩ := aux_le_lem_4063 (aux_sym_6769 + 1) (by omega)
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℕ, c₀ = 200 * (aux_sym_6769 + 3) * (aux_sym_6769 + 3) := ⟨_, rfl⟩
  obtain ⟨c, h_step_26585, h_step_33191, h_step_5202, h_step_31936⟩ : ∃ c : ℕ, c₀ ≤ c ∧ 20 * aux_sym_6769 + 20 ≤ c ∧ aux_sym_2016 ≤ c ∧ cN ≤ c :=
    ⟨c₀ + aux_sym_2016 + cN + 20 * aux_sym_6769 + 20, by omega, by omega, by omega, by omega⟩
  refine ⟨c, ?_⟩
  intro w sc sc₁ g h1 hω hT he hτ hG hlo hY h_step_5876 q₀ hq₀ σ _ _ hσ L aux_sym_8806 iA aux_sym_6470 hK h_step_12244 h_step_2835 h_step_51384 h_step_39667 h_step_27759
    n' b k z hn' hk hb h_step_37733 h_step_49685 h_step_36618 aux_sym_3147 _ aux_sym_9753 _ h_step_290 h_step_40234 h_step_39481 aux_sym_4873 JB R aux_sym_2868 aux_sym_2374 ε h_step_13420 h_step_55255 hR1 h_step_28626 hDA h_step_35767 hε0 aux_sym_3785
    Ps hPs s aux_sym_3442 hs h_step_10875 h_step_15372
  rcases isEmpty_or_nonempty σ with h_step_44511 | h_step_20038
  ·
    have h_step_37854 := AuxNs5885.aux_sym_189 w h_step_13420
    have hB0 := AuxNs5885.aux_sym_189 w h_step_55255
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Finset.sum_const_zero, Fintype.card_eq_zero,
      Nat.cast_zero, zero_mul, add_zero]
    linarith
  have h_step_51065 : aux_sym_2016 ≤ c := by nlinarith
  have h_step_7475 : cN ≤ c := by nlinarith
  obtain ⟨sc', h_step_9435, h_step_44199, h_step_1206, h'Y, h'T, h_step_38168, h_step_34173, h_step_21635, h'e, h_step_37517, h_step_38085, h_step_22496, h_step_34413⟩ :=
    h_step_292 sc g (AuxNs1240.mono h_step_51065 h_step_5876)
  obtain ⟨aux_sym_1257, h_step_14302, h_step_28731, h_step_31457, h_step_11114, h_step_51843, h_step_3611, h_step_18008, h_step_50243, h_step_7913, h_step_16073, h_step_33056, h_step_445, h_step_13884⟩ :=
    h_step_292 sc₁ g (AuxNs1240.mono h_step_51065 (AuxNs1240.aux_lem_8318 h_step_5876 hω hT he hτ hlo hY))
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith only [sc.aux_sym_5686]
  have h_step_44204 : (1 : ℝ) ≤ sc'.T := by rw [h'T]; exact one_le_pow₀ aux_sym_9572
  have h_step_42502 : (1 : ℝ) ≤ aux_sym_1257.T := by rw [h_step_51843, hT]; exact one_le_pow₀ aux_sym_9572
  have hTT' : sc.T ≤ sc'.T := by rw [h'T]; exact le_self_pow₀ aux_sym_9572 (by norm_num)
  have h_step_16672 : sc₁.T ≤ aux_sym_1257.T := by rw [h_step_51843, hT]; exact le_self_pow₀ aux_sym_9572 (by norm_num)
  have hee' : sc.e ≤ sc'.e := le_trans (le_mul_of_one_le_left sc.aux_sym_1729.le (one_le_pow₀ h_step_44204)) h_step_37517
  have h_step_26485 : sc₁.e ≤ aux_sym_1257.e := le_trans (le_mul_of_one_le_left sc₁.aux_sym_1729.le (one_le_pow₀ h_step_42502)) h_step_16073
  have hGG' : sc.G ≤ sc'.G :=
    le_trans (le_mul_of_one_le_left (by linarith only [sc.aux_sym_5686, sc.aux_sym_10381]) (one_le_pow₀ h_step_44204)) h_step_38085
  have h_step_48395 : sc₁.G ≤ aux_sym_1257.G :=
    le_trans (le_mul_of_one_le_left (by linarith only [sc₁.aux_sym_5686, sc₁.aux_sym_10381]) (one_le_pow₀ h_step_42502)) h_step_33056
  have h_step_10953 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) h_step_5876.2.2.2.1
  have h_step_45884 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  have h_step_33655 : (0 : ℝ) ≤ sc.Y := by linarith only [sc.aux_le_lem_6323]
  have aux_sym_514 : 2 ≤ c * (sc.n + 1) := le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  have hc1 : 1 ≤ c := by omega
  have h_step_5714 : ∀ x : ℝ, 0 ≤ x → 10 * x ≤ g.β⁻¹ * (x * (g.β * sc.T) ^ 2) := by
    intro x hx
    have aux_sym_989 : 0 < g.β := g.fld_2271
    have : g.β⁻¹ * (x * (g.β * sc.T) ^ 2) = x * (g.β * sc.T ^ 2) := by field_simp
    rw [this]
    have h_step_31682 : (10000 : ℝ) ≤ sc.T ^ 2 := by nlinarith only [sc.aux_sym_5686]
    have aux_sym_10464 : (10 : ℝ) ≤ g.β * sc.T ^ 2 := by nlinarith only [h_step_10953, h_step_31682]
    nlinarith only [hx, aux_sym_10464, mul_le_mul_of_nonneg_left aux_sym_10464 hx]
  have h_step_51172 : 10 * sc'.Y ^ sc'.n ≤ sc'.τ * aux_sym_9753 := by
    rw [h'Y, h_step_44199]
    calc 10 * sc.Y ^ sc.n ≤ g.β⁻¹ * (sc.Y ^ sc.n * (g.β * sc.T) ^ 2) := h_step_5714 _ (pow_nonneg h_step_33655 _)
      _ ≤ g.β⁻¹ * aux_sym_9753 := by
          gcongr
          exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_step_45884 aux_sym_514) (pow_nonneg h_step_33655 _)) h_step_39481
      _ ≤ sc'.τ * aux_sym_9753 := by gcongr
  have h_step_39607 : ∀ α, (aux_sym_3147 α : ℝ) = (q₀ : ℝ) ^ n' α * (q₀ : ℝ) ^ b := fun α => by
    rw [h_step_290 α]; push_cast; ring
  have h_step_1180 : ∀ α, sc.Y * (g.β * sc.T) ^ 2 ≤ aux_sym_3147 α := fun α => by
    rw [h_step_39607 α]
    have h1 : g.β * sc.T ≤ (g.β * sc.T) ^ (c) := le_self_pow₀ h_step_45884 (by omega)
    have h2 := le_trans h1 hb
    have h3 := h_step_37733 α
    calc sc.Y * (g.β * sc.T) ^ 2 = (sc.Y * (g.β * sc.T)) * (g.β * sc.T) := by ring
      _ ≤ (sc.Y * (g.β * sc.T) ^ (c)) * (q₀ : ℝ) ^ b := by
          gcongr
      _ ≤ (q₀ : ℝ) ^ n' α * (q₀ : ℝ) ^ b := by gcongr
  have h_step_31416 : ∀ α, 10 * aux_sym_1257.Y ^ aux_sym_1257.n ≤ aux_sym_1257.τ * aux_sym_3147 α := fun α => by
    rw [h_step_11114, h_step_28731, h1, hY, pow_one]
    calc 10 * sc.Y ≤ g.β⁻¹ * (sc.Y * (g.β * sc.T) ^ 2) := h_step_5714 _ h_step_33655
      _ ≤ g.β⁻¹ * aux_sym_3147 α := by gcongr; exact h_step_1180 α
      _ ≤ aux_sym_1257.τ * aux_sym_3147 α := by gcongr
  have hA' : ∀ α, ∃ J' : w.AuxNs3805 aux_sym_1257 (aux_sym_3147 α) (g.nnrealFinsetIndicatorDef_9 (iA α) (aux_sym_6470 α)), J'.Y = (aux_sym_4873 α).Y := fun α =>
    AuxNs1686.AuxNs3805.aux_decl_337 w (aux_sym_4873 α) h_step_14302 h_step_28731 h_step_31457 h_step_11114 h_step_16672 h_step_26485 h_step_48395 h_step_3611 (h_step_31416 α)
  choose h_step_17299 h_step_53256 using hA'
  have hB' : ∀ α, ∃ J' : w.AuxNs3805 sc' aux_sym_9753 ((aux_sym_8806 α).nnrealFinsetIndicatorDef (iA α)), J'.Y = (JB α).Y := fun α =>
    AuxNs1686.AuxNs3805.aux_decl_337 w (JB α) h_step_9435 h_step_44199 h_step_1206 h'Y hTT' hee' hGG' h_step_38168 h_step_51172
  choose h_step_9553 h_step_7229 using hB'
  have hSA : ∀ α, ∃ J' : w.AuxNs3805 aux_sym_1257 (aux_sym_3147 α) (g.aux_sym_4361 (iA α) (aux_sym_6470 α)).aux_sym_3831, J'.Y = (aux_sym_4873 α).Y := fun α => by
    obtain ⟨J', hJ'⟩ := AuxNs1686.AuxNs3805.eq_of_nnreal_lem_420 w (h_step_17299 α) (g.aux_eq_lem_14381 (h_step_2835 α).2.2).symm
    exact ⟨J', hJ'.trans (h_step_53256 α)⟩
  choose h_step_46472 h_step_24608 using hSA
  have hSB : ∀ α, ∃ J' : w.AuxNs3805 sc' aux_sym_9753 ((aux_sym_8806 α).auxDef_13255 (iA α)).aux_sym_3831, J'.Y = (JB α).Y := fun α => by
    obtain ⟨J', hJ'⟩ := AuxNs1686.AuxNs3805.eq_of_nnreal_lem_420 w (h_step_9553 α)
      ((aux_sym_8806 α).aux_eq_lem_8015 (le_trans (h_step_2835 α).2.1 (h_step_2835 α).2.2)).symm
    exact ⟨J', hJ'.trans (h_step_7229 α)⟩
  choose h_step_19277 h_step_4498 using hSB
  set N : ℕ := ⌈sc'.T ^ aux_sym_6769⌉₊ with hN
  obtain ⟨E, -, -, hE, -⟩ := aux_lem_31689 (σ × Fin N → ZMod aux_sym_9753) ∅
  set aux_sym_9593 : σ × Fin N → aux_sym_1797 → ZMod aux_sym_9753 := fun k ω => E ω k with hLc
  have h_step_29163 : AuxNs2909 fun ω k => aux_sym_9593 k ω := hE
  set Ω : σ → ℕ := fun α => (q₀ : ℕ) ^ n' α with h_step_54887
  haveI h_step_3190 : ∀ α, NeZero (aux_sym_9753 / aux_sym_3147 α) := fun α => ⟨(Nat.div_pos (by rw [h_step_290 α, h_step_40234]; exact Nat.pow_le_pow_right q₀.2.pos (hk α))
    (NeZero.pos _)).ne'⟩
  set ν : aux_sym_279.AuxNs3 w.A := finsetDef_274 Ps (fun P => aux_sym_4518 Finset.univ fun k : σ × Fin N =>
      (s k.1 P).toNNReal • aux_sym_9505 w.A.toAuxStruct53
        (fun ω => (((aux_sym_9593 k ω).val : ZMod (P : ℕ)), (aux_sym_9593 k ω).val / Ω k.1, (0 : Fin 1)))) with hν
  have h_step_41466 : (0 : ℝ) < sc.T := by linarith only [sc.aux_sym_5686]
  have h_step_43568 : 20 * aux_sym_6769 + 1 ≤ c := by omega
  have h_step_47858 : 20 * aux_sym_6769 ≤ c * (sc.n + 1) :=
    le_trans (by omega) (Nat.le_mul_of_pos_right _ (by positivity))
  have h_step_13276 : sc'.T ^ aux_sym_6769 ≤ (g.β * sc.T) ^ (c) := by
    rw [h'T, ← pow_mul]
    exact le_trans (pow_le_pow_left₀ h_step_41466.le (le_mul_of_one_le_left h_step_41466.le h_step_10953) _)
      (pow_le_pow_right₀ h_step_45884 (by omega))
  have h_step_40752 : (1 : ℝ) ≤ sc.Y := by linarith only [sc.aux_le_lem_6323]
  have h_step_30075 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast q₀.2.one_lt.le
  have hσ' : (Fintype.card σ : ℝ) ≤ sc'.T := le_trans hσ hTT'
  have hfB : ∀ α i, ((aux_sym_8806 α).auxDef_13255 (iA α)).f i ≤ sc'.n := by
    intro α i
    rw [h_step_44199]
    simp only [AuxStruct14.auxDef_13255, AuxStruct14.aux_sym_8131]
    split_ifs
    · exact le_trans (Nat.sub_le _ _) (le_trans ((aux_sym_8806 α).anti (Nat.zero_le i)) (h_step_27759 α))
    · exact Nat.zero_le _
  have h_step_28523 : ∀ α, ((aux_sym_8806 α).auxDef_13255 (iA α)).AuxNs1162 (g.β * Real.exp (iA α * g.η)) := by
    intro α i _ _ hf
    simp only [AuxStruct14.auxDef_13255] at hf
    split_ifs at hf with hi
    · have : ((i : ℝ) + 1) * g.η ≤ (iA α : ℝ) * g.η :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hi) g.fld_2681.le
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact_mod_cast this)) g.fld_2271.le
    · exact absurd rfl hf
  have h_step_29004 : ∀ _ : σ, sc'.Y ^ sc'.n * (g.β * sc'.T) ^ aux_sym_6769 ≤ aux_sym_9753 := by
    intro _
    rw [h'Y, h_step_44199, h'T]
    have hb20 : g.β * sc.T ^ 20 ≤ (g.β * sc.T) ^ 20 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ h_step_10953 (by norm_num)) (by positivity)
    have : (g.β * sc.T ^ 20) ^ aux_sym_6769 ≤ (g.β * sc.T) ^ (c * (sc.n + 1)) :=
      le_trans (pow_le_pow_left₀ (mul_pos g.fld_2271 (by positivity)).le hb20 aux_sym_6769)
        (by rw [← pow_mul]; exact pow_le_pow_right₀ h_step_45884 h_step_47858)
    exact le_trans (mul_le_mul_of_nonneg_left this (pow_nonneg h_step_33655 _)) h_step_39481
  have h_step_9512 : ∀ _ : σ, Real.log aux_sym_9753 ≤ z := by
    intro _; rw [h_step_40234]; push_cast; rw [Real.log_pow]; exact h_step_49685
  have h_step_18726 : 0 ≤ z := le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h_step_30075)) h_step_49685
  have h_step_6555 : z ≤ sc'.T := le_trans h_step_36618 hTT'
  have h_step_50127 : R ≤ sc'.G :=
    calc R ≤ R ^ (c) := le_self_pow₀ hR1 (by omega)
      _ ≤ g.β := h_step_28626
      _ ≤ g.β * sc'.T := le_mul_of_one_le_right g.fld_2271.le h_step_44204
      _ ≤ (g.β * sc'.T) ^ (aux_sym_6769 + 1) := le_self_pow₀ (one_le_mul_of_one_le_of_one_le h_step_10953 h_step_44204) (by omega)
      _ ≤ sc'.G := h_step_22496
  have h_step_28692 : aux_sym_2374 ≤ sc'.G := le_trans h_step_35767 hGG'
  have h_step_12600 : ∀ α, 1 ≤ Ω α := fun α => Nat.one_le_pow _ _ q₀.2.pos
  have h_step_42989 : ∀ α, (Ω α : ℝ) = (q₀ : ℝ) ^ n' α := fun α => by simp [h_step_54887]
  have h_step_50877 : ∀ α, sc'.T ^ aux_sym_6769 ≤ Ω α := fun α => by
    rw [h_step_42989 α]
    exact le_trans h_step_13276 (le_trans (le_mul_of_one_le_left (by positivity) h_step_40752) (h_step_37733 α))
  have h_step_27604 : ∀ α, (Ω α : ℝ) * sc'.T ^ aux_sym_6769 ≤ aux_sym_9753 := fun α => by
    rw [h_step_42989 α, h_step_40234]; push_cast
    calc (q₀ : ℝ) ^ n' α * sc'.T ^ aux_sym_6769 ≤ (q₀ : ℝ) ^ n' α * (q₀ : ℝ) ^ b :=
          mul_le_mul_of_nonneg_left (le_trans h_step_13276 hb) (by positivity)
      _ = (q₀ : ℝ) ^ (n' α + b) := by rw [pow_add]
      _ ≤ (q₀ : ℝ) ^ k := pow_le_pow_right₀ h_step_30075 (hk α)
  have h_step_32190 : ∀ P ∈ Ps, (P : ℝ) ≤ sc'.T := fun P hP => le_trans (hPs P hP) hTT'
  have hs' : ∀ α P, s α P = 0 ∨ g.β / sc'.T ≤ s α P ∧ s α P ≤ g.β * sc'.T := by
    intro α P
    rcases hs α P with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨le_trans (div_le_div_of_nonneg_left g.fld_2271.le h_step_41466 hTT') h1,
        le_trans h2 (mul_le_mul_of_nonneg_left hTT' g.fld_2271.le)⟩
  have h_step_38920 : sc'.T ^ aux_sym_6769 ≤ N := Nat.le_ceil _
  have h_step_11470 : (N : ℝ) ≤ g.β := by
    have h1 : (N : ℝ) < sc'.T ^ aux_sym_6769 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ sc'.T ^ aux_sym_6769 := one_le_pow₀ h_step_44204
    have h3 : sc'.T ^ aux_sym_6769 * sc.T ≤ sc.T ^ (c) := by
      rw [h'T, ← pow_mul, ← pow_succ]; exact pow_le_pow_right₀ aux_sym_9572 (by omega)
    have h4 : 2 * sc'.T ^ aux_sym_6769 ≤ sc'.T ^ aux_sym_6769 * sc.T := by nlinarith only [h2, sc.aux_sym_5686]
    linarith only [h1, h2, h3, h4, h_step_5876.2.2.2.1]
  have h_step_28299 : ∀ _ : σ, Real.log ((1 : ℕ) : ℝ) ≤ z := fun _ => by simp [h_step_18726]
  have h_step_6070 : AuxNs2909 fun ω (k : σ × Fin N) => (aux_sym_9593 k ω, (0 : Fin 1)) := by
    have := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_17925 h_step_29163 (Equiv.piCongrRight fun _ : σ × Fin N => (Equiv.prodUnique (ZMod aux_sym_9753) (Fin 1)).symm)
    exact this
  have h_step_136 : aux_sym_1257.T = sc'.T := by rw [h_step_51843, h'T, hT]
  have hfA : ∀ α i, (g.aux_sym_4361 (iA α) (aux_sym_6470 α)).f i ≤ aux_sym_1257.n := by
    intro α i; rw [h_step_28731, h1]; simp only [aux_sym_6503.aux_sym_4361]; split_ifs <;> omega
  have h_step_25824 : ∀ α, (g.aux_sym_4361 (iA α) (aux_sym_6470 α)).AuxNs1162 (g.β * Real.exp (aux_sym_6470 α * g.η)) := by
    intro α i _ _ hf
    simp only [aux_sym_6503.aux_sym_4361] at hf
    split_ifs at hf with hi
    · have : ((i : ℝ) + 1) * g.η ≤ (aux_sym_6470 α : ℝ) * g.η :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hi.2) g.fld_2681.le
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact_mod_cast this)) g.fld_2271.le
    · exact absurd rfl hf
  have h_step_14516 : ∀ α, aux_sym_1257.Y ^ aux_sym_1257.n * (g.β * aux_sym_1257.T) ^ aux_sym_6769 ≤ aux_sym_3147 α := by
    intro α
    rw [h_step_11114, h_step_28731, h1, hY, pow_one, h_step_136, h_step_39607 α]
    have hb20 : (g.β * sc'.T) ^ aux_sym_6769 ≤ (g.β * sc.T) ^ (c) := by
      rw [h'T]
      have : g.β * sc.T ^ 20 ≤ (g.β * sc.T) ^ 20 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ h_step_10953 (by norm_num)) (by positivity)
      exact le_trans (pow_le_pow_left₀ (mul_pos g.fld_2271 (by positivity)).le this aux_sym_6769)
        (by rw [← pow_mul]; exact pow_le_pow_right₀ h_step_45884 (by omega))
    have h_step_9267 : sc.Y ≤ (q₀ : ℝ) ^ n' α :=
      le_trans (le_mul_of_one_le_right h_step_33655 (one_le_pow₀ h_step_45884)) (h_step_37733 α)
    exact mul_le_mul h_step_9267 (le_trans hb20 hb) (by positivity) (by positivity)
  have h_step_45476 : ∀ α, Real.log (aux_sym_3147 α) ≤ z := by
    intro α
    rw [h_step_290 α]; push_cast; rw [Real.log_pow]
    exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk α) (Real.log_nonneg h_step_30075)) h_step_49685
  have h_step_17667 : R ≤ aux_sym_1257.G :=
    calc R ≤ R ^ (c) := le_self_pow₀ hR1 (by omega)
      _ ≤ g.β := h_step_28626
      _ ≤ g.β * aux_sym_1257.T := le_mul_of_one_le_right g.fld_2271.le h_step_42502
      _ ≤ (g.β * aux_sym_1257.T) ^ (aux_sym_6769 + 1) := le_self_pow₀ (one_le_mul_of_one_le_of_one_le h_step_10953 h_step_42502) (by omega)
      _ ≤ aux_sym_1257.G := h_step_445
  have h_step_48090 : aux_sym_2868 ≤ aux_sym_1257.G := le_trans (hG ▸ hDA) h_step_48395
  have h_step_9045 : ∀ α, (Ω α : ℝ) * aux_sym_1257.T ^ aux_sym_6769 ≤ aux_sym_3147 α := fun α => by
    rw [h_step_42989 α, h_step_39607 α, h_step_136]
    exact mul_le_mul_of_nonneg_left (le_trans h_step_13276 hb) (by positivity)
  have hdvd : ∀ α, aux_sym_3147 α ∣ aux_sym_9753 := fun α => by rw [h_step_290 α, h_step_40234]; exact pow_dvd_pow _ (hk α)
  have hmul : ∀ α, aux_sym_3147 α * (aux_sym_9753 / aux_sym_3147 α) = aux_sym_9753 := fun α => Nat.mul_div_cancel' (hdvd α)
  have h_step_9234 : ∀ α, Real.log ((aux_sym_9753 / aux_sym_3147 α : ℕ) : ℝ) ≤ z := fun α => by
    have h0 : (0 : ℝ) < ((aux_sym_9753 / aux_sym_3147 α : ℕ) : ℝ) := by exact_mod_cast NeZero.pos _
    refine le_trans (Real.log_le_log h0 (by exact_mod_cast Nat.div_le_self _ _)) (h_step_9512 α)
  have h_step_43301 : AuxNs2909 fun ω (k : σ × Fin N) => (zmodDef_109 (aux_sym_3147 k.1) (aux_sym_9593 k) ω, zmodDef_135 (aux_sym_3147 k.1) (aux_sym_9753 / aux_sym_3147 k.1) (aux_sym_9593 k) ω) :=
    of_zmod_lem_212 (fun k => aux_sym_3147 k.1) (fun k => aux_sym_9753 / aux_sym_3147 k.1) (fun k => hmul k.1) aux_sym_9593 h_step_29163
  have h_step_7372 : ∀ α, Ω α ∣ aux_sym_3147 α := fun α => by rw [h_step_290 α]; exact pow_dvd_pow _ (Nat.le_add_right _ _)
  obtain ⟨aux_sym_2552, h_step_20297, h_step_10743, h_step_17955⟩ := h_step_23767 w sc' g (AuxNs1240.mono (by omega) h_step_34413) σ hσ'
    (fun α => (aux_sym_8806 α).auxDef_13255 (iA α)) hfB (fun α => g.β * Real.exp (iA α * g.η)) h_step_28523
    (fun _ => aux_sym_9753) z h_step_29004 h_step_9512 h_step_6555 h_step_19277 R aux_sym_2374 ε (AuxNs5885.of_nnreal_lem_487 w h_step_4498 h_step_55255) hR1 h_step_50127
    h_step_28692 hε0 aux_sym_3785 Ω h_step_12600 h_step_50877 (fun α => h_step_27604 α) Ps h_step_32190 s aux_sym_3442 hs' h_step_10875 h_step_15372 N
    h_step_38920 h_step_11470 (fun _ => 1) h_step_28299 aux_sym_9593 (fun _ _ => (0 : Fin 1)) h_step_6070 ν rfl
    (fun P hP => eq_of_finset_lem_337 _ hP)
  obtain ⟨aux_sym_10926, h_step_35051, h_step_25387, h_step_46581⟩ := h_step_23767 w aux_sym_1257 g (AuxNs1240.mono (by omega) h_step_13884) σ (h_step_136 ▸ hσ')
    (fun α => g.aux_sym_4361 (iA α) (aux_sym_6470 α)) hfA (fun α => g.β * Real.exp (aux_sym_6470 α * g.η)) h_step_25824
    aux_sym_3147 z h_step_14516 h_step_45476 (h_step_136 ▸ h_step_6555) h_step_46472 R aux_sym_2868 ε (AuxNs5885.of_nnreal_lem_487 w h_step_24608 h_step_13420) hR1 h_step_17667
    h_step_48090 hε0 aux_sym_3785 Ω h_step_12600 (h_step_136 ▸ h_step_50877) h_step_9045 Ps (h_step_136 ▸ h_step_32190) s aux_sym_3442 (h_step_136 ▸ hs') h_step_10875 h_step_15372 N
    (h_step_136 ▸ h_step_38920) h_step_11470 (fun α => aux_sym_9753 / aux_sym_3147 α) h_step_9234
    (fun k => zmodDef_109 (aux_sym_3147 k.1) (aux_sym_9593 k)) (fun k => zmodDef_135 (aux_sym_3147 k.1) (aux_sym_9753 / aux_sym_3147 k.1) (aux_sym_9593 k)) h_step_43301 ν rfl
    (fun P hP => by
      rw [eq_of_finset_lem_337 _ hP]
      congr 2
      funext aux_sym_2730
      congr 1
      exact (zmod_lem_121 _ _ (hmul aux_sym_2730.1) (h_step_7372 aux_sym_2730.1) (Nat.pos_of_ne_zero (by have := h_step_12600 aux_sym_2730.1; omega)) (aux_sym_9593 aux_sym_2730)).symm)
  have h_step_35760 : (g.β * sc.T) ^ cN ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ h_step_45884 h_step_31936
  have h_step_52714 : ∀ b' : ℕ, (g.β * sc.T) ^ c ≤ (q₀ : ℝ) ^ b' → sc.T ^ cN ≤ (q₀ : ℝ) ^ b' := fun b' h =>
    le_trans (pow_le_pow_left₀ h_step_41466.le (le_mul_of_one_le_left h_step_41466.le h_step_10953) cN) (le_trans h_step_35760 h)
  replace h_step_52714 := h_step_52714 b hb
  have h_step_35213 : ∀ α, sc.Y * (g.β * sc.T) ^ cN ≤ (q₀ : ℝ) ^ n' α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left h_step_35760 h_step_33655) (h_step_37733 α)
  have h_step_2300 : sc.Y ^ sc.n * (g.β * sc.T) ^ (cN * (sc.n + 1)) ≤ aux_sym_9753 :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_step_45884 (Nat.mul_le_mul_right _ h_step_31936)) (pow_nonneg h_step_33655 _))
      h_step_39481
  have h_step_10881 := fun α => hName w sc sc₁ g h1 hω hT he hτ hG hlo hY (AuxNs1240.mono h_step_7475 h_step_5876) q₀ hq₀ L (aux_sym_8806 α) (iA α)
    (aux_sym_6470 α) hK h_step_12244 (h_step_2835 α).1 (h_step_2835 α).2.1 (h_step_2835 α).2.2 (h_step_51384 α) (h_step_39667 α) (h_step_27759 α) (n' α) b k z (hn' α) (hk α)
    h_step_52714 (h_step_35213 α) h_step_49685 h_step_36618 (aux_sym_3147 α) aux_sym_9753 (h_step_290 α) h_step_40234 h_step_2300 (aux_sym_4873 α) (JB α)
  choose S hS using h_step_10881
  set r : ℝ≥0 := (⌈sc.T ^ 3⌉₊ : ℝ≥0) with hr
  set aux_sym_8538 : w.A.M.F := aux_sym_9505 w.A.toAuxStruct53 (fun ω (k : σ × Fin N) => (aux_sym_9593 k ω).val / Ω k.1) with h_step_41594
  set yh : w.A.M.F := aux_sym_4518 Finset.univ (fun k : σ × Fin N => S k.1 (aux_sym_9593 k)) ⊞₂ (2 * r) • aux_sym_8538 with hyh
  have h_step_17317 : dist ((w.nnrealFinsetDef (fun k : σ × Fin N => h_step_46472 k.1) (fun k => zmodDef_109 (aux_sym_3147 k.1) (aux_sym_9593 k)) ⊞₂ r • aux_sym_8538) ⊞₂
      (w.nnrealFinsetDef (fun k : σ × Fin N => h_step_19277 k.1) aux_sym_9593 ⊞₂ r • aux_sym_8538)) yh ≤
      (sc.T ^ 3)⁻¹ * Real.sqrt (Fintype.card σ * N) := by
    have key := dist_sqrt_le_lem_3 w aux_sym_3147 hdvd Ω (fun α => (aux_sym_4873 α).Y) (fun α => (JB α).Y) S
      (fun α X hX => ⟨(aux_sym_4873 α).fix X hX, (aux_sym_4873 α).mean X hX⟩) (fun α X hX => ⟨(JB α).fix X hX, (JB α).mean X hX⟩)
      (fun α X hX => ⟨(hS α).1.aux_sym_35 hX, (hS α).2.1 X hX⟩) r (ρ := (sc.T ^ 3)⁻¹)
      (fun α X hX => (hS α).2.2.2.2.2.2 X hX) aux_sym_9593 h_step_29163
    simp only [AuxNs1686.nnrealFinsetDef, h_step_24608, h_step_4498]
    exact key
  rw [h_step_136] at h_step_35051 h_step_25387 h_step_46581
  set δ : ℝ := (sc'.T)⁻¹ with hδ
  set R₁ : ℝ := ((N : ℝ) * R * sc'.T) ^ (aux_sym_6769 + 2) with hR₁
  set B₁ : ℝ := r * (2000 * (Real.sqrt (Fintype.card σ * N * z) + 2)) with hB₁
  have h_step_54862 : (1 : ℝ) ≤ N * R * sc'.T :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (le_trans (one_le_pow₀ h_step_44204) h_step_38920) hR1) h_step_44204
  have h_step_29357 : ((N : ℝ) * R * sc'.T) ^ aux_sym_6769 ≤ R₁ := pow_le_pow_right₀ h_step_54862 (by omega)
  have h_step_43757 : 1 ≤ R₁ := one_le_pow₀ h_step_54862
  have h_step_4630 : 0 < δ := inv_pos.mpr (by linarith)
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ h_step_44204
  have h_step_46249 : Loc (fun ω (k : σ × Fin N) => (aux_sym_9593 k ω).val / Ω k.1) :=
    h_step_29163.1.comp (fun v (k : σ × Fin N) => (v k).val / Ω k.1)
  have h_step_5092 : aux_sym_8538.aux_sym_181 = 0 := (w.A.toAuxStruct53.aux_eq_zero_lem_665 (aux_lem_15041 h_step_46249)).1
  have h_step_6692 : (r • aux_sym_8538).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_sym_1080, h_step_5092, mul_zero]
  have hN1 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ h_step_44204) h_step_38920
  have hK1 : (1 : ℝ) ≤ Fintype.card σ * N :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Fintype.card_pos) hN1
  have h_step_2236 : (Fintype.card σ : ℝ) * N ≤ sc.T * N := mul_le_mul_of_nonneg_right hσ (Nat.cast_nonneg _)
  have aux_sym_8532 := aux_sym_9833.AuxNs1673.card_le_of_zmod_log_lem aux_sym_9593 h_step_29163 Ω (h_step_9512 h_step_20038.some)
  have hrR : (r : ℝ) = (⌈sc.T ^ 3⌉₊ : ℝ) := by rw [hr, NNReal.coe_natCast]
  have hr1 : (1 : ℝ) ≤ r := by
    rw [hrR]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (pow_pos h_step_41466 3)).ne'
  have aux_sym_4352 : (r : ℝ) ≤ 2 * sc.T ^ 3 := by
    rw [hrR]
    linarith only [Nat.ceil_lt_add_one (pow_pos h_step_41466 3).le, one_le_pow₀ (n := 3) aux_sym_9572]
  have hΦ : w.aux_sym_49 (r • aux_sym_8538) R₁ B₁ δ :=
    aux_sym_9833.AuxNs1673.sqrt_of_nnreal_lem w h_step_46249 r aux_sym_8532 hK1 h_step_2236 h_step_18726 h_step_36618 sc.aux_sym_5686 hN1 hR1 h'T hδ hr1 aux_sym_4352 (by omega)
  have h_step_48636 : ∀ k : σ × Fin N, AuxNs2909 (aux_sym_9593 k) := fun k => (aux_iff_lem_1763.mp h_step_29163).1 k
  have h_step_25399 : yh.aux_sym_181 = 0 :=
    aux_sym_9833.AuxNs1673.finset_eq_zero_of_nnreal_lem _ _ _ (fun k => (hS k.1).2.1 (aux_sym_9593 k) (h_step_48636 k)) h_step_5092
  have h0 := log_le_of_dist_lem w ν (h_step_35051.mono h_step_29357 le_rfl) (h_step_20297.mono h_step_29357 le_rfl) h_step_43757 h_step_46581 h_step_17955
    h_step_25387 h_step_10743 h_step_6692 hΦ h_step_17317 h_step_25399 h_step_4630 hδ1
  have hs0 : ∀ α P, 0 ≤ s α P := fun α P => by
    rcases hs α P with h | ⟨h1, -⟩
    · exact h.ge
    · exact le_trans (div_nonneg g.fld_2271.le h_step_41466.le) h1
  have h_step_32775 : 41 ≤ c := by
    have h3 : 3 ≤ aux_sym_6769 + 3 := by omega
    have : 1800 ≤ c₀ := by
      rw [hc₀]
      calc 1800 = 200 * 3 * 3 := by norm_num
        _ ≤ 200 * (aux_sym_6769 + 3) * (aux_sym_6769 + 3) := Nat.mul_le_mul (Nat.mul_le_mul_left 200 h3) h3
    omega
  have h_step_25988 : ∀ α, sc.T ^ 41 ≤ (Ω α : ℝ) := fun α => by
    rw [h_step_42989 α]
    calc sc.T ^ 41 ≤ (g.β * sc.T) ^ 41 := pow_le_pow_left₀ h_step_41466.le (le_mul_of_one_le_left h_step_41466.le h_step_10953) 41
      _ ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ h_step_45884 h_step_32775
      _ ≤ sc.Y * (g.β * sc.T) ^ c := le_mul_of_one_le_left (by positivity) h_step_40752
      _ ≤ _ := h_step_37733 α
  obtain ⟨hprime, hsize⟩ := AuxNs1673.zmod_log_le_of_dist_lem w Ω (fun α => dvd_trans (h_step_7372 α) (hdvd α)) h_step_12600
    sc.aux_sym_5686 h_step_25988 Ps hPs (h_step_9512 h_step_20038.some) h_step_36618 aux_sym_9593 h_step_29163 S (fun α => (hS α).1) (fun α => (hS α).2.1)
    (fun α => (hS α).2.2.1) (fun α => (hS α).2.2.2.1) (fun α => (hS α).2.2.2.2.1)
    (fun α => (hS α).2.2.2.2.2.1) s aux_sym_3442 hs0 h_step_10875 h_step_15372
  have h_step_18617 : aux_sym_2804 yh.aux_sym_2728 ≤ 10 * sc.T ^ 4 * (Fintype.card σ * N) :=
    aux_sym_9833.AuxNs1673.finset_le_of_sqrt_nnreal_lem (fun k : σ × Fin N => S k.1 (aux_sym_9593 k)) aux_sym_8538 r (fun k => (hS k.1).2.2.1 (aux_sym_9593 k) (h_step_48636 k))
      (by rw [h_step_41594, aux_eq_lem_12804 h_step_46249]; exact aux_sym_8532) (by simp [Fintype.card_prod]) hK1 h_step_18726 h_step_36618 sc.aux_sym_5686 aux_sym_4352 h_step_25399
  haveI := h_step_20038
  exact AuxNs1673.log_sqrt_le_of_finset_lem sc.aux_sym_5686 h'T h_step_38920 (Nat.ceil_lt_add_one (by positivity)).le hR1 h_step_28626 h_step_5876.2.2.2.1
    (hc₀ ▸ h_step_26585) h_step_10953 (log_le_lem_552 hc1 h_step_5876) rfl h_step_136 hσ h_step_18726 h_step_36618 hε0 hr1 aux_sym_4352 hPs h_step_15372 h0 hprime
    h_step_18617 (AuxNs1673.aux_le_lem_4800 sc.aux_sym_5686) (AuxNs1673.log_sum_le_of_finset_lem_39 aux_sym_9572 hPs) hsize

end aux_sym_9833
