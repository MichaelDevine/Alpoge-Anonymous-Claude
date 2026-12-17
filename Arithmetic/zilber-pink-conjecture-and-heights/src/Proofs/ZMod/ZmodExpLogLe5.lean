module
public import Proofs.Metric.DistNnrealFinsetLe14
public import Proofs.Finset.NnrealFinsetEq5
public import Proofs.Metric.ZmodDistLogLe18
public import Proofs.Metric.DistExpLogLe5
public import Proofs.General.ExpLogLe24
public import Proofs.Metric.ZmodDistExpEqZero4
public import Proofs.Metric.ZmodDistLogLe21
public import Proofs.ZMod.ZmodExpLogLe6
public import Proofs.ZMod.ZmodNnreal15
public import Proofs.Measure.MeasurableMeasureIntegrable163
public import Proofs.Metric.ZmodDistLog12
public import Proofs.Finset.LogFinsetCardNonempty2
public import Proofs.ZMod.RingHomZmodLe
public import Proofs.Measure.MeasureZmodFinsetLe3
public import Proofs.Measure.MeasureZmodFinset2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem le_of_zmod_log_lem_13 {K : Type} [Field K] (W : AuxStruct53 K) {q : ℕ} [NeZero q] {X : aux_sym_1797 → ZMod q} (hX : AuxNs2909 X)
    {Γ : Type} (f : ZMod q → Γ) {T : ℝ} (hT : Real.log q ≤ T) : aux_sym_2804 (aux_sym_9505 W fun ω => f (X ω)) ≤ √T := by
  have hL : Loc X := hX.1
  have h_step_10613 : Loc fun ω => f (X ω) := by
    obtain ⟨I, hI⟩ := hL
    refine ⟨I, ?_⟩
    intro x y h
    exact congrArg f (hI h)
  have h_step_55675 : auxDef_10189 (fun ω => f (X ω)) X := fun ω ω' h => by simp only [h]
  have h1 := aux_eq_lem_12804 (W := W) h_step_10613
  have h2 := aux_eq_lem_981 (W := W) hL h_step_55675
  have h3 := aux_eq_lem_12804 (W := W) hL
  have h4 : H X = Real.log q := by rw [hX.H, ZMod.card]
  have hcs := aux_le_lem_2748 (aux_sym_9505 W X) (aux_sym_9505 W fun ω => f (X ω))
  have h_step_13948 : aux_sym_2804 (aux_sym_9505 W fun ω => f (X ω)) ≤ aux_sym_2804 (aux_sym_9505 W X) := by
    rcases (aux_sym_6881 (aux_sym_9505 W fun ω => f (X ω))).eq_or_lt with h | h
    · rw [← h]; exact aux_sym_6881 _
    · nlinarith [le_abs_self (aux_sym_6129 (aux_sym_9505 W X) (aux_sym_9505 W fun ω => f (X ω))), aux_sym_6881 (aux_sym_9505 W X)]
  calc aux_sym_2804 (aux_sym_9505 W fun ω => f (X ω)) ≤ aux_sym_2804 (aux_sym_9505 W X) := h_step_13948
    _ = √(H X) := by rw [← h3, Real.sqrt_sq (aux_sym_6881 _)]
    _ ≤ √T := Real.sqrt_le_sqrt (by rw [h4]; exact hT)

theorem lt_of_zmod_lem_8 {p a n' : ℕ} [NeZero p] (hn : n' ≤ a) (x : ZMod (p ^ a)) : x.val / p ^ n' < p ^ (a - n') :=
  Nat.div_lt_of_lt_mul (by rw [← pow_add, Nat.add_sub_cancel' hn]; exact ZMod.val_lt x)

theorem zmod_lem_139 {K : Type} [Field K] (W : AuxStruct53 K) {p a n' : ℕ} [NeZero p] (hn : n' ≤ a)
    (X : aux_sym_1797 → ZMod (p ^ a)) : aux_sym_9505 W (fun ω => (X ω).val / p ^ n') =
      aux_sym_9505 W (fun ω => (((X ω).val / p ^ n' : ℕ) : ZMod (p ^ (a - n')))) := by
  refine aux_eq_lem_12077 (fun ω ω' h => ?_) (fun ω ω' h => by simp only [h])
  have h' := congrArg ZMod.val h
  simp only [ZMod.val_natCast_of_lt (lt_of_zmod_lem_8 hn _)] at h'
  exact h'

theorem AuxNs1686.AuxNs3805.eq_of_nnreal_lem_152 (w : AuxNs1686) {sc : AuxStruct286} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0} (h : a = b)
    (J : w.AuxNs3805 sc q a) : (h ▸ J).Y = J.Y := by
  subst h; rfl

theorem aux_sym_84 (hH : expNnrealDef_4) (hR : zmodDistExpDef) : ∃ c : ℕ, ∀ (w : AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g →
    ∀ (q₀ : Nat.Primes), ((q₀ : ℕ) : ℝ) ≤ sc.T → ∀ (Lp : ℕ) (t : AuxStruct14 g Lp), t.n ≤ sc.n →
    Real.exp (Lp * g.η) ≤ ((q₀ : ℕ) : ℝ) * (1 - 1 / sc.T) →
    ∀ (k n' : ℕ), t.n ≤ n' → n' ≤ k →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ ((q₀ : ℕ) : ℝ) ^ k →
      ((q₀ : ℕ) : ℝ) ^ k ≤ Real.exp sc.T →
    ∀ (J : w.AuxNs3805 sc ((q₀ : ℕ) ^ k) (t.trunc t.n).aux_sym_3831) (X : aux_sym_1797 → ZMod ((q₀ : ℕ) ^ k)), AuxNs2909 X →
      aux_sym_6129 (J.Y X) (aux_sym_9505 w.A.toAuxStruct53 fun ω => (X ω).val / (q₀ : ℕ) ^ n') ≤ 1 / sc.T := by
  obtain ⟨aux_sym_2847, h_step_42221⟩ := AuxNs1641.log_le_lem_582 hR
  obtain ⟨cS, hS⟩ := aux_le_lem_4564 hH aux_sym_2847
  refine ⟨max cS 6, ?_⟩
  intro w sc g h_step_4520 q₀ hq₀ Lp t aux_sym_1982 h_step_3053 k n' hn' h_step_30573 aux_sym_8976 aux_sym_10764 J X hX
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_41466 : 0 < sc.T := by linarith
  have h_step_11987 : AuxNs1240 6 sc g := AuxNs1240.mono (le_max_right _ _) h_step_4520
  have h_step_7959 : Real.log (((q₀ : ℕ) ^ k : ℕ) : ℝ) ≤ sc.T := by
    rw [Nat.cast_pow, Real.log_le_iff_le_exp (pow_pos (by exact_mod_cast q₀.2.pos) k)]; exact aux_sym_10764
  have h_step_27243 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 fun ω => (X ω).val / (q₀ : ℕ) ^ n') ≤ √sc.T :=
    le_of_zmod_log_lem_13 _ hX (fun x => x.val / (q₀ : ℕ) ^ n') h_step_7959
  rcases Nat.eq_zero_or_pos t.n with h0 | hpos
  · have he : sc.e ≤ (sc.T ^ 6)⁻¹ := h_step_11987.1.1
    have he0 : 0 ≤ sc.e := sc.aux_sym_1729.le
    have hz : (t.trunc t.n).aux_sym_3831 = 0 := by
      funext m μ
      simp [AuxNs38.aux_sym_3831, AuxStruct14.trunc, h0]
    have hg := AuxNs1686.AuxNs3805.le_of_nnreal_lem_24 w J hX
    have h_step_44196 : integralNnrealFinsetDef sc.n (t.trunc t.n).aux_sym_3831 (t.trunc t.n).aux_sym_3831 = 0 := by
      rw [hz]; simp [integralNnrealFinsetDef]
    rw [h_step_44196, sub_zero] at hg
    have hn2 : aux_sym_2804 (J.Y X) ^ 2 ≤ 100 * sc.e * sc.T := le_trans (le_abs_self _) hg
    have h_step_14050 : sc.e * sc.T ^ 6 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ sc.T ^ 6)
      rwa [inv_mul_cancel₀ (by positivity)] at this
    have h_step_15334 : aux_sym_2804 (J.Y X) ≤ √(100 * sc.e * sc.T) := by
      rw [← Real.sqrt_sq (aux_sym_6881 (J.Y X))]; exact Real.sqrt_le_sqrt hn2
    have aux_sym_10464 : (100 : ℝ) ≤ sc.T ^ 2 := by nlinarith
    have key : 100 * sc.e * sc.T * sc.T * sc.T ^ 2 ≤ 1 := by
      calc 100 * sc.e * sc.T * sc.T * sc.T ^ 2 = 100 * (sc.e * sc.T ^ 4) := by ring
        _ ≤ sc.T ^ 2 * (sc.e * sc.T ^ 4) := mul_le_mul_of_nonneg_right aux_sym_10464 (by positivity)
        _ = sc.e * sc.T ^ 6 := by ring
        _ ≤ 1 := h_step_14050
    calc aux_sym_6129 (J.Y X) (aux_sym_9505 w.A.toAuxStruct53 fun ω => (X ω).val / (q₀ : ℕ) ^ n')
        ≤ |aux_sym_6129 (J.Y X) (aux_sym_9505 w.A.toAuxStruct53 fun ω => (X ω).val / (q₀ : ℕ) ^ n')| := le_abs_self _
      _ ≤ aux_sym_2804 (J.Y X) * aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 fun ω => (X ω).val / (q₀ : ℕ) ^ n') := aux_le_lem_2748 _ _
      _ ≤ √(100 * sc.e * sc.T) * √sc.T := mul_le_mul h_step_15334 h_step_27243 (aux_sym_6881 _) (Real.sqrt_nonneg _)
      _ = √(100 * sc.e * sc.T * sc.T) := (Real.sqrt_mul (mul_nonneg (mul_nonneg (by norm_num) he0) h_step_41466.le) _).symm
      _ ≤ √((1 / sc.T) ^ 2) := Real.sqrt_le_sqrt (by
          rw [div_pow, one_pow, le_div_iff₀ (by positivity)]; exact key)
      _ = 1 / sc.T := Real.sqrt_sq (by positivity)
  · have h_step_25339 : AuxNs1240 cS sc g := AuxNs1240.mono (le_max_left _ _) h_step_4520
    have h_step_55759 : sc.T ^ 6 ≤ g.β := h_step_11987.2.2.2.1
    have h_step_45884 : 1 ≤ g.β * sc.T := by
      have h1 : (1 : ℝ) ≤ sc.T ^ 6 := one_le_pow₀ (by linarith)
      nlinarith
    have h_step_33655 : 0 ≤ sc.Y := by linarith [sc.aux_le_lem_6323]
    have h_step_55 : sc.Y ^ sc.n * (g.β * sc.T) ^ (cS * (sc.n + 1)) ≤ ((q₀ : ℕ) : ℝ) ^ k :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_step_45884
        (Nat.mul_le_mul_right _ (le_max_left _ _))) (pow_nonneg h_step_33655 _)) aux_sym_8976
    obtain ⟨sc', L, G₀, e₀, ε₀, κ, aux_sym_6957, aux_sym_5531, h_step_17833, hq, h_step_25519, hk, hT', hN1, hN2, hβ, aux_sym_7719, h_step_18868, hκ, h_step_27984, hω, hn, hlo,
      hY, h_step_23329, hee, h_step_35702, h_step_35642, aux_sym_903, hnorm, h_step_29915, J', hJ'⟩ :=
      hS w sc g h_step_25339 q₀ hq₀ Lp t aux_sym_1982 hpos h_step_3053 k h_step_55 aux_sym_10764
    subst hk
    subst hq
    have h_step_25834 : 0 < L.n := h_step_25519 ▸ hpos
    have aux_sym_6924 : L.n ≤ n' := h_step_25519 ▸ hn'
    have h_step_22923 : Real.log (((L.q₀ : ℕ) : ℝ) ^ (2 * L.b * L.n + L.b₀)) ≤ sc.T := by
      simpa [Nat.cast_pow] using h_step_7959
    have h_step_54353 : AuxNs2909 (aux_sym_4713 (L.M 0) (L.aux_sym_7269 0)) := L.aux_lem_26744 (Nat.zero_le _)
    have aux_sym_2439 : 0 < (L.q₀ : ℕ) := L.q₀.2.pos
    have h_step_20491 : Real.log (Fintype.card (ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ≤ sc.T := by
      rw [ZMod.card]
      refine le_trans (Real.log_le_log (by positivity) ?_) h_step_22923
      exact_mod_cast Nat.pow_le_pow_right aux_sym_2439 (Nat.sub_le _ _)
    have h_step_25688 : Loc fun ω =>
        (((aux_sym_4713 (L.M 0) (L.aux_sym_7269 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))) := by
      obtain ⟨I, hI⟩ := h_step_54353.1
      refine ⟨I, ?_⟩
      intro x y h
      simp only [hI h]
    have h_step_37990 := le_trans (log_card_le_lem_38 h_step_25688) h_step_20491
    have h_step_31185 := h_step_42221 w sc sc' g Lp t L G₀ e₀ ε₀ h_step_17833 hT' hN1 hN2 hβ aux_sym_7719 h_step_25834 h_step_22923 aux_sym_6957 aux_sym_5531 hnorm n' aux_sym_6924 h_step_30573 κ h_step_18868
      hκ (fun k _ aux_sym_11025 => h_step_29915 _ _ h_step_25688 h_step_37990 _ _ _ (L.aux_lem_26744 aux_sym_11025.le))
    obtain ⟨J₁, hJ₁⟩ := AuxNs1686.AuxNs3805.aux_decl_337 w J hω hn hlo hY h_step_23329 hee h_step_35702 h_step_35642 aux_sym_903
    have hst : (t.trunc t.n).aux_sym_3831 = (t.trunc L.n).aux_sym_3831 := by rw [h_step_25519]
    have aux_sym_6778 := le_of_zmod_log_lem_12 w (hst ▸ J₁) J' hX h_step_54353
      (fun x => ((x.val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      (le_trans h_step_20491 h_step_23329)
    rw [AuxNs1686.AuxNs3805.eq_of_nnreal_lem_152, hJ₁, hJ'] at aux_sym_6778
    rw [zmod_lem_139 _ h_step_30573 X]
    calc _ ≤ _ := aux_sym_6778
      _ ≤ 1 / (2 * sc.T) + 1 / (2 * sc.T) := add_le_add (by rw [aux_sym_876]; exact h_step_31185) h_step_27984
      _ = 1 / sc.T := by field_simp; ring

end aux_sym_9833
