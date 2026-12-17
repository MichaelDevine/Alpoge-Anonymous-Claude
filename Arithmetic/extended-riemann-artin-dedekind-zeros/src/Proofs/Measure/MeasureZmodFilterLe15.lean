module
public import Proofs.Measure.MeasureZmodFilter38
import Proofs.Measure.MeasureZmodFilterNeZero2
import Proofs.Measure.MeasureFilterExp6
import Proofs.Measure.MeasureMatrixFilter11
import Proofs.Measure.MeasurableMeasureZmodEq9
import Proofs.Measure.MeasureZmodFilter5
import Proofs.Measure.MeasureExpNnrealEq
import Proofs.Measure.MeasureZmodPrime122
import Proofs.ZMod.ZmodNnreal9
import Proofs.Finset.ExpLogNnrealLe6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142.AuxNs4769
open aux_sym_10207.aux_sym_142
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

private theorem aux_le_lem_4037 {Θ : ℝ} (hΘ : 2 ≤ Θ) (x : ℕ) : (x : ℝ) ≤ Θ ^ x :=
  calc (x : ℝ) ≤ 2 ^ x := by exact_mod_cast Nat.lt_two_pow_self.le
    _ ≤ Θ ^ x := pow_le_pow_left₀ (by norm_num) hΘ x

private theorem aux_le_lem_7914 {Θ T x : ℝ} {c : ℕ} (hΘ : 0 ≤ Θ) (h : Θ ^ c ≤ T) (hx : 0 ≤ x) :
    Θ ^ ((c : ℝ) * x) ≤ T ^ x := by
  rw [Real.rpow_mul hΘ, Real.rpow_natCast]
  exact Real.rpow_le_rpow (pow_nonneg hΘ c) h hx

private theorem aux_le_lem_2092 {Θ T x : ℝ} {c : ℕ} (hΘ : 0 < Θ) (h : Θ ^ c ≤ T) (hx : 0 ≤ x) :
    T ^ (-x) ≤ Θ ^ (-((c : ℝ) * x)) := by
  have hT : 0 ≤ T := (pow_pos hΘ c).le.trans h
  rw [Real.rpow_neg hT, Real.rpow_neg hΘ.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hΘ _) (aux_le_lem_7914 hΘ.le h hx)

private theorem of_zmod_lem_132 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {τ' e e' : ℝ} {y : AuxStruct302 w (∀ α, ZMod (q α))}
    {yp : ∀ P : Nat.Primes, (aux_sym_1797 → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : auxDef_258 sc τ' y yp e) (he : e ≤ e') : auxDef_258 sc τ' y yp e' := by
  intro X hX
  exact AuxNs26.AuxNs6603.mono sc.ω (h X hX) he fun P _ hP E hE h_step_37732 => (hP E hE h_step_37732).trans he

theorem aux_lem_9896 (hTS : AuxNs77.zmodExpLogDef_2) (h_step_8873 : aux_sym_9833.expNnrealDef_4) : zmodExpLogDef := by
  obtain ⟨h_step_29003, h_step_54020⟩ := exp_log_ne_zero_lem_3 hTS
  obtain ⟨h_step_47366, h_step_27436⟩ := aux_sym_3255 h_step_8873
  obtain ⟨h_step_51312, h_step_42678⟩ := exp_log_ne_zero_lem_11
  refine ⟨h_step_29003 + h_step_47366 + h_step_51312, fun ce hce A => ?_⟩
  obtain ⟨C, aux_sym_8218, hq⟩ := h_step_54020 ce (by omega) (A + 1)
  obtain ⟨c₂, hmo⟩ := h_step_27436 ce (aux_sym_8218 + 1)
  set s : ℕ := aux_sym_8218 + c₂ + h_step_51312 + 20 * ce + 729 * A + 20000 with hs
  refine ⟨C, 1000000 * s * s, ?_⟩
  intro w sc g hR h_step_2235 hG h_step_50137 h_step_29810 he Θ r m k hm1 aux_sym_1068 hrn h_step_8765 hΘ aux_sym_7601 h_step_55190 hβ hη ϖ i₀ hi₀ h_step_19059 hϖ f hf hft
  set c : ℕ := 1000000 * s * s with hc
  have hs1 : 1 ≤ s := by omega
  have h_step_54529 : 10000 + 20 * ce ≤ s := by omega
  have aux_sym_9897 : 1000000 * s ≤ c := Nat.le_mul_of_pos_right _ hs1
  have hss : s * s ≤ c := by
    rw [hc, mul_assoc]
    exact Nat.le_mul_of_pos_left (s * s) (by norm_num)
  have hcs : s ≤ c := le_trans (Nat.le_mul_of_pos_left s (by norm_num)) aux_sym_9897
  have h_step_9736 : (aux_sym_8218 + c₂ + 9) * aux_sym_8218 ≤ c := le_trans (Nat.mul_le_mul (by omega) (by omega)) hss
  have h_step_34892 : ∀ a : ℕ, a ≤ s → a * 1000000 ≤ c := fun a ha =>
    le_trans (Nat.mul_le_mul_right _ ha) (by rw [mul_comm]; exact aux_sym_9897)
  have h_step_29876 : ∀ a : ℕ, a ≤ s → 1000 * a ≤ c := fun a ha =>
    le_trans (by rw [mul_comm]; exact Nat.mul_le_mul_left a (by norm_num : 1000 ≤ 1000000)) (h_step_34892 a ha)
  have hle : ∀ a : ℕ, a ≤ s → a ≤ c := fun a ha => le_trans ha hcs
  have hc0 : c ≠ 0 := Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (by omega : 0 < s) hcs)
  have h_step_23845 : 0 < Θ := by linarith
  have h_step_36657 : 1 ≤ Θ := by linarith
  have aux_sym_9572 : 1 ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4786 : 0 < sc.T := by linarith
  have aux_sym_5406 : ∀ a : ℕ, a ≤ c → Θ ^ a ≤ sc.T := fun a ha => (pow_le_pow_right₀ h_step_36657 ha).trans aux_sym_7601
  have aux_sym_5102 : ∀ a : ℕ, 1000 * a ≤ c → Θ ^ a ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro a ha
    calc Θ ^ a = Θ ^ ((a : ℕ) : ℝ) := (Real.rpow_natCast Θ a).symm
      _ ≤ Θ ^ ((c : ℝ) * (1 / 1000)) := by
          refine Real.rpow_le_rpow_of_exponent_le h_step_36657 ?_
          have : (1000 * a : ℕ) ≤ (c : ℕ) := ha
          have h' : ((1000 * a : ℕ) : ℝ) ≤ c := by exact_mod_cast this
          push_cast at h'
          linarith
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := aux_le_lem_7914 h_step_23845.le aux_sym_7601 (by norm_num)
  have h_step_7507 : Θ ≤ Θ ^ 3 := le_self_pow₀ h_step_36657 (by norm_num)
  have h_step_18324 : 100 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hΘ h_step_23845.le
  have h_step_8675 : 5 * Θ + 4 ≤ Θ ^ 2 := by rw [sq]; linarith
  have h_step_10953 : 1 ≤ g.β := by
    have h1 : 1 ≤ sc.T ^ c := one_le_pow₀ aux_sym_9572
    exact h1.trans h_step_2235.2.2.1
  have h_step_17974 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  have aux_sym_4939 : 1 ≤ sc.G := by linarith [sc.aux_sym_5686, sc.aux_sym_10381]
  have h_step_7385 : ∀ a : ℕ, a ≤ c → sc.G ^ a ≤ sc.ω.Λ := fun a ha => (pow_le_pow_right₀ aux_sym_4939 ha).trans h_step_29810
  have h_step_30913 : ∀ a : ℕ, a ≤ c → (g.β * sc.T) ^ a ≤ sc.G := fun a ha => (pow_le_pow_right₀ h_step_17974 ha).trans hG
  have h_step_37784 : m ≤ r := by omega
  have hrR : (r : ℝ) = m + k := by exact_mod_cast aux_sym_1068.symm
  obtain ⟨q, q', N₁, R, iq, h_step_2465, iN, J, aux_sym_7561, hN₁, h_step_1414, h_step_22689, hlq, h_step_18468, h_step_11863, hR1, h_step_2433⟩ :=
    hmo c (hle _ (by omega)) w sc g (aux_sym_9833.AuxNs1240.mono (by omega) hR) h_step_2235 hG h_step_50137 h_step_29810 he Θ r m k hm1 aux_sym_1068 hrn h_step_8765 hΘ aux_sym_7601 h_step_55190 hβ
      hη ϖ i₀ ⌈C * Real.log Θ / g.η⌉₊ hi₀ h_step_19059 hϖ f hf hft
  haveI := iq
  haveI := h_step_2465
  haveI := iN
  have h_step_27044 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_step_27720 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have h_step_7190 : (1 : ℝ) ≤ N₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N₁)
  have h_step_41390 : (1 : ℝ) ≤ Θ ^ (((aux_sym_8218 + 1 : ℕ) : ℝ) * Θ) := Real.one_le_rpow h_step_36657 (by positivity)
  have h_step_20127 : (N₁ : ℝ) ≤ q' := le_trans (le_mul_of_one_le_right (by positivity) h_step_41390) h_step_1414
  have h_step_21381 : (q' : ℝ) ≤ q := by
    refine le_trans ?_ h_step_22689
    have h3 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    have h_step_53901 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ aux_sym_9572
    have hr1 : (1 : ℝ) ≤ r + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    have h1 : (1 : ℝ) ≤ 3 ^ r * (r + 1) * sc.T ^ 10 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h3 hr1) h_step_53901
    calc (q' : ℝ) = q' * 1 := by ring
      _ ≤ q' * (3 ^ r * (r + 1) * sc.T ^ 10) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = q' * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
  have h_step_31768 : 0 ≤ Real.log q := Real.log_nonneg h_step_27044
  have h_step_12648 : Real.log q' ≤ Real.log q := Real.log_le_log (by linarith) h_step_21381
  have h_step_8977 : Real.log N₁ ≤ Real.log q := Real.log_le_log (by linarith) (h_step_20127.trans h_step_21381)
  set Z : ℝ := ((aux_sym_8218 + c₂ + 6 : ℕ) : ℝ) * Θ ^ 3 with aux_sym_5944
  have h_step_48058 : 0 ≤ Θ ^ 3 := (pow_pos h_step_23845 3).le
  have h_step_52626 : Θ ^ 3 ≤ Z :=
    le_mul_of_one_le_left h_step_48058 (by exact_mod_cast (by omega : 1 ≤ aux_sym_8218 + c₂ + 6))
  have h_step_10079 : Z ≤ Θ ^ (aux_sym_8218 + c₂ + 9) := by
    rw [aux_sym_5944, show aux_sym_8218 + c₂ + 9 = (aux_sym_8218 + c₂ + 6) + 3 by omega, pow_add]
    exact mul_le_mul_of_nonneg_right (aux_le_lem_4037 (by linarith) _) h_step_48058
  have h_step_14398 : Real.log q ≤ Z := by
    refine hlq.trans ?_
    rw [aux_sym_5944]
    refine mul_le_mul_of_nonneg_right ?_ h_step_48058
    push_cast
    linarith
  have h_step_34391 : 100 ≤ Z := by linarith
  have hZT : Z ^ 1000000 ≤ sc.T := by
    calc Z ^ 1000000 ≤ (Θ ^ (aux_sym_8218 + c₂ + 9)) ^ 1000000 := pow_le_pow_left₀ (by linarith) h_step_10079 _
      _ = Θ ^ ((aux_sym_8218 + c₂ + 9) * 1000000) := (pow_mul _ _ _).symm
      _ ≤ sc.T := aux_sym_5406 _ (h_step_34892 _ (by omega))
  have h_step_5598 : Real.log q ^ aux_sym_8218 ≤ sc.T := by
    calc Real.log q ^ aux_sym_8218 ≤ (Θ ^ (aux_sym_8218 + c₂ + 9)) ^ aux_sym_8218 := pow_le_pow_left₀ h_step_31768 (h_step_14398.trans h_step_10079) _
      _ = Θ ^ ((aux_sym_8218 + c₂ + 9) * aux_sym_8218) := (pow_mul _ _ _).symm
      _ ≤ sc.T := aux_sym_5406 _ h_step_9736
  have h_step_11388 : Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hP := pow_pos h_step_23845 (aux_sym_8218 + c₂ + 9)
    have h1 : Real.log q + Real.log q' ≤ Θ ^ (aux_sym_8218 + c₂ + 10) := by
      calc Real.log q + Real.log q' ≤ 2 * Θ ^ (aux_sym_8218 + c₂ + 9) := by linarith
        _ ≤ Θ ^ (aux_sym_8218 + c₂ + 9) * Θ := by
          have := mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ)      ≤ Θ) hP.le
          linarith
        _ = Θ ^ (aux_sym_8218 + c₂ + 10) := (pow_succ _ _).symm
    exact h1.trans (aux_sym_5102 _ (h_step_29876 _ (by omega)))
  have h_step_49767 : (m : ℝ) + k + 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : (m : ℝ) + k + 4 ≤ Θ ^ 2 := by rw [← hrR]; linarith
    exact this.trans (aux_sym_5102 2 (h_step_29876 _ (by omega)))
  have h_step_22233 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast h_step_37784) h_step_8765
  have h_step_22908 : (5 * m : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (by linarith : (5 * m : ℝ) + 4 ≤ Θ ^ 2).trans (aux_sym_5102 2 (h_step_29876 _ (by omega)))
  have h_step_34463 : Real.exp (i₀ * g.η) ≤ sc.T := by
    refine le_trans (Real.exp_le_exp.2 ?_) h_step_2235.2.1
    have : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (by omega : i₀ ≤ g.K)
    exact mul_le_mul_of_nonneg_right this g.fld_2681.le
  have h_step_34010 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.fld_2681.le)
  have h_step_49283 : sc.T ^ 2 ≤ g.β := (pow_le_pow_right₀ aux_sym_9572 (hle 2 (by omega))).trans h_step_2235.2.2.1
  have h_step_18296 : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right g.fld_2271.le h_step_34010
  have aux_sym_10464 : 100 * sc.T ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right sc.aux_sym_5686 aux_sym_4786.le
  have h_step_3930 : sc.T ≤ (ϖ : ℝ) := by rw [hϖ]; linarith
  have h_step_10152 : g.β * sc.T ≤ sc.G := (le_self_pow₀ h_step_17974 hc0).trans hG
  have h_step_29110 : g.β * Real.exp (i₀ * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left h_step_34463 g.fld_2271.le
  have h_step_27148 : (ϖ : ℝ) ≤ sc.G := by rw [hϖ]; linarith
  have h_step_47396 : (R : ℝ) ≤ sc.G ^ 4 := h_step_2433.trans (pow_le_pow_right₀ aux_sym_4939 (by norm_num))
  have h_step_30683 : (3 : ℝ) ^ m * (m + 1) * q' * sc.T ^ 10 ≤ q := by
    refine le_trans ?_ h_step_22689
    have h3 : (3 : ℝ) ^ m ≤ 3 ^ r := pow_le_pow_right₀ (by norm_num) h_step_37784
    have hm' : (m : ℝ) + 1 ≤ r + 1 := by
      have : (m : ℝ) ≤ r := by exact_mod_cast h_step_37784
      linarith
    have hA : (3 : ℝ) ^ m * (m + 1) ≤ 3 ^ r * (r + 1) := mul_le_mul h3 hm' (by positivity) (by positivity)
    have hB : (0 : ℝ) ≤ q' * sc.T ^ 10 := mul_nonneg (by positivity) (pow_nonneg aux_sym_4786.le _)
    calc (3 : ℝ) ^ m * (m + 1) * q' * sc.T ^ 10 = (3 ^ m * (m + 1)) * (q' * sc.T ^ 10) := by ring
      _ ≤ (3 ^ r * (r + 1)) * (q' * sc.T ^ 10) := mul_le_mul_of_nonneg_right hA hB
      _ = q' * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
  have h_step_36575 := hq w sc g (aux_sym_9833.AuxNs1240.mono (by omega) hR) (aux_sym_9833.AuxNs3631.aux_lem_15531 h_step_2235 (hle _ (by omega)))
    (h_step_30913 aux_sym_8218 (hle _ (by omega))) h_step_50137 (h_step_7385 aux_sym_8218 (hle _ (by omega))) he Θ r m k hm1 aux_sym_1068 hrn h_step_8765 hΘ (aux_sym_5406 aux_sym_8218 (hle _ (by omega))) h_step_55190 hβ
    hη ϖ i₀ hi₀ h_step_19059 hϖ f hf hft q q' N₁ R
    (le_trans (Real.rpow_le_rpow_of_exponent_le h_step_36657 (by push_cast; rw [add_mul, one_mul]; linarith)) hN₁)
    (le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h_step_36657 (by push_cast; rw [add_mul, one_mul]; linarith))
      (by positivity)) h_step_1414)
    h_step_22689 h_step_5598 h_step_18468 h_step_11863 hR1 h_step_2433 J aux_sym_7561
  have h_step_49632 := h_step_42678 w sc g (aux_sym_9833.AuxNs1240.mono (by omega) hR) (h_step_30913 h_step_51312 (hle _ (by omega))) h_step_50137 (h_step_7385 h_step_51312 (hle _ (by omega))) Θ r
    m k hm1 aux_sym_1068 hrn h_step_8765 hΘ (aux_sym_5406 h_step_51312 (hle _ (by omega))) h_step_55190 hβ hη ϖ i₀ h_step_19059 hϖ f hf hft R hR1 h_step_47396 q q' h_step_22689 h_step_11388 h_step_18468 J
  have h_step_50180 := (log_le_of_nnreal_lem_11 h_step_50137 h_step_49767 (aux_sym_10207.MeasureZmodNs45.aux_lem_1722 g f hf)
    (aux_sym_10207.aux_sym_142.AuxNs3728.aux_le_lem_3636 g f) J h_step_30683 h_step_11388 h_step_18468 (h_step_7385 100 (hle _ (by omega))) h_step_3930 h_step_27148 hR1 h_step_47396).1
  have h_step_35743 : Real.log N₁ ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans h_step_8977 (le_trans (by linarith [Real.log_nonneg h_step_27720]) h_step_11388)
  have h_step_13873 := nnreal_le_of_log_lem h_step_50137 g (by omega : m ≤ sc.n) h_step_22908 i₀ ⌈C * Real.log Θ / g.η⌉₊ ⌈Real.log 2 / g.η⌉₊ aux_sym_7561 h_step_11863
    h_step_35743
  have h_step_45179 : 0 ≤ aux_sym_7357.aux_decl_302 sc 6 := Real.rpow_nonneg aux_sym_4786.le _
  have h_step_4952 : aux_sym_7357.aux_decl_302 sc 5 ≤ aux_sym_7357.aux_decl_302 sc 6 := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_1128 : aux_sym_7357.aux_decl_302 sc 6 ≤ Θ ^ (-((A : ℝ) + 10)) := by
    have h1 := aux_le_lem_2092 (x := (1 / 3 : ℝ) ^ 6) h_step_23845 aux_sym_7601 (by norm_num)
    unfold aux_sym_7357.aux_decl_302
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le h_step_36657 ?_)
    have : ((729 * (A + 10) : ℕ) : ℝ) ≤ c := by exact_mod_cast le_trans (Nat.mul_le_mul_right _ (by norm_num : 729 ≤ 1000)) (h_step_29876 (A + 10) (by omega))
    push_cast at this
    norm_num
    linarith
  have hu : 0 < Θ ^ (-(A : ℝ)) := Real.rpow_pos_of_pos h_step_23845 _
  have h_step_42554 : Θ ^ (-((A : ℝ) + 10)) ≤ Θ ^ (-(A : ℝ)) / 10000 := by
    rw [show -((A : ℝ) + 10) = -(A : ℝ) + (-10) by ring, Real.rpow_add h_step_23845]
    have h_step_42131 : Θ ^ (-10 : ℝ) ≤ 1 / 10000 := by
      rw [Real.rpow_neg h_step_23845.le]
      have h2 : (10000 : ℝ) ≤ Θ ^ (10 : ℝ) := by
        have h3 : Θ ^ (2 : ℝ) ≤ Θ ^ (10 : ℝ) := Real.rpow_le_rpow_of_exponent_le h_step_36657 (by norm_num)
        rw [Real.rpow_two, sq] at h3
        have h4 : (100 : ℝ) * 100 ≤ Θ * Θ := mul_le_mul hΘ hΘ (by norm_num) h_step_23845.le
        linarith
      rw [one_div]
      exact inv_anti₀ (by norm_num) h2
    calc Θ ^ (-(A : ℝ)) * Θ ^ (-10 : ℝ) ≤ Θ ^ (-(A : ℝ)) * (1 / 10000) := mul_le_mul_of_nonneg_left h_step_42131 hu.le
      _ = Θ ^ (-(A : ℝ)) / 10000 := by ring
  have h1 : Θ ^ (-((A + 1 : ℕ) : ℝ)) ≤ Θ ^ (-(A : ℝ)) / 100 := by
    rw [show -((A + 1 : ℕ) : ℝ) = -(A : ℝ) + (-1) by push_cast; ring, Real.rpow_add h_step_23845, Real.rpow_neg_one]
    have h_step_48525 : Θ⁻¹ ≤ 1 / 100 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) hΘ
    calc Θ ^ (-(A : ℝ)) * Θ⁻¹ ≤ Θ ^ (-(A : ℝ)) * (1 / 100) := mul_le_mul_of_nonneg_left h_step_48525 hu.le
      _ = Θ ^ (-(A : ℝ)) / 100 := by ring
  have ho : 10 * aux_sym_7357.aux_decl_302 sc 5 ≤ sc.T ^ (-(1 / 400 : ℝ)) := by
    have h_step_6220 : (10 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := (by rw [pow_one]; linarith : (10 : ℝ) ≤ Θ ^ 1).trans (aux_sym_5102 1 (h_step_29876 _ (by omega)))
    unfold aux_sym_7357.aux_decl_302
    calc 10 * sc.T ^ (-((1 / 3 : ℝ) ^ 5)) ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-((1 / 3 : ℝ) ^ 5)) :=
          mul_le_mul_of_nonneg_right h_step_6220 (Real.rpow_nonneg aux_sym_4786.le _)
      _ = sc.T ^ (1 / 1000 + -((1 / 3 : ℝ) ^ 5)) := (Real.rpow_add aux_sym_4786 _ _).symm
      _ ≤ sc.T ^ (-(1 / 400 : ℝ)) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_52891 : 1 / sc.T ≤ 10 * aux_sym_7357.aux_decl_302 sc 5 := by
    unfold aux_sym_7357.aux_decl_302
    have h_step_48525 : 1 / sc.T = sc.T ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
    rw [h_step_48525]
    have h2 : sc.T ^ (-1 : ℝ) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    linarith [Real.rpow_nonneg aux_sym_4786.le (-((1 / 3 : ℝ) ^ 5))]
  have h_step_31128 : sc.τ ≠ 0 := sc.aux_sym_3445.ne'
  have h_step_41579 : sc.T / sc.τ ≤ g.β * sc.T := by
    have h_step_48525 : sc.T / sc.τ ≤ sc.T / g.β⁻¹ :=
      div_le_div_of_nonneg_left aux_sym_4786.le (inv_pos.2 g.fld_2271) hR.1.2
    rw [div_inv_eq_mul] at h_step_48525
    linarith
  have h_step_17399 : g.β * sc.T ≤ Real.exp Θ := by
    rw [← Real.exp_log (by linarith : 0 < g.β * sc.T)]
    exact Real.exp_le_exp.2 hβ
  have h_step_44275 : Real.exp Θ ≤ Θ ^ (((aux_sym_8218 + 1 : ℕ) : ℝ) * Θ) := by
    rw [Real.rpow_def_of_pos h_step_23845]
    apply Real.exp_le_exp.2
    have hl : 1 ≤ Real.log Θ := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have hc1 : (1 : ℝ) ≤ ((aux_sym_8218 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ aux_sym_8218 + 1)
    have hP : 1 ≤ Real.log Θ * ((aux_sym_8218 + 1 : ℕ) : ℝ) := one_le_mul_of_one_le_of_one_le hl hc1
    calc Θ = 1 * Θ := by ring
      _ ≤ (Real.log Θ * ((aux_sym_8218 + 1 : ℕ) : ℝ)) * Θ := mul_le_mul_of_nonneg_right hP h_step_23845.le
      _ = Real.log Θ * (((aux_sym_8218 + 1 : ℕ) : ℝ) * Θ) := by ring
  have h_step_48168 : (N₁ : ℝ) ≤ sc.τ / sc.T * q' := by
    have h_step_53543 : 0 ≤ sc.τ / sc.T := div_nonneg sc.aux_sym_3445.le aux_sym_4786.le
    calc (N₁ : ℝ) = sc.τ / sc.T * (N₁ * (sc.T / sc.τ)) := by field_simp
      _ ≤ sc.τ / sc.T * (N₁ * Θ ^ (((aux_sym_8218 + 1 : ℕ) : ℝ) * Θ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h_step_41579.trans (h_step_17399.trans h_step_44275)) (by positivity)) h_step_53543
      _ ≤ sc.τ / sc.T * q' := mul_le_mul_of_nonneg_left h_step_1414 h_step_53543
  have h_step_15342 : 10 * sc.Y ^ sc.n ≤ sc.τ / sc.T * N₁ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ aux_sym_4786]
    linarith
  have h_step_26919 : ((((5 * r - k : ℕ) : ℝ≥0)) : ℝ) ≤ Z := by
    rw [NNReal.coe_natCast]
    have h_step_48525 : ((5 * r - k : ℕ) : ℝ) ≤ 5 * r := by
      have : (5 * r - k : ℕ) ≤ 5 * r := Nat.sub_le _ _
      exact_mod_cast this
    have h_step_35800 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ h_step_36657 (by norm_num)
    linarith
  have h_step_42509 : (Fintype.card (Unit × Fin (m + 1)) : ℝ) ≤ Z := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    have h_step_35800 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ h_step_36657 (by norm_num)
    linarith
  refine ⟨q', N₁, h_step_2465, iN, zmodNnrealDef m k J q' ϖ R, AuxStruct302.smul (5 * m : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (aux_sym_7561 α).toAuxStruct96.toAuxStruct302),
    sc.τ / sc.T, Θ ^ (-((A + 1 : ℕ) : ℝ)), 20 * aux_sym_7357.aux_decl_302 sc 6, 10 * aux_sym_7357.aux_decl_302 sc 5, Z, ?_⟩
  have h_step_1099 : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ := h_step_7385 (10000 + 20 * ce) (hle _ h_step_54529)
  refine ⟨h_step_34391, hZT, h_step_55190.trans (h_step_7507.trans h_step_52626), h_step_1099, div_pos sc.aux_sym_3445 aux_sym_4786, div_le_self sc.aux_sym_3445.le aux_sym_9572,
    h_step_15342, h_step_8977.trans h_step_14398, h_step_48168, h_step_12648.trans h_step_14398, h_step_26919, h_step_42509, h_step_36575, ?_, ?_, ?_, h_step_49632, ?_, ?_, ?_⟩
  · exact ho
  · exact AuxNs207.aux_lem_32701 h_step_50180 (pow_le_pow_right₀ aux_sym_4939 (by norm_num)) (pow_le_pow_right₀ aux_sym_4939 (by norm_num)) le_rfl
  · exact AuxNs207.aux_lem_32701 h_step_13873.2 (pow_le_pow_right₀ aux_sym_4939 (by norm_num)) (pow_le_pow_right₀ aux_sym_4939 (by norm_num)) h_step_52891
  · exact of_zmod_lem_132 h_step_13873.1 (by linarith)
  · linarith
  · linarith

end aux_sym_10207.aux_sym_142.AuxNs4769
