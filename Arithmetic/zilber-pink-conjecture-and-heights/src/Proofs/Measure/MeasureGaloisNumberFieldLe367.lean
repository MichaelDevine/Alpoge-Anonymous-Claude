module
public import Proofs.Measure.MeasureGaloisNumberField310
public import Proofs.Measure.MeasurableMeasureGalois14
public import Proofs.Measure.MeasureGaloisNumberFieldNonempty4
public import Proofs.Measure.MeasureGaloisNumberField327
public import Proofs.Measure.MeasureZmodNnreal37
public import Proofs.Measure.MeasureDistLog11
public import Proofs.Measure.MeasurableMeasureGaloisNe2
public import Proofs.Galois.GaloisNumberFieldAlgHomLe70
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.General.ExpLogSqrt14
public import Proofs.Measure.MeasurableIndicatorLe2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

private theorem aux_le_lem_2263 {c : ℕ} {T lam lo hi S : ℝ} (hD : ExpLogNs9.AuxStruct29 c T lam lo hi S) :
    3 * (Real.sqrt ((100 * T ^ 2)⁻¹ + 1 / S) + 1 / S) ≤ 1 / (2 * T) := by
  have hT := hD.aux_lem_30024
  have aux_sym_4786 : 0 < T := by linarith
  have hA : 0 < 100 * T ^ 2 := by positivity
  have h1 : 1 / S ≤ (100 * T ^ 2)⁻¹ := by rw [one_div]; exact inv_anti₀ hA hD.aux_le_lem_10605
  have hu : (100 * T ^ 2)⁻¹ = 1 / 100 * T⁻¹ ^ 2 := by ring
  have aux_sym_6589 : 1 / (2 * T) = 1 / 2 * T⁻¹ := by ring
  have aux_sym_8999 : 0 < T⁻¹ := inv_pos.2 aux_sym_4786
  have hi1 : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  rw [hu] at h1 ⊢
  have hsq : Real.sqrt (1 / 100 * T⁻¹ ^ 2 + 1 / S) ≤ 3 / 20 * T⁻¹ := by
    calc Real.sqrt (1 / 100 * T⁻¹ ^ 2 + 1 / S) ≤ Real.sqrt ((3 / 20 * T⁻¹) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [h1, sq_nonneg T⁻¹])
      _ = 3 / 20 * T⁻¹ := Real.sqrt_sq (by positivity)
  rw [aux_sym_6589]
  nlinarith [hsq, h1, aux_sym_8999, hi1]

set_option maxHeartbeats 800000 in
theorem aux_lem_1271 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (h : expLogDef_3 L) :
    expLogDef_2 L := by
  obtain ⟨aux_sym_3954, hW⟩ := h
  refine ⟨ExpLogNs9.aux_sym_10904 (aux_sym_3954 + 4), ?_⟩
  intro w β T hT h_step_14040 n j lam lo hi Y Y₀ ω q _ h_step_29166 hjn aux_sym_6910 hlo hlh hhi hwi h_step_7003 h_step_8188 hΛ h_step_9267 h_step_38262
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (100 * T ^ 2) ^ (aux_sym_3954 + 4 + 1) := ⟨_, rfl⟩
  have aux_sym_8036 : ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have h1 := ω.aux_sym_7409
    rw [he, Finset.sum_empty] at h1
    norm_num at h1
  obtain ⟨P₀, hP₀⟩ := aux_sym_8036
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have hc0 : ExpLogNs9.aux_sym_10904 (aux_sym_3954 + 4) ≠ 0 := by have := ExpLogNs9.aux_le_lem_5511 (aux_sym_3954 + 4); omega
  have h_step_24759 : T ≤ lam := (le_self_pow₀ aux_sym_9572 hc0).trans aux_sym_6910
  have h_step_32984 : (1 : ℝ) ≤ lam := by linarith
  have h_step_45268 : lam ≤ lam ^ ExpLogNs9.aux_sym_10904 (aux_sym_3954 + 4) := le_self_pow₀ h_step_32984 hc0
  have h_step_45060 : (1 : ℝ) ≤ lam ^ ExpLogNs9.aux_sym_10904 (aux_sym_3954 + 4) := one_le_pow₀ h_step_32984
  have h_step_54236 := (hwi P₀ hP₀).1
  have h_step_37588 := (hwi P₀ hP₀).2
  have h_step_48149 : 0 < Y := by
    have h7 : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast ω.aux_sym_9979 P₀ hP₀
    linarith
  have h_step_29956 : Y ≤ Real.exp T := by
    rw [← Real.exp_log h_step_48149]; exact Real.exp_le_exp.2 h_step_8188
  have hD : ExpLogNs9.AuxStruct29 (aux_sym_3954 + 4) T lam lo hi S := ⟨hT, aux_sym_6910, hlo, hlh, hhi, by linarith, hS⟩
  have h_step_27044 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_step_7959 : Real.log q ≤ T := (Real.log_le_iff_le_exp h_step_27044).2 h_step_38262
  have h_step_29079 : 0 ≤ Y ^ n := pow_nonneg h_step_48149.le n
  have h_step_43576 : ∀ P ∈ ω.S, ((P : ℕ) : ℝ) ^ n ≤ Y ^ n := fun P hP =>
    pow_le_pow_left₀ (Nat.cast_nonneg _) (hwi P hP).2 n
  have h_step_56121 : ∀ P ∈ ω.S, (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ T := by
    intro P hP
    have h_step_5230 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.prop.pos
    rw [← Real.log_pow]
    refine le_trans (Real.log_le_log (pow_pos h_step_5230 n) ?_) h_step_7959
    calc ((P : ℕ) : ℝ) ^ n ≤ Y ^ n := h_step_43576 P hP
      _ ≤ Y ^ n * lam ^ ExpLogNs9.aux_sym_10904 (aux_sym_3954 + 4) := le_mul_of_one_le_right h_step_29079 h_step_45060
      _ ≤ q := h_step_9267
  have hS0 : 0 < S := by linarith [hD.aux_le_lem_6207]
  have h_step_23329 : (1 : ℝ) ≤ 100 * T ^ 2 := by nlinarith
  have h_step_24761 : T ≤ 100 * T ^ 2 := by nlinarith
  have h_step_40367 : (100 : ℝ) ≤ 100 * T ^ 2 := by nlinarith
  have hcard : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := AuxNs1686.card_le_lem_138 w
  have h_step_35407 : 0 ≤ w.aux_sym_9065 := le_trans (Nat.cast_nonneg _) hcard
  have h_step_49661 : w.aux_sym_9065 ^ 10 ≤ S := by
    calc w.aux_sym_9065 ^ 10 ≤ T ^ 10 := pow_le_pow_left₀ h_step_35407 h_step_14040 10
      _ = (T ^ 2) ^ 5 := by ring
      _ ≤ (100 * T ^ 2) ^ 5 := pow_le_pow_left₀ (by positivity) (by nlinarith) 5
      _ ≤ (100 * T ^ 2) ^ (aux_sym_3954 + 4 + 1) := pow_le_pow_right₀ h_step_23329 (by omega)
      _ = S := hS.symm
  have hIn : w.AuxStruct101 ω := h_step_7003.2.1
  have hreg : w.AuxNs6363 ω S ((hi * S) ^ 50) :=
    ⟨⟨by nlinarith [hD.aux_le_lem_10605], hD.aux_le_lem_10369, hD.log_le_lem_519, hD.aux_lem_13516.trans hΛ⟩, hIn, h_step_49661⟩
  have hst : AuxNs2219 ω S n (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_55 j (Set.Ioc lo hi)) := by
    refine ⟨fun P _ => ⟨fun _ => aux_lem_710 hjn measurableSet_Ioc, fun _ m μ => ?_⟩, by simpa using hD.aux_le_lem_6207,
      fun P hP => (h_step_56121 P hP).trans hD.aux_le_lem_2878⟩
    have h1 : ((aux_sym_55 j (Set.Ioc lo hi) m μ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast aux_le_lem_7582 j _ m μ
    linarith [hD.aux_le_lem_6207]
  have h_step_34073 : w.AuxNs2627 ω S n (fun _ : Unit => q) := fun _ => ⟨by
    calc (Fintype.card w.D : ℝ) * Real.log q ≤ T * T :=
          mul_le_mul (hcard.trans h_step_14040) h_step_7959 (Real.log_natCast_nonneg q) (by linarith)
      _ = T ^ 2 := by ring
      _ ≤ 100 * T ^ 2 := by linarith [sq_nonneg T]
      _ ≤ S := hD.aux_le_lem_10605, fun P hP => by
    calc 4 * ((P : ℕ) : ℝ) ^ n * S ^ 20 = ((P : ℕ) : ℝ) ^ n * (4 * S ^ 20) := by ring
      _ ≤ Y ^ n * lam ^ ExpLogNs9.aux_sym_10904 (aux_sym_3954 + 4) := mul_le_mul (h_step_43576 P hP) hD.aux_le_lem_424 (by positivity) h_step_29079
      _ ≤ q := h_step_9267⟩
  have h_step_13241 : (100 * T ^ 2) ^ aux_sym_3954 ≤ (100 * T ^ 2) ^ (aux_sym_3954 + 4) := pow_le_pow_right₀ h_step_23329 (by omega)
  have h_step_26028 : (hi * S) ^ aux_sym_3954 ≤ (hi * S) ^ (aux_sym_3954 + 4) := pow_le_pow_right₀ hD.aux_le_lem_2771 (by omega)
  have h_step_5248 : 0 ≤ hi := by linarith [hD.aux_le_lem_9163]
  have h_step_3908 : w.AuxNs346 ω S n (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_55 j (Set.Ioc lo hi)) β (fun _ => q)
      (hi * (100 * T ^ 2) ^ aux_sym_3954) (100 * T ^ 2)⁻¹ := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have hz : (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_55 0 (Set.Ioc lo hi)) = 0 := by
        funext P u
        exact aux_eq_zero_lem_107 _
      rw [hz]
      intro X _
      exact (w.aux_lem_6942 ω hS0.le n _).mono (mul_nonneg h_step_5248 (pow_nonneg (by linarith) _)) (by positivity)
    · have hinv : (T ^ ExpLogNs9.aux_sym_10904 (aux_sym_3954 + 4))⁻¹ ≤ 1 := by simpa using inv_anti₀ one_pos (one_le_pow₀ aux_sym_9572)
      have h_step_13468 : (0 : ℝ) ≤ Y₀ := Nat.cast_nonneg _
      have h_step_44725 : (Y₀ : ℝ) < ((P₀ : ℕ) : ℝ) := by exact_mod_cast (h_step_7003.1 P₀ hP₀).1
      have h_step_18560 : (Y₀ : ℝ) ≤ Y := by linarith
      have h_step_45182 : lam ^ ExpLogNs9.aux_sym_10904 (aux_sym_3954 + 4) ≤ 2 * Y₀ := by
        nlinarith [(h_step_7003.1 P₀ hP₀).2, mul_le_of_le_one_right h_step_13468 hinv]
      have hSc : (S ^ (aux_sym_3954 + 4))⁻¹ ≤ (S ^ aux_sym_3954)⁻¹ :=
        inv_anti₀ (pow_pos hS0 _) (pow_le_pow_right₀ hD.aux_le_lem_6207    (by omega))
      have h_step_12496 : w.AuxNs1736 ω Y₀ (S ^ aux_sym_3954)⁻¹ := AuxNs1686.AuxNs1736.mono w (hD.aux_le_lem_7245.trans hSc) h_step_7003
      have h_step_11388 : (n : ℝ) * Real.log (2 * Y₀) ≤ 100 * T ^ 2 :=  by
        have h2p : (0 : ℝ) < 2 * Y₀ := by linarith
        have hl : Real.log (2 * Y₀) ≤ 1 + T := by
          have e := Real.log_le_log h2p (by linarith : (2 : ℝ)     * Y₀ ≤ 2 * Y)
          rw [Real.log_mul (by norm_num) h_step_48149.ne'] at e
          linarith [Real.log_two_lt_d9]
        have h_step_17229 : 0 ≤ Real.log (2 * Y₀) := Real.log_nonneg (by linarith)
        calc (n : ℝ) * Real.log (2 * Y₀) ≤ T * (1 + T) := mul_le_mul h_step_29166 hl h_step_17229 (by linarith)
          _ ≤ 100 * T ^ 2 := by nlinarith
      have h_step_50514 : (hi * S) ^ (aux_sym_3954 + 4) ≤ Y₀ := by linarith [hD.aux_le_lem_7940]
      have hq' : (Y₀ : ℝ) ^ n * (hi * S) ^ (aux_sym_3954 + 4) ≤ q :=
        (mul_le_mul (pow_le_pow_left₀ h_step_13468 h_step_18560 n) hD.aux_le_lem_8201
          (pow_nonneg (by linarith [hD.aux_le_lem_2771]) _) h_step_29079).trans h_step_9267
      have hq'' : (Y₀ : ℝ) ^ n * (hi * S) ^ aux_sym_3954 ≤ q :=
        (mul_le_mul_of_nonneg_left h_step_26028 (pow_nonneg h_step_13468 n)).trans hq'
      have hr1 : 1 ≤ S * hi / lo := by
        rw [le_div_iff₀ hD.aux_sym_10720, one_mul]
        exact hlh.le.trans (le_mul_of_one_le_left h_step_5248 hD.aux_le_lem_6207)
      have h_step_28292 : (S * hi / lo) ^ aux_sym_3954 ≤ lo :=
        (pow_le_pow_right₀ hr1 (by omega)).trans hD.aux_le_lem_8110
      have h_step_18511 : (q : ℝ) ≤ Real.exp (100 * T ^ 2) := h_step_38262.trans (Real.exp_le_exp.2 h_step_24761)
      exact hW w ω β S ((hi * S) ^ 50) (100 * T ^ 2) lo hi Y₀      n j q hreg (h_step_14040.trans h_step_24761) h_step_40367
        (h_step_13241.trans hD.aux_le_lem_2645) h_step_12496 h_step_11388 hj hjn hD.aux_le_lem_141 h_step_28292 hlh (h_step_26028.trans h_step_50514)
        (h_step_26028.trans (hD.aux_le_lem_8201.trans hΛ)) hq'' h_step_18511
  have he1 : (100 * T ^ 2)⁻¹ ≤ 1 := by simpa using inv_anti₀ one_pos h_step_23329
  have hB : hi * (100 * T ^ 2) ^ aux_sym_3954 ≤ (hi * S) ^ 50 :=
    (mul_le_mul_of_nonneg_left h_step_13241 h_step_5248).trans hD.aux_le_lem_5419
  have h_step_20195 := h_step_3908.exit hreg hst h_step_34073 hB (by positivity) he1
  have h_step_24901 : ∀ X : aux_sym_1797 → aux_sym_8728 w.D q, AuxNs2909 X → ∀ P ∈ ω.S, ∃ E : aux_sym_1797 → ZMod ((P : ℕ) ^ n),
      w.AuxNs4512 P n (aux_sym_358 S) E (w.algHomDef_175 β X) := by
    intro X hX P hP
    have hSp : P ∈ w.aux_sym_5458 := hIn (Finset.mem_coe.2 hP)
    obtain ⟨E, hE⟩ := w.aux_lem_4050 hSp (n := n) (β := β) hX
    refine ⟨E, hE.mono ?_⟩
    have hf := (h_step_34073 ()).2 P hP
    have h_step_14798 : (0 : ℝ) < S ^ 20 := pow_pos hS0 20
    have h_step_51406 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := pow_nonneg (Nat.cast_nonneg _) n
    unfold aux_sym_358
    rw [inv_pow, div_le_iff₀ h_step_27044]
    push_cast
    calc ((P : ℕ) : ℝ) ^ n = (S ^ 20)⁻¹ * (S ^ 20 * ((P : ℕ) : ℝ) ^ n) := (inv_mul_cancel_left₀ h_step_14798.ne' _).symm
      _ ≤ (S ^ 20)⁻¹ * q :=
        mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg h_step_51406 h_step_14798.le]) (inv_nonneg.2 h_step_14798.le)
  obtain ⟨ζ⟩ := aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxStruct96.nonempty_of_zmod_log_lem (aux_lem_710 hjn measurableSet_Ioc) (ϱ := 1)
    (fun i μ => aux_le_lem_7582 j _ i μ) (S := T) h_step_56121 hD.aux_le_lem_2934 hD.aux_le_lem_8851 h_step_24901 h_step_20195
  have h_step_1806 := aux_le_lem_2263 hD
  have h_step_29808 := hD.aux_le_lem_2080
  have aux_sym_4786 : 0 < T := by linarith
  have e2 : 1 / (2 * T) + 1 / (2 * T) = T⁻¹ := by ring
  have hTi : 0 ≤ T⁻¹ := inv_nonneg.2 aux_sym_4786.le
  have h_step_13691 : hi * (100 * T ^ 2) ^ aux_sym_3954 + S ^ 30 ≤ lam * T ^ ExpLogNs9.aux_sym_10904 (aux_sym_3954 + 4) := by
    nlinarith [hD.aux_sym_33, mul_le_mul_of_nonneg_left h_step_13241 h_step_5248]
  obtain ⟨ζ', -⟩ := aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxStruct96.mono w ζ hD.aux_le_lem_46 h_step_13691
    (by simp only [NNReal.coe_one, mul_one]; linarith) le_rfl (by linarith)
  exact ⟨ζ'⟩

end aux_sym_9833.Field.AuxNs305
