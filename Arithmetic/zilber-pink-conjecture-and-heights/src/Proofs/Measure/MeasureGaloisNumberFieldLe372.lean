module
public import Proofs.Measure.MeasureGaloisNumberField331
public import Proofs.Measure.MeasureGaloisNumberFieldLe381
public import Proofs.Galois.GaloisNumberFieldAlgHom42
public import Proofs.General.LogLe52
public import Proofs.Finset.SqrtFinsetSumLe3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AuxNs1686 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {aux_sym_3147 : κ → ℕ} [∀ α, NeZero (aux_sym_3147 α)] {aux_sym_9753 : ℕ} [NeZero aux_sym_9753]

theorem aux_le_lem_4606 {β T X : ℝ} (hβ : 0 ≤ β) (hT : 0 < T) (hX : 4 * T ≤ X) :
    β / X ≤ 3 * β / T / 4 := by
  have h_step_54353 : 0 < X := by linarith
  rw [div_div, div_le_div_iff₀ h_step_54353 (by positivity)]
  nlinarith

theorem aux_le_lem_7178 {T : ℝ} (hT : 2 ≤ T) {m : ℕ} (hm : 3 ≤ m) : 4 * T ≤ T ^ m := by
  have h3 : T ^ 3 ≤ T ^ m := pow_le_pow_right₀ (by linarith) hm
  have h4 : 4 ≤ T * T := by nlinarith
  have : 4 * T ≤ T ^ 3 := by
    calc 4 * T ≤ (T * T) * T := by nlinarith
      _ = T ^ 3 := by ring
  linarith

theorem aux_le_lem_10000 {T : ℝ} (hT : 2 ≤ T) {k : ℕ} (hk : 4 ≤ k) : 2 * T ^ 2 ≤ T ^ k := by
  have h4 : T ^ 4 ≤ T ^ k := pow_le_pow_right₀ (by linarith) hk
  have h2 : 4 ≤ T ^ 2 := by nlinarith
  have e : T ^ 4 = T ^ 2 * T ^ 2 := by ring
  nlinarith

theorem aux_le_lem_7219 {c aux_sym_6769 k c₁ : ℕ} (hc : 1000 * (aux_sym_6769 + 2) * (k + 2) * (c₁ + 2) ≤ c) : 200 * k ≤ c := by
  have h1 : 1 ≤ (aux_sym_6769 + 2) * (c₁ + 2) := by nlinarith
  nlinarith

theorem log_prod_le_of_finset_lem {Qs : Finset Nat.Primes} {T : ℝ} (hT : 1 ≤ T)
    (hQ : ∀ Q ∈ Qs, ((Q : ℕ) : ℝ) ≤ T) : Real.log ((∏ Q ∈ Qs, (Q : ℕ) : ℕ) : ℝ) ≤ T ^ 2 := by
  have hcard : (Qs.card : ℝ) ≤ T := by
    have h1 : Qs.card ≤ (Finset.Icc 1 ⌊T⌋₊).card := by
      apply Finset.card_le_card_of_injOn (fun Q : Nat.Primes => (Q : ℕ))
      · intro Q hQs
        simp only [Finset.coe_Icc, Set.mem_Icc, Finset.mem_Icc, Finset.mem_coe]
        exact ⟨Q.2.one_lt.le, Nat.le_floor (hQ Q hQs)⟩
      · intro a _ b _ h
        exact Subtype.ext h
    rw [Nat.card_Icc] at h1
    have h2 : (Qs.card : ℝ) ≤ (⌊T⌋₊ : ℝ) := by exact_mod_cast (by omega : Qs.card ≤ ⌊T⌋₊)
    exact h2.trans (Nat.floor_le (by linarith))
  rw [Nat.cast_prod, Real.log_prod (fun Q _ => by exact_mod_cast Q.2.ne_zero)]
  calc ∑ Q ∈ Qs, Real.log ((Q : ℕ) : ℝ) ≤ ∑ _Q ∈ Qs, T := by
        refine Finset.sum_le_sum fun Q hQs => ?_
        have hpos : (0 : ℝ) < ((Q : ℕ) : ℝ) := by exact_mod_cast Q.2.pos
        linarith [Real.log_le_sub_one_of_pos hpos, hQ Q hQs]
    _ = Qs.card * T := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ T * T := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ = T ^ 2 := by ring

namespace aux_sym_7425
variable (D : aux_sym_7425 w c c₁ k κ aux_sym_3147 aux_sym_9753)

set_option maxHeartbeats 800000 in
open Classical in
theorem of_exp_log_lem_3 {aux_sym_6769 : ℕ} (h_step_43568 : aux_sym_6769 ≤ c₁) (hk : 20 * c₁ + 2 ≤ k) (hc : 1000 * (aux_sym_6769 + 2) * (k + 2) * (c₁ + 2) ≤ c)
    {aux_sym_8248 B₁ B₂ δ κ' ρ E₀ : ℝ} (hδ : δ = (D.aux_sym_5316.T ^ 20)⁻¹) (hκ' : κ' = (D.aux_sym_5316.T ^ 20)⁻¹)
    (hρ : D.aux_sym_5316.T ^ 10 ≤ ρ) (h_step_47988 : 0 ≤ B₁) (hB₁ : B₁ ≤ (D.N * D.aux_sym_5316.T) ^ (c₁ + 2)) (h_step_11226 : 0 ≤ B₂)
    (hB₂ : B₂ ≤ (D.N * D.aux_sym_5316.T) ^ (c₁ + 2)) (h_step_8988 : 0 ≤ E₀)
    (h_step_35869 : E₀ ≤ (D.aux_sym_5316.T ^ 5)⁻¹ * Real.sqrt (Fintype.card κ * D.N)) (h_step_50071 : 0 ≤ aux_sym_8248)
    (h_step_50472 : aux_sym_8248 ≤ ∑ p ∈ D.Ps ∪ D.P₂, w.logCardDef_9 p * (min (D.auxDef_821 p) (D.g.β * D.sc.T) *
      Real.sqrt (Fintype.card κ * D.N * D.z)))
    (hG' : Real.log (D.g.β * D.sc'.G) ≤ D.sc'.T)
    (h_step_54124 : ∀ p ∈ D.P₂, ∀ α, (1 - D.g.η) * (D.g.β * Real.exp (D.aux_sym_6470 α * D.g.η) - D.g.β * Real.exp (D.iA α * D.g.η)) ≤
        (D.g.aux_sym_4361 (D.iA α) (D.aux_sym_6470 α)).aux_sym_5421 (D.g.β * Real.exp (D.aux_sym_6470 α * D.g.η)) (D.aux_sym_4639 α p) (p.1.P : ℕ) ∧
      0 ≤ ((D.aux_sym_8806 α).auxDef_13255 (D.iA α)).aux_sym_5421 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.aux_sym_4639 α p) (p.1.P : ℕ))
    (hP₂ : ∑ p ∈ D.P₂, w.logCardDef_9 p = Real.log D.N₀) (hdisj : Disjoint D.Ps D.P₂) (hc₁ : 100 ≤ c₁) {aux_sym_5292 AuxStruct50 : ℝ}
    (h_step_49307 : 1 ≤ aux_sym_5292) (hRs : aux_sym_5292 ≤ (D.N * D.R * D.sc'.T) ^ aux_sym_6769 + D.aux_sym_5316.T ^ (c₁ + 110)) (h_step_27672 : 0 ≤ AuxStruct50)
    (hBs : AuxStruct50 ≤ D.N * D.sc.G + (D.N * D.R * D.sc'.T) ^ aux_sym_6769 + D.g.β * D.aux_sym_5316.T ^ c₁) :
    let m₁ := (D.N * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ aux_sym_6769
    let E := 4 * w.aux_sym_9065 * (D.ε + 1 / D.sc'.T) * Real.sqrt (Fintype.card κ * D.N)
    let R' := 22 * aux_sym_5292 + 56
    let B' := 2 * AuxStruct50 + 2 * B₁ + 100 * w.aux_sym_9065 * aux_sym_5292 * Real.log (100 * aux_sym_5292 / δ)
    let hi : κ → ℝ := fun α => D.g.β * Real.exp (D.iA α * D.g.η)
    let top : κ → ℝ := fun α => D.g.β * Real.exp (D.aux_sym_6470 α * D.g.η)
    let h_step_10922 : aux_sym_360 L → ℝ := fun p => D.g.β / D.sc'.T + 400 * w.aux_sym_9065 * D.ε * D.auxDef_821 p * Real.sqrt D.z
    0 ≤ (D.N * (D.aux_sym_2868 - ∑ p ∈ D.Ps ∪ D.P₂, w.logCardDef_9 p * ∑ α,
          ((D.g.aux_sym_4361 (D.iA α) (D.aux_sym_6470 α)).aux_sym_5421 (top α) (D.aux_sym_4639 α p) (p.1.P : ℕ) - h_step_10922 p)) + m₁) +
        (D.N * (D.aux_sym_2374 - ∑ p ∈ D.Ps ∪ D.P₂, w.logCardDef_9 p * ∑ α,
          (((D.aux_sym_8806 α).auxDef_13255 (D.iA α)).aux_sym_5421 (hi α) (D.aux_sym_4639 α p) (p.1.P : ℕ) - h_step_10922 p)) + m₁) +
        2 * B₁ + B₂ + 100 * w.aux_sym_9065 * aux_sym_5292 * Real.log (100 * aux_sym_5292 / δ) + 30 * δ * aux_sym_8248 +
        ∑ p ∈ D.Ps, w.logCardDef_9 p * (∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) +
          200 * D.sc.n * Real.log (D.g.β * D.aux_sym_5316.T) * hi i.1 / (p.1.P : ℕ)) + D.g.β / D.aux_sym_5316.T) +
        ∑ p ∈ D.P₂, w.logCardDef_9 p * (D.a₂ * (Fintype.card κ * D.N / D.aux_sym_5316.T + D.aux_sym_5316.T ^ 9 / (2 * ρ))) +
        100 * w.aux_sym_9065 ^ 3 * R' * Real.log (100 * w.aux_sym_9065 * R' * (B' + B₂ + 3) / κ') ^ 2 +
        10 * w.aux_sym_9065 * (2 * E + 30 * δ + E₀ + κ') * aux_sym_8248 →
    ∑ p ∈ D.Ps, w.logCardDef_9 p * ∑ α,
        ((D.g.aux_sym_4361 (D.iA α) (D.aux_sym_6470 α)).aux_sym_5421 (top α) (D.s α p) p.1.P +
          ((D.aux_sym_8806 α).auxDef_13255 (D.iA α)).aux_sym_5421 (hi α) (D.s α p) p.1.P - D.s α p * Real.log (p.1.P : ℕ)) ≤
      D.aux_sym_2868 + D.aux_sym_2374 - (1 - D.g.η) * Real.log (∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) * ∑ α, (top α - hi α) +
        ∑ p ∈ D.Ps, w.logCardDef_9 p * ∑ α, (3 * D.g.β / D.sc.T +
          10 ^ 4 * w.aux_sym_9065 ^ 2 * D.ε * D.aux_sym_3442 p * Real.sqrt D.z + 3 * D.g.η * D.s α p +
          c * D.sc.n * Real.log (D.g.β * D.sc.T) * hi α / (p.1.P : ℕ)) +
        Fintype.card κ * (10 ^ 4 * w.aux_sym_9065 ^ 2 * D.ε * D.a₂ * Real.sqrt D.z *
          Real.log (∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) + D.a₂ + 10 * D.g.β) := by
  dsimp only
  subst hδ hκ'
  obtain ⟨-, -, -, -, hT', -, -, -, -, -, h_step_35702, h_step_26254, -⟩ := D.inner'
  obtain ⟨-, -, -, -, hT'', -, -, -, -, -, -, -, -⟩ := D.fld_2165
  obtain ⟨⟨-, ⟨-, -, h_step_45884, -⟩⟩, ⟨-, ⟨-, -, m₀, -, -, h0, hm, -⟩, h_step_45000⟩⟩ := D.aux_sym_7415
  have hq₀ : (2 : ℝ) ≤ ((D.q₀ : ℕ) : ℝ) := by exact_mod_cast D.q₀.2.two_le
  have aux_sym_10464 : (2 : ℝ) ≤ D.sc.T := hq₀.trans D.fld_2985
  have aux_sym_9572 : (1 : ℝ) ≤ D.sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) < D.sc.T := by linarith
  have h_step_18879 : (1 : ℝ) ≤ w.aux_sym_9065 := by
    have : (1 : ℝ) ≤ m₀ := by exact_mod_cast h0
    linarith
  have h_step_3886 : w.aux_sym_9065 ≤ w.aux_sym_9065 ^ 2 := by nlinarith only [h_step_18879]
  have h_step_10953 : (1 : ℝ) ≤ D.g.β := (one_le_pow₀ aux_sym_9572).trans h_step_45884
  have h_step_45916 : (0 : ℝ) < D.g.β := by linarith
  have hN1 : (1 : ℝ) ≤ (D.N : ℝ) := by exact_mod_cast D.aux_sym_2120
  have aux_sym_6804 : (0 : ℝ) < (D.N : ℝ) := by linarith
  have h_step_54209 : 4 ≤ k := by omega
  have h_step_44204 : (1 : ℝ) ≤ D.sc'.T := by rw [hT']; exact one_le_pow₀ aux_sym_9572
  have h_step_54854 : 4 * D.sc.T ≤ D.sc'.T := by rw [hT']; exact aux_le_lem_7178 aux_sym_10464 (by norm_num)
  have h_step_19134 : 4 * D.sc.T ≤ D.aux_sym_5316.T := by rw [hT'']; exact aux_le_lem_7178 aux_sym_10464 (by omega)
  have h_step_23785 : 4 * D.sc.T ≤ D.sc.T ^ 3 := aux_le_lem_7178 aux_sym_10464 (by norm_num)
  have h_step_44850 : 0 < D.aux_sym_5316.T := by linarith
  have h_step_21873 : 0 < D.sc'.T := by linarith
  have h_step_14355 : D.sc.T ^ 2 ≤ D.sc'.T := by rw [hT']; exact pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  have h_step_20627 : 2 * D.sc.T ^ 2 ≤ D.aux_sym_5316.T := by rw [hT'']; exact aux_le_lem_10000 aux_sym_10464 h_step_54209
  have h_step_18726 : 0 ≤ D.z := by
    have h1 : (1 : ℝ) ≤ (aux_sym_9753 : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne aux_sym_9753)
    have := D.log_card_fld_2
    have : 0 ≤ (Fintype.card w.D : ℝ) * Real.log aux_sym_9753 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h1)
    linarith
  have hwt : ∀ p, 0 ≤ w.logCardDef_9 p := fun p => by
    unfold Ext.logCardDef_9
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (p.1.P).2.one_lt.le)) (Nat.cast_nonneg _)
  have h_step_50850 : 0 ≤ D.a₂ := le_trans (div_nonneg h_step_45916.le aux_sym_4786.le) D.fld_720
  have h_step_3086 : ∀ p, 0 ≤ D.auxDef_821 p := fun p => by
    unfold aux_sym_7425.auxDef_821
    split_ifs
    · exact D.fld_1562 p
    · exact h_step_50850
    · exact le_rfl
  have h_step_8977 : Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) ≤ D.sc.T ^ 2 := log_prod_le_of_finset_lem aux_sym_9572 fun Q hQ => (D.fld_1685 Q hQ).2.2.1
  have h_step_2706 : 0 ≤ Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun (Q : Nat.Primes) _ => Q.2.ne_zero)
  have h_step_49733 : ∑ p ∈ D.P₂, w.logCardDef_9 p = Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) := hP₂
  rcases Nat.eq_zero_or_pos (Fintype.card κ) with h_step_18868 | h_step_28070
  · intro _
    haveI : IsEmpty κ := Fintype.card_eq_zero_iff.mp h_step_18868
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, h_step_18868, Nat.cast_zero, zero_mul,
      sub_zero, add_zero, Finset.sum_const_zero, le_refl]
    linarith [AuxNs5885.aux_sym_189 w D.fld_2269, AuxNs5885.aux_sym_189 w D.fld_2788]
  have h_step_18374 : (1 : ℝ) ≤ (Fintype.card κ : ℝ) := by exact_mod_cast h_step_28070
  have h_step_35096 : (0 : ℝ) ≤ (Fintype.card κ : ℝ) := by linarith
  have h_step_41258 : 1 ≤ D.sc'.G := (one_le_pow₀ (one_le_mul_of_one_le_of_one_le h_step_10953 h_step_44204)).trans h_step_26254
  have h_step_51441 : D.sc.G ≤ D.sc'.G := by
    rcases le_or_gt D.sc.G 0 with h | h
    · linarith
    · have h1 : 1 ≤ D.sc'.T ^ c₁ := one_le_pow₀ h_step_44204
      nlinarith only [h, h1, h_step_35702]
  have h_step_41110 : (D.N : ℝ) ≤ (D.sc.T ^ 20) ^ c₁ + 1 := by rw [← hT']; exact D.aux_sym_9794
  have h_step_47942 : Real.log (D.g.β * D.sc'.G) ≤ D.sc.T ^ 20 := by rw [← hT']; exact hG'
  have h_step_51105 : B₁ ≤ ((D.N : ℝ) * D.sc.T ^ k) ^ (c₁ + 2) := by rw [← hT'']; exact hB₁
  have h_step_26018 : B₂ ≤ ((D.N : ℝ) * D.sc.T ^ k) ^ (c₁ + 2) := by rw [← hT'']; exact hB₂
  have h_step_30359 : aux_sym_5292 ≤ ((D.N : ℝ) * D.R * D.sc.T ^ 20) ^ aux_sym_6769 + (D.sc.T ^ k) ^ (c₁ + 110) := by
    rw [← hT', ← hT'']; exact hRs
  have h_step_12305 : AuxStruct50 ≤ (D.N : ℝ) * D.sc'.G + ((D.N : ℝ) * D.R * D.sc.T ^ 20) ^ aux_sym_6769 + D.g.β * (D.sc.T ^ k) ^ c₁ := by
    have := mul_le_mul_of_nonneg_left h_step_51441 aux_sym_6804.le
    rw [← hT', ← hT'']
    linarith
  have hM := LogNs11.log_le_lem_835 aux_sym_10464 h_step_18879 h_step_45000 h_step_45884 D.fld_1170 D.fld_1215 hN1 h_step_41110 h_step_41258 h_step_47942 h_step_43568 hk hc
    hc₁ h_step_47988 h_step_51105 h_step_11226 h_step_26018 h_step_49307 h_step_30359 h_step_27672 h_step_12305
  rw [← hT'', ← hT'] at hM
  rw [hT''] at h_step_35869
  have h_step_33833 := SqrtFinsetNs2.sqrt_sum_le_of_finset_lem (D.Ps ∪ D.P₂) w.logCardDef_9 D.auxDef_821 aux_sym_10464 h_step_18879 h_step_45000 h_step_45916.le h_step_54209 hN1 h_step_18374 h_step_18726
    D.aux_sym_7790 D.fld_412 (fun p _ => hwt p) (fun p _ => h_step_3086 p) h_step_8988 h_step_35869 h_step_50071 h_step_50472
  rw [← hT'', ← hT', Finset.sum_union hdisj] at h_step_33833
  have h_step_16966 : ∀ p ∈ D.P₂, D.auxDef_821 p = D.a₂ := fun p hp => by
    simp [aux_sym_7425.auxDef_821, hp, Finset.disjoint_right.mp hdisj hp]
  have h_step_47498 : ∀ p ∈ D.P₂, ∀ α, D.aux_sym_4639 α p = D.a₂ := fun p hp α => by
    simp [aux_sym_7425.aux_sym_4639, hp, Finset.disjoint_right.mp hdisj hp]
  have h_step_13187 : (∑ p ∈ D.P₂, w.logCardDef_9 p * ((Fintype.card κ : ℝ) * (80 * w.aux_sym_9065 ^ 2 * D.ε * D.auxDef_821 p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3))) = Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((Fintype.card κ : ℝ) * (80 * w.aux_sym_9065 ^ 2 * D.ε * D.a₂ * Real.sqrt D.z + D.g.β / D.sc.T ^ 3)) := by
    rw [← h_step_49733, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p hp => by rw [h_step_16966 p hp]
  have h_step_31429 : Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((1 - D.g.η) * ∑ α, ((D.g.β * Real.exp (D.aux_sym_6470 α * D.g.η)) - (D.g.β * Real.exp (D.iA α * D.g.η))) - (Fintype.card κ : ℝ) * (D.g.β / D.sc'.T + 400 * w.aux_sym_9065 * D.ε * D.a₂ * Real.sqrt D.z)) ≤ (∑ p ∈ D.P₂, w.logCardDef_9 p * (∑ α, ((D.g.aux_sym_4361 (D.iA α) (D.aux_sym_6470 α)).aux_sym_5421 (D.g.β * Real.exp (D.aux_sym_6470 α * D.g.η)) (D.aux_sym_4639 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.aux_sym_9065 * D.ε * D.auxDef_821 p * Real.sqrt D.z)))) := by
    rw [← h_step_49733, Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (hwt p)
    rw [h_step_16966 p hp]
    calc (1 - D.g.η) * ∑ α, ((D.g.β * Real.exp (D.aux_sym_6470 α * D.g.η)) - (D.g.β * Real.exp (D.iA α * D.g.η))) - (Fintype.card κ : ℝ) * (D.g.β / D.sc'.T + 400 * w.aux_sym_9065 * D.ε * D.a₂ * Real.sqrt D.z)
        = ∑ α, ((1 - D.g.η) * ((D.g.β * Real.exp (D.aux_sym_6470 α * D.g.η)) - (D.g.β * Real.exp (D.iA α * D.g.η))) - (D.g.β / D.sc'.T + 400 * w.aux_sym_9065 * D.ε * D.a₂ * Real.sqrt D.z)) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] <;> ring
      _ ≤ ∑ α, ((D.g.aux_sym_4361 (D.iA α) (D.aux_sym_6470 α)).aux_sym_5421 (D.g.β * Real.exp (D.aux_sym_6470 α * D.g.η)) (D.aux_sym_4639 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.aux_sym_9065 * D.ε * D.a₂ * Real.sqrt D.z)) := Finset.sum_le_sum fun α _ => by
          linarith [(h_step_54124 p hp α).1]
  have h_step_16276 : -(Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((Fintype.card κ : ℝ) * (D.g.β / D.sc'.T + 400 * w.aux_sym_9065 * D.ε * D.a₂ * Real.sqrt D.z))) ≤ (∑ p ∈ D.P₂, w.logCardDef_9 p * (∑ α, (((D.aux_sym_8806 α).auxDef_13255 (D.iA α)).aux_sym_5421 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.aux_sym_4639 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.aux_sym_9065 * D.ε * D.auxDef_821 p * Real.sqrt D.z)))) := by
    rw [← h_step_49733, neg_mul_eq_mul_neg, Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (hwt p)
    rw [h_step_16966 p hp]
    calc -((Fintype.card κ : ℝ) * (D.g.β / D.sc'.T + 400 * w.aux_sym_9065 * D.ε * D.a₂ * Real.sqrt D.z)) = ∑ α, (0 - (D.g.β / D.sc'.T + 400 * w.aux_sym_9065 * D.ε * D.a₂ * Real.sqrt D.z)) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_const_zero, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul] <;> ring
      _ ≤ ∑ α, (((D.aux_sym_8806 α).auxDef_13255 (D.iA α)).aux_sym_5421 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.aux_sym_4639 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.aux_sym_9065 * D.ε * D.a₂ * Real.sqrt D.z)) := Finset.sum_le_sum fun α _ => by
          linarith [(h_step_54124 p hp α).2]
  have h_step_53514 := mul_le_mul_of_nonneg_left h_step_31429 aux_sym_6804.le
  have h_step_54364 := mul_le_mul_of_nonneg_left h_step_16276 aux_sym_6804.le
  have h_step_5467 : (∑ p ∈ D.P₂, w.logCardDef_9 p * (D.a₂ * ((Fintype.card κ : ℝ) * (D.N : ℝ) / D.aux_sym_5316.T + D.aux_sym_5316.T ^ 9 / (2 * ρ)))) ≤ (D.N : ℝ) * ((Fintype.card κ : ℝ) * D.a₂) := by
    rw [← Finset.sum_mul, h_step_49733]
    have h_step_22640 : 0 < ρ := lt_of_lt_of_le (pow_pos h_step_44850 10) hρ
    have hX1 : (Fintype.card κ : ℝ) * (D.N : ℝ) / D.aux_sym_5316.T ≤ (Fintype.card κ : ℝ) * (D.N : ℝ) / (2 * D.sc.T ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h_step_20627
    have hX2 : D.aux_sym_5316.T ^ 9 / (2 * ρ) ≤ 1 / (2 * D.sc.T ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h_step_42363 : D.sc.T ^ 2 ≤ D.aux_sym_5316.T := by linarith only [h_step_20627, sq_nonneg D.sc.T]
      have h_step_256 := mul_le_mul_of_nonneg_left h_step_42363 (pow_pos h_step_44850 9).le
      have e : D.aux_sym_5316.T ^ 9 * D.aux_sym_5316.T = D.aux_sym_5316.T ^ 10 := by ring
      linarith only [h_step_256, e, hρ]
    have hY : (Fintype.card κ : ℝ) * (D.N : ℝ) / D.aux_sym_5316.T + D.aux_sym_5316.T ^ 9 / (2 * ρ) ≤ ((Fintype.card κ : ℝ) * (D.N : ℝ) + 1) / (2 * D.sc.T ^ 2) := by
      rw [add_div]; linarith
    have hnN : 1 ≤ (Fintype.card κ : ℝ) * (D.N : ℝ) := one_le_mul_of_one_le_of_one_le h_step_18374 hN1
    calc Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (D.a₂ * ((Fintype.card κ : ℝ) * (D.N : ℝ) / D.aux_sym_5316.T + D.aux_sym_5316.T ^ 9 / (2 * ρ)))
        ≤ D.sc.T ^ 2 * (D.a₂ * (((Fintype.card κ : ℝ) * (D.N : ℝ) + 1) / (2 * D.sc.T ^ 2))) :=
          mul_le_mul h_step_8977 (mul_le_mul_of_nonneg_left hY h_step_50850) (mul_nonneg h_step_50850 (by positivity)) (by positivity)
      _ = D.a₂ * (((Fintype.card κ : ℝ) * (D.N : ℝ) + 1) / 2) := by field_simp
      _ ≤ (D.N : ℝ) * ((Fintype.card κ : ℝ) * D.a₂) := by nlinarith only [hnN, h_step_50850]
  have aux_sym_7634 : 2 * (Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((Fintype.card κ : ℝ) * (D.g.β / D.sc'.T + 400 * w.aux_sym_9065 * D.ε * D.a₂ * Real.sqrt D.z))) + D.g.β +
      Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((Fintype.card κ : ℝ) * (80 * w.aux_sym_9065 ^ 2 * D.ε * D.a₂ * Real.sqrt D.z + D.g.β / D.sc.T ^ 3)) + (Fintype.card κ : ℝ) * D.a₂ ≤
      (Fintype.card κ : ℝ) * (10 ^ 4 * w.aux_sym_9065 ^ 2 * D.ε * D.a₂ * Real.sqrt D.z * Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) + D.a₂ + 10 * D.g.β) := by
    have f1 : Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (D.g.β / D.sc'.T) ≤ D.g.β := by
      calc Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (D.g.β / D.sc'.T) ≤ D.sc'.T * (D.g.β / D.sc'.T) :=
            mul_le_mul_of_nonneg_right (h_step_8977.trans h_step_14355) (div_nonneg h_step_45916.le h_step_21873.le)
        _ = D.g.β := by field_simp
    have f2 : Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (D.g.β / D.sc.T ^ 3) ≤ D.g.β := by
      have : D.sc.T ^ 2 ≤ D.sc.T ^ 3 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
      calc Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (D.g.β / D.sc.T ^ 3) ≤ D.sc.T ^ 3 * (D.g.β / D.sc.T ^ 3) :=
            mul_le_mul_of_nonneg_right (h_step_8977.trans this) (div_nonneg h_step_45916.le (by positivity))
        _ = D.g.β := by field_simp
    have hQ : 0 ≤ Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (Fintype.card κ : ℝ) * D.ε * D.a₂ * Real.sqrt D.z := by
      have := D.fld_412
      positivity
    have aux_sym_2616 := mul_le_mul_of_nonneg_right h_step_3886 hQ
    have aux_sym_9157 := mul_le_mul_of_nonneg_left f1 h_step_35096
    have aux_sym_3991 := mul_le_mul_of_nonneg_left f2 h_step_35096
    have aux_sym_2362 : D.g.β ≤ (Fintype.card κ : ℝ) * D.g.β := by
      have := mul_le_mul_of_nonneg_right h_step_18374 h_step_45916.le
      linarith only [this]
    have aux_sym_6272 : 0 ≤ (Fintype.card κ : ℝ) * D.g.β := mul_nonneg h_step_35096 h_step_45916.le
    have aux_sym_1203 : 0 ≤ w.aux_sym_9065 ^ 2 * (Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (Fintype.card κ : ℝ) * D.ε * D.a₂ * Real.sqrt D.z) := mul_nonneg (by positivity) hQ
    linarith only [aux_sym_2616, aux_sym_9157, aux_sym_3991, aux_sym_2362, aux_sym_6272, aux_sym_1203]
  have h_step_23392 := mul_le_mul_of_nonneg_left aux_sym_7634 aux_sym_6804.le
  have hper : ∀ p ∈ D.Ps, (D.N : ℝ) * (∑ α, ((D.g.aux_sym_4361 (D.iA α) (D.aux_sym_6470 α)).aux_sym_5421 (D.g.β * Real.exp (D.aux_sym_6470 α * D.g.η)) (D.s α p) (p.1.P : ℕ) + ((D.aux_sym_8806 α).auxDef_13255 (D.iA α)).aux_sym_5421 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.s α p) (p.1.P : ℕ) - D.s α p * Real.log (p.1.P : ℕ))) + (∑ α, (D.N : ℝ) * (D.s α p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.aux_sym_5316.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.aux_sym_5316.T) + (D.N : ℝ) * ((Fintype.card κ : ℝ) * (80 * w.aux_sym_9065 ^ 2 * D.ε * D.auxDef_821 p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3)) ≤
      (D.N : ℝ) * (∑ α, ((D.g.aux_sym_4361 (D.iA α) (D.aux_sym_6470 α)).aux_sym_5421 (D.g.β * Real.exp (D.aux_sym_6470 α * D.g.η)) (D.aux_sym_4639 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.aux_sym_9065 * D.ε * D.auxDef_821 p * Real.sqrt D.z))) + (D.N : ℝ) * (∑ α, (((D.aux_sym_8806 α).auxDef_13255 (D.iA α)).aux_sym_5421 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.aux_sym_4639 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.aux_sym_9065 * D.ε * D.auxDef_821 p * Real.sqrt D.z))) + (D.N : ℝ) * (∑ α, (3 * D.g.β / D.sc.T + 10 ^ 4 * w.aux_sym_9065 ^ 2 * D.ε * D.aux_sym_3442 p * Real.sqrt D.z + 3 * D.g.η * D.s α p + c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ))) := by
    intro p hp
    have h_step_2048 : ∀ α, D.aux_sym_4639 α p = D.s α p := fun α => by simp [aux_sym_7425.aux_sym_4639, hp]
    have h_step_35520 : D.auxDef_821 p = D.aux_sym_3442 p := by simp [aux_sym_7425.auxDef_821, hp]
    simp only [h_step_2048, h_step_35520]
    have hP0 : (0 : ℝ) < ((p.1.P : ℕ) : ℝ) := by exact_mod_cast (p.1.P).2.pos
    have h_step_6006 : 2 * (D.g.β / D.sc'.T) + D.g.β / D.sc.T ^ 3 + D.g.β / D.aux_sym_5316.T ≤ 3 * D.g.β / D.sc.T := by
      have a1 := aux_le_lem_4606 h_step_45916.le aux_sym_4786 h_step_54854
      have a2 := aux_le_lem_4606 h_step_45916.le aux_sym_4786 h_step_23785
      have a3 := aux_le_lem_4606 h_step_45916.le aux_sym_4786 h_step_19134
      linarith
    have h_step_19954 : 2 * (400 * w.aux_sym_9065 * D.ε * D.aux_sym_3442 p * Real.sqrt D.z) + 80 * w.aux_sym_9065 ^ 2 * D.ε * D.aux_sym_3442 p * Real.sqrt D.z ≤
        10 ^ 4 * w.aux_sym_9065 ^ 2 * D.ε * D.aux_sym_3442 p * Real.sqrt D.z := by
      have hQ : 0 ≤ D.ε * D.aux_sym_3442 p * Real.sqrt D.z :=
        mul_nonneg (mul_nonneg D.fld_412 (D.fld_1562 p)) (Real.sqrt_nonneg _)
      have := mul_le_mul_of_nonneg_right h_step_3886 hQ
      have h2 : 0 ≤ w.aux_sym_9065 ^ 2 * (D.ε * D.aux_sym_3442 p * Real.sqrt D.z) := mul_nonneg (by positivity) hQ
      linarith only [this, h2]
    have hL : 200 * Real.log (D.g.β * D.aux_sym_5316.T) ≤ (c : ℝ) * Real.log (D.g.β * D.sc.T) := by
      have h_step_18002 : 200 * k ≤ c := aux_le_lem_7219 hc
      have h_step_18949 : (200 : ℝ) * k ≤ c := by exact_mod_cast h_step_18002
      have hlb : 0 ≤ Real.log D.g.β := Real.log_nonneg h_step_10953
      have h_step_10141 : 0 ≤ Real.log D.sc.T := Real.log_nonneg aux_sym_9572
      have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      rw [hT'', Real.log_mul h_step_45916.ne' (by positivity), Real.log_pow, Real.log_mul h_step_45916.ne' aux_sym_4786.ne']
      nlinarith only [h_step_18949, hlb, h_step_10141, aux_sym_6640]
    have hα : ∀ α ∈ (Finset.univ : Finset κ),
        2 * (D.g.β / D.sc'.T + 400 * w.aux_sym_9065 * D.ε * D.aux_sym_3442 p * Real.sqrt D.z) + (80 * w.aux_sym_9065 ^ 2 * D.ε * D.aux_sym_3442 p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3) +
          D.g.β / D.aux_sym_5316.T + 3 * D.g.η * D.s α p +
          200 * D.sc.n * Real.log (D.g.β * D.aux_sym_5316.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ) ≤
        3 * D.g.β / D.sc.T + 10 ^ 4 * w.aux_sym_9065 ^ 2 * D.ε * D.aux_sym_3442 p * Real.sqrt D.z + 3 * D.g.η * D.s α p +
          c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ) := by
      intro α _
      have h_step_15408 : 0 ≤ (D.sc.n : ℝ) * (D.g.β * Real.exp (D.iA α * D.g.η)) / ((p.1.P : ℕ) : ℝ) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg h_step_45916.le (Real.exp_pos _).le)) hP0.le
      have h2 : 200 * D.sc.n * Real.log (D.g.β * D.aux_sym_5316.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ) ≤
          c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ) := by
        calc 200 * D.sc.n * Real.log (D.g.β * D.aux_sym_5316.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)
            = (200 * Real.log (D.g.β * D.aux_sym_5316.T)) * ((D.sc.n : ℝ) * (D.g.β * Real.exp (D.iA α * D.g.η)) / ((p.1.P : ℕ) : ℝ)) := by ring
          _ ≤ ((c : ℝ) * Real.log (D.g.β * D.sc.T)) * ((D.sc.n : ℝ) * (D.g.β * Real.exp (D.iA α * D.g.η)) / ((p.1.P : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hL h_step_15408
          _ = c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ) := by ring
      linarith
    have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hα) aux_sym_6804.le
    have h_step_35014 : D.g.β / D.aux_sym_5316.T ≤ (D.N : ℝ) * ((Fintype.card κ : ℝ) * (D.g.β / D.aux_sym_5316.T)) := by
      have h_step_51736 : 0 ≤ D.g.β / D.aux_sym_5316.T := div_nonneg h_step_45916.le h_step_44850.le
      have : 1 ≤ (D.N : ℝ) * (Fintype.card κ : ℝ) := one_le_mul_of_one_le_of_one_le hN1 h_step_18374
      nlinarith only [this, h_step_51736]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_add, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div] at hsum ⊢
    linarith only [hsum, h_step_35014]
  have hW := Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hper p hp) (hwt p)
  have e1 : (D.N : ℝ) * (∑ p ∈ D.Ps, w.logCardDef_9 p * (∑ α, ((D.g.aux_sym_4361 (D.iA α) (D.aux_sym_6470 α)).aux_sym_5421 (D.g.β * Real.exp (D.aux_sym_6470 α * D.g.η)) (D.s α p) (p.1.P : ℕ) + ((D.aux_sym_8806 α).auxDef_13255 (D.iA α)).aux_sym_5421 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.s α p) (p.1.P : ℕ) - D.s α p * Real.log (p.1.P : ℕ)))) + (∑ p ∈ D.Ps, w.logCardDef_9 p * (∑ α, (D.N : ℝ) * (D.s α p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.aux_sym_5316.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.aux_sym_5316.T)) + (D.N : ℝ) * (∑ p ∈ D.Ps, w.logCardDef_9 p * ((Fintype.card κ : ℝ) * (80 * w.aux_sym_9065 ^ 2 * D.ε * D.auxDef_821 p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3))) =
      ∑ p ∈ D.Ps, w.logCardDef_9 p * ((D.N : ℝ) * (∑ α, ((D.g.aux_sym_4361 (D.iA α) (D.aux_sym_6470 α)).aux_sym_5421 (D.g.β * Real.exp (D.aux_sym_6470 α * D.g.η)) (D.s α p) (p.1.P : ℕ) + ((D.aux_sym_8806 α).auxDef_13255 (D.iA α)).aux_sym_5421 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.s α p) (p.1.P : ℕ) - D.s α p * Real.log (p.1.P : ℕ))) + (∑ α, (D.N : ℝ) * (D.s α p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.aux_sym_5316.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.aux_sym_5316.T) + (D.N : ℝ) * ((Fintype.card κ : ℝ) * (80 * w.aux_sym_9065 ^ 2 * D.ε * D.auxDef_821 p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have e2 : (D.N : ℝ) * (∑ p ∈ D.Ps, w.logCardDef_9 p * (∑ α, ((D.g.aux_sym_4361 (D.iA α) (D.aux_sym_6470 α)).aux_sym_5421 (D.g.β * Real.exp (D.aux_sym_6470 α * D.g.η)) (D.aux_sym_4639 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.aux_sym_9065 * D.ε * D.auxDef_821 p * Real.sqrt D.z)))) + (D.N : ℝ) * (∑ p ∈ D.Ps, w.logCardDef_9 p * (∑ α, (((D.aux_sym_8806 α).auxDef_13255 (D.iA α)).aux_sym_5421 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.aux_sym_4639 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.aux_sym_9065 * D.ε * D.auxDef_821 p * Real.sqrt D.z)))) + (D.N : ℝ) * (∑ p ∈ D.Ps, w.logCardDef_9 p * (∑ α, (3 * D.g.β / D.sc.T + 10 ^ 4 * w.aux_sym_9065 ^ 2 * D.ε * D.aux_sym_3442 p * Real.sqrt D.z + 3 * D.g.η * D.s α p + c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)))) =
      ∑ p ∈ D.Ps, w.logCardDef_9 p * ((D.N : ℝ) * (∑ α, ((D.g.aux_sym_4361 (D.iA α) (D.aux_sym_6470 α)).aux_sym_5421 (D.g.β * Real.exp (D.aux_sym_6470 α * D.g.η)) (D.aux_sym_4639 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.aux_sym_9065 * D.ε * D.auxDef_821 p * Real.sqrt D.z))) + (D.N : ℝ) * (∑ α, (((D.aux_sym_8806 α).auxDef_13255 (D.iA α)).aux_sym_5421 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.aux_sym_4639 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.aux_sym_9065 * D.ε * D.auxDef_821 p * Real.sqrt D.z))) + (D.N : ℝ) * (∑ α, (3 * D.g.β / D.sc.T + 10 ^ 4 * w.aux_sym_9065 ^ 2 * D.ε * D.aux_sym_3442 p * Real.sqrt D.z + 3 * D.g.η * D.s α p + c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)))) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  intro h_step_20626
  simp only [Finset.sum_union hdisj, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h_step_20626
  have h_step_11303 : 0 ≤ ((D.N : ℝ) * (D.aux_sym_2868 - ((∑ p ∈ D.Ps, w.logCardDef_9 p * (∑ α, ((D.g.aux_sym_4361 (D.iA α) (D.aux_sym_6470 α)).aux_sym_5421 (D.g.β * Real.exp (D.aux_sym_6470 α * D.g.η)) (D.aux_sym_4639 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.aux_sym_9065 * D.ε * D.auxDef_821 p * Real.sqrt D.z)))) + (∑ p ∈ D.P₂, w.logCardDef_9 p * (∑ α, ((D.g.aux_sym_4361 (D.iA α) (D.aux_sym_6470 α)).aux_sym_5421 (D.g.β * Real.exp (D.aux_sym_6470 α * D.g.η)) (D.aux_sym_4639 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.aux_sym_9065 * D.ε * D.auxDef_821 p * Real.sqrt D.z)))))) + ((D.N : ℝ) * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ aux_sym_6769) +
        ((D.N : ℝ) * (D.aux_sym_2374 - ((∑ p ∈ D.Ps, w.logCardDef_9 p * (∑ α, (((D.aux_sym_8806 α).auxDef_13255 (D.iA α)).aux_sym_5421 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.aux_sym_4639 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.aux_sym_9065 * D.ε * D.auxDef_821 p * Real.sqrt D.z)))) + (∑ p ∈ D.P₂, w.logCardDef_9 p * (∑ α, (((D.aux_sym_8806 α).auxDef_13255 (D.iA α)).aux_sym_5421 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.aux_sym_4639 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.aux_sym_9065 * D.ε * D.auxDef_821 p * Real.sqrt D.z)))))) + ((D.N : ℝ) * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ aux_sym_6769) +
        2 * B₁ + B₂ + 100 * w.aux_sym_9065 * aux_sym_5292 * Real.log (100 * aux_sym_5292 / (D.aux_sym_5316.T ^ 20)⁻¹) + 30 * (D.aux_sym_5316.T ^ 20)⁻¹ * aux_sym_8248 +
        (∑ p ∈ D.Ps, w.logCardDef_9 p * (∑ α, (D.N : ℝ) * (D.s α p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.aux_sym_5316.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.aux_sym_5316.T)) + (∑ p ∈ D.P₂, w.logCardDef_9 p * (D.a₂ * ((Fintype.card κ : ℝ) * (D.N : ℝ) / D.aux_sym_5316.T + D.aux_sym_5316.T ^ 9 / (2 * ρ)))) +
        100 * w.aux_sym_9065 ^ 3 * (22 * aux_sym_5292 + 56) * Real.log (100 * w.aux_sym_9065 * (22 * aux_sym_5292 + 56) * (2 * AuxStruct50 + 2 * B₁ +
          100 * w.aux_sym_9065 * aux_sym_5292 * Real.log (100 * aux_sym_5292 / (D.aux_sym_5316.T ^ 20)⁻¹) + B₂ + 3) / (D.aux_sym_5316.T ^ 20)⁻¹) ^ 2 +
        10 * w.aux_sym_9065 * (2 * (4 * w.aux_sym_9065 * (D.ε + 1 / D.sc'.T) * Real.sqrt ((Fintype.card κ : ℝ) * (D.N : ℝ))) + 30 * (D.aux_sym_5316.T ^ 20)⁻¹ + E₀ + (D.aux_sym_5316.T ^ 20)⁻¹) * aux_sym_8248 := h_step_20626
  have hM' : 2 * ((D.N : ℝ) * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ aux_sym_6769 + 2 * B₁ + B₂ + 100 * w.aux_sym_9065 * aux_sym_5292 * Real.log (100 * aux_sym_5292 / (D.aux_sym_5316.T ^ 20)⁻¹) +
      100 * w.aux_sym_9065 ^ 3 * (22 * aux_sym_5292 + 56) * Real.log (100 * w.aux_sym_9065 * (22 * aux_sym_5292 + 56) * (2 * AuxStruct50 + 2 * B₁ +
          100 * w.aux_sym_9065 * aux_sym_5292 * Real.log (100 * aux_sym_5292 / (D.aux_sym_5316.T ^ 20)⁻¹) + B₂ + 3) / (D.aux_sym_5316.T ^ 20)⁻¹) ^ 2 ≤ (D.N : ℝ) * D.g.β := hM
  have h_step_42194 : 30 * (D.aux_sym_5316.T ^ 20)⁻¹ * aux_sym_8248 + 10 * w.aux_sym_9065 * (2 * (4 * w.aux_sym_9065 * (D.ε + 1 / D.sc'.T) * Real.sqrt ((Fintype.card κ : ℝ) * (D.N : ℝ))) +
      30 * (D.aux_sym_5316.T ^ 20)⁻¹ + E₀ + (D.aux_sym_5316.T ^ 20)⁻¹) * aux_sym_8248 ≤ (D.N : ℝ) * ((∑ p ∈ D.Ps, w.logCardDef_9 p * ((Fintype.card κ : ℝ) * (80 * w.aux_sym_9065 ^ 2 * D.ε * D.auxDef_821 p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3))) + (∑ p ∈ D.P₂, w.logCardDef_9 p * ((Fintype.card κ : ℝ) * (80 * w.aux_sym_9065 ^ 2 * D.ε * D.auxDef_821 p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3)))) := h_step_33833
  have aux_sym_6716 : (D.N : ℝ) * (∑ p ∈ D.Ps, w.logCardDef_9 p * (∑ α, ((D.g.aux_sym_4361 (D.iA α) (D.aux_sym_6470 α)).aux_sym_5421 (D.g.β * Real.exp (D.aux_sym_6470 α * D.g.η)) (D.s α p) (p.1.P : ℕ) + ((D.aux_sym_8806 α).auxDef_13255 (D.iA α)).aux_sym_5421 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.s α p) (p.1.P : ℕ) - D.s α p * Real.log (p.1.P : ℕ)))) ≤ (D.N : ℝ) * (∑ p ∈ D.Ps, w.logCardDef_9 p * (∑ α, ((D.g.aux_sym_4361 (D.iA α) (D.aux_sym_6470 α)).aux_sym_5421 (D.g.β * Real.exp (D.aux_sym_6470 α * D.g.η)) (D.aux_sym_4639 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.aux_sym_9065 * D.ε * D.auxDef_821 p * Real.sqrt D.z)))) + (D.N : ℝ) * (∑ p ∈ D.Ps, w.logCardDef_9 p * (∑ α, (((D.aux_sym_8806 α).auxDef_13255 (D.iA α)).aux_sym_5421 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.aux_sym_4639 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.aux_sym_9065 * D.ε * D.auxDef_821 p * Real.sqrt D.z)))) + (D.N : ℝ) * (∑ p ∈ D.Ps, w.logCardDef_9 p * (∑ α, (3 * D.g.β / D.sc.T + 10 ^ 4 * w.aux_sym_9065 ^ 2 * D.ε * D.aux_sym_3442 p * Real.sqrt D.z + 3 * D.g.η * D.s α p + c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)))) -
      (∑ p ∈ D.Ps, w.logCardDef_9 p * (∑ α, (D.N : ℝ) * (D.s α p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.aux_sym_5316.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.aux_sym_5316.T)) - (D.N : ℝ) * (∑ p ∈ D.Ps, w.logCardDef_9 p * ((Fintype.card κ : ℝ) * (80 * w.aux_sym_9065 ^ 2 * D.ε * D.auxDef_821 p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3))) := by linarith only [hW, e1, e2]
  have aux_sym_7381 : (D.N : ℝ) * (∑ p ∈ D.Ps, w.logCardDef_9 p * (∑ α, ((D.g.aux_sym_4361 (D.iA α) (D.aux_sym_6470 α)).aux_sym_5421 (D.g.β * Real.exp (D.aux_sym_6470 α * D.g.η)) (D.aux_sym_4639 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.aux_sym_9065 * D.ε * D.auxDef_821 p * Real.sqrt D.z)))) + (D.N : ℝ) * (∑ p ∈ D.Ps, w.logCardDef_9 p * (∑ α, (((D.aux_sym_8806 α).auxDef_13255 (D.iA α)).aux_sym_5421 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.aux_sym_4639 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.aux_sym_9065 * D.ε * D.auxDef_821 p * Real.sqrt D.z)))) ≤ (D.N : ℝ) * D.aux_sym_2868 + (D.N : ℝ) * D.aux_sym_2374 -
      (D.N : ℝ) * (∑ p ∈ D.P₂, w.logCardDef_9 p * (∑ α, ((D.g.aux_sym_4361 (D.iA α) (D.aux_sym_6470 α)).aux_sym_5421 (D.g.β * Real.exp (D.aux_sym_6470 α * D.g.η)) (D.aux_sym_4639 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.aux_sym_9065 * D.ε * D.auxDef_821 p * Real.sqrt D.z)))) - (D.N : ℝ) * (∑ p ∈ D.P₂, w.logCardDef_9 p * (∑ α, (((D.aux_sym_8806 α).auxDef_13255 (D.iA α)).aux_sym_5421 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.aux_sym_4639 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.aux_sym_9065 * D.ε * D.auxDef_821 p * Real.sqrt D.z)))) + (2 * ((D.N : ℝ) * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ aux_sym_6769 + 2 * B₁ + B₂ + 100 * w.aux_sym_9065 * aux_sym_5292 * Real.log (100 * aux_sym_5292 / (D.aux_sym_5316.T ^ 20)⁻¹) +
      100 * w.aux_sym_9065 ^ 3 * (22 * aux_sym_5292 + 56) * Real.log (100 * w.aux_sym_9065 * (22 * aux_sym_5292 + 56) * (2 * AuxStruct50 + 2 * B₁ +
          100 * w.aux_sym_9065 * aux_sym_5292 * Real.log (100 * aux_sym_5292 / (D.aux_sym_5316.T ^ 20)⁻¹) + B₂ + 3) / (D.aux_sym_5316.T ^ 20)⁻¹) ^ 2) + (30 * (D.aux_sym_5316.T ^ 20)⁻¹ * aux_sym_8248 + 10 * w.aux_sym_9065 * (2 * (4 * w.aux_sym_9065 * (D.ε + 1 / D.sc'.T) * Real.sqrt ((Fintype.card κ : ℝ) * (D.N : ℝ))) +
      30 * (D.aux_sym_5316.T ^ 20)⁻¹ + E₀ + (D.aux_sym_5316.T ^ 20)⁻¹) * aux_sym_8248) + (∑ p ∈ D.Ps, w.logCardDef_9 p * (∑ α, (D.N : ℝ) * (D.s α p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.aux_sym_5316.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.aux_sym_5316.T)) + (∑ p ∈ D.P₂, w.logCardDef_9 p * (D.a₂ * ((Fintype.card κ : ℝ) * (D.N : ℝ) / D.aux_sym_5316.T + D.aux_sym_5316.T ^ 9 / (2 * ρ)))) := by
    linarith only [h_step_11303]
  have step3 : -((D.N : ℝ) * (∑ p ∈ D.P₂, w.logCardDef_9 p * (∑ α, ((D.g.aux_sym_4361 (D.iA α) (D.aux_sym_6470 α)).aux_sym_5421 (D.g.β * Real.exp (D.aux_sym_6470 α * D.g.η)) (D.aux_sym_4639 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.aux_sym_9065 * D.ε * D.auxDef_821 p * Real.sqrt D.z))))) - (D.N : ℝ) * (∑ p ∈ D.P₂, w.logCardDef_9 p * (∑ α, (((D.aux_sym_8806 α).auxDef_13255 (D.iA α)).aux_sym_5421 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.aux_sym_4639 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.aux_sym_9065 * D.ε * D.auxDef_821 p * Real.sqrt D.z)))) ≤
      -((D.N : ℝ) * (Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((1 - D.g.η) * ∑ α, ((D.g.β * Real.exp (D.aux_sym_6470 α * D.g.η)) - (D.g.β * Real.exp (D.iA α * D.g.η)))))) + 2 * ((D.N : ℝ) * (Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((Fintype.card κ : ℝ) * (D.g.β / D.sc'.T + 400 * w.aux_sym_9065 * D.ε * D.a₂ * Real.sqrt D.z)))) := by
    linarith only [h_step_53514, h_step_54364]
  refine le_of_mul_le_mul_left ?_ aux_sym_6804
  show (D.N : ℝ) * (∑ p ∈ D.Ps, w.logCardDef_9 p * (∑ α, ((D.g.aux_sym_4361 (D.iA α) (D.aux_sym_6470 α)).aux_sym_5421 (D.g.β * Real.exp (D.aux_sym_6470 α * D.g.η)) (D.s α p) (p.1.P : ℕ) + ((D.aux_sym_8806 α).auxDef_13255 (D.iA α)).aux_sym_5421 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.s α p) (p.1.P : ℕ) - D.s α p * Real.log (p.1.P : ℕ)))) ≤ (D.N : ℝ) * (D.aux_sym_2868 + D.aux_sym_2374 - (1 - D.g.η) * Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ∑ α, ((D.g.β * Real.exp (D.aux_sym_6470 α * D.g.η)) - (D.g.β * Real.exp (D.iA α * D.g.η))) + (∑ p ∈ D.Ps, w.logCardDef_9 p * (∑ α, (3 * D.g.β / D.sc.T + 10 ^ 4 * w.aux_sym_9065 ^ 2 * D.ε * D.aux_sym_3442 p * Real.sqrt D.z + 3 * D.g.η * D.s α p + c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)))) +
    (Fintype.card κ : ℝ) * (10 ^ 4 * w.aux_sym_9065 ^ 2 * D.ε * D.a₂ * Real.sqrt D.z * Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) + D.a₂ + 10 * D.g.β))
  rw [h_step_13187] at h_step_42194
  linarith only [aux_sym_7381, step3, hM', h_step_42194, h_step_5467, h_step_23392, aux_sym_6716]

end aux_sym_7425
end aux_sym_9833.Field.AuxNs305
