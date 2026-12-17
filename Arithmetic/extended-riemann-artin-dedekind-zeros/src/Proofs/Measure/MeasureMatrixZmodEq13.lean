module

public import Proofs.Measure.MeasureZmodLog8
public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureZmodLog16
public import Proofs.Measure.MeasureZmodPrime118
public import Proofs.Measure.MeasureZmodDistLe59
public import Proofs.Measure.MeasureZmodPrime73
public import Proofs.Measure.MeasureZmodPrime119
public import Proofs.General.Nnreal39
public import Proofs.Measure.MeasurableMeasureIntegralIff4
public import Proofs.Matrix.MatrixDetFinsetMem
public import Proofs.Measure.MeasureZmodFilter11
public import Proofs.ZMod.ZmodPrimeNnrealEq11
public import Proofs.Measure.MeasureZmodPrime65

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1422.MeasureMatrixNs6

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200 aux_sym_10207.AuxNs200.AuxNs1422

theorem aux_eq_lem_10389 (h η : ℝ) (r : ℕ) (k₀ : ℤ) :
    nnrealDef_33 h η r k₀ = (AuxNs6849.auxDef_8659 η r k₀).aux_sym_3831 h η := by
  unfold nnrealDef_33
  congr 1
  funext j k
  simp only [AuxNs6849.auxDef_8659, auxDef_7234]
  by_cases h1 : j < r <;> by_cases h2 : k₀ ≤ k <;> by_cases h3 : k < logDef_79 η <;> simp [h1, h2, h3]

theorem aux_lem_1203 (h η : ℝ) {r n : ℕ} (k₀ : ℤ) (hrn : r ≤ n) : AuxNs5949 n (nnrealDef_33 h η r k₀) := by
  rw [aux_eq_lem_10389]
  exact aux_sym_9833.Cone.MeasureZmodNs46.of_nnreal_lem_328 (aux_sym_2427.aux_lem_32991 (AuxNs6849.aux_lem_19913 η r k₀) h η) hrn

theorem of_zmod_nnreal_lem_74 {w : aux_sym_9833.AuxNs1686} (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n m : ℕ} {s : ℕ → ℝ → ℝ≥0}
    (hs : AuxNs5949 n s) {E : aux_sym_1797 → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 E) :
    aux_sym_86.aux_sym_8110 (w := w) P n (fun _ : Unit => fun _ : Fin (m + 1) => s) E (some 0) =
      Cone.aux_decl_413 (w.sys P h7) n (fun _ => s) E := by
  unfold aux_sym_86.aux_sym_8110
  rw [dif_pos h7]
  have aux_sym_903 : ∀ u : Unit → (w.core P).W'.M.F, aux_sym_4518 Finset.univ u = u () := by
    intro u
    unfold aux_sym_4518
    rw [Finset.univ_unique, Finset.toList_singleton]
    simp [aux_sym_10020.aux_sym_4274]
  rw [aux_sym_903]
  show zmodDef_34 (w.sys P h7) n (fun _ : Fin (m + 1) => s) (fun o l => E o ((), l)) 0 = _
  unfold zmodDef_34
  have h_step_19844 : (fun ω => aux_sym_8814 (((0 : ℤ) : ZMod ((P : ℕ) ^ n))) (fun l : Fin (m + 1) => E ω ((), l))) =
      fun ω l => E ω ((), l) := by
    funext ω
    rw [Int.cast_zero]
    unfold aux_sym_8814
    rw [aux_eq_lem_9915, Matrix.one_mulVec]
  rw [h_step_19844]
  let e : Fin (m + 1) ≃ Unit × Fin (m + 1) :=
    { toFun := fun l => ((), l), invFun := fun x => x.2, left_inv := fun _ => rfl,
      right_inv := fun x => by cases x; rfl }
  exact aux_sym_9833.Cone.eq_of_zmod_nnreal_lem_17 (w.sys P h7) e (a := fun _ => s) (fun _ => hs) hE

theorem aux_lem_26937 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    ∃ c : ℝ, 5 / 2 ≤ c ∧ c ^ 10935 = T ∧ ∀ k : ℕ, T ^ ((k : ℝ) / 10935) = c ^ k := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have aux_sym_4786 : (0 : ℝ) < T := lt_of_lt_of_le one_pos aux_sym_9572
  refine ⟨T ^ (1 / 10935 : ℝ), ?_⟩
  have h_step_23397 : ∀ k : ℕ, T ^ ((k : ℝ) / 10935) = (T ^ (1 / 10935 : ℝ)) ^ k := fun k => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]; congr 1; ring
  have h_step_14040 : (T ^ (1 / 10935 : ℝ)) ^ 10935 = T := by
    rw [← h_step_23397 10935]; norm_num
  refine ⟨?_, h_step_14040, h_step_23397⟩
  have h1 : (10 : ℝ) ^ (5000 / 10935 : ℝ) ≤ T ^ (1 / 10935 : ℝ) := by
    calc (10 : ℝ) ^ (5000 / 10935 : ℝ) = ((10 : ℝ) ^ (5000 : ℕ)) ^ (1 / 10935 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ T ^ (1 / 10935 : ℝ) := Real.rpow_le_rpow (by positivity) hT (by norm_num)
  have h3 : (10 : ℝ) ^ (2 / 5 : ℝ) ≤ (10 : ℝ) ^ (5000 / 10935 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h4 : (5 / 2 : ℝ) ≤ (10 : ℝ) ^ (2 / 5 : ℝ) := by
    have h5 : ((10 : ℝ) ^ (2 / 5 : ℝ)) ^ 5 = 100 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    by_contra hlt
    push_neg at hlt
    have aux_sym_10106 := pow_lt_pow_left₀ hlt (Real.rpow_nonneg (by norm_num) _) (by norm_num : (5 : ℕ) ≠ 0)
    rw [h5] at aux_sym_10106
    norm_num at aux_sym_10106
  linarith

theorem aux_le_lem_1613 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) : 11 * T ^ (-((1 / 3 : ℝ) ^ 6)) ≤ 1 / 4 := by
  have aux_sym_4786 : (0 : ℝ) < T := lt_of_lt_of_le (by positivity) hT
  obtain ⟨c, hc, -, h_step_23397⟩ := aux_lem_26937 hT
  have aux_sym_8197 : T ^ (-((1 / 3 : ℝ) ^ 6)) = (c ^ 15)⁻¹ := by
    rw [Real.rpow_neg aux_sym_4786.le, ← h_step_23397 15]; norm_num
  rw [aux_sym_8197]
  have h_step_8262 : (44 : ℝ) ≤ c ^ 15 := by
    have := pow_le_pow_left₀ (by norm_num) hc 15
    norm_num at this
    linarith
  have h_step_50457 : 0 < c ^ 15 := by linarith
  rw [← div_eq_mul_inv, div_le_iff₀ h_step_50457]
  linarith

theorem aux_le_lem_1803 {T K lq e : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hK1 : 1 ≤ K) (hK : K ≤ T ^ (1 / 100000 : ℝ))
    (h_step_49658 : 0 ≤ lq) (hlq : lq ≤ T ^ (1 / 1000 : ℝ)) (he : e ≤ T ^ (-20 : ℝ)) :
    (11 * T ^ (-((1 / 3 : ℝ) ^ 6)) + 4 * T ^ (-((1 / 3 : ℝ) ^ 1)) + 1 * Real.sqrt K / T) *
        Real.sqrt (K * lq) + 1000 * 1 * e * T * K ≤ T ^ (-((1 / 3 : ℝ) ^ 7)) := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have aux_sym_4786 : (0 : ℝ) < T := lt_of_lt_of_le one_pos aux_sym_9572
  obtain ⟨c, hc, h_step_14040, h_step_23397⟩ := aux_lem_26937 hT
  have hc0 : 0 < c := by linarith
  have aux_sym_8197 : T ^ (-((1 / 3 : ℝ) ^ 6)) = (c ^ 15)⁻¹ := by
    rw [Real.rpow_neg aux_sym_4786.le, ← h_step_23397 15]; norm_num
  have h_step_33036 : T ^ (-((1 / 3 : ℝ) ^ 7)) = (c ^ 5)⁻¹ := by
    rw [Real.rpow_neg aux_sym_4786.le, ← h_step_23397 5]; norm_num
  have e1 : T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ (c ^ 15)⁻¹ := by
    rw [← aux_sym_8197]; exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have hKc : K ≤ c := by
    refine hK.trans ?_
    have h1 := h_step_23397 1
    rw [pow_one] at h1
    rw [← h1]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_47496 : K * lq ≤ (c ^ 6) ^ 2 := by
    rw [← pow_mul, ← h_step_23397 12]
    calc K * lq ≤ T ^ (1 / 100000 : ℝ) * T ^ (1 / 1000 : ℝ) :=
          mul_le_mul hK hlq h_step_49658 (Real.rpow_nonneg aux_sym_4786.le _)
      _ = T ^ ((1 / 100000 : ℝ) + 1 / 1000) := (Real.rpow_add aux_sym_4786 _ _).symm
      _ ≤ T ^ (((6 * 2 : ℕ) : ℝ) / 10935) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have hs : Real.sqrt (K * lq) ≤ c ^ 6 :=
    (Real.sqrt_le_sqrt h_step_47496).trans_eq (Real.sqrt_sq (by positivity))
  have hsK : Real.sqrt K ≤ c := Real.sqrt_le_iff.mpr ⟨hc0.le, by nlinarith⟩
  have h_step_13241 : c ^ 20 ≤ T := by
    rw [← h_step_14040]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_step_33191 : 0 < c ^ 20 := by positivity
  have h_step_14050 : e * T ≤ T⁻¹ := by
    have h1 : T ^ (-20 : ℝ) ≤ T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    have h2 : T ^ (-2 : ℝ) = (T ^ 2)⁻¹ := by rw [Real.rpow_neg aux_sym_4786.le]; norm_num
    calc e * T ≤ (T ^ 2)⁻¹ * T := mul_le_mul_of_nonneg_right (he.trans (h1.trans h2.le)) aux_sym_4786.le
      _ = T⁻¹ := by rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ aux_sym_4786.ne', mul_one]
  have aux_sym_9222 : 1 * Real.sqrt K / T ≤ (c ^ 15)⁻¹ := by
    rw [one_mul, div_le_iff₀ aux_sym_4786]
    calc Real.sqrt K ≤ c := hsK
      _ ≤ c ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
      _ = (c ^ 15)⁻¹ * c ^ 20 := by field_simp; try ring
      _ ≤ (c ^ 15)⁻¹ * T := mul_le_mul_of_nonneg_left h_step_13241 (by positivity)
  have hb1 : 11 * T ^ (-((1 / 3 : ℝ) ^ 6)) + 4 * T ^ (-((1 / 3 : ℝ) ^ 1)) + 1 * Real.sqrt K / T ≤
      16 * (c ^ 15)⁻¹ := by
    rw [aux_sym_8197]; linarith [e1, aux_sym_9222]
  have h_step_27497 : (11 * T ^ (-((1 / 3 : ℝ) ^ 6)) + 4 * T ^ (-((1 / 3 : ℝ) ^ 1)) + 1 * Real.sqrt K / T) *
      Real.sqrt (K * lq) ≤ 16 * (c ^ 15)⁻¹ * c ^ 6 :=
    mul_le_mul hb1 hs (Real.sqrt_nonneg _) (by positivity)
  have h_step_22814 : 1000 * 1 * e * T * K ≤ 1000 * (c ^ 19)⁻¹ := by
    have hTi : T⁻¹ ≤ (c ^ 20)⁻¹ := inv_anti₀ h_step_33191 h_step_13241
    calc 1000 * 1 * e * T * K = 1000 * (e * T) * K := by ring
      _ ≤ 1000 * (c ^ 20)⁻¹ * c :=
          mul_le_mul (mul_le_mul_of_nonneg_left (h_step_14050.trans hTi) (by norm_num)) hKc (by linarith)
            (by positivity)
      _ = 1000 * (c ^ 19)⁻¹ := by field_simp; try ring
  have key : 16 * c ^ 10 + 1000 ≤ c ^ 14 := by
    have h4 : (39 : ℝ) ≤ c ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num) hc 4
      norm_num at this
      linarith
    have h_step_42554 : (9000 : ℝ) ≤ c ^ 10 := by
      have := pow_le_pow_left₀ (by norm_num) hc 10
      norm_num at this
      linarith
    have h_step_8709 : c ^ 14 = c ^ 10 * c ^ 4 := by ring
    nlinarith
  have hfin : 16 * (c ^ 15)⁻¹ * c ^ 6 + 1000 * (c ^ 19)⁻¹ ≤ (c ^ 5)⁻¹ := by
    have h_step_9353 : 0 < c ^ 19 := by positivity
    calc 16 * (c ^ 15)⁻¹ * c ^ 6 + 1000 * (c ^ 19)⁻¹ = (16 * c ^ 10 + 1000) / c ^ 19 := by
          field_simp; try ring
      _ ≤ c ^ 14 / c ^ 19 := div_le_div_of_nonneg_right key h_step_9353.le
      _ = (c ^ 5)⁻¹ := by field_simp; try ring
  rw [h_step_33036]
  linarith [h_step_27497, h_step_22814, hfin]

end aux_sym_10207.AuxNs200.AuxNs1422.MeasureMatrixNs6

namespace aux_sym_10207.AuxNs200.AuxNs1422

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200 MeasureMatrixNs6

theorem zmod_log_le_lem_7 : ∃ c : ℕ, ∃ C : ℝ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type}
    [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_step_38513 US zc : ℝ} {aux_sym_3342 Q aux_sym_4692 : ℕ} [NeZero aux_sym_3342] [NeZero Q]
    [NeZero aux_sym_4692],
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 → AuxNs6424 β r sc h_step_38513 US aux_sym_3342 Q →
    h_step_38513 ≤ Real.log Q → sc.T ^ C * aux_sym_4692 ≤ Q → zc ≤ Real.log aux_sym_4692 →
    ∀ (aux_sym_2506 : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc aux_sym_3342 (aux_sym_8570 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))) (α : Φ × Fin (r + 1))
      (B' : aux_sym_1797 → Unit × Fin (aux_sym_637 β r + 1) → ZMod Q) (Z : aux_sym_1797 → Unit × Fin (aux_sym_637 β r + 1) → ZMod aux_sym_4692),
      AuxNs2909 (fun o => (B' o, Z o)) →
      aux_sym_6129 ((aux_sym_7739 h η β r k₀ Q aux_sym_2506 α).Y fun o => zmodDef_292 (B' o) (Z o)) (aux_sym_9505 w.A.toAuxStruct53 B') ≤ aux_sym_7357.aux_decl_302 sc 7 := by
  obtain ⟨c₁, h₁⟩ := aux_exists_lem_525
  obtain ⟨c₂, h₂⟩ := nnreal_mem_lem_2
  obtain ⟨c₃, h₃⟩ := zmod_dist_le_lem_42
  refine ⟨max c₁ (max c₂ c₃), 10, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_38513 US zc aux_sym_3342 Q aux_sym_4692 _ _ _ h_step_46287 h_step_5876 h_step_52301 h_step_23366 h_step_6843 aux_sym_1439 aux_sym_2506 α B' Z h_step_10233
  have hR₁ := AuxNs1240.mono (le_max_left _ _) h_step_5876
  have hR₂ := AuxNs1240.mono ((le_max_left _ _).trans (le_max_right _ _)) h_step_5876
  have h_step_44588 := AuxNs1240.mono ((le_max_right _ _).trans (le_max_right _ _)) h_step_5876
  have h_step_15874 : aux_sym_7357.auxDef_12108 sc := h_step_5876.env.aux_sym_4140
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := h_step_15874.1
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  have h_step_50144 : Fintype.card (Unit × Fin (aux_sym_637 β r + 1)) = aux_sym_637 β r + 1 := by simp
  have h_step_32069 : (1 : ℝ) ≤ Fintype.card (Unit × Fin (aux_sym_637 β r + 1)) := by
    rw [h_step_50144]; push_cast; linarith [(Nat.cast_nonneg (aux_sym_637 β r) : (0 : ℝ) ≤ aux_sym_637 β r)]
  have h_step_12348 : (Fintype.card (Unit × Fin (aux_sym_637 β r + 1)) : ℝ) ≤ sc.T ^ (1 / 100000 : ℝ) := by
    refine le_trans ?_ h_step_5876.card_le
    exact_mod_cast Fintype.card_le_of_injective
      (fun b : Unit × Fin (aux_sym_637 β r + 1) => ((α, b.2) : aux_sym_4585 Φ β r)) fun x y hxy => by
        obtain ⟨⟨⟩, i⟩ := x
        obtain ⟨⟨⟩, j⟩ := y
        simp only [Prod.mk.injEq] at hxy
        rw [hxy.2]
  have hσ : (Fintype.card (Unit × Fin (aux_sym_637 β r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    h_step_12348.trans (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num))
  have hS' := h_step_52301
  obtain ⟨h_step_31429, -, h_step_19818, h_step_195, h_step_9247⟩ := hS'
  have h_step_17208 : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
  have h_step_29981 : (0 : ℝ) < aux_sym_4692 := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne aux_sym_4692))
  have hK1 : (1 : ℝ) ≤ (4 : ℝ) ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (by linarith [(Nat.cast_nonneg (aux_sym_637 β r) : (0 : ℝ) ≤ aux_sym_637 β r)]))
      (one_le_pow₀ aux_sym_9572)
  have h_step_40299 : (Q : ℝ) ≤ aux_sym_3342 := le_trans (le_mul_of_one_le_left h_step_17208.le hK1) h_step_31429
  have h_step_4010 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q))
  have h_step_29463 : Real.log Q ≤ Real.log aux_sym_3342 := Real.log_le_log h_step_17208 h_step_40299
  have h_step_32459 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_step_2782 : Real.log Q ≤ US := h_step_29463.trans h_step_19818
  have h_step_49821 : (aux_sym_4692 : ℝ) * sc.T ^ 10 ≤ Q := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h_step_6843
    linarith
  have h_step_53995 : (aux_sym_4692 : ℝ) ≤ Q := le_trans (le_mul_of_one_le_right h_step_29981.le (one_le_pow₀ aux_sym_9572)) h_step_49821
  have h_step_45145 : Real.log aux_sym_4692 ≤ US := (Real.log_le_log h_step_29981 h_step_53995).trans h_step_2782
  have hsup := h_step_5876.aux_sym_8401 (AuxNs6849.auxDef_8659 η r k₀) (AuxNs6849.aux_lem_19913 η r k₀)
  rw [← aux_eq_lem_10389] at hsup
  obtain ⟨aux_sym_9461⟩ := hsup.1 Q h_step_23366 h_step_2782
  obtain ⟨ζ, -⟩ := hsup.2 aux_sym_4692 aux_sym_1439 h_step_45145
  have hs : AuxNs5949 sc.n (nnrealDef_33 h η r k₀) := aux_lem_1203 h η k₀ h_step_5876.r_le
  have h_step_45126 := (h₁ h_step_46287 hR₁ h_step_52301 aux_sym_2506 α).1
  have hP : ∀ P ∈ sc.ω.S, ∀ h7 : 7 ≤ (P : ℕ),
      ∀ E : aux_sym_1797 → Unit × Fin (aux_sym_637 β r + 1) → ZMod ((P : ℕ) ^ sc.n), AuxNs2909 E →
        aux_sym_6129 (zmodNnrealFinsetDef_2 h η β r k₀ w sc.n (α.2 : ℕ) P E) (aux_sym_9505 (w.core P).W' B') ≤
          1 * aux_sym_6129 (Cone.aux_decl_413 (w.sys P h7) sc.n (fun _ => nnrealDef_33 h η r k₀) E) (aux_sym_9505 (w.core P).W' B') +
            4 * aux_sym_7357.aux_decl_302 sc 1 * aux_sym_2804 (aux_sym_9505 (w.core P).W' B') := by
    intro P h_step_32314 h7 E hE
    haveI : (w.core P).W'.IsDense := (w.core P).dense
    obtain ⟨-, h_step_1953, h_step_4236, h_step_38548⟩ := h₂ h_step_46287 hR₂ P h_step_32314 (α.2 : ℕ)
    obtain ⟨u₀, h_step_22970, h_step_28910⟩ := h₃ h_step_46287 h_step_44588 P h_step_32314 (α.2 : ℕ)
    have hle : distDef_23 (aux_sym_7357.aux_decl_302 sc 1) (zmodNnrealFinsetDef_2 h η β r k₀ w sc.n (α.2 : ℕ) P)
        (fun E => Cone.aux_decl_413 (w.sys P h7) sc.n (fun _ => nnrealDef_33 h η r k₀) E) := by
      intro E₁ E₂ h12
      have h2 := h_step_1953 E₁ E₂ h12
      beta_reduce at h2 ⊢
      rwa [of_zmod_nnreal_lem_74 P h7 hs (aux_sym_1069.aux_sym_10511 h12)] at h2
    have hV : Loc B' := (aux_sym_1069.aux_sym_9113 (E := B') (E' := Z) h_step_10233).1
    have key := le_of_zmod_dist_lem_8 (w.sys P h7) hs h_step_4236 h_step_38548 hle h_step_22970
      (fun E hE => (aux_iff_lem_2107 _).1 (h_step_28910 E hE).1) (fun E hE => (h_step_28910 E hE).1) (fun E hE => (h_step_28910 E hE).2.1)
      (fun E hE => (h_step_28910 E hE).2.2) hE hV
    linarith [key]
  have hε0 : 0 ≤ 11 * aux_sym_7357.aux_decl_302 sc 6 := mul_nonneg (by norm_num) (Real.rpow_nonneg aux_sym_4786.le _)
  have hε : 11 * aux_sym_7357.aux_decl_302 sc 6 ≤ 1 / 4 := aux_le_lem_1613 hT
  have aux_sym_6035 : 0 ≤ 4 * aux_sym_7357.aux_decl_302 sc 1 := mul_nonneg (by norm_num) (Real.rpow_nonneg aux_sym_4786.le _)
  have h_step_7688 := MeasureZmodNs3.log_sqrt_le_of_zmod_lem_3 h_step_15874 hσ (fun _ : Unit × Fin (aux_sym_637 β r + 1) => aux_sym_9461) ζ h_step_49821 h_step_32459
    h_step_9247 h_step_45126 hε0 hε zero_le_one aux_sym_6035 h_step_10233 hP
  refine h_step_7688.trans ?_
  unfold aux_sym_7357.aux_decl_302
  exact aux_le_lem_1803 hT h_step_32069 h_step_12348 h_step_4010 h_step_32459 h_step_15874.2.2

end aux_sym_10207.AuxNs200.AuxNs1422

end
