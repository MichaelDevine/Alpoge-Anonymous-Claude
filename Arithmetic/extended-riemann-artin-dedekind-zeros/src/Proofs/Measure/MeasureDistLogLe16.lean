module

public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureZmodFilter46
public import Proofs.Measure.MeasureExpLogLe16
public import Proofs.Measure.MeasureDistExp
public import Proofs.Measure.MeasureDistLogLe15

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1530

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207
open aux_sym_4249.aux_sym_1256.aux_sym_1069

private theorem dist_sum_le_of_finset_lem_4 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (aux_sym_4518 s u) (aux_sym_4518 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold aux_sym_4518
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_lem_19 _ _ _ _).trans (add_le_add le_rfl ih)

private theorem log_card_lem_14 {w : aux_sym_9833.AuxNs1686} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type}
    [∀ α, Fintype (Γ α)] {S δ : ℝ} (hS : 100 ≤ S) (h_step_21803 : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) (ω : AuxNs26)
    (hΛ : S ^ 70 ≤ ω.Λ) (hN : (Fintype.card σ : ℝ) ≤ S) {F : ∀ α, AuxStruct302 w (Γ α)} {R D o : ℝ}
    (hRS : R ≤ S) (h_step_48966 : D ≤ S) (h : ∀ α, AuxNs243 (F α) R D o) :
    AuxNs243 (AuxStruct302.aux_decl_151 F) (Fintype.card σ * R + δ)
      (Fintype.card σ * D + 2 * 10 ^ 5 * Fintype.card σ * (Fintype.card σ * R + 1) * Real.log S)
      (Fintype.card σ * o + δ) := by
  intro X hX
  have h_step_33693 : ∀ α, AuxNs2909 fun o => X o α := fun α =>
    ((aux_iff_lem_1763 (E := fun α o => X o α)).1 hX).1 α
  have h' : ∀ α, ∃ v, IsRat w.d v R D ∧ dist v ((F α).Y fun o => X o α) ≤ o := fun α => h α _ (h_step_33693 α)
  choose u hu hdu using h'
  obtain ⟨v, aux_sym_6589, h_step_37899, -⟩ := dist_log_le_of_finset_lem w.aux_sym_8186 ω hS h_step_21803 hδ₁ Finset.univ
    (by rw [Finset.card_univ]; exact hN) (u := u) (R := fun _ => R) (B := fun _ => D)
    (fun i _ => hu i) (fun _ _ => hRS) (fun _ _ => h_step_48966) hΛ
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at aux_sym_6589 h_step_37899
  refine ⟨v, aux_sym_6589, ?_⟩
  have hsum : dist (aux_sym_4518 Finset.univ u) (aux_sym_4518 Finset.univ fun α => (F α).Y fun o => X o α) ≤
      Fintype.card σ * o := by
    refine (dist_sum_le_of_finset_lem_4 _ _ _).trans ?_
    calc ∑ α, dist (u α) ((F α).Y fun o => X o α) ≤ ∑ _α : σ, o := Finset.sum_le_sum fun α _ => hdu α
      _ = Fintype.card σ * o := by simp
  have h_step_35581 := dist_triangle v (aux_sym_4518 Finset.univ u) (aux_sym_4518 Finset.univ fun α => (F α).Y fun o => X o α)
  show dist v (aux_sym_4518 Finset.univ fun α => (F α).Y fun o => X o α) ≤ Fintype.card σ * o + δ
  linarith

theorem log_nnreal_le_lem : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {h η β : ℝ} {r : ℕ}
    {k₀ : ℤ} {Θ z lo U h_step_38513 US zc : ℝ} {Q Q' : ℕ} [NeZero Q] [NeZero Q'] {st : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0},
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 → Real.log Q ≤ US →
    Real.log Q' ≤ US → ∀ J : ∀ α, w.AuxNs3805 sc Q (st α), ∀ i : Fin 3,
    AuxNs5581 (aux_sym_9018 (β := β) (some (auxDef_8627 i)) Q' (aux_decl_291 (β := β) (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302)))
      (sc.G ^ 2) (aux_sym_7357.aux_decl_302 sc 6) := by
  obtain ⟨C, aux_sym_9176, hC⟩ := log_sqrt_le_lem_70
  refine ⟨3000 + ⌈C⌉₊, ?_⟩
  intro w sc Φ _ _ h η β r k₀ Θ z lo U h_step_38513 US zc Q Q' _ _ st h_step_46287 h_step_51115 hQ hQ' J i
  have env := h_step_51115.env
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_41943 : sc.T ≤ sc.G := sc.aux_sym_10381
  have h_step_45916 := h_step_46287.fld_2271
  have h_step_3022 := h_step_46287.fld_1526
  have h_step_42797 : (20 : ℝ) ≤ Θ := by
    have : (20 : ℝ) ≤ 1 / β := by rw [le_div_iff₀ h_step_45916]; linarith
    linarith [h_step_51115.fld_472]
  have aux_sym_7601 : Θ ≤ sc.T := by
    have h1 : Θ ≤ Θ ^ (3000 + ⌈C⌉₊) := le_self_pow₀ (by linarith) (by omega)
    linarith [env.fld_1300]
  have hPc : (10 : ℝ) ^ 18 * (C + 1) * sc.T ^ 5 ≤ sc.T ^ (3000 + ⌈C⌉₊) := by
    have hN1 : C + 1 ≤ (100 : ℝ) ^ ⌈C⌉₊ := by
      have h1 : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
      have h2 := one_add_mul_le_pow (show (-2 : ℝ) ≤ 99 by norm_num) ⌈C⌉₊
      norm_num at h2
      linarith
    have h_step_40367 : (100 : ℝ) ^ (9 + ⌈C⌉₊) ≤ sc.T ^ (2995 + ⌈C⌉₊) :=
      (pow_le_pow_right₀ (by norm_num) (by omega)).trans (pow_le_pow_left₀ (by norm_num) h_step_49552 _)
    have h_step_256 : (100 : ℝ) ^ (9 + ⌈C⌉₊) = 10 ^ 18 * 100 ^ ⌈C⌉₊ := by rw [pow_add]; norm_num
    have hsplit : sc.T ^ (3000 + ⌈C⌉₊) = sc.T ^ 5 * sc.T ^ (2995 + ⌈C⌉₊) := by
      rw [← pow_add]; congr 1; omega
    have aux_sym_8951 : (0 : ℝ) ≤ sc.T ^ 5 := by positivity
    rw [hsplit]
    have : (10 : ℝ) ^ 18 * (C + 1) ≤ sc.T ^ (2995 + ⌈C⌉₊) := by linarith only [h_step_40367, h_step_256, hN1]
    have h' := mul_le_mul_of_nonneg_left this aux_sym_8951
    linarith only [h']
  have hP1 : (1 : ℝ) ≤ sc.T ^ (3000 + ⌈C⌉₊) := one_le_pow₀ aux_sym_9572
  have h_step_23650 : 1 ≤ h := le_trans hP1 env.aux_sym_10381
  have h_step_15831 : sc.T ^ (3000 + ⌈C⌉₊) ≤ sc.G :=
    (pow_le_pow_left₀ aux_sym_4786.le (le_mul_of_one_le_left aux_sym_4786.le h_step_23650) _).trans env.fld_2759
  have aux_sym_4939 : (1 : ℝ) ≤ sc.G := by linarith
  have h_step_41509 : (0 : ℝ) < sc.G := by linarith
  have aux_sym_9197 : (0 : ℝ) ≤ C := aux_sym_9176.le
  have aux_sym_8951 : (1 : ℝ) ≤ sc.T ^ 5 := one_le_pow₀ aux_sym_9572
  have h_step_26694 : (10 : ℝ) ^ 18 ≤ sc.G := by
    have : 1 ≤ (C + 1) * sc.T ^ 5 := one_le_mul_of_one_le_of_one_le (by linarith) aux_sym_8951
    linarith only [this, hPc, h_step_15831]
  have h_step_51316 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_step_25893 : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T := by
    have h1 : Fintype.card (Φ × Fin (r + 1)) ≤ Fintype.card (aux_sym_4585 Φ β r) := by
      simp only [aux_sym_4585, Fintype.card_prod, Fintype.card_fin]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have h2 : ((Fintype.card (Φ × Fin (r + 1)) : ℕ) : ℝ) ≤ (Fintype.card (aux_sym_4585 Φ β r) : ℝ) := by
      exact_mod_cast h1
    linarith [env.aux_sym_2731]
  have hm0 : (0 : ℝ) ≤ Fintype.card (Φ × Fin (r + 1)) := Nat.cast_nonneg _
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast h_step_46287.fld_2639
  have h_step_27763 : 2 * (r : ℝ) ≤ aux_sym_637 β r := by
    have h1 : 60 * (r : ℝ) / β ≤ (aux_sym_637 β r : ℝ) := by unfold aux_sym_637; exact Nat.le_ceil _
    have h2 : 60 * (r : ℝ) ≤ 60 * (r : ℝ) / β := by
      rw [le_div_iff₀ h_step_45916]; nlinarith
    linarith
  have hρ : (aux_sym_3513 β r : ℝ) = aux_sym_637 β r + 2 * r := by simp [aux_sym_3513]
  have h_step_36804 : (1 : ℝ) ≤ aux_sym_3513 β r := by rw [hρ]; linarith
  have h_step_17569 : (aux_sym_3513 β r : ℝ) ≤ 2 * sc.T := by rw [hρ]; linarith [h_step_51115.fld_2346]
  have h_step_52261 : (aux_sym_637 β r : ℝ) + 1 ≤ 2 * sc.T := by linarith [h_step_51115.fld_2346]
  have h_step_2462 : (1 : ℝ) ≤ (aux_sym_637 β r : ℝ) + 1 := by linarith [(Nat.cast_nonneg (aux_sym_637 β r) : (0 : ℝ) ≤ _)]
  have aux_sym_10234 : (1 : ℝ) ≤ max US 1 := le_max_right _ _
  have hQz : Real.log Q ≤ max US 1 := hQ.trans (le_max_left _ _)
  have h_step_36618 : max US 1 ≤ sc.T := max_le (h_step_51115.fld_2164.trans h_step_51316) aux_sym_9572
  have aux_sym_7803 : sc.G ≤ sc.G ^ 2 := le_self_pow₀ aux_sym_4939 (by norm_num)
  have h_step_37597 : sc.G ≤ sc.G ^ 16 := le_self_pow₀ aux_sym_4939 (by norm_num)
  have h_step_36391 : sc.G ^ (3000 + ⌈C⌉₊) ≤ sc.ω.Λ := env.fld_2092
  have h_step_10213 : AuxStruct74 (sc.G ^ 16) (sc.G ^ 2) (sc.G ^ 2)⁻¹ :=
    { fld_1307 := by linarith
      fld_2679 := by  linarith only [h_step_26694, aux_sym_7803]
      fld_526 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
      fld_780 := le_of_eq (by rw [← pow_mul])
      fld_1423 := by rw [one_div]
      fld_2776 := inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_4939)
      aux_sym_7314 := ⟨sc.ω, by
        rw [← pow_mul]
        exact (pow_le_pow_right₀ aux_sym_4939 (by omega)).trans h_step_36391⟩ }
  have aux_sym_5952 : ∀ α, AuxNs243 ((J α).toAuxStruct96.toAuxStruct302) sc.G sc.G sc.e := fun α X hX => (J α).approx X hX
  have hpi := log_card_lem_14 (S := sc.G ^ 16) (δ := (sc.G ^ 2)⁻¹) (by linarith)
    (by rw [one_div]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_4939 (by norm_num)))
    h_step_10213.fld_2776 sc.ω (by rw [← pow_mul]; exact (pow_le_pow_right₀ aux_sym_4939 (by omega)).trans h_step_36391)
    (by linarith) h_step_37597 h_step_37597 aux_sym_5952
  have aux_sym_9303 : Real.log (sc.G ^ 2) ≤ 2 * sc.G := by
    rw [Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos h_step_41509]
  have h_step_40826 : 0 ≤ Real.log (sc.G ^ 2) := Real.log_nonneg (one_le_pow₀ aux_sym_4939)
  have h_step_43050 : Real.log (sc.G ^ 16) ≤ 16 * sc.G := by
    rw [Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos h_step_41509]
  have h_step_21563 : 0 ≤ Real.log (sc.G ^ 16) := Real.log_nonneg (one_le_pow₀ aux_sym_4939)
  have hsq : Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * max US 1 + 1) ≤ 2 * sc.T := by
    have h1 : (Fintype.card (Φ × Fin (r + 1)) : ℝ) * max US 1 ≤ sc.T ^ 2 := by
      rw [pow_two]; exact mul_le_mul h_step_25893 h_step_36618 (by linarith) aux_sym_4786.le
    have h2 : (Fintype.card (Φ × Fin (r + 1)) : ℝ) * max US 1 + 1 ≤ (2 * sc.T) ^ 2 := by
      nlinarith only [h1, aux_sym_9572]
    calc Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * max US 1 + 1) ≤ Real.sqrt ((2 * sc.T) ^ 2) :=
          Real.sqrt_le_sqrt h2
      _ = 2 * sc.T := Real.sqrt_sq (by linarith)
  have h_step_12763 : 0 ≤ Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * max US 1 + 1) := Real.sqrt_nonneg _
  have hsr : Real.sqrt ((aux_sym_637 β r : ℝ) + 1) ≤ (aux_sym_637 β r : ℝ) + 1 := by
    have h1 : (aux_sym_637 β r : ℝ) + 1 ≤ ((aux_sym_637 β r : ℝ) + 1) ^ 2 := by nlinarith only [h_step_2462]
    calc Real.sqrt ((aux_sym_637 β r : ℝ) + 1) ≤ Real.sqrt (((aux_sym_637 β r : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt h1
      _ = (aux_sym_637 β r : ℝ) + 1 := Real.sqrt_sq (by linarith)
  have h_step_54660 : 0 ≤ Real.sqrt ((aux_sym_637 β r : ℝ) + 1) := Real.sqrt_nonneg _
  have aux_sym_6035 : (0 : ℝ) ≤ (sc.G ^ 2)⁻¹ := by positivity
  have hδ1 : (sc.G ^ 2)⁻¹ ≤ 1 := h_step_10213.fld_2776
  set m : ℝ := (Fintype.card (Φ × Fin (r + 1)) : ℝ) with hm
  set δ : ℝ := (sc.G ^ 2)⁻¹ with hδ
  have h_step_29897 : 2 ≤ sc.T * sc.G := by nlinarith only [h_step_49552, aux_sym_4939]
  have h_step_37269 : sc.T * sc.G ≤ sc.T ^ 2 * sc.G ^ 2 := by nlinarith only [h_step_29897]
  have h_step_2580 : 0 ≤ C * sc.T ^ 5 := mul_nonneg aux_sym_9197 (by positivity)
  have aux_sym_7472 : m * sc.G + δ + 1 + Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2) ≤ 6 * sc.T * sc.G := by
    have h1 : m * sc.G ≤ sc.T * sc.G := mul_le_mul_of_nonneg_right h_step_25893 h_step_41509.le
    have h2 : Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2) ≤ (2 * sc.T) * (2 * sc.G) :=
      mul_le_mul hsq aux_sym_9303 h_step_40826 (by linarith)
    linarith only [h1, h2, hδ1, h_step_29897]
  have h_step_5343 : 0 ≤ m * sc.G + δ + 1 + Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2) := by positivity
  have h_step_17156 : 24 * C * sc.T ^ 3 ≤ sc.G := by
    have : sc.T ^ 3 ≤ sc.T ^ 5 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
    linarith only [hPc, h_step_15831, mul_le_mul_of_nonneg_left this aux_sym_9197, h_step_2580, aux_sym_8951]
  have h_step_42525 : C * aux_sym_3513 β r * (m * sc.G + δ + 1 + Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2)) *
      (aux_sym_637 β r + 1) ≤ sc.G ^ 2 := by
    calc C * aux_sym_3513 β r * (m * sc.G + δ + 1 + Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2)) * (aux_sym_637 β r + 1)
        ≤ C * (2 * sc.T) * (6 * sc.T * sc.G) * (2 * sc.T) := by gcongr
      _ = (24 * C * sc.T ^ 3) * sc.G := by ring
      _ ≤ sc.G * sc.G := by gcongr
      _ = sc.G ^ 2 := by ring
  have h_step_44460 : (aux_sym_3513 β r : ℝ) * (aux_sym_637 β r + 1) ^ 2 *
      (m * sc.G + 2 * 10 ^ 5 * m * (m * sc.G + 1) * Real.log (sc.G ^ 16)) ≤ sc.G ^ 16 / 10 ^ 10 := by
    have hD : m * sc.G + 2 * 10 ^ 5 * m * (m * sc.G + 1) * Real.log (sc.G ^ 16) ≤
        65 * 10 ^ 5 * sc.T ^ 2 * sc.G ^ 2 := by
      have h1 : m * sc.G ≤ sc.T * sc.G := mul_le_mul_of_nonneg_right h_step_25893 h_step_41509.le
      have h2 : m * sc.G + 1 ≤ 2 * sc.T * sc.G := by linarith only [h1, h_step_29897]
      have h3 : 2 * 10 ^ 5 * m * (m * sc.G + 1) * Real.log (sc.G ^ 16) ≤
          2 * 10 ^ 5 * sc.T * (2 * sc.T * sc.G) * (16 * sc.G) := by gcongr
      have h4 : 0 ≤ sc.T ^ 2 * sc.G ^ 2 := by positivity
      linarith only [h1, h3, h_step_37269, h4]
    have hD0 : 0 ≤ m * sc.G + 2 * 10 ^ 5 * m * (m * sc.G + 1) * Real.log (sc.G ^ 16) := by positivity
    have h_step_31608 : sc.G ≤ sc.G ^ 14 := le_self_pow₀ aux_sym_4939 (by norm_num)
    calc (aux_sym_3513 β r : ℝ) * (aux_sym_637 β r + 1) ^ 2 * (m * sc.G + 2 * 10 ^ 5 * m * (m * sc.G + 1) * Real.log (sc.G ^ 16))
        ≤ (2 * sc.T) * (2 * sc.T) ^ 2 * (65 * 10 ^ 5 * sc.T ^ 2 * sc.G ^ 2) := by gcongr
      _ = (52 * 10 ^ 6 * sc.T ^ 5) * sc.G ^ 2 := by ring
      _ ≤ (sc.G ^ 14 / 10 ^ 10) * sc.G ^ 2 := by
          gcongr
          rw [le_div_iff₀ (by norm_num)]
          linarith only [hPc, h_step_15831, h_step_31608, h_step_2580, aux_sym_8951]
      _ = sc.G ^ 16 / 10 ^ 10 := by ring
  have h_step_3829 := hC (q := Q) (q' := Q') (y := AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302) (S₁ := sc.G ^ 2)
    (z := max US 1) h_step_46287 h_step_10213 hpi hQz aux_sym_10234 h_step_42525 h_step_44460 i
  have h_step_38681 : C * (Real.sqrt ((aux_sym_637 β r : ℝ) + 1) * (m * sc.e + δ) + δ) ≤ aux_sym_7357.aux_decl_302 sc 6 := by
    set P : ℝ := sc.T ^ (3000 + ⌈C⌉₊) with hP
    have hP0 : 0 < P := by linarith
    have he : sc.e ≤ P⁻¹ := env.aux_sym_2272
    have he0 : 0 ≤ sc.e := sc.aux_sym_1729.le
    have h_step_35101 : 0 ≤ P⁻¹ := by positivity
    have h_step_40482 : P * P⁻¹ = 1 := mul_inv_cancel₀ hP0.ne'
    have h_step_27092 : δ ≤ P⁻¹ := inv_anti₀ hP0 (h_step_15831.trans aux_sym_7803)
    have h1 : m * sc.e ≤ sc.T * P⁻¹ := mul_le_mul h_step_25893 he he0 aux_sym_4786.le
    have h2 : Real.sqrt ((aux_sym_637 β r : ℝ) + 1) * (m * sc.e + δ) ≤ (2 * sc.T) * (2 * sc.T * P⁻¹) := by
      apply mul_le_mul (hsr.trans h_step_52261)
        (by linarith only [h1, h_step_27092, le_mul_of_one_le_left h_step_35101 aux_sym_9572]) (by positivity) (by linarith)
    have h3 : C * (Real.sqrt ((aux_sym_637 β r : ℝ) + 1) * (m * sc.e + δ) + δ) ≤ 5 * C * sc.T ^ 2 * P⁻¹ := by
      have aux_sym_10464 : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ aux_sym_9572
      have : Real.sqrt ((aux_sym_637 β r : ℝ) + 1) * (m * sc.e + δ) + δ ≤ 5 * sc.T ^ 2 * P⁻¹ := by
        linarith only [h2, h_step_27092, le_mul_of_one_le_left h_step_35101 aux_sym_10464]
      have h' := mul_le_mul_of_nonneg_left this aux_sym_9197
      linarith only [h']
    have h4 : 5 * C * sc.T ^ 2 * P⁻¹ ≤ 1 / sc.T := by
      rw [le_div_iff₀ aux_sym_4786]
      have h5 : 5 * C * sc.T ^ 3 ≤ P := by
        have : sc.T ^ 3 ≤ sc.T ^ 5 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
        linarith only [hPc, mul_le_mul_of_nonneg_left this aux_sym_9197, h_step_2580, aux_sym_8951]
      linarith only [mul_le_mul_of_nonneg_right h5 h_step_35101, h_step_40482]
    have aux_sym_10106 : 1 / sc.T ≤ aux_sym_7357.aux_decl_302 sc 6 := by
      unfold aux_sym_7357.aux_decl_302
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    linarith
  have hR' : C * (m * sc.G + δ + 1 + Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2)) * (aux_sym_637 β r + 1) ≤
      sc.G ^ 2 := by
    refine le_trans ?_ h_step_42525
    have : 0 ≤ C * (m * sc.G + δ + 1 + Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2)) * (aux_sym_637 β r + 1) := by
      positivity
    linarith only [mul_le_mul_of_nonneg_left h_step_36804 this]
  exact aux_sym_10207.aux_sym_5838.aux_lem_11380 (aux_lem_32701 h_step_3829 hR' le_rfl h_step_38681)

end aux_sym_10207.AuxNs200.AuxNs1530
