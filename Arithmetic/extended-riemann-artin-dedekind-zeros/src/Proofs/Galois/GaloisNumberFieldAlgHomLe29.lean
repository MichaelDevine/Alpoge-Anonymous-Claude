module

public import Proofs.Measure.MeasureGaloisNumberField61
public import Proofs.Galois.GaloisNumberFieldAlgHomLe21
public import Proofs.Galois.GaloisNumberFieldAlgHomEqZero2

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.GaloisNumberFieldNs14

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_5191 {x : ℝ} (hx : 3 ≤ x) :
    1 ≤ ⌈x * Real.log x ^ 2⌉₊ / 2 ∧ (⌈x * Real.log x ^ 2⌉₊ : ℝ) ≤ x ^ 4 := by
  have hx0 : 0 < x := by linarith
  have he : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
  have h_step_28299 : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have h_step_51966 : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  have aux_sym_7560 : 1 ≤ Real.log x ^ 2 := one_le_pow₀ h_step_28299
  have hy : (1 : ℝ) < x * Real.log x ^ 2 := by nlinarith
  have h2 : 1 < ⌈x * Real.log x ^ 2⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast hy)
  refine ⟨by omega, ?_⟩
  have hc := Nat.ceil_lt_add_one (mul_nonneg hx0.le (sq_nonneg (Real.log x)))
  have hsq : Real.log x ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by linarith) h_step_51966 2
  have h3 : x * Real.log x ^ 2 ≤ x ^ 3 := by
    calc x * Real.log x ^ 2 ≤ x * x ^ 2 := mul_le_mul_of_nonneg_left hsq hx0.le
      _ = x ^ 3 := by ring
  have hx3 : 1 ≤ x ^ 3 := one_le_pow₀ (by linarith)
  have h4 : x ^ 4 = x * x ^ 3 := by ring
  nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hx3)]

theorem aux_le_lem_3562 {x a : ℝ} (hx : 1 ≤ x) (ha : 0 ≤ a) : x ^ 4 ≤ x ^ (4 * (a + 30)) := by
  have h := Real.rpow_le_rpow_of_exponent_le hx (show (4 : ℝ) ≤ 4 * (a + 30) by linarith)
  have e : x ^ (4 : ℝ) = x ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast]
    norm_num
  rwa [e] at h

theorem aux_le_lem_1172 {x a : ℝ} (hx : 1 ≤ x) (ha : 0 ≤ a) : x ≤ x ^ (a + 30) := by
  have h := Real.rpow_le_rpow_of_exponent_le hx (show (1 : ℝ) ≤ a + 30 by linarith)
  rwa [Real.rpow_one] at h

variable (E : AuxNs3964 L)

theorem aux_lt_lem_1180 (j : ℕ) : 0 < E.expDef_32 j :=
  mul_pos E.g.fld_2271 (Real.exp_pos _)

theorem aux_le_lem_9182 {i j : ℕ} (h : i ≤ j) : E.expDef_32 i ≤ E.expDef_32 j := by
  unfold AuxNs3964.expDef_32
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) E.g.fld_2271.le
  have hN : (0 : ℝ) ≤ E.N₁ := Nat.cast_nonneg _
  have hij : (i : ℝ) ≤ j := by exact_mod_cast h
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hij hN) E.g.fld_2681.le

theorem aux_lt_lem_79 {j : ℕ} {μ : ℝ} (h : μ ∈ E.aux_sym_3794 j) : E.expDef_32 j < μ := by
  simp only [AuxNs3964.aux_sym_3794, Set.mem_iUnion, exists_prop] at h
  obtain ⟨t, ht, hμ⟩ := h
  simp only [AuxNs3964.aux_decl_89, Finset.mem_Ico] at ht
  have hη := E.g.fld_2681
  have hβ := E.g.fld_2271
  obtain ⟨h1, -⟩ := hμ
  refine lt_of_le_of_lt ?_ h1
  unfold AuxNs3964.expDef_32
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hβ.le
  have h_step_15035 : ((j : ℝ) * E.N₁) ≤ t := by exact_mod_cast ht.1
  exact mul_le_mul_of_nonneg_right h_step_15035 hη.le

end aux_sym_10207.GaloisNumberFieldNs14

namespace aux_sym_10207.AuxNs601

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020
open aux_sym_10207.GaloisNumberFieldNs14

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem alg_hom_ne_zero_lem_41 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x → ∀ p : R.supp,
      1 ≤ AuxStruct101.aux_sym_3042 / 2 ∧ (AuxStruct101.aux_sym_3042 : ℝ) ≤ (R.L' p).Z ∧ 0 < ((R.L' p).A : ℝ) ∧
      ((AuxStruct101.aux_sym_3042 / 2 : ℕ) : ℝ) * (2 * AuxStruct101.a₀) / (R.L' p).P ≤ (R.L' p).A ∧
      ∀ (k : R.AuxStruct203) (τ : L ≃ₐ[ℚ] L) (j : ℕ), (R.L' p).flat AuxStruct101.a₀ (R.S k) τ j ≠ 0 →
        j + (R.L' p).m₁ < (R.L' p).aux_sym_7328 ∧ (R.L' p).expDef_32 (j + 1) ≤ 2 * AuxStruct101.a₀ := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hc₀⟩ := AuxNs3715.aux_lem_53 (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun h_step_22687 h_step_21470 aux_sym_10075 aux_sym_1105 c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hc₀ h_step_22687 h_step_21470 aux_sym_10075 aux_sym_1105 c B
  refine ⟨max x₁ 3, fun AuxStruct101 R hx p => ?_⟩
  have hx3 : (3 : ℝ) ≤ AuxStruct101.x := le_trans (le_max_right _ _) hx
  have hF := (hx₁ AuxStruct101 R (le_trans (le_max_left _ _) hx)).1
  have hx0 : 0 < AuxStruct101.x := by linarith
  have ha := R.fld_404
  obtain ⟨h_step_37417, aux_sym_1714⟩ := aux_le_lem_5191 hx3
  have h_step_5074 : (AuxStruct101.aux_sym_3042 : ℝ) ≤ AuxStruct101.x ^ 4 := aux_sym_1714
  have aux_sym_1386 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_3.one_lt.le
  have hcard : 3 ≤ 10 * Fintype.card (L ≃ₐ[ℚ] L) := by
    have := Fintype.card_pos_iff.2 ⟨(1 : L ≃ₐ[ℚ] L)⟩
    omega
  have hq3 : (R.q₀ : ℝ) ^ 3 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
    pow_le_pow_right₀ aux_sym_1386 hcard
  have h_step_28230 := aux_le_lem_3562 (by linarith : (1 : ℝ) ≤ AuxStruct101.x) ha
  have h_step_27929 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := one_le_pow₀ aux_sym_1386
  have h_step_31069 : 0 ≤ AuxStruct101.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
  have h_step_51894 : (AuxStruct101.aux_sym_3042 : ℝ) * (R.q₀ : ℝ) ^ 3 ≤ R.Z := by
    calc (AuxStruct101.aux_sym_3042 : ℝ) * (R.q₀ : ℝ) ^ 3 ≤ AuxStruct101.x ^ (4 * (a + 30)) * (R.q₀ : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right (h_step_5074.trans h_step_28230) (by positivity)
      _ = (R.q₀ : ℝ) ^ 3 * AuxStruct101.x ^ (4 * (a + 30)) := mul_comm _ _
      _ ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * AuxStruct101.x ^ (4 * (a + 30)) :=
          mul_le_mul_of_nonneg_right hq3 h_step_31069
      _ ≤ R.Z := R.alg_hom_card_fld
  have h_step_9870 : (AuxStruct101.aux_sym_3042 : ℝ) ≤ R.Z := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) AuxStruct101.aux_sym_3042) (sub_nonneg.2 h_step_27929)]
  have h_step_1054 : 0 < R.Z := by linarith [R.aux_sym_5516]
  have hh : 0 < AuxStruct101.h := lt_of_lt_of_le (pow_pos h_step_1054 _) R.fld_2191
  have h_step_41905 : AuxStruct101.a₀ = AuxStruct101.h * AuxStruct101.x := rfl
  have ha₀ : 0 < AuxStruct101.a₀ := by rw [h_step_41905]; exact mul_pos hh hx0
  have aux_sym_2439 : (0 : ℝ) < (R.q₀ : ℝ) ^ 3 := pow_pos (by linarith) 3
  have h_step_49034 : 0 < R.β := by rw [R.β_eq]; exact div_pos (mul_pos hh hx0) aux_sym_2439
  have h_step_26938 : (R.L' p).Z = R.Z := rfl
  have h_step_23071 : (R.L' p).g.β = R.β := R.fld_551 p.1 p.2
  have hA : ((R.L' p).A : ℝ) = R.β * R.Z := by
    show (((R.L' p).g.β * (R.L' p).Z).toNNReal : ℝ) = _
    rw [h_step_23071, h_step_26938, Real.coe_toNNReal _ (mul_pos h_step_49034 h_step_1054).le]
  refine ⟨h_step_37417, h_step_9870, by rw [hA]; exact mul_pos h_step_49034 h_step_1054, ?_, ?_⟩
  · rw [hA]
    have hP : (1 : ℝ) ≤ ((R.L' p).P : ℝ) := by
      have h5 : 1 ≤ (R.L' p).P := le_trans (by norm_num) (R.L' p).aux_sym_10850
      exact_mod_cast h5
    have hd : ((AuxStruct101.aux_sym_3042 / 2 : ℕ) : ℝ) * 2 ≤ AuxStruct101.aux_sym_3042 := by exact_mod_cast Nat.div_mul_le_self AuxStruct101.aux_sym_3042 2
    have hnum : 0 ≤ ((AuxStruct101.aux_sym_3042 / 2 : ℕ) : ℝ) * (2 * AuxStruct101.a₀) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    calc ((AuxStruct101.aux_sym_3042 / 2 : ℕ) : ℝ) * (2 * AuxStruct101.a₀) / (R.L' p).P ≤ ((AuxStruct101.aux_sym_3042 / 2 : ℕ) : ℝ) * (2 * AuxStruct101.a₀) :=
          div_le_self hnum hP
      _ ≤ AuxStruct101.aux_sym_3042 * AuxStruct101.a₀ := by nlinarith
      _ ≤ R.β * R.Z := by
          rw [R.β_eq, h_step_41905, div_mul_eq_mul_div, le_div_iff₀ aux_sym_2439]
          nlinarith [mul_le_mul_of_nonneg_left h_step_51894 (mul_pos hh hx0).le]
  · intro k τ j aux_sym_10493
    have h_step_34492 := hF p (R.auxDef_8728 k)
    rcases ((R.L' p).aux_sym_3794 j).eq_empty_or_nonempty with hj | ⟨μ, hμ⟩
    · exact absurd (aux_sym_10207.GaloisNumberFieldNs48.eq_zero_of_alg_hom_lem_47 (E := R.L' p) (a₀ := AuxStruct101.a₀) (S := R.S) k τ j hj)
        aux_sym_10493
    have aux_sym_6589 : ((R.L' p).flat AuxStruct101.a₀ (R.S k) τ j : ℝ) ≤ R.S k τ (Real.log (AuxStruct101.a₀ / μ)) :=
      aux_sym_10207.GaloisNumberFieldNs48.log_le_of_alg_hom_lem h_step_34492 ⟨k, rfl⟩ τ j hμ
    have h1 : (1 : ℝ) ≤ ((R.L' p).flat AuxStruct101.a₀ (R.S k) τ j : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 aux_sym_10493
    have hS : R.S k τ (Real.log (AuxStruct101.a₀ / μ)) ≠ 0 := by
      intro h0
      rw [h0] at aux_sym_6589
      linarith
    have hsupp := (h_step_34492.supp ⟨k, rfl⟩ τ (Real.log (AuxStruct101.a₀ / μ)) hS).2
    have aux_sym_8976 := aux_lt_lem_79 (R.L' p) hμ
    have hμ0 : 0 < μ := lt_trans (aux_lt_lem_1180 (R.L' p) j) aux_sym_8976
    have h_step_53620 : AuxStruct101.a₀ * Real.exp (-Real.log (AuxStruct101.a₀ / μ)) = μ := by
      rw [Real.exp_neg, Real.exp_log (div_pos ha₀ hμ0)]
      field_simp
    rw [h_step_53620] at hsupp
    have h_step_38958 : (R.L' p).m₁ ≤ (R.L' p).aux_sym_7328 := (R.L' p).fld_2823
    have h_step_19727 : j + (R.L' p).m₁ < (R.L' p).aux_sym_7328 := by
      by_contra hc
      push_neg at hc
      have := aux_le_lem_9182 (R.L' p) (show (R.L' p).aux_sym_7328 - (R.L' p).m₁ ≤ j by omega)
      linarith
    refine ⟨h_step_19727, (aux_le_lem_9182 (R.L' p) (show j + 1 ≤ (R.L' p).aux_sym_7328 - (R.L' p).m₁ by omega)).trans ?_⟩
    have htop : R.β * Real.exp ((((R.L' p).aux_sym_7328 : ℝ) - 1 - (R.L' p).m₁) * (R.L' p).N₁ * (R.L' p).g.η) <
        AuxStruct101.a₀ := R.exp_fld_5 p.1 p.2
    have h_step_6298 : ((R.L' p).N₁ : ℝ) * (R.L' p).m₁ * (R.L' p).g.η = Real.log ((R.L' p).P : ℝ) :=
      (R.L' p).aux_sym_5647
    have hm1 : (R.L' p).m₁ = ⌈Real.log ((R.L' p).P : ℝ) * AuxStruct101.x ^ (a + 30)⌉₊ := R.log_fld_3 p.1 p.2
    have h_step_52355 : Real.log ((R.L' p).P : ℝ) * AuxStruct101.x ^ (a + 30) ≤ (R.L' p).m₁ := by
      rw [hm1]
      exact Nat.le_ceil _
    have h_step_26212 : 0 < Real.log ((R.L' p).P : ℝ) := by
      have h5 : 1 < (R.L' p).P := lt_of_lt_of_le (by norm_num) (R.L' p).aux_sym_10850
      exact Real.log_pos (by exact_mod_cast h5)
    have hc0 : 0 ≤ ((R.L' p).N₁ : ℝ) * (R.L' p).g.η :=
      mul_nonneg (Nat.cast_nonneg _) (R.L' p).g.fld_2681.le
    have hX : 3 ≤ AuxStruct101.x ^ (a + 30) := hx3.trans (aux_le_lem_1172 (by linarith) ha)
    have aux_sym_7610 : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * (R.L' p).m₁ = Real.log ((R.L' p).P : ℝ) := by
      rw [← h_step_6298]
      ring
    have e1 : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * (Real.log ((R.L' p).P : ℝ) * AuxStruct101.x ^ (a + 30)) ≤
        Real.log ((R.L' p).P : ℝ) :=
      (mul_le_mul_of_nonneg_left h_step_52355 hc0).trans aux_sym_7610.le
    have h_step_31711 : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * AuxStruct101.x ^ (a + 30) ≤ 1 := by
      by_contra hcon
      push_neg at hcon
      have h3 := mul_lt_mul_of_pos_left hcon h_step_26212
      have h4 : Real.log ((R.L' p).P : ℝ) * (((R.L' p).N₁ : ℝ) * (R.L' p).g.η * AuxStruct101.x ^ (a + 30)) =
          ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * (Real.log ((R.L' p).P : ℝ) * AuxStruct101.x ^ (a + 30)) := by ring
      linarith
    have aux_sym_514 : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η ≤ Real.log 2 := by
      nlinarith [Real.log_two_gt_d9, mul_nonneg hc0 (sub_nonneg.2 hX)]
    have h_step_19585 : Real.exp (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) ≤ 2 :=
      (Real.exp_le_exp.2 aux_sym_514).trans (Real.exp_log (by norm_num)).le
    have hsplit : (R.L' p).expDef_32 ((R.L' p).aux_sym_7328 - (R.L' p).m₁) =
        R.β * Real.exp ((((R.L' p).aux_sym_7328 : ℝ) - 1 - (R.L' p).m₁) * (R.L' p).N₁ * (R.L' p).g.η) *
          Real.exp (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) := by
      have e : (((R.L' p).aux_sym_7328 : ℝ) - (R.L' p).m₁) * (R.L' p).N₁ * (R.L' p).g.η =
          (((R.L' p).aux_sym_7328 : ℝ) - 1 - (R.L' p).m₁) * (R.L' p).N₁ * (R.L' p).g.η +
            (R.L' p).N₁ * (R.L' p).g.η := by ring
      unfold AuxNs3964.expDef_32
      rw [h_step_23071, Nat.cast_sub h_step_38958, e, Real.exp_add]
      ring
    rw [hsplit]
    calc R.β * Real.exp ((((R.L' p).aux_sym_7328 : ℝ) - 1 - (R.L' p).m₁) * (R.L' p).N₁ * (R.L' p).g.η) *
          Real.exp (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) ≤
          AuxStruct101.a₀ * Real.exp (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) :=
          mul_le_mul_of_nonneg_right htop.le (Real.exp_pos _).le
      _ ≤ AuxStruct101.a₀ * 2 := mul_le_mul_of_nonneg_left h_step_19585 ha₀.le
      _ = 2 * AuxStruct101.a₀ := mul_comm _ _

end aux_sym_10207.AuxNs601

end
