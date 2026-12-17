module

public import Proofs.Measure.MeasureGaloisNumberField138
public import Proofs.Galois.GaloisNumberFieldAlgHomLe21

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_10207

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs3919.MeasureGaloisNs143

theorem exp_iff_lem_6 {a₀ x y : ℝ} (ha : 0 < a₀) : a₀ * Real.exp (-y) < a₀ * Real.exp (-x) ↔ x < y := by
  constructor
  · intro h
    by_contra hc
    have hc' := not_lt.mp hc
    have : Real.exp (-x) ≤ Real.exp (-y) := Real.exp_le_exp.mpr (by linarith)
    have := mul_le_mul_of_nonneg_left this ha.le
    linarith
  · intro h
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) ha

theorem exp_iff_lem_9 {a₀ x y : ℝ} (ha : 0 < a₀) : a₀ * Real.exp (-x) ≤ a₀ * Real.exp (-y) ↔ y ≤ x := by
  constructor
  · intro h
    by_contra hc
    have hc' := not_le.mp hc
    have : Real.exp (-y) < Real.exp (-x) := Real.exp_lt_exp.mpr (by linarith)
    have := mul_lt_mul_of_pos_left this ha
    linarith
  · intro h
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) ha.le

theorem aux_iff_lem_577 {a₀ η x : ℝ} (ha : 0 < a₀) (M : ℝ) (t : ℕ) :
    a₀ * Real.exp (-x) ∈ Set.Ioc (a₀ * Real.exp (-(M * η)) * Real.exp (t * η))
      (a₀ * Real.exp (-(M * η)) * Real.exp ((t + 1) * η)) ↔
      (M - t - 1) * η ≤ x ∧ x < (M - t) * η := by
  have e1 : a₀ * Real.exp (-(M * η)) * Real.exp (t * η) = a₀ * Real.exp (-((M - t) * η)) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have e2 : a₀ * Real.exp (-(M * η)) * Real.exp ((t + 1) * η) = a₀ * Real.exp (-((M - t - 1) * η)) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [Set.mem_Ioc, e1, e2, exp_iff_lem_6 ha, exp_iff_lem_9 ha]
  exact and_comm

theorem exp_log_iff_lem_2 {a₀ η μ : ℝ} (ha : 0 < a₀) (hη : 0 < η) (hμ : 0 < μ) (M : ℤ) (t : ℕ) :
    μ ∈ Set.Ioc (a₀ * Real.exp (-((M : ℝ) * η)) * Real.exp (t * η))
        (a₀ * Real.exp (-((M : ℝ) * η)) * Real.exp ((t + 1) * η)) ↔
      ⌊Real.log (a₀ / μ) / η⌋ = M - t - 1 := by
  have h_step_23756 : a₀ * Real.exp (-Real.log (a₀ / μ)) = μ := by
    have := ha.ne'
    rw [Real.exp_neg, Real.exp_log (div_pos ha hμ), inv_div]
    field_simp
  have h := aux_iff_lem_577 (x := Real.log (a₀ / μ)) (η := η) ha (M : ℝ) t
  rw [h_step_23756] at h
  rw [h, Int.floor_eq_iff, le_div_iff₀ hη, div_lt_iff₀ hη]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem le_of_alg_hom_lem_8 {β₀ A a : ℝ} {c : ℕ} {B : ℝ} (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (b : Fin AuxStruct101.I)
    (τ : L ≃ₐ[ℚ] L) (u : ℝ) : 0 ≤ AuxStruct101.aux_sym_7528 b τ u := by
  unfold aux_sym_2318.aux_sym_7528 aux_sym_8317
  refine Finset.sum_nonneg fun ν _ => ?_
  unfold aux_sym_7892
  split_ifs <;> positivity

theorem exp_le_lem_97 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
    ∀ bi : Fin AuxStruct101.I × Fin R.aux_decl_444, ∃ g : aux_sym_6503, AuxStruct101.a₀ / (R.q₀ : ℝ) ^ 3 ≤ g.β ∧ g.β ≤ AuxStruct101.a₀ / R.q₀ ∧
      (g.K : ℝ) ≤ AuxStruct101.x ^ (a + 12) ∧ Real.exp (g.K * g.η) ≤ 2 ∧
      aux_sym_4209.aux_sym_7508 g AuxStruct101.sc.n (algHomDef_93 AuxStruct101.a₀ (R.S (.inr bi))) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hc₀⟩ := AuxNs3715.aux_lem_53 (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun h_step_22687 h_step_21470 aux_sym_10075 aux_sym_1105 c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hc₀ h_step_22687 h_step_21470 aux_sym_10075 aux_sym_1105 c B
  refine ⟨max x₁ 8, fun AuxStruct101 R hx bi => ?_⟩
  have h_step_23563 : (8 : ℝ) ≤ AuxStruct101.x := le_trans (le_max_right _ _) hx
  obtain ⟨-, -, -, h_step_32598, -⟩ := hx₁ AuxStruct101 R (le_trans (le_max_left _ _) hx)
  have hx0 : 0 < AuxStruct101.x := by linarith
  have hx1 : 1 ≤ AuxStruct101.x := by linarith
  have hT : (100 : ℝ) ≤ AuxStruct101.sc.T := AuxStruct101.sc.aux_sym_5686
  have hh : 0 < AuxStruct101.h := lt_of_lt_of_le (by positivity) AuxStruct101.aux_sym_4392.fld_2143
  have ha₀ : 0 < AuxStruct101.a₀ := by unfold aux_sym_2318.a₀; positivity
  have h_step_25833 : 0 < AuxStruct101.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) AuxStruct101.fld_2507
  have hM : (1 : ℝ) ≤ R.M₀ := by exact_mod_cast R.fld_972
  have aux_sym_706 : 0 < R.aux_sym_3124 := by unfold AuxNs3715.aux_sym_3124; positivity
  have h_step_22012 : R.aux_sym_3124 ≤ 1 / 50 := by
    unfold AuxNs3715.aux_sym_3124
    exact (div_le_self h_step_25833.le hM).trans AuxStruct101.fld_1681
  have h_step_26556 : R.aux_sym_3124 ≤ 1 / 10 := by linarith
  obtain ⟨h_step_30850, h_step_28164⟩ := log_le_lem_461 aux_sym_706 h_step_26556
  have h_step_2591 : (0 : ℝ) < logDef_82 R.aux_sym_3124 := by exact_mod_cast h_step_30850
  have h_step_43038 : AuxStruct101.x ≤ R.q₀ := by
    have h1 : (1 : ℝ) ≤ (a + 12) * cH + 10 * (a + 8) := by
      have ha := R.fld_404
      have : (0 : ℝ) ≤ (a + 12) * cH := mul_nonneg (by linarith) (Nat.cast_nonneg cH)
      linarith
    calc AuxStruct101.x = AuxStruct101.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ AuxStruct101.x ^ ((a + 12) * cH + 10 * (a + 8)) := Real.rpow_le_rpow_of_exponent_le hx1 h1
      _ ≤ R.q₀ := R.fld_986
  have aux_sym_2439 : (0 : ℝ) < R.q₀ := by linarith
  have hL2 : 2 ≤ R.auxDef_5804 := by
    unfold AuxNs3715.auxDef_5804
    have h_step_21241 : Real.log 8 ≤ Real.log R.q₀ := Real.log_le_log (by norm_num) (by linarith)
    have h_step_37326 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      norm_num
    have := Real.log_two_gt_d9
    linarith
  have h_step_11388 := Real.log_two_lt_d9
  have h_step_54448 : ((bi.2 : ℕ) : ℝ) + 1 ≤ R.aux_decl_444 := by exact_mod_cast bi.2.isLt
  have hpc : (R.aux_decl_444 : ℝ) * (R.aux_sym_3124 * logDef_82 R.aux_sym_3124) ≤ R.auxDef_5804 + 2 * Real.log 2 := by
    have hm : 0 < R.aux_sym_3124 * logDef_82 R.aux_sym_3124 := mul_pos aux_sym_706 h_step_2591
    have hc := Nat.ceil_lt_add_one (div_nonneg (by linarith : (0 : ℝ) ≤ R.auxDef_5804) hm.le)
    have h_step_36676 : (R.aux_decl_444 : ℝ) = ⌈R.auxDef_5804 / (R.aux_sym_3124 * logDef_82 R.aux_sym_3124)⌉₊ + 1 := by
      unfold AuxNs3715.aux_decl_444 auxDef_2439
      push_cast
      ring
    rw [h_step_36676]
    have h1 : ((⌈R.auxDef_5804 / (R.aux_sym_3124 * logDef_82 R.aux_sym_3124)⌉₊ : ℝ) + 1) * (R.aux_sym_3124 * logDef_82 R.aux_sym_3124) ≤
        (R.auxDef_5804 / (R.aux_sym_3124 * logDef_82 R.aux_sym_3124) + 2) * (R.aux_sym_3124 * logDef_82 R.aux_sym_3124) :=
      mul_le_mul_of_nonneg_right (by linarith) hm.le
    rw [add_mul (R.auxDef_5804 / (R.aux_sym_3124 * logDef_82 R.aux_sym_3124)), div_mul_cancel₀ _ hm.ne'] at h1
    linarith
  obtain ⟨M, h_step_20107⟩ : ∃ M : ℤ, M = ⌈R.auxDef_5804 / R.aux_sym_3124⌉ + ((bi.2 : ℕ) + 1) * (logDef_82 R.aux_sym_3124 : ℤ) := ⟨_, rfl⟩
  have aux_sym_6640 : R.auxDef_5804 ≤ (⌈R.auxDef_5804 / R.aux_sym_3124⌉ : ℝ) * R.aux_sym_3124 := (div_le_iff₀ aux_sym_706).mp (Int.le_ceil _)
  have aux_sym_969 : (⌈R.auxDef_5804 / R.aux_sym_3124⌉ : ℝ) * R.aux_sym_3124 < R.auxDef_5804 + R.aux_sym_3124 := by
    have := Int.ceil_lt_add_one (R.auxDef_5804 / R.aux_sym_3124)
    have h := mul_lt_mul_of_pos_right this aux_sym_706
    rwa [add_mul, div_mul_cancel₀ _ aux_sym_706.ne', one_mul] at h
  have h_step_22929 : (M : ℝ) * R.aux_sym_3124 =
      (⌈R.auxDef_5804 / R.aux_sym_3124⌉ : ℝ) * R.aux_sym_3124 + (((bi.2 : ℕ) : ℝ) + 1) * (R.aux_sym_3124 * logDef_82 R.aux_sym_3124) := by
    rw [h_step_20107]
    push_cast
    ring
  have hcol : (((bi.2 : ℕ) : ℝ) + 1) * (R.aux_sym_3124 * logDef_82 R.aux_sym_3124) ≤ R.aux_decl_444 * (R.aux_sym_3124 * logDef_82 R.aux_sym_3124) :=
    mul_le_mul_of_nonneg_right h_step_54448 (mul_pos aux_sym_706 h_step_2591).le
  have h_step_548 : 0 ≤ (((bi.2 : ℕ) : ℝ) + 1) * (R.aux_sym_3124 * logDef_82 R.aux_sym_3124) := by positivity
  have aux_sym_4735 : R.auxDef_5804 ≤ (M : ℝ) * R.aux_sym_3124 := by linarith
  have aux_sym_2947 : (M : ℝ) * R.aux_sym_3124 ≤ 3 * R.auxDef_5804 := by linarith
  have h_step_49034 : 0 < AuxStruct101.a₀ * Real.exp (-((M : ℝ) * R.aux_sym_3124)) := mul_pos ha₀ (Real.exp_pos _)
  refine ⟨⟨AuxStruct101.a₀ * Real.exp (-((M : ℝ) * R.aux_sym_3124)), R.aux_sym_3124, logDef_82 R.aux_sym_3124, h_step_49034, aux_sym_706, h_step_22012⟩, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have hq3 : (R.q₀ : ℝ) ^ 3 = Real.exp (3 * R.auxDef_5804) := by
      unfold AuxNs3715.auxDef_5804
      rw [show (3 : ℝ) * Real.log R.q₀ = ((3 : ℕ) : ℝ) * Real.log R.q₀ by norm_num, Real.exp_nat_mul,
        Real.exp_log aux_sym_2439]
    show AuxStruct101.a₀ / (R.q₀ : ℝ) ^ 3 ≤ AuxStruct101.a₀ * Real.exp (-((M : ℝ) * R.aux_sym_3124))
    rw [hq3, div_eq_mul_inv, ← Real.exp_neg, exp_iff_lem_9 ha₀]
    exact aux_sym_2947
  ·
    have aux_sym_1386 : (R.q₀ : ℝ) = Real.exp R.auxDef_5804 := by unfold AuxNs3715.auxDef_5804; rw [Real.exp_log aux_sym_2439]
    show AuxStruct101.a₀ * Real.exp (-((M : ℝ) * R.aux_sym_3124)) ≤ AuxStruct101.a₀ / R.q₀
    rw [aux_sym_1386, div_eq_mul_inv, ← Real.exp_neg, exp_iff_lem_9 ha₀]
    exact aux_sym_4735
  ·
    show (logDef_82 R.aux_sym_3124 : ℝ) ≤ AuxStruct101.x ^ (a + 12)
    have aux_sym_6200 : (logDef_82 R.aux_sym_3124 : ℝ) ≤ Real.log 2 / R.aux_sym_3124 :=
      Nat.floor_le (div_nonneg (Real.log_nonneg one_le_two) aux_sym_706.le)
    have aux_sym_4620 : Real.log 2 / R.aux_sym_3124 ≤ 1 / R.aux_sym_3124 := div_le_div_of_nonneg_right (by linarith) aux_sym_706.le
    have hxa : (AuxStruct101.x ^ (a + 7))⁻¹ ≤ R.aux_sym_3124 := by
      have h1 : AuxStruct101.x ^ (-a) * AuxStruct101.x ^ (-7 : ℝ) ≤ AuxStruct101.η * AuxStruct101.x ^ (-7 : ℝ) :=
        mul_le_mul_of_nonneg_right AuxStruct101.fld_2507 (by positivity)
      have h2 : AuxStruct101.x ^ (-a) * AuxStruct101.x ^ (-7 : ℝ) = (AuxStruct101.x ^ (a + 7))⁻¹ := by
        rw [← Real.rpow_add hx0, ← Real.rpow_neg hx0.le]
        ring_nf
      have h3 := R.fld_2216
      unfold AuxNs3715.aux_sym_3124
      linarith
    have hinv : 1 / R.aux_sym_3124 ≤ AuxStruct101.x ^ (a + 7) := by
      rw [one_div]
      exact (inv_le_comm₀ (by positivity) aux_sym_706).mp hxa
    have hmono : AuxStruct101.x ^ (a + 7) ≤ AuxStruct101.x ^ (a + 12) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    linarith
  ·
    show Real.exp ((logDef_82 R.aux_sym_3124 : ℝ) * R.aux_sym_3124) ≤ 2
    calc Real.exp ((logDef_82 R.aux_sym_3124 : ℝ) * R.aux_sym_3124) ≤ Real.exp (Real.log 2) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = 2 := Real.exp_log two_pos
  ·
    have h_step_49971 : ∀ τ u, R.S (.inr bi) τ u ≤ AuxStruct101.sc.n := by
      intro τ u
      show aux_sym_4541 R.aux_sym_3124 R.auxDef_5804 AuxStruct101.sc.n (AuxStruct101.aux_sym_7528 bi.1) bi.2 τ u ≤ AuxStruct101.sc.n
      unfold aux_sym_4541
      split_ifs
      · exact aux_le_lem_3155 (fun τ u => le_of_alg_hom_lem_8 AuxStruct101 bi.1 τ u) τ u
      · exact Nat.cast_nonneg _
    intro τ
    obtain ⟨-, -, g', -, -, h_step_54922⟩ := h_step_32598 (.inr bi)
    obtain ⟨⟨hmeas, hbdd, hanti, -⟩, -, -⟩ := h_step_54922 τ
    refine ⟨⟨hmeas, hbdd, hanti, fun m hm => ?_⟩, ⟨fun d t ht μ hμ μ' hμ' => ?_, fun d μ hoff => ?_⟩, ?_⟩
    ·
      funext μ
      show aux_sym_2208 AuxStruct101.a₀ (R.S (.inr bi) τ) m μ = 0
      unfold aux_sym_2208
      rw [ite_eq_right_iff]
      rintro ⟨-, hlt⟩
      exfalso
      have h1 := h_step_49971 τ (Real.log (AuxStruct101.a₀ / μ))
      have h2 : (AuxStruct101.sc.n : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    ·
      have h_step_40290 : 0 < μ := lt_trans (mul_pos h_step_49034 (Real.exp_pos _)) hμ.1
      have h_step_15344 : 0 < μ' := lt_trans (mul_pos h_step_49034 (Real.exp_pos _)) hμ'.1
      have hc := (exp_log_iff_lem_2 ha₀ aux_sym_706 h_step_40290 M t).mp hμ
      have hc' := (exp_log_iff_lem_2 ha₀ aux_sym_706 h_step_15344 M t).mp hμ'
      have aux_sym_5024 := aux_lem_2654 (L := R.auxDef_5804) (n := AuxStruct101.sc.n) (F := AuxStruct101.aux_sym_7528 bi.1) aux_sym_706 (bi.2 : ℕ) τ
      have e1 : R.S (.inr bi) τ (Real.log (AuxStruct101.a₀ / μ)) = R.S (.inr bi) τ (Real.log (AuxStruct101.a₀ / μ')) := by
        show aux_sym_4541 R.aux_sym_3124 R.auxDef_5804 AuxStruct101.sc.n (AuxStruct101.aux_sym_7528 bi.1) bi.2 τ (Real.log (AuxStruct101.a₀ / μ)) =
          aux_sym_4541 R.aux_sym_3124 R.auxDef_5804 AuxStruct101.sc.n (AuxStruct101.aux_sym_7528 bi.1) bi.2 τ (Real.log (AuxStruct101.a₀ / μ'))
        rw [aux_sym_5024 (Real.log (AuxStruct101.a₀ / μ)), aux_sym_5024 (Real.log (AuxStruct101.a₀ / μ')), hc, hc']
      show aux_sym_2208 AuxStruct101.a₀ (R.S (.inr bi) τ) d μ = aux_sym_2208 AuxStruct101.a₀ (R.S (.inr bi) τ) d μ'
      unfold aux_sym_2208
      rw [e1]
      simp only [h_step_40290, h_step_15344, true_and]
    ·
      show aux_sym_2208 AuxStruct101.a₀ (R.S (.inr bi) τ) d μ = 0
      unfold aux_sym_2208
      rw [ite_eq_right_iff]
      rintro ⟨h_step_40290, hlt⟩
      exfalso
      have aux_sym_8036 : R.S (.inr bi) τ (Real.log (AuxStruct101.a₀ / μ)) ≠ 0 := by
        have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        intro h0
        rw [h0] at hlt
        linarith
      have aux_sym_7472 : ((⌈R.auxDef_5804 / R.aux_sym_3124⌉ : ℝ) + ((bi.2 : ℕ) : ℝ) * logDef_82 R.aux_sym_3124) * R.aux_sym_3124 ≤
            Real.log (AuxStruct101.a₀ / μ) ∧
          Real.log (AuxStruct101.a₀ / μ) < ((⌈R.auxDef_5804 / R.aux_sym_3124⌉ : ℝ) + (((bi.2 : ℕ) : ℝ) + 1) * logDef_82 R.aux_sym_3124) * R.aux_sym_3124 := by
        by_contra hcon
        apply aux_sym_8036
        apply aux_eq_zero_lem_736 aux_sym_706 h_step_26556
        rcases not_and_or.mp hcon with h | h
        · exact Or.inl (not_le.mp h)
        · exact Or.inr (not_lt.mp h)
      obtain ⟨N, hN⟩ : ∃ N : ℤ, N = ⌊Real.log (AuxStruct101.a₀ / μ) / R.aux_sym_3124⌋ := ⟨_, rfl⟩
      have hN1 : ⌈R.auxDef_5804 / R.aux_sym_3124⌉ + ((bi.2 : ℕ) : ℤ) * (logDef_82 R.aux_sym_3124 : ℤ) ≤ N := by
        rw [hN, Int.le_floor, le_div_iff₀ aux_sym_706]
        push_cast
        exact aux_sym_7472.1
      have hN2 : N < M := by
        rw [hN, Int.floor_lt, div_lt_iff₀ aux_sym_706, h_step_20107]
        push_cast
        exact aux_sym_7472.2
      obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : ℤ) = M - 1 - N := ⟨(M - 1 - N).toNat, Int.toNat_of_nonneg (by omega)⟩
      have aux_sym_9582 : t < logDef_82 R.aux_sym_3124 := by
        have : (t : ℤ) < (logDef_82 R.aux_sym_3124 : ℤ) := by rw [ht, h_step_20107]; linarith
        exact_mod_cast this
      have hmem : μ ∈ Set.Ioc (AuxStruct101.a₀ * Real.exp (-((M : ℝ) * R.aux_sym_3124)) * Real.exp (t * R.aux_sym_3124))
          (AuxStruct101.a₀ * Real.exp (-((M : ℝ) * R.aux_sym_3124)) * Real.exp ((t + 1) * R.aux_sym_3124)) := by
        rw [exp_log_iff_lem_2 ha₀ aux_sym_706 h_step_40290 M t, ← hN]
        omega
      exact hoff t aux_sym_9582 hmem
    ·
      intro k μ
      show aux_sym_2208 AuxStruct101.a₀ (R.S (.inr bi) τ) k μ ≤ 1
      unfold aux_sym_2208
      split_ifs <;> simp

end AuxNs3919.MeasureGaloisNs143

end aux_sym_10207
