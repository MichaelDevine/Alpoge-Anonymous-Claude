module

public import Proofs.Measure.MeasureIntegralGalois2
public import Proofs.Measure.MeasureNumberFieldExp

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace aux_sym_10207.AuxNs214.MeasureNumberFieldNs8

open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs214 aux_sym_10207.AuxNs214.MeasureNumberFieldNs4

section AuxNs2019

variable {N k M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ h η : ℝ}

theorem aux_sym_6984 {r : ℕ} (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    auxDef_8707 (n := k) f h η r h β i j μ = nnrealSumDef_2 (n := k) f h η β.1 j μ +
      ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * AuxNs829.aux_sym_7793 r i).toNNReal * aux_sym_9270 f h η β j μ := rfl

theorem sum_eq_lem_41 (t : Fin N) (j : ℕ) (μ : ℝ) :
    nnrealSumDef_2 (n := k) f h η t j μ = ∑ k' : Fin k, aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 fun K => f t K - k') h η j μ := by
  simp [nnrealSumDef_2, Finset.sum_apply]

theorem aux_le_lem_6223 (g : ℤ → ℕ) {j' j : ℕ} (h_step_34372 : j' ≤ j) (μ : ℝ) :
    aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 g) h η j μ ≤ aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 g) h η j' μ := by
  unfold aux_sym_2427.aux_sym_3831 aux_sym_2427.aux_decl_583
  split_ifs <;> first | exact le_rfl | (exfalso; omega) | norm_num

theorem aux_le_lem_3429 (g : ℤ → ℕ) (j : ℕ) (μ : ℝ) : aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 g) h η j μ ≤ 1 := by
  unfold aux_sym_2427.aux_sym_3831 aux_sym_2427.aux_decl_583
  split_ifs <;> simp

theorem aux_le_lem_8871 {r : ℕ} (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) {j' j : ℕ} (h_step_34372 : j' ≤ j) (μ : ℝ) :
    auxDef_8707 (n := k) f h η r h β i j μ ≤ auxDef_8707 (n := k) f h η r h β i j' μ := by
  rw [aux_sym_6984, aux_sym_6984, sum_eq_lem_41, sum_eq_lem_41]
  exact add_le_add (Finset.sum_le_sum fun k' _ => aux_le_lem_6223 _ h_step_34372 μ)
    (mul_le_mul_of_nonneg_left (aux_le_lem_6223 _ h_step_34372 μ) (by positivity))

theorem aux_lem_26783 (h_step_3053 : ∀ t, auxDef_10122 β₀ η k (f t)) {r : ℕ} (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {j : ℕ} {μ : ℝ} (aux_sym_8036 : auxDef_8707 (n := k) f h η r h β i j μ ≠ 0) :
    0 < μ ∧ j < k ∧ 0 ≤ auxDef_12773 h η μ ∧ (auxDef_12773 h η μ + 1) * η ≤ β₀ := by
  by_cases hμ : 0 < μ
  · by_cases hj : j < f β.1 (auxDef_12773 h η μ)
    · have hw := h_step_3053 β.1
      have hf : f β.1 (auxDef_12773 h η μ) ≠ 0 := by omega
      exact ⟨hμ, lt_of_lt_of_le hj (hw.1 _), (hw.2 _ hf).1, (hw.2 _ hf).2⟩
    · exfalso
      apply aux_sym_8036
      have hz : ∀ c : ℕ, ¬ j < f β.1 (auxDef_12773 h η μ) - c := fun c hc => hj (lt_of_lt_of_le hc (Nat.sub_le _ _))
      rw [aux_sym_6984, sum_eq_lem_41]
      simp only [aux_sym_9270, aux_eq_lem_3529 hμ, aux_sym_2427.aux_decl_583, hz, if_false, Finset.sum_const_zero, mul_zero, add_zero]
  · exfalso
    apply aux_sym_8036
    rw [aux_sym_6984, sum_eq_lem_41]
    simp [aux_sym_2427.aux_sym_3831, hμ, aux_sym_9270]

theorem aux_le_lem_7982 (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h) (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k)
    (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) {D : ℕ} (h_step_15859 : η ≤ 1 / D) (j : ℕ) {μ μ' : ℝ}
    (hμ : 0 < μ) (hμ' : 0 < μ') (hK : auxDef_12773 h η μ' = auxDef_12773 h η μ) (hK0 : 0 ≤ auxDef_12773 h η μ)
    (h_step_6261 : (auxDef_12773 h η μ + 1) * η ≤ β₀) :
    |(D : ℝ) * (auxDef_8707 (n := k) f h η r h β i j μ' : ℝ) / (64 * k) - D * (auxDef_8707 (n := k) f h η r h β i j μ : ℝ) / (64 * k)| ≤ 3 / 5 := by
  have aux_sym_6142 : (0 : ℝ) < k := by exact_mod_cast hk
  have aux_sym_7095 : nnrealSumDef_2 (n := k) f h η β.1 j μ' = nnrealSumDef_2 (n := k) f h η β.1 j μ := by
    rw [sum_eq_lem_41, sum_eq_lem_41]
    simp only [aux_eq_lem_3529 hμ, aux_eq_lem_3529 hμ', hK]
  have hb_eq : aux_sym_9270 f h η β j μ' = aux_sym_9270 f h η β j μ := by
    simp only [aux_sym_9270, aux_eq_lem_3529 hμ, aux_eq_lem_3529 hμ', hK]
  have aux_sym_989 : (0 : ℝ) ≤ (aux_sym_9270 f h η β j μ : ℝ) := NNReal.coe_nonneg _
  have hb1 : (aux_sym_9270 f h η β j μ : ℝ) ≤ 1 := by exact_mod_cast aux_le_lem_3429 _ j μ
  have hdiff : (auxDef_8707 (n := k) f h η r h β i j μ' : ℝ) - auxDef_8707 (n := k) f h η r h β i j μ =
      ((((r : ℝ) / 2 + (1 - 2 * μ' / (3 * h)) * AuxNs829.aux_sym_7793 r i).toNNReal : ℝ) -
        (((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * AuxNs829.aux_sym_7793 r i).toNNReal : ℝ)) * (aux_sym_9270 f h η β j μ : ℝ) := by
    rw [aux_sym_6984, aux_sym_6984, aux_sym_7095, hb_eq]
    push_cast
    ring
  have hmem := exp_le_lem_92 hh hη hμ
  have h_step_25680 := exp_le_lem_92 hh hη hμ'
  rw [hK] at h_step_25680
  have h_step_15978 : (0 : ℝ) ≤ (auxDef_12773 h η μ : ℝ) := by exact_mod_cast hK0
  have h_step_1154 : |μ' - μ| ≤ h * Real.exp ((auxDef_12773 h η μ + 1) * η) - h * Real.exp (auxDef_12773 h η μ * η) := by
    rw [abs_le]
    constructor <;> linarith [hmem.1, hmem.2, h_step_25680.1, h_step_25680.2]
  have h_step_18742 : η ≤ β₀ := by nlinarith
  have h_step_27655 : (auxDef_12773 h η μ : ℝ) * η ≤ β₀ := by nlinarith
  have he1 : Real.exp η - 1 ≤ 2 * η := by
    have := Real.abs_exp_sub_one_le (x := η) (by rw [abs_le]; constructor <;> linarith)
    rw [abs_of_pos hη] at this
    exact (le_abs_self _).trans this
  have h_step_35432 : Real.exp β₀ ≤ 1 + 2 * β₀ := by
    have := Real.abs_exp_sub_one_le (x := β₀) (by rw [abs_le]; constructor <;> linarith)
    rw [abs_of_nonneg (show (0 : ℝ) ≤ β₀ by linarith)] at this
    linarith [(le_abs_self (Real.exp β₀ - 1)).trans this]
  have h_step_10424 : Real.exp (auxDef_12773 h η μ * η) ≤ Real.exp β₀ := Real.exp_le_exp.2 h_step_27655
  have h_step_41141 : h * Real.exp ((auxDef_12773 h η μ + 1) * η) - h * Real.exp (auxDef_12773 h η μ * η) ≤
      h * (1 + 2 * β₀) * (2 * η) := by
    have hsplit : Real.exp ((auxDef_12773 h η μ + 1) * η) = Real.exp (auxDef_12773 h η μ * η) * Real.exp η := by
      rw [← Real.exp_add]; ring_nf
    rw [hsplit]
    have h_step_25833 : 0 ≤ Real.exp η - 1 := by linarith [Real.add_one_le_exp η]
    calc h * (Real.exp (auxDef_12773 h η μ * η) * Real.exp η) - h * Real.exp (auxDef_12773 h η μ * η)
        = h * Real.exp (auxDef_12773 h η μ * η) * (Real.exp η - 1) := by ring
      _ ≤ h * (1 + 2 * β₀) * (2 * η) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (h_step_10424.trans h_step_35432) hh.le) he1 h_step_25833 (by nlinarith)
  have hρ : |AuxNs829.aux_sym_7793 r i| ≤ (r : ℝ) / 2 := by
    unfold AuxNs829.aux_sym_7793
    have hi : (i : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.isLt
    have aux_sym_8999 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith
  have ha : |((r : ℝ) / 2 + (1 - 2 * μ' / (3 * h)) * AuxNs829.aux_sym_7793 r i) - ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * AuxNs829.aux_sym_7793 r i)|
      ≤ 2 / (3 * h) * |μ' - μ| * ((r : ℝ) / 2) := by
    have heq : ((r : ℝ) / 2 + (1 - 2 * μ' / (3 * h)) * AuxNs829.aux_sym_7793 r i) - ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * AuxNs829.aux_sym_7793 r i)
        = -(2 / (3 * h)) * (μ' - μ) * AuxNs829.aux_sym_7793 r i := by
      field_simp
      ring
    rw [heq, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 / (3 * h))]
    exact mul_le_mul_of_nonneg_left hρ (by positivity)
  have hs : |(auxDef_8707 (n := k) f h η r h β i j μ' : ℝ) - auxDef_8707 (n := k) f h η r h β i j μ| ≤ 34 * k * η := by
    rw [hdiff, abs_mul, abs_of_nonneg aux_sym_989]
    have hmax : |((((r : ℝ) / 2 + (1 - 2 * μ' / (3 * h)) * AuxNs829.aux_sym_7793 r i).toNNReal : ℝ) -
        (((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * AuxNs829.aux_sym_7793 r i).toNNReal : ℝ))| ≤
        |((r : ℝ) / 2 + (1 - 2 * μ' / (3 * h)) * AuxNs829.aux_sym_7793 r i) - ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * AuxNs829.aux_sym_7793 r i)| := by
      rw [Real.coe_toNNReal', Real.coe_toNNReal']
      exact abs_max_sub_max_le_abs _ _ _
    have aux_sym_1515 : 2 / (3 * h) * (h * (1 + 2 * β₀) * (2 * η)) * ((50 * (k : ℝ)) / 2) =
        100 / 3 * (1 + 2 * β₀) * (k * η) := by
      field_simp
      ring
    have h_step_20961 : 0 ≤ (k : ℝ) * η := by positivity
    calc _ ≤ |((r : ℝ) / 2 + (1 - 2 * μ' / (3 * h)) * AuxNs829.aux_sym_7793 r i) - ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * AuxNs829.aux_sym_7793 r i)| * 1 :=
          mul_le_mul hmax hb1 aux_sym_989 (abs_nonneg _)
      _ ≤ 2 / (3 * h) * (h * (1 + 2 * β₀) * (2 * η)) * ((r : ℝ) / 2) := by
          rw [mul_one]
          refine ha.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h_step_1154.trans h_step_41141) (by positivity)) (by positivity))
      _ = 100 / 3 * (1 + 2 * β₀) * (k * η) := by rw [hr]; push_cast; exact aux_sym_1515
      _ ≤ 34 * k * η := by nlinarith
  have h_step_41802 : (D : ℝ) * η ≤ 1 := by
    rcases Nat.eq_zero_or_pos D with h0 | h0
    · simp [h0]
    · have hD0 : (0 : ℝ) < D := by exact_mod_cast h0
      have := (le_div_iff₀ hD0).1 h_step_15859
      linarith
  have aux_sym_8919 : (D : ℝ) * (auxDef_8707 (n := k) f h η r h β i j μ' : ℝ) / (64 * k) - D * (auxDef_8707 (n := k) f h η r h β i j μ : ℝ) / (64 * k) =
      (D / (64 * k)) * ((auxDef_8707 (n := k) f h η r h β i j μ' : ℝ) - auxDef_8707 (n := k) f h η r h β i j μ) := by ring
  rw [aux_sym_8919, abs_mul, abs_of_nonneg (by positivity)]
  calc (D : ℝ) / (64 * k) * |(auxDef_8707 (n := k) f h η r h β i j μ' : ℝ) - auxDef_8707 (n := k) f h η r h β i j μ| ≤ (D : ℝ) / (64 * k) * (34 * k * η) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 34 / 64 * (D * η) := by field_simp
    _ ≤ 3 / 5 := by nlinarith

theorem exp_lt_lem_4 (h_step_3053 : ∀ t, auxDef_10122 β₀ η k (f t)) (hh : 0 < h) (hη : 0 < η) {r : ℕ}
    (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) {j : ℕ} {μ : ℝ} (aux_sym_8036 : auxDef_8707 (n := k) f h η r h β i j μ ≠ 0) :
    j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) := by
  obtain ⟨hμ, hjk, hK0, h_step_6261⟩ := aux_lem_26783 f h_step_3053 β i aux_sym_8036
  have hmem := exp_le_lem_92 hh hη hμ
  have h_step_15978 : (0 : ℝ) ≤ (auxDef_12773 h η μ : ℝ) := by exact_mod_cast hK0
  refine ⟨hjk, ?_, ?_⟩
  · have : h ≤ h * Real.exp (auxDef_12773 h η μ * η) :=
      le_mul_of_one_le_right hh.le (Real.one_le_exp (by positivity))
    linarith [hmem.1]
  · exact hmem.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h_step_6261) hh.le)

theorem aux_sym_1648 (h_step_3053 : ∀ t, auxDef_10122 β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h)
    (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {D : ℕ} (h_step_15859 : η ≤ 1 / D) (n : ℕ) {j : ℕ} (hj : j < n) (μ : ℝ) (α : ℕ) :
    (aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (expNnrealFinsetDef_2 (slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) h η n)) h η j μ = 1 ∧ (slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) j μ = 1) ∨
      (aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (expNnrealFinsetDef_2 (slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) h η n)) h η j μ = 0 ∧ ((slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) j μ = 0 ∨ ((α : ℝ) < (D : ℝ) * (auxDef_8707 (n := k) f h η r h β i j μ : ℝ) / (64 * k) ∧ (D : ℝ) * (auxDef_8707 (n := k) f h η r h β i j μ : ℝ) / (64 * k) < α + 2))) := by
  classical
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have aux_sym_6142 : (0 : ℝ) < 64 * k := by linarith
  have hanti : ∀ j' j'' μ', j' ≤ j'' → slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α j'' μ' ≤ slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α j' μ' :=
    fun j' j'' μ' h_step_34372 => aux_le_lem_6856 aux_sym_6142 α (aux_le_lem_8871 f β i h_step_34372 μ')
  have hle : ∀ j' μ', slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α j' μ' ≤ 1 := fun j' μ' => min_le_left _ _
  by_cases hμ : 0 < μ
  · rw [aux_eq_lem_3529 hμ]
    simp only [aux_sym_2427.aux_decl_583]
    by_cases hlt : j < expNnrealFinsetDef_2 (slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) h η n (auxDef_12773 h η μ)
    · left
      refine ⟨if_pos hlt, ?_⟩
      exact (exp_iff_of_nnreal_lem _ hanti hle hj _).1 hlt μ (exp_le_lem_92 hh hη hμ).1 (exp_le_lem_92 hh hη hμ).2
    · right
      refine ⟨if_neg hlt, ?_⟩
      by_cases hz : (slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) j μ = 0
      · exact Or.inl hz
      · right
        have hpos : (α : ℝ) < (D : ℝ) * (auxDef_8707 (n := k) f h η r h β i j μ : ℝ) / (64 * k) := by
          by_contra hc
          apply hz
          unfold slice
          rw [Real.toNNReal_eq_zero.2 (by linarith)]
          simp
        have hsne : auxDef_8707 (n := k) f h η r h β i j μ ≠ 0 := by
          intro h0
          rw [h0] at hpos
          simp at hpos
          linarith [(Nat.cast_nonneg α : (0 : ℝ) ≤ α)]
        obtain ⟨-, -, hK0, h_step_6261⟩ := aux_lem_26783 f h_step_3053 β i hsne
        have hnot : ¬ ∀ μ', h * Real.exp (auxDef_12773 h η μ * η) < μ' → μ' ≤ h * Real.exp ((auxDef_12773 h η μ + 1) * η) →
            (slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) j μ' = 1 := fun aux_sym_3246 => hlt ((exp_iff_of_nnreal_lem _ hanti hle hj _).2 aux_sym_3246)
        push_neg at hnot
        obtain ⟨μ', h1, h2, hne1⟩ := hnot
        have hμ' : 0 < μ' := lt_of_le_of_lt (by positivity) h1
        have hK' : auxDef_12773 h η μ' = auxDef_12773 h η μ := aux_eq_lem_11264 hh hη h1 h2
        have hx' : (D : ℝ) * (auxDef_8707 (n := k) f h η r h β i j μ' : ℝ) / (64 * k) < α + 1 := by
          by_contra hc
          apply hne1
          unfold slice
          have h_step_48525 : (1 : ℝ≥0) ≤ Real.toNNReal ((D : ℝ) * (auxDef_8707 (n := k) f h η r h β i j μ' : ℝ) / (64 * k) - α) := by
            rw [← Real.toNNReal_one]
            exact Real.toNNReal_le_toNNReal (by linarith)
          exact min_eq_left h_step_48525
        have aux_sym_6589 := aux_le_lem_7982 f hβ₀ hh hη hr hk β i h_step_15859 j hμ hμ' hK' hK0 h_step_6261
        rw [abs_le] at aux_sym_6589
        exact ⟨hpos, by linarith [aux_sym_6589.1, aux_sym_6589.2]⟩
  · right
    refine ⟨by simp [aux_sym_2427.aux_sym_3831, hμ], Or.inl ?_⟩
    have hs0 : auxDef_8707 (n := k) f h η r h β i j μ = 0 := by
      by_contra h0
      exact hμ (aux_lem_26783 f h_step_3053 β i h0).1
    simp [slice, hs0]

theorem aux_lem_28088 (h_step_3053 : ∀ t, auxDef_10122 β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h)
    (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {D : ℕ} (hD : 0 < D) (h_step_15859 : η ≤ 1 / D) (n : ℕ) (aux_sym_11025 : k ≤ n) (α : ℕ) :
    auxDef_10122 β₀ η k (expNnrealFinsetDef_2 (slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) h η n) := by
  classical
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have aux_sym_6142 : (0 : ℝ) < 64 * k := by linarith
  have hanti : ∀ j' j'' μ', j' ≤ j'' → slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α j'' μ' ≤ slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α j' μ' :=
    fun j' j'' μ' h_step_34372 => aux_le_lem_6856 aux_sym_6142 α (aux_le_lem_8871 f β i h_step_34372 μ')
  have hle : ∀ j' μ', slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α j' μ' ≤ 1 := fun j' μ' => min_le_left _ _
  have aux_sym_3753 : ∀ (K : ℤ) (j : ℕ), (∀ μ, h * Real.exp (K * η) < μ → μ ≤ h * Real.exp ((K + 1) * η) →
      (slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) j μ = 1) → j < k ∧ 0 ≤ K ∧ (K + 1) * η ≤ β₀ := by
    intro K j hP
    have hlt : h * Real.exp (K * η) < h * Real.exp ((K + 1) * η) :=
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith)) hh
    have h1 := hP _ hlt le_rfl
    have aux_sym_8036 : auxDef_8707 (n := k) f h η r h β i j (h * Real.exp ((K + 1) * η)) ≠ 0 := by
      intro h0
      rw [slice, h0] at h1
      simp at h1
      linarith [(Nat.cast_nonneg α : (0 : ℝ) ≤ α)]
    obtain ⟨-, hjk, hK0, h_step_6261⟩ := aux_lem_26783 f h_step_3053 β i aux_sym_8036
    rw [aux_eq_lem_11264 hh hη hlt le_rfl] at hK0 h_step_6261
    exact ⟨hjk, hK0, h_step_6261⟩
  constructor
  · intro K
    unfold expNnrealFinsetDef_2
    refine (Finset.card_le_card (t := Finset.range k) fun j hj => ?_).trans (Finset.card_range k).le
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact (aux_sym_3753 K j hj.2).1
  · intro K hK
    have h_step_41092 : 0 < n := by omega
    have hpos : 0 < expNnrealFinsetDef_2 (slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) h η n K := Nat.pos_of_ne_zero hK
    have hP := (exp_iff_of_nnreal_lem _ hanti hle h_step_41092 K).1 hpos
    exact ⟨(aux_sym_3753 K 0 hP).2.1, (aux_sym_3753 K 0 hP).2.2⟩

theorem exp_finset_le_lem_3 (h_step_3053 : ∀ t, auxDef_10122 β₀ η k (f t)) (hh : 0 < h) (hη : 0 < η) {r : ℕ}
    (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (D : ℕ) (j : ℕ) (μ : ℝ) :
    ∑ α ∈ Finset.range D, (if (α : ℝ) < (D : ℝ) * (auxDef_8707 (n := k) f h η r h β i j μ : ℝ) / (64 * k) ∧ (D : ℝ) * (auxDef_8707 (n := k) f h η r h β i j μ : ℝ) / (64 * k) < α + 2 then (1 : ℝ) else 0) ≤
      2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then 1 else 0) := by
  classical
  by_cases hc : j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀)
  · rw [if_pos hc, Finset.sum_boole, mul_one]
    exact_mod_cast finset_card_le_lem_72 _ D
  · rw [if_neg hc, mul_zero]
    refine (Finset.sum_eq_zero fun α _ => if_neg fun hα => hc ?_).le
    have aux_sym_8036 : auxDef_8707 (n := k) f h η r h β i j μ ≠ 0 := by
      intro h0
      have := hα.1
      rw [h0] at this
      simp at this
      linarith [(Nat.cast_nonneg α : (0 : ℝ) ≤ α)]
    exact exp_lt_lem_4 f h_step_3053 hh hη β i aux_sym_8036

theorem exp_finset_le_lem_10 (h_step_3053 : ∀ t, auxDef_10122 β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h)
    (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {D : ℕ} (hD : 0 < D) (h_step_15859 : η ≤ 1 / D) (n : ℕ) (aux_sym_11025 : k ≤ n) {j : ℕ} (hj : j < n) (μ : ℝ) :
    ∑ α ∈ Finset.range D, (((slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) j μ : ℝ) -
        (aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (expNnrealFinsetDef_2 (slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ)) ^ 2 ≤
      2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then 1 else 0) := by
  classical
  refine le_trans (Finset.sum_le_sum fun α _ => ?_) (exp_finset_le_lem_3 f h_step_3053 hh hη β i D j μ)
  have hS0 : (0 : ℝ) ≤ ((slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) j μ : ℝ) := NNReal.coe_nonneg _
  have hS1 : ((slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) j μ : ℝ) ≤ 1 := by exact_mod_cast (min_le_left _ _ : (slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) j μ ≤ 1)
  rcases aux_sym_1648 f h_step_3053 hβ₀ hh hη hr hk β i h_step_15859 n hj μ α with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩
  · rw [h1, h2]
    split_ifs <;> norm_num
  · rw [h1, h2]
    split_ifs <;> norm_num
  · rw [h1, if_pos h2]
    push_cast
    nlinarith

theorem aux_lem_504 (h_step_3053 : ∀ t, auxDef_10122 β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h)
    (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {D : ℕ} (hD : 0 < D) (h_step_15859 : η ≤ 1 / D) (n : ℕ) (aux_sym_11025 : k ≤ n) {j : ℕ} (hj : j < n) (μ : ℝ) :
    ∑ α ∈ Finset.range D, ((slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) j μ : ℝ) ≤
      ∑ α ∈ Finset.range D, (aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (expNnrealFinsetDef_2 (slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) +
        2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then 1 else 0) := by
  classical
  have h_step_12338 : ∀ α, ((slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) j μ : ℝ) ≤ (aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (expNnrealFinsetDef_2 (slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) + (if (α : ℝ) < (D : ℝ) * (auxDef_8707 (n := k) f h η r h β i j μ : ℝ) / (64 * k) ∧ (D : ℝ) * (auxDef_8707 (n := k) f h η r h β i j μ : ℝ) / (64 * k) < α + 2 then (1 : ℝ) else 0) := by
    intro α
    have hS1 : ((slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) j μ : ℝ) ≤ 1 := by exact_mod_cast (min_le_left _ _ : (slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) j μ ≤ 1)
    have hI0 : (0 : ℝ) ≤ (if (α : ℝ) < (D : ℝ) * (auxDef_8707 (n := k) f h η r h β i j μ : ℝ) / (64 * k) ∧ (D : ℝ) * (auxDef_8707 (n := k) f h η r h β i j μ : ℝ) / (64 * k) < α + 2 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    rcases aux_sym_1648 f h_step_3053 hβ₀ hh hη hr hk β i h_step_15859 n hj μ α with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩
    · rw [h1, h2]; push_cast; linarith
    · rw [h1, h2]; push_cast; linarith
    · rw [h1, if_pos h2]; push_cast; linarith
  calc ∑ α ∈ Finset.range D, ((slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) j μ : ℝ)
      ≤ ∑ α ∈ Finset.range D, ((aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (expNnrealFinsetDef_2 (slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) + (if (α : ℝ) < (D : ℝ) * (auxDef_8707 (n := k) f h η r h β i j μ : ℝ) / (64 * k) ∧ (D : ℝ) * (auxDef_8707 (n := k) f h η r h β i j μ : ℝ) / (64 * k) < α + 2 then (1 : ℝ) else 0)) := Finset.sum_le_sum fun α _ => h_step_12338 α
    _ = ∑ α ∈ Finset.range D, (aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (expNnrealFinsetDef_2 (slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) + ∑ α ∈ Finset.range D, (if (α : ℝ) < (D : ℝ) * (auxDef_8707 (n := k) f h η r h β i j μ : ℝ) / (64 * k) ∧ (D : ℝ) * (auxDef_8707 (n := k) f h η r h β i j μ : ℝ) / (64 * k) < α + 2 then (1 : ℝ) else 0) := Finset.sum_add_distrib
    _ ≤ _ := add_le_add le_rfl (exp_finset_le_lem_3 f h_step_3053 hh hη β i D j μ)

end AuxNs2019

end aux_sym_10207.AuxNs214.MeasureNumberFieldNs8
