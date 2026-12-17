import Proofs.NumberField.NumberFieldPlaceMvpoly8

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open NumberField
open aux_sym_5167.aux_sym_349 (aux_sym_2211)
open aux_sym_5167.E.AuxNs5223 (aux_sym_6686 auxDef_6706 auxDef_12700 aux_sym_10288 auxDef_709 aux_sym_6111)

private theorem aux_lt_lem_387 {n k : ℕ} (hk : 1 ≤ k) : (0 : ℝ) < aux_sym_6686 n k := by
  unfold aux_sym_6686
  have : 0 < 4 * (n + 1) * k ^ 2 := by positivity
  exact_mod_cast this

private theorem aux_eq_lem_8553 {n k : ℕ} (hk : 1 ≤ k) (J : ℝ) :
    auxDef_709 n k * (auxDef_12700 k * J) = (1 / (aux_sym_6686 n k : ℝ) + auxDef_6706 k) * J := by
  have hs : (auxDef_12700 k : ℝ) ≠ 0 := by
    unfold auxDef_12700
    have : 0 < 4 * k := by omega
    exact_mod_cast this.ne'
  unfold auxDef_709
  field_simp

private theorem log_le_lem_534 {n k q : ℕ} (hk : 1 ≤ k) (hL : 0 < Real.log q) (J : ℝ) :
    J / (aux_sym_6686 n k : ℝ) ≤ aux_sym_6111 n k q J * Real.log q := by
  have hr := aux_lt_lem_387 (n := n) hk
  have h := Nat.le_ceil (J / ((aux_sym_6686 n k : ℝ) * Real.log q))
  unfold aux_sym_6111
  rw [div_le_iff₀ hr]
  rw [div_le_iff₀ (mul_pos hr hL)] at h
  nlinarith

private theorem log_le_lem_520 {n k q : ℕ} (hk : 1 ≤ k) (hL : 0 < Real.log q) {J : ℝ} (aux_sym_5952 : 0 < J)
    (hq : Real.log q ≤ auxDef_6706 k * J) : aux_sym_6111 n k q J * Real.log q ≤ (1 / (aux_sym_6686 n k : ℝ) + auxDef_6706 k) * J := by
  have hr := aux_lt_lem_387 (n := n) hk
  have h := Nat.ceil_lt_add_one (div_nonneg aux_sym_5952.le (mul_pos hr hL).le)
  unfold aux_sym_6111
  have e : J / ((aux_sym_6686 n k : ℝ) * Real.log q) * Real.log q = 1 / (aux_sym_6686 n k : ℝ) * J := by
    field_simp
  nlinarith

private theorem aux_lem_30658 {F : Type} [Field F] [NumberField F] : aux_sym_2211 (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_pow (1 : F) 0
  simp [aux_sym_2211, h]

theorem aux_lem_24061 : numberFieldPrimeLogDef_3 := by
  intro F _ _ ι n s k hn hnk Q' J z u τ q c aux_sym_5952 hqp hq hz
  have hk : 1 ≤ k := by omega
  have hL : 0 < Real.log q := Real.log_pos (by exact_mod_cast hqp.one_lt)
  have hr := aux_lt_lem_387 (n := n) hk
  have aux_sym_10764 := log_le_lem_520 (n := n) hk hL aux_sym_5952 hq
  have aux_sym_8976 := log_le_lem_534 (n := n) hk hL J
  have aux_sym_9897 : (0 : ℝ) ≤ auxDef_12700 k * J := by positivity
  have hT := aux_eq_lem_8553 (n := n) hk J
  refine ⟨fun l => ⟨?_, ?_⟩, ?_, ?_⟩
  · show (aux_sym_6111 n k q J * aux_sym_10288 n k τ l : ℕ) * Real.log q ≤ (aux_sym_10288 n k τ l * auxDef_709 n k) * (auxDef_12700 k * J)
    push_cast
    rw [mul_assoc (aux_sym_10288 n k τ l : ℝ) (auxDef_709 n k), hT]
    have : (0 : ℝ) ≤ aux_sym_10288 n k τ l := Nat.cast_nonneg _
    nlinarith
  · show (Q' : ℝ) * (aux_sym_2211 (z l) - ((aux_sym_6111 n k q J * aux_sym_10288 n k τ l : ℕ) : ℝ) * Real.log q) ≤ auxDef_12700 k * J
    have h_step_29808 : (aux_sym_6686 n k : ℝ) * τ l ≤ aux_sym_10288 n k τ l := Nat.le_ceil _
    have h1 : τ l * J ≤ aux_sym_10288 n k τ l * (J / (aux_sym_6686 n k : ℝ)) := by
      rw [mul_div_assoc']
      rw [le_div_iff₀ hr]
      nlinarith
    have h2 : (aux_sym_10288 n k τ l : ℝ) * (J / (aux_sym_6686 n k : ℝ)) ≤ aux_sym_10288 n k τ l * (aux_sym_6111 n k q J * Real.log q) :=
      mul_le_mul_of_nonneg_left aux_sym_8976 (Nat.cast_nonneg _)
    have hneg : aux_sym_2211 (z l) - ((aux_sym_6111 n k q J * aux_sym_10288 n k τ l : ℕ) : ℝ) * Real.log q ≤ 0 := by
      push_cast
      nlinarith [(hz l).1]
    have : (Q' : ℝ) * (aux_sym_2211 (z l) - ((aux_sym_6111 n k q J * aux_sym_10288 n k τ l : ℕ) : ℝ) * Real.log q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg
    linarith
  · show (aux_sym_6111 n k q J : ℝ) * Real.log q ≤ auxDef_709 n k * (auxDef_12700 k * J)
    rw [hT]
    exact aux_sym_10764
  · show (Q' : ℝ) * (aux_sym_2211 (1 : 𝓞 F) - (aux_sym_6111 n k q J : ℝ) * Real.log q) ≤ auxDef_12700 k * J
    rw [aux_lem_30658]
    have : 0 ≤ (aux_sym_6111 n k q J : ℝ) * Real.log q := by positivity
    have : (Q' : ℝ) * (0 - (aux_sym_6111 n k q J : ℝ) * Real.log q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
    linarith

end aux_sym_5167.aux_sym_10058.AuxNs5223
