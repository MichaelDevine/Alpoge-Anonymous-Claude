import Proofs.NumberField.NumberFieldPlaceMvpoly8

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open MvPolynomial
open aux_sym_5167.E.AuxNs5223 (aux_sym_1981 aux_sym_6686 auxDef_6706 aux_sym_10288 auxDef_12700 auxDef_709 aux_decl_585 aux_sym_1547)

namespace AuxNs4387

theorem aux_eq_lem_5762 (n k : ℕ) : (aux_sym_6686 n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  simp [aux_sym_6686]

theorem aux_sym_420 {ι : Type} (n k : ℕ) (τ : ι → ℝ) (l : ι) (h : τ l ≤ 1 / 4) :
    aux_sym_10288 n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold aux_sym_10288
  rw [Nat.ceil_le, aux_eq_lem_5762]
  push_cast
  have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

theorem aux_le_lem_288 (k : ℕ) (hk : 1 ≤ k) : 0 < auxDef_6706 k ∧ auxDef_6706 k ≤ 1 / 40 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have aux_sym_10106 : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ hK
  unfold auxDef_6706
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem aux_le_lem_6052 (n k : ℕ) (hk : 1 ≤ k) : 0 < 1 / (aux_sym_6686 n k : ℝ) ∧ 1 / (aux_sym_6686 n k : ℝ) ≤ 1 / 4 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_step_21241 : (4 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by nlinarith
  rw [aux_eq_lem_5762]
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) h_step_21241⟩

theorem aux_le_lem_7391 (k : ℕ) (hk : 1 ≤ k) : (4 : ℝ) ≤ auxDef_12700 k := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  simp only [auxDef_12700, Nat.cast_mul, Nat.cast_ofNat]
  linarith

theorem aux_le_lem_6987 (k : ℕ) (hk : 1 ≤ k) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    0 ≤ a / auxDef_12700 k ∧ a / auxDef_12700 k ≤ 1 / 4 := by
  have h4 := aux_le_lem_7391 k hk
  refine ⟨div_nonneg h0 (by linarith), ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem aux_le_lem_3845 (n k : ℕ) (hk : 1 ≤ k) : 0 ≤ auxDef_709 n k ∧ auxDef_709 n k ≤ 1 / 4 := by
  have := aux_le_lem_288 k hk
  have := aux_le_lem_6052 n k hk
  exact aux_le_lem_6987 k hk (by linarith) (by linarith)

theorem aux_le_lem_6374 (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) :
    ((n : ℝ) + 1) * (k : ℝ) ^ 2 * auxDef_709 n k ≤ 1 / 4 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have aux_sym_2065 : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hK (by norm_num)
  have e : ((n : ℝ) + 1) * (k : ℝ) ^ 2 * auxDef_709 n k =
      (1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) / (4 * k) := by
    unfold auxDef_709 auxDef_6706 auxDef_12700
    rw [aux_eq_lem_5762]
    push_cast
    field_simp
  have h : ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4) ≤ 1 / 20 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [e]
  have := aux_le_lem_6987 k hk (a := 1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) (by positivity) (by linarith)
  simpa [auxDef_12700] using this.2

theorem aux_le_lem_2564 {ι : Type} (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) (τ : ι → ℝ) (l : ι)
    (h : τ l ≤ 1 / 4) : 0 ≤ (aux_sym_10288 n k τ l : ℝ) * auxDef_709 n k ∧ (aux_sym_10288 n k τ l : ℝ) * auxDef_709 n k ≤ 1 / 4 := by
  have ht := aux_le_lem_3845 n k hk
  have hκ : (aux_sym_10288 n k τ l : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by exact_mod_cast aux_sym_420 n k τ l h
  refine ⟨mul_nonneg (Nat.cast_nonneg _) ht.1, ?_⟩
  calc (aux_sym_10288 n k τ l : ℝ) * auxDef_709 n k ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 * auxDef_709 n k :=
        mul_le_mul_of_nonneg_right hκ ht.1
    _ ≤ 1 / 4 := aux_le_lem_6374 n k hk hnk

theorem mvpoly_eq_lem_103 {ι : Type} (w : ι → ℕ) (i : ι) : aux_sym_1547 w (X i : MvPolynomial ι ℤ) = w i := by
  simp [aux_sym_1547, support_X, Finsupp.weight_apply, Finsupp.sum_single_index]

end AuxNs4387

open AuxNs4387 in
theorem aux_lem_2818 : auxDef_5949 := by
  intro ι n s k τ u hn hnk hτ
  have hk : 1 ≤ k := by omega
  have ht := aux_le_lem_3845 n k hk
  have he := aux_le_lem_288 k hk
  have hr := aux_le_lem_6052 n k hk
  refine ⟨fun l => ⟨Nat.le_ceil _, aux_sym_420 n k τ l (hτ l).2⟩, ?_, fun j => ?_⟩
  · intro l
    rcases l with l | (_ | ⟨⟨j, f⟩, a⟩)
    · exact aux_le_lem_2564 n k hk hnk τ l (hτ l).2
    · exact ht
    · fin_cases a <;> simp only [auxDef_10361, aux_decl_585, mvpolyDef_244, mvpoly_eq_lem_103] <;> simp
      · exact inv_le_one_of_one_le₀ (by linarith [aux_le_lem_7391 k hk])
      · simpa [one_div] using aux_le_lem_2564 n k hk hnk τ (u j) (hτ (u j)).2
      · simpa [one_div] using aux_le_lem_6987 k hk (a := 1 / 4 + auxDef_6706 k) (by linarith) (by linarith)
      · simpa [one_div] using aux_le_lem_6987 k hk (a := 1 / (aux_sym_6686 n k : ℝ) + 2 * auxDef_6706 k) (by linarith) (by linarith)
  · simp [auxDef_10361, aux_decl_585, aux_sym_1981, mvpolyDef_244, mvpoly_eq_lem_103]

end aux_sym_5167.aux_sym_10058.AuxNs5223
