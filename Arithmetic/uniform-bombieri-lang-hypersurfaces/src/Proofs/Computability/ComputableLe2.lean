import Proofs.Measure.MeasureZmodPrime4

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.E.aux_sym_5792
namespace ComputableNs

theorem aux_le_lem_1700 (a : ℝ) (ha : 1 ≤ a) : ∀ n : ℕ, 1 ≤ a ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ]
    have := aux_le_lem_1700 a ha n
    nlinarith

theorem aux_le_lem_6912 (b : ℕ) (hb : 1 ≤ b) : (2 : ℝ) ≤ (2 * (b : ℝ)) ^ b := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  rw [pow_succ]
  have hc : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have h1 : (2 : ℝ) ≤ 2 * ((c + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h2 : (1 : ℝ) ≤ (2 * ((c + 1 : ℕ) : ℝ)) ^ c := aux_le_lem_1700 _ (by linarith) c
  nlinarith

theorem aux_le_lem_143 (b : ℕ) : 0 ≤ aux_sym_10846 b := by
  have h : 0 ≤ auxDef_7220 b (aux_sym_65 b) := by unfold auxDef_7220 aux_sym_10311 aux_sym_3048; positivity
  unfold aux_sym_10846
  have := le_max_right (max (max (auxDef_324 b (aux_sym_65 b)) (auxDef_2496 b (aux_sym_65 b))) (auxDef_5326 b (aux_sym_65 b))) (auxDef_7220 b (aux_sym_65 b))
  linarith

theorem aux_le_lem_4916 (b : ℕ) (hb : 1 ≤ b) : aux_sym_10846 b ≤ 10 ^ 4 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
  have hB : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hX := aux_le_lem_6912 b hb
  have hc0 : |aux_sym_65 b| = 65 * (b : ℝ) + 5 := by
    unfold aux_sym_65
    rw [abs_of_nonneg (by positivity)]
    ring
  have aux_sym_4104 : (b : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
  have f1 : (b : ℝ) * (2 * (b : ℝ)) ^ b ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b :=
    mul_le_mul_of_nonneg_right aux_sym_4104 (by linarith)
  have aux_sym_1305 : (b : ℝ) ^ 2 * 2 ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b :=
    mul_le_mul_of_nonneg_left hX (by positivity)
  have f2 : 2 * (b : ℝ) ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by linarith
  have aux_sym_2616 : (2 : ℝ) ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by linarith
  have hT : auxDef_7220 b (aux_sym_65 b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [auxDef_7220, aux_sym_10311, aux_sym_3048, hc0]; nlinarith
  have h_step_38903 : auxDef_5326 b (aux_sym_65 b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [auxDef_5326, auxDef_7220, auxDef_8550, aux_sym_10311, auxDef_8745, aux_sym_3048, hc0]; nlinarith
  have h_step_23698 : auxDef_324 b (aux_sym_65 b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [auxDef_324, auxDef_5326, auxDef_7220, auxDef_8550, auxDef_10824, auxDef_611, aux_sym_10311, auxDef_8745, aux_sym_3048, hc0]; nlinarith
  have h_step_15425 : auxDef_2496 b (aux_sym_65 b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [auxDef_2496, auxDef_5326, auxDef_7220, auxDef_8550, auxDef_10824, auxDef_611, aux_sym_10311, auxDef_8745, aux_sym_3048, hc0]; nlinarith
  have hmax := max_le (max_le (max_le h_step_23698 h_step_15425) h_step_38903) hT
  unfold aux_sym_10846
  nlinarith

theorem aux_le_lem_8602 (b k : ℕ) (hk : 1 ≤ k) : 0 < auxDef_11389 b k ∧ auxDef_11389 b k ≤ 1 ∧
    100 * ((b : ℝ) + 1) * auxDef_11389 b k ≤ 1 ∧ aux_sym_10846 b * k * auxDef_11389 b k ≤ 1 / k := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hc := aux_le_lem_143 b
  have h_step_54076 : 0 ≤ aux_sym_10846 b * k := mul_nonneg hc (by linarith)
  have hc1 : 0 < aux_sym_10846 b * k + 1 := by linarith
  have hp : (0 : ℝ) < 100 * ((b : ℝ) + 1) := by positivity
  have h1 : 0 < 1 / (100 * ((b : ℝ) + 1)) := by positivity
  have h2 : 0 < (1 / (k : ℝ)) / (aux_sym_10846 b * k + 1) := div_pos (by positivity) hc1
  have e0 : 0 < auxDef_11389 b k := by unfold auxDef_11389; exact lt_min one_pos (lt_min h1 h2)
  have e1 : auxDef_11389 b k ≤ 1 := by unfold auxDef_11389; exact min_le_left _ _
  have e2 : auxDef_11389 b k ≤ 1 / (100 * ((b : ℝ) + 1)) := by
    unfold auxDef_11389; exact (min_le_right _ _).trans (min_le_left _ _)
  have aux_sym_7858 : auxDef_11389 b k ≤ (1 / (k : ℝ)) / (aux_sym_10846 b * k + 1) := by
    unfold auxDef_11389; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨e0, e1, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left e2 hp.le
    rwa [mul_one_div_cancel hp.ne'] at this
  · have h3 := mul_le_mul_of_nonneg_left aux_sym_7858 h_step_54076
    have h4 : aux_sym_10846 b * k * ((1 / (k : ℝ)) / (aux_sym_10846 b * k + 1)) ≤ 1 / k := by
      rw [← mul_div_assoc, div_le_iff₀ hc1]
      have : (0 : ℝ) ≤ 1 / k := by positivity
      nlinarith
    linarith

def aux_sym_2971 (b k : ℕ) : ℕ := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
def aux_sym_5446 (b n k : ℕ) : ℕ := 4 * n * (5 + (b + 2) * aux_sym_2971 b k + 2 * b)
def aux_decl_352 (b n k : ℕ) : ℕ := (3 ^ (25 + b) * aux_sym_2971 b k ^ (b + 2)) ^ (8 * n ^ 2)
def aux_sym_6884 (b n k : ℕ) : ℕ := 7 * n * aux_decl_352 b n k * b * aux_sym_2971 b k ^ 3 * aux_sym_5446 b n k ^ 2

theorem aux_eq_lem_12913 (b n k : ℕ) :
    aux_decl_712 b n k = 100 * b * n * aux_sym_2971 b k ^ 3 * aux_sym_5446 b n k * aux_sym_6884 b n k ^ (2 * b) + 100 := rfl

theorem pm {a a' m m' : ℕ} (ha : 1 ≤ a) (h : a ≤ a') (hm : m ≤ m') : a ^ m ≤ a' ^ m' :=
  le_trans (Nat.pow_le_pow_left h m) (Nat.pow_le_pow_right (by omega) hm)

section mono
variable {b b' n n' k k' : ℕ} (hb : 1 ≤ b) (hn : 1 ≤ n) (hk : 1 ≤ k) (h_step_51704 : b ≤ b') (hnn : n ≤ n') (h_step_3248 : k ≤ k')
include hb hk in
theorem aux_lt_lem_700 : 0 < aux_sym_2971 b k := by
  unfold aux_sym_2971
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos b)) (by omega)) (Nat.succ_pos _)
include hb h_step_51704 h_step_3248 in
theorem aux_le_lem_5437 : aux_sym_2971 b k ≤ aux_sym_2971 b' k' := by
  unfold aux_sym_2971
  have hx : (2 * b) ^ b ≤ (2 * b') ^ b' := pm (by omega) (by omega) h_step_51704
  gcongr
include hb hk h_step_51704 hnn h_step_3248 in
theorem aux_le_lem_1408 : aux_sym_5446 b n k ≤ aux_sym_5446 b' n' k' := by
  unfold aux_sym_5446
  have := aux_le_lem_5437 hb h_step_51704 h_step_3248
  gcongr
include hb hn hk in
theorem aux_lt_lem_841 : 0 < aux_sym_5446 b n k := by
  unfold aux_sym_5446
  exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by positivity)
include hb hk in
theorem aux_lt_lem_590 : 0 < aux_decl_352 b n k := by
  unfold aux_decl_352
  exact pow_pos (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (aux_lt_lem_700 hb hk) _)) _
include hb hk h_step_51704 hnn h_step_3248 in
theorem aux_sym_2138 : aux_decl_352 b n k ≤ aux_decl_352 b' n' k' := by
  unfold aux_decl_352
  have h1 : 3 ^ (25 + b) ≤ 3 ^ (25 + b') := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : aux_sym_2971 b k ^ (b + 2) ≤ aux_sym_2971 b' k' ^ (b' + 2) := pm (aux_lt_lem_700 hb hk) (aux_le_lem_5437 hb h_step_51704 h_step_3248) (by omega)
  have h3 : 3 ^ (25 + b) * aux_sym_2971 b k ^ (b + 2) ≤ 3 ^ (25 + b') * aux_sym_2971 b' k' ^ (b' + 2) := Nat.mul_le_mul h1 h2
  have h4 : 8 * n ^ 2 ≤ 8 * n' ^ 2 := by gcongr
  exact pm (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (aux_lt_lem_700 hb hk) _)) h3 h4
include hb hn hk in
theorem aux_lt_lem_33 : 0 < aux_sym_6884 b n k := by
  unfold aux_sym_6884
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega))
    (aux_lt_lem_590 hb hk)) (by omega)) (pow_pos (aux_lt_lem_700 hb hk) _)) (pow_pos (aux_lt_lem_841 hb hn hk) _)
include hb hn hk h_step_51704 hnn h_step_3248 in
theorem aux_le_lem_8345 : aux_sym_6884 b n k ≤ aux_sym_6884 b' n' k' := by
  unfold aux_sym_6884
  have h1 := aux_sym_2138 (n := n) (n' := n') hb hk h_step_51704 hnn h_step_3248
  have h2 := aux_le_lem_5437 hb h_step_51704 h_step_3248
  have h3 := aux_le_lem_1408 hb hk h_step_51704 hnn h_step_3248
  gcongr
include hb hn hk h_step_51704 hnn h_step_3248 in
theorem aux_le_lem_5501 : aux_decl_712 b n k ≤ aux_decl_712 b' n' k' := by
  rw [aux_eq_lem_12913, aux_eq_lem_12913]
  have h2 := aux_le_lem_5437 hb h_step_51704 h_step_3248
  have h3 := aux_le_lem_1408 hb hk h_step_51704 hnn h_step_3248
  have h4 : aux_sym_6884 b n k ^ (2 * b) ≤ aux_sym_6884 b' n' k' ^ (2 * b') :=
    pm (aux_lt_lem_33 hb hn hk) (aux_le_lem_8345 hb hn hk h_step_51704 hnn h_step_3248) (by omega)
  gcongr
end mono

theorem aux_eq_lem_11710 (b n k : ℕ) (h : b * n * k = 0) : aux_decl_712 b n k = 100 := by
  rw [aux_eq_lem_12913]
  rcases Nat.mul_eq_zero.1 h with h | h
  · rcases Nat.mul_eq_zero.1 h with h | h <;> simp [h]
  · simp [h, aux_sym_2971]

theorem aux_sym_10502 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun x => f x + g x :=
  Primrec.nat_add.to_comp.comp hf hg
theorem aux_sym_828 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun x => f x * g x :=
  Primrec.nat_mul.to_comp.comp hf hg
theorem aux_lem_67 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun x => f x ^ g x :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
theorem aux_sym_435 (c : ℕ) : Computable fun _ : ℕ => c := Computable.const c

end ComputableNs

open ComputableNs in
theorem aux_decl_994 : auxDef_987 :=
  ⟨fun b hb => ⟨aux_le_lem_143 b, aux_le_lem_4916 b hb⟩, fun b k hk => aux_le_lem_8602 b k hk⟩

open ComputableNs in
theorem aux_sym_2319 : auxDef_5601 := by
  intro b b' n n' k k' h_step_51704 hnn h_step_3248
  by_cases h : b * n * k = 0
  · rw [aux_eq_lem_11710 b n k h, aux_eq_lem_12913]
    exact Nat.le_add_left _ _
  · have hb : 1 ≤ b := Nat.pos_of_ne_zero (fun h0 => h (by simp [h0]))
    have hn : 1 ≤ n := Nat.pos_of_ne_zero (fun h0 => h (by simp [h0]))
    have hk : 1 ≤ k := Nat.pos_of_ne_zero (fun h0 => h (by simp [h0]))
    exact aux_le_lem_5501 hb hn hk h_step_51704 hnn h_step_3248

open ComputableNs in
theorem aux_lem_32065 : computableDef_84 := by
  have aux_sym_8526 : Computable fun k : ℕ => k := Computable.id
  have hb : Computable fun k : ℕ => k ^ 2 := aux_lem_67 aux_sym_8526 (aux_sym_435 2)
  have hE : Computable fun k : ℕ => aux_sym_2971 (k ^ 2) k := by
    have h := aux_sym_828 (aux_sym_828 (aux_sym_828 (aux_sym_435 100) (aux_sym_10502 hb (aux_sym_435 1))) aux_sym_8526)
      (aux_sym_10502 (aux_sym_828 (aux_sym_828 (aux_sym_828 (aux_sym_435 (10 ^ 4)) (aux_lem_67 hb (aux_sym_435 2))) (aux_lem_67 (aux_sym_828 (aux_sym_435 2) hb) hb)) aux_sym_8526) (aux_sym_435 1))
    exact h
  have hA : Computable fun k : ℕ => aux_sym_5446 (k ^ 2) k k := by
    have h := aux_sym_828 (aux_sym_828 (aux_sym_435 4) aux_sym_8526) (aux_sym_10502 (aux_sym_10502 (aux_sym_435 5) (aux_sym_828 (aux_sym_10502 hb (aux_sym_435 2)) hE)) (aux_sym_828 (aux_sym_435 2) hb))
    exact h
  have hH : Computable fun k : ℕ => aux_decl_352 (k ^ 2) k k := by
    have h := aux_lem_67 (aux_sym_828 (aux_lem_67 (aux_sym_435 3) (aux_sym_10502 (aux_sym_435 25) hb)) (aux_lem_67 hE (aux_sym_10502 hb (aux_sym_435 2))))
      (aux_sym_828 (aux_sym_435 8) (aux_lem_67 aux_sym_8526 (aux_sym_435 2)))
    exact h
  have hY : Computable fun k : ℕ => aux_sym_6884 (k ^ 2) k k := by
    have h := aux_sym_828 (aux_sym_828 (aux_sym_828 (aux_sym_828 (aux_sym_828 (aux_sym_435 7) aux_sym_8526) hH) hb) (aux_lem_67 hE (aux_sym_435 3))) (aux_lem_67 hA (aux_sym_435 2))
    exact h
  have h := aux_sym_10502 (aux_sym_828 (aux_sym_828 (aux_sym_828 (aux_sym_828 (aux_sym_435 100) hb) aux_sym_8526) (aux_lem_67 hE (aux_sym_435 3))) hA)
    (aux_sym_435 100)
  have h' : Computable fun k : ℕ =>
      100 * k ^ 2 * k * aux_sym_2971 (k ^ 2) k ^ 3 * aux_sym_5446 (k ^ 2) k k * aux_sym_6884 (k ^ 2) k k ^ (2 * k ^ 2) + 100 := by
    have h2 := aux_sym_10502 (aux_sym_828 (aux_sym_828 (aux_sym_828 (aux_sym_828 (aux_sym_828 (aux_sym_435 100) hb) aux_sym_8526) (aux_lem_67 hE (aux_sym_435 3))) hA)
      (aux_lem_67 hY (aux_sym_828 (aux_sym_435 2) hb))) (aux_sym_435 100)
    exact h2
  have heq : aux_decl_896 = fun k : ℕ =>
      100 * k ^ 2 * k * aux_sym_2971 (k ^ 2) k ^ 3 * aux_sym_5446 (k ^ 2) k k * aux_sym_6884 (k ^ 2) k k ^ (2 * k ^ 2) + 100 := by
    funext k; exact aux_eq_lem_12913 (k ^ 2) k k
  unfold computableDef_84
  rw [heq]
  exact h'

end aux_sym_5167.E.aux_sym_5792
