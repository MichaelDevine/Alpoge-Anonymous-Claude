module
public import Proofs.NumberField.NumberFieldDerivationMatrix

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs5360
open aux_sym_4157 NumberField Height Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs228 aux_sym_5167.V.aux_sym_956 AuxNs4790

variable {G : ℕ → ℕ}

def aux_sym_10864 (G : ℕ → ℕ) (g : ℕ) : ℕ := G^[3] (g + 1)

def aux_sym_5678 (G : ℕ → ℕ) (g : ℕ) : ℕ := (g + 1) * G (aux_sym_10864 G g)

def aux_sym_5499 (G : ℕ → ℕ) (e : ℕ → ℕ → ℕ) (g d : ℕ) : ℕ := e (aux_sym_5678 G g) d + G (aux_sym_5678 G g)

private theorem aux_le_lem_8671 (hG : aux_sym_8606 G) (c : ℕ) : c + 2 ≤ G c :=
  (Nat.le_self_pow (by omega) (c + 2)).trans (hG.2 c)

private theorem aux_le_lem_9836 (hG : aux_sym_8606 G) (c : ℕ) : (c + 2) * (c + 2) ≤ G c := by
  calc (c + 2) * (c + 2) = (c + 2) ^ 2 := (sq _).symm
    _ ≤ (c + 2) ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G c := hG.2 c

private theorem aux_le_lem_5421 (hG : aux_sym_8606 G) (b : ℕ) {i j : ℕ} (hij : i ≤ j) :
    G^[i] b ≤ G^[j] b :=
  hG.1.monotone_iterate_of_le_map (by have := aux_le_lem_8671 hG b; omega) hij

private theorem aux_le_lem_5789 (hG : aux_sym_8606 G) {x b k : ℕ} (hx : x ≤ G^[k] b) :
    G x ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem aux_le_lem_6908 (hG : aux_sym_8606 G) {x y b k : ℕ} (hx : x ≤ G^[k] b)
    (hy : y ≤ G^[k] b) :
    x + y ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  have := aux_le_lem_9836 hG (G^[k] b)
  nlinarith

private theorem aux_le_lem_9758 (hG : aux_sym_8606 G) {x y b k : ℕ} (hx : x ≤ G^[k] b)
    (hy : y ≤ G^[k] b) :
    x * y ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  have := aux_le_lem_9836 hG (G^[k] b)
  have := Nat.mul_le_mul hx hy
  nlinarith

private theorem aux_le_lem_2165 (hG : aux_sym_8606 G) (n : ℕ) : n.factorial ≤ G n :=
  calc n.factorial ≤ n ^ n := Nat.factorial_le_pow n
    _ ≤ (n + 2) ^ n := Nat.pow_le_pow_left (by omega) n
    _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G n := hG.2 n

private theorem aux_le_lem_7759 (hG : aux_sym_8606 G) {g b : ℕ} (hg : g ≤ b) :
    g + 1 ≤ G^[1] b ∧ G (aux_sym_10864 G g) ≤ G^[5] b ∧ aux_sym_5678 G g ≤ G^[6] b := by
  have h1 : g + 1 ≤ G^[1] b := by
    have := aux_le_lem_8671 hG g
    have := hG.1 hg
    simp only [Function.iterate_one]
    omega
  have h4 : aux_sym_10864 G g ≤ G^[4] b := by
    unfold aux_sym_10864
    rw [show 4 = 3 + 1 from rfl, Function.iterate_add_apply]
    exact hG.1.iterate 3 h1
  have h5 : G (aux_sym_10864 G g) ≤ G^[5] b := aux_le_lem_5789 hG h4
  refine ⟨h1, h5, ?_⟩
  exact aux_le_lem_9758 hG (h1.trans (aux_le_lem_5421 hG b (by omega))) h5

private theorem aux_le_lem_7494 (hG : aux_sym_8606 G) {g d b : ℕ} (hg : g ≤ b) (hd : d ≤ b) :
    G (aux_sym_5678 G g + d) + (d * G (aux_sym_10864 G g) + 2 * d * (G (aux_sym_10864 G g)).factorial) ≤
      G^[9] b := by
  obtain ⟨-, h5, aux_sym_10106⟩ := aux_le_lem_7759 hG hg
  have h_step_35987 : d ≤ G^[5] b := hd.trans (aux_le_lem_5421 hG b (Nat.zero_le 5))
  have h_step_294 : d ≤ G^[6] b := hd.trans (aux_le_lem_5421 hG b (Nat.zero_le 6))
  have hf : (G (aux_sym_10864 G g)).factorial ≤ G^[6] b :=
    (aux_le_lem_2165 hG _).trans (aux_le_lem_5789 hG h5)
  have h_step_38452 : 2 * d ≤ G^[6] b := by
    rw [two_mul]
    exact aux_le_lem_6908 hG h_step_35987 h_step_35987
  have hdn : d * G (aux_sym_10864 G g) ≤ G^[7] b :=
    (aux_le_lem_9758 hG h_step_35987 h5).trans (aux_le_lem_5421 hG b (by omega))
  have aux_sym_7270 : 2 * d * (G (aux_sym_10864 G g)).factorial ≤ G^[7] b := aux_le_lem_9758 hG h_step_38452 hf
  have hsum : d * G (aux_sym_10864 G g) + 2 * d * (G (aux_sym_10864 G g)).factorial ≤ G^[8] b :=
    aux_le_lem_6908 hG hdn aux_sym_7270
  have hs : G (aux_sym_5678 G g + d) ≤ G^[8] b :=
    aux_le_lem_5789 hG (aux_le_lem_6908 hG aux_sym_10106 h_step_294)
  exact aux_le_lem_6908 hG hs hsum

private theorem log_le_lem_614 (d N : ℕ) :
    (d : ℝ) * N + 2 * d * Real.log (N.factorial : ℝ) ≤ (d : ℝ) * N + 2 * d * (N.factorial : ℝ) := by
  have hpos : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have aux_sym_5417 := Real.log_le_sub_one_of_pos hpos
  have hd : (0 : ℝ) ≤ 2 * d := by positivity
  nlinarith

theorem aux_sym_2227 (hG : aux_sym_8606 G) (e : ℕ → ℕ → ℕ) (g d : ℕ) :
    g + 1 ≤ aux_sym_10864 G g ∧ G (G (G g)) ≤ aux_sym_10864 G g ∧ 0 < G (aux_sym_10864 G g) ∧ G (aux_sym_10864 G g) ≤ aux_sym_5678 G g ∧
      (g + 1) * G (aux_sym_10864 G g) ≤ aux_sym_5678 G g + 1 ∧ e (aux_sym_5678 G g) d ≤ aux_sym_5499 G e g d ∧
      G (aux_sym_10864 G g) ≤ aux_sym_5499 G e g d := by
  have hc : ∀ c, c + 2 ≤ G c := aux_le_lem_8671 hG
  have hi : g + 1 ≤ aux_sym_10864 G g := by
    have := aux_le_lem_5421 hG (g + 1) (Nat.zero_le 3)
    simpa [aux_sym_10864] using this
  have h3 : G (G (G g)) ≤ aux_sym_10864 G g := by
    have : G^[3] g ≤ G^[3] (g + 1) := hG.1.iterate 3 (Nat.le_succ g)
    simpa [aux_sym_10864] using this
  have hp : 0 < G (aux_sym_10864 G g) := by have := hc (aux_sym_10864 G g); omega
  have h12 : G (aux_sym_10864 G g) ≤ aux_sym_5678 G g := by
    unfold aux_sym_5678
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos g)
  refine ⟨hi, h3, hp, h12, ?_, Nat.le_add_right _ _, ?_⟩
  · unfold aux_sym_5678; omega
  · unfold aux_sym_5499
    have : aux_sym_10864 G g ≤ aux_sym_5678 G g := by have := hc (aux_sym_10864 G g); omega
    have := hG.1 this
    omega

theorem aux_le_lem_1764 {H X S E₀ : ℝ} {g a b d : ℕ} (hH : 0 ≤ H) (ha : 0 < a) (hab : (g + 1) * a ≤ b + 1)
    (h_step_37984 : H ≤ a * (X + d * a)) (hS : S ≤ 1 / (b + 1) * H + E₀) : S ≤ 1 / (g + 1) * X + (E₀ + d * a) := by
  have hb : (0 : ℝ) < (g + 1) * a := by positivity
  have hab' : ((g + 1 : ℕ) : ℝ) * a ≤ (b + 1 : ℕ) := by exact_mod_cast hab
  push_cast at hab'
  have hb1 : (0 : ℝ) < b + 1 := by linarith
  have hda : (0 : ℝ) ≤ d * a := by positivity
  have h1 : 1 / (b + 1) * H ≤ 1 / ((g + 1) * a) * H := by
    apply mul_le_mul_of_nonneg_right _ hH
    exact one_div_le_one_div_of_le hb hab'
  have h2 : 1 / ((g + 1) * a) * H ≤ 1 / (g + 1) * X + d * a / (g + 1) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hb]
    have : (1 / (g + 1 : ℝ) * X + d * a / (g + 1)) * ((g + 1) * a) = a * (X + d * a) := by
      field_simp
    rw [this]; exact h_step_37984
  have h3 : d * a / (g + 1 : ℝ) ≤ d * a := div_le_self hda (by linarith)
  linarith

theorem log_le_lem_365 {G' : ℕ → ℕ} (h : Lift G G') (g d : ℕ) :
    G (aux_sym_5499 G (auxDef_4561 G) g d) ≤ auxDef_4561 G' g d ∧ ∀ L : ℝ, 0 ≤ L →
      L + G (aux_sym_5678 G g + d) + (d * G (aux_sym_10864 G g) + 2 * d * Real.log (G (aux_sym_10864 G g)).factorial) ≤
        L + G' (g + d) := by
  have hG := h.1
  have hb : G^[9] (g + d) ≤ G' (g + d) := (aux_le_lem_5421 hG _ (by omega)).trans (h.2 _)
  refine ⟨?_, fun L _ => ?_⟩
  · obtain ⟨-, -, aux_sym_10106⟩ := aux_le_lem_7759 hG (Nat.le_add_right g d)
    have h_step_294 : d ≤ G^[6] (g + d) :=
      (Nat.le_add_left d g).trans (aux_le_lem_5421 hG _ (Nat.zero_le 6))
    have h_step_21241 : G (aux_sym_5678 G g + d) ≤ G^[8] (g + d) :=
      aux_le_lem_5789 hG (aux_le_lem_6908 hG aux_sym_10106 h_step_294)
    have h_step_46257 : G (aux_sym_5678 G g) ≤ G^[8] (g + d) :=
      (aux_le_lem_5789 hG aux_sym_10106).trans (aux_le_lem_5421 hG _ (by omega))
    have h_step_42554 := aux_le_lem_5789 hG (aux_le_lem_6908 hG h_step_21241 h_step_46257)
    unfold aux_sym_5499 auxDef_4561
    exact h_step_42554.trans ((aux_le_lem_5421 hG _ (by omega)).trans (h.2 _))
  · have hn := (aux_le_lem_7494 hG (Nat.le_add_right g d) (Nat.le_add_left d g)).trans hb
    have hn' := (Nat.cast_le (α := ℝ)).2 hn
    have hE := log_le_lem_614 d (G (aux_sym_10864 G g))
    push_cast at hn'
    linarith

theorem log_le_lem_101 {G' : ℕ → ℕ} (h : Lift G G') (g d : ℕ) :
    G (aux_sym_5499 G (fun g _ => G g) g d) ≤ G' g ∧ ∀ L : ℝ, 0 ≤ L →
      G (aux_sym_5678 G g + d) * (1 + L) + (d * G (aux_sym_10864 G g) + 2 * d * Real.log (G (aux_sym_10864 G g)).factorial) ≤
        G' (g + d) * (1 + L) := by
  have hG := h.1
  refine ⟨?_, fun L hL => ?_⟩
  · obtain ⟨-, -, aux_sym_10106⟩ := aux_le_lem_7759 hG (le_refl g)
    have h7 : G (aux_sym_5678 G g) ≤ G^[7] g := aux_le_lem_5789 hG aux_sym_10106
    have h_step_256 := aux_le_lem_5789 hG (aux_le_lem_6908 hG h7 h7)
    unfold aux_sym_5499
    exact h_step_256.trans ((aux_le_lem_5421 hG _ (by omega)).trans (h.2 _))
  · have hb : G^[9] (g + d) ≤ G' (g + d) := (aux_le_lem_5421 hG _ (by omega)).trans (h.2 _)
    have hn := (aux_le_lem_7494 hG (Nat.le_add_right g d) (Nat.le_add_left d g)).trans hb
    have hn' := (Nat.cast_le (α := ℝ)).2 hn
    have hE := log_le_lem_614 d (G (aux_sym_10864 G g))
    have aux_sym_5417 : 0 ≤ Real.log ((G (aux_sym_10864 G g)).factorial : ℝ) := Real.log_natCast_nonneg _
    push_cast at hn'
    have h_step_4308 : (0 : ℝ) ≤
        d * G (aux_sym_10864 G g) + 2 * d * Real.log ((G (aux_sym_10864 G g)).factorial : ℝ) := by
      positivity
    nlinarith

end aux_sym_5167.AuxNs416.AuxNs5360
