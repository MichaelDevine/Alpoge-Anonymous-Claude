module
public import Proofs.Polynomial.PolyComplexNormLe4
public import Proofs.Finset.FinsetCardCoeffDefs
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace67
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace29

@[expose] public section

noncomputable section

open aux_sym_5167.V.aux_sym_7037

namespace aux_sym_5167.aux_sym_3096

variable {G : ℕ → ℕ} {i b : ℕ} {s : AuxNs1294}

private theorem card_le_lem_297 (hG : aux_sym_8606 G) (h : s.AuxNs5898 (G^[i] b)) :
    2 ^ (s.σ.auxDef_1669 * s.β.d) * ((s.β.r + 2) ^ s.β.r) ^
      (s.σ.auxDef_1669 * s.β.d + Fintype.card (auxDef_12251 s.σ.g) * s.auxDef_3911) ≤ G^[i + 15] b := by
  have hn : s.σ.auxDef_1669 * s.β.d ≤ G^[i + 4] b :=
    hG.aux_sym_351 (h.model.aux_le_lem_3215 hG) (hG.up h.branch.degree (by omega))
  have aux_sym_4352 : s.β.r + 2 ≤ G^[i + 2] b := hG.aux_le_lem_105 (hG.aux_le_lem_105 h.branch.values)
  have aux_sym_5406 : (s.β.r + 2) ^ s.β.r ≤ G^[i + 3] b := hG.aux_sym_32 aux_sym_4352 (hG.up h.branch.values (by omega))
  have hF : Fintype.card (auxDef_12251 s.σ.g) ≤ G^[i + 11] b := by
    rw [← Nat.card_eq_fintype_card]; exact card_le_lem_273 hG h.model.aux_sym_2928
  have hE : s.σ.auxDef_1669 * s.β.d + Fintype.card (auxDef_12251 s.σ.g) * s.auxDef_3911 ≤ G^[i + 13] b :=
    hG.aux_sym_266 (hG.up hn (by omega)) (hG.aux_sym_351 hF (hG.up (h.aux_le_lem_9500 hG) (by omega)))
  exact hG.aux_sym_351 (hG.up (hG.aux_sym_1341 hn) (by omega)) (hG.aux_sym_32 (hG.up aux_sym_5406 (by omega)) hE)

theorem AuxNs1294.AuxNs5898.aux_le_lem_7505 (hG : aux_sym_8606 G) (h : s.AuxNs5898 (G^[i] b)) :
    s.cardDef_140 ≤ (G^[i + 40] b : ℕ) := by
  have hC : normFinsetCoeffDef s.aux_sym_4591 ≤ (G^[i + 30] b : ℕ) := by
    have := aux_le_lem_575 hG (h.aux_le_lem_10483 hG)
    rwa [show i + 20 + 10 = i + 30 by omega] at this
  have hM := hG.aux_le_lem_83 (i := i + 30) (hG.up (card_le_lem_297 hG h) (by omega))
  have hR : ((s.β.r + 2 : ℕ) : ℝ) ≤ (G^[i + 31] b : ℕ) :=
    hG.aux_le_lem_83 (hG.up (hG.aux_le_lem_105 (hG.aux_le_lem_105 h.branch.values)) (by omega))
  have heq : s.cardDef_140 = normFinsetCoeffDef s.aux_sym_4591 * ((2 ^ (s.σ.auxDef_1669 * s.β.d) * ((s.β.r + 2) ^ s.β.r) ^
      (s.σ.auxDef_1669 * s.β.d + Fintype.card (auxDef_12251 s.σ.g) * s.auxDef_3911) : ℕ) : ℝ) + ((s.β.r + 2 : ℕ) : ℝ) := by
    rw [AuxNs1294.cardDef_140]; push_cast; ring
  rw [heq]
  exact hG.aux_lem_21738 (hG.aux_le_lem_2056 (hG.aux_le_lem_4713 hC hM (Nat.cast_nonneg _)) hR) (by omega)

private theorem aux_le_lem_1605 (hG : aux_sym_8606 G) (h : s.AuxNs5898 (G^[i] b)) :
    (s.σ.auxDef_1669 * s.β.d) ^ 2 * 2 ^ (s.σ.auxDef_1669 * s.β.d) * ((s.σ.auxDef_1669 * s.β.d * (4 * s.aux_decl_836) + 1) *
      (2 * (auxDef_6044 s.σ.g 4 + 1)) ^ (s.σ.auxDef_1669 * s.β.d - 1)) ≤ G^[i + 17] b := by
  have hn : s.σ.auxDef_1669 * s.β.d ≤ G^[i + 4] b :=
    hG.aux_sym_351 (h.model.aux_le_lem_3215 hG) (hG.up h.branch.degree (by omega))
  have hA : (s.σ.auxDef_1669 * s.β.d) ^ 2 * 2 ^ (s.σ.auxDef_1669 * s.β.d) ≤ G^[i + 6] b :=
    hG.aux_sym_351 (hG.aux_sym_32 hn (hG.aux_le_lem_107 (i := i + 2) (by norm_num))) (hG.aux_sym_1341 hn)
  have hP : 4 * s.aux_decl_836 ≤ G^[i + 13] b := hG.aux_sym_351 (hG.aux_le_lem_107 (i := i + 10) (by norm_num)) (h.aux_le_lem_4696 hG)
  have hB : s.σ.auxDef_1669 * s.β.d * (4 * s.aux_decl_836) + 1 ≤ G^[i + 15] b :=
    hG.aux_le_lem_105 (hG.aux_sym_351 (hG.up hn (by omega)) hP)
  have hS : auxDef_6044 s.σ.g 4 ≤ G^[i + 6] b :=
    aux_le_lem_10246 hG (i := i + 2) (hG.up h.model.aux_sym_2928 (by omega)) (hG.aux_le_lem_107 (i := i) (by norm_num))
  have hS2 : 2 * (auxDef_6044 s.σ.g 4 + 1) ≤ G^[i + 8] b :=
    hG.aux_sym_351 (hG.aux_le_lem_107 (i := i + 5) (by norm_num)) (hG.aux_le_lem_105 hS)
  have aux_sym_6639 : (2 * (auxDef_6044 s.σ.g 4 + 1)) ^ (s.σ.auxDef_1669 * s.β.d - 1) ≤ G^[i + 9] b :=
    hG.aux_sym_32 hS2 (hG.up (hG.aux_lem_490 hn) (by omega))
  exact hG.aux_sym_351 (hG.up hA (by omega)) (hG.aux_sym_351 (hG.up hB (by omega)) (hG.up aux_sym_6639 (by omega)))

theorem AuxNs1294.AuxNs5898.exp_le_lem_67 (hG : aux_sym_8606 G) (h : s.AuxNs5898 (G^[i] b)) {c Q x : ℝ} (hc : c ≤ (G^[i] b : ℕ))
    (hQ : 0 ≤ Q) (hx : 1 ≤ x) (hQx : Q ≤ Real.exp (c * x)) :
    s.aux_decl_978 Q ≤ Real.exp ((G^[i + 40] b : ℕ) * x) := by
  have hx0 : 0 ≤ x := by linarith
  obtain ⟨n, hn⟩ : ∃ n, n = s.σ.auxDef_1669 * s.β.d := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = n ^ 2 * 2 ^ n * ((n * (4 * s.aux_decl_836) + 1) *
      (2 * (auxDef_6044 s.σ.g 4 + 1)) ^ (n - 1)) := ⟨_, rfl⟩
  have h_step_10229 : (K : ℝ) ≤ (G^[i + 18] b : ℕ) := hG.aux_le_lem_83 (hG.up (by rw [hK, hn]; exact aux_le_lem_1605 hG h) (by omega))
  have heq : s.aux_decl_978 Q = (K : ℝ) * Q ^ (n - 1 + 1) := by
    rw [AuxNs1294.aux_decl_978, ← hn, mul_pow, hK]
    push_cast
    ring
  have hm : n - 1 + 1 ≤ G^[i + 5] b := by
    have : n ≤ G^[i + 4] b := hn ▸ hG.aux_sym_351 (h.model.aux_le_lem_3215 hG) (hG.up h.branch.degree (by omega))
    exact hG.aux_le_lem_105 (hG.aux_lem_490 this)
  have hc' : max c 0 ≤ (G^[i + 17] b : ℕ) := hG.aux_lem_21738 (max_le hc (Nat.cast_nonneg _)) (by omega)
  have aux_sym_7610 : max c 0 * ((n - 1 + 1 : ℕ) : ℝ) ≤ (G^[i + 18] b : ℕ) :=
    hG.aux_le_lem_4713 hc' (hG.aux_le_lem_83 (hG.up hm (by omega))) (Nat.cast_nonneg _)
  have hL : (K : ℝ) + max c 0 * ((n - 1 + 1 : ℕ) : ℝ) ≤ (G^[i + 40] b : ℕ) :=
    hG.aux_lem_21738 (hG.aux_le_lem_2056 h_step_10229 aux_sym_7610) (by omega)
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hQ' : Q ≤ Real.exp (max c 0 * x) :=
    hQx.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left c 0) hx0))
  have h1 : (K : ℝ) ≤ Real.exp (K * x) :=
    (by linarith [Real.add_one_le_exp (K : ℝ)] : (K : ℝ) ≤ Real.exp K).trans (Real.exp_le_exp.2 (by nlinarith))
  have h2 : Q ^ (n - 1 + 1) ≤ Real.exp (max c 0 * ((n - 1 + 1 : ℕ) : ℝ) * x) := by
    calc Q ^ (n - 1 + 1) ≤ Real.exp (max c 0 * x) ^ (n - 1 + 1) := pow_le_pow_left₀ hQ hQ' _
      _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
  rw [heq]
  calc (K : ℝ) * Q ^ (n - 1 + 1) ≤ Real.exp (K * x) * Real.exp (max c 0 * ((n - 1 + 1 : ℕ) : ℝ) * x) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = Real.exp (((K : ℝ) + max c 0 * ((n - 1 + 1 : ℕ) : ℝ)) * x) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp ((G^[i + 40] b : ℕ) * x) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hL hx0)

end aux_sym_5167.aux_sym_3096
