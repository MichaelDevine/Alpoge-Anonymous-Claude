module
public import Proofs.General.AuxLemmas1033
public import Proofs.Polynomial.PolyComplexDerivEq5
public import Proofs.Weierstrass.WeierstrassZmodComplex
public import Proofs.Matrix.MatrixComplexNormLe4
public import Proofs.Metric.ComplexDist
public import Proofs.Norm.ComplexNormExpLe3
public import Proofs.Topology.LinIndepZmodComplexMem
public import Proofs.Matrix.MatrixZmodComplexEq6
public import Proofs.Matrix.MatrixComplexNorm28
public import Proofs.Calculus.ZmodComplexDerivNeZero
public import Proofs.General.ExpLogLe7
public import Proofs.Norm.NormExpNeZero
public import Proofs.Matrix.MatrixZmodPrimeEq16

@[expose] public section

namespace AuxNs3019.AuxNs6114

open Real AuxNs4897

namespace AuxNs2353

private lemma aux_le_lem_6101 {l T : ℝ} (hl : 10 ^ 8 ≤ l) (hT : l ^ 15 ≤ T) :
    192 * l ^ 9 ≤ T ∧ 10 ^ 8 * l ≤ T := by
  have h1 : 1 ≤ l := by linarith
  have aux_sym_10106 : (192 : ℝ) ≤ l ^ 6 := by
    calc (192 : ℝ) ≤ (10 ^ 8) ^ 6 := by norm_num
      _ ≤ l ^ 6 := by gcongr
  have h_step_24143 : (10 : ℝ) ^ 8 ≤ l ^ 14 := le_trans hl (le_self_pow₀ h1 (by norm_num))
  have h0 : 0 ≤ l := by linarith
  refine ⟨?_, ?_⟩
  · calc 192 * l ^ 9 ≤ l ^ 6 * l ^ 9 := by gcongr
      _ = l ^ 15 := by ring
      _ ≤ T := hT
  · calc 10 ^ 8 * l ≤ l ^ 14 * l := by gcongr
      _ = l ^ 15 := by ring
      _ ≤ T := hT

private lemma exp_le_lem_164 {p T : ℕ} {l : ℝ} (aux_sym_7039 : (p : ℝ) ≤ exp (l / 100)) (h_step_18917 : T ≤ p ^ 2) :
    (T : ℝ) ≤ exp (l / 50) := by
  calc (T : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast h_step_18917
    _ ≤ exp (l / 100) ^ 2 := by gcongr
    _ = exp (l / 50) := by rw [← Real.exp_nat_mul]; ring_nf

private lemma exp_le_lem_322 {x : ℝ} (hx : 0 ≤ x) : exp x + 1 ≤ exp (x + 1) := by
  have h2 : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h1 : 1 ≤ exp x := Real.one_le_exp hx
  rw [Real.exp_add]
  nlinarith

private lemma exp_le_lem_123 {p N T : ℕ} {l w : ℝ} (hl : 10 ^ 8 ≤ l) (hw : 0 < w)
    (hwl : w⁻¹ ≤ exp (l / 100)) (aux_sym_7039 : (p : ℝ) ≤ exp (l / 100)) (h_step_16365 : N ≤ p ^ 4)
    (hT : l ^ 15 ≤ T) : auxDef_8000 p N T l w ≤ exp (302 * T) := by
  obtain ⟨-, h_step_10141⟩ := aux_le_lem_6101 hl hT
  have h_step_24319 : (p : ℝ) ^ 4 ≤ exp (l / 25) := by
    calc (p : ℝ) ^ 4 ≤ exp (l / 100) ^ 4 := by gcongr
      _ = exp (l / 25) := by rw [← Real.exp_nat_mul]; ring_nf
  have hN : (N : ℝ) ≤ exp (l / 25) := le_trans (by exact_mod_cast h_step_16365) h_step_24319
  have h_step_38512 : (p : ℝ) / w ≤ exp (l / 50) := by
    rw [div_eq_mul_inv]
    calc (p : ℝ) * w⁻¹ ≤ exp (l / 100) * exp (l / 100) := by gcongr
      _ = exp (l / 50) := by rw [← Real.exp_add]; ring_nf
  have h_step_44630 : (2 : ℝ) ^ T ≤ exp T := by
    have h2 : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (2 : ℝ) ^ T ≤ exp 1 ^ T := by gcongr
      _ = exp T := by rw [← Real.exp_nat_mul]; ring_nf
  have hQ : 0 ≤ l / 25 + (l / 25 + T + l) + 2 * (2 * (l / 50) + 150 * l * (l ^ 7) ^ 2) := by
    have : 0 ≤ l := by linarith
    positivity
  unfold auxDef_8000
  calc (p : ℝ) ^ 4 * (N * 2 ^ T * exp l) * ((p / w) ^ 2 * exp (150 * l * (l ^ 7) ^ 2)) ^ 2 + 1
      ≤ exp (l / 25) * (exp (l / 25) * exp T * exp l) *
          (exp (l / 50) ^ 2 * exp (150 * l * (l ^ 7) ^ 2)) ^ 2 + 1 := by gcongr
    _ = exp (l / 25 + (l / 25 + T + l) + 2 * (2 * (l / 50) + 150 * l * (l ^ 7) ^ 2)) + 1 := by
        simp only [← Real.exp_nat_mul, ← Real.exp_add]
        congr 2
    _ ≤ exp (l / 25 + (l / 25 + T + l) + 2 * (2 * (l / 50) + 150 * l * (l ^ 7) ^ 2) + 1) :=
        exp_le_lem_322 hQ
    _ ≤ exp (302 * T) := by
        apply Real.exp_le_exp.mpr
        have e : 150 * l * (l ^ 7) ^ 2 = 150 * l ^ 15 := by ring
        rw [e]
        nlinarith

private lemma aux_le_lem_1886 {l : ℝ} {T : ℕ} (hl : 1 ≤ l) (hT : 3 ≤ (T : ℝ)) :
    (auxDef_4828 l T : ℝ) ≤ 3 * T ∧ 2 * (l ^ 2 * T) ≤ auxDef_4828 l T * l ^ 7 := by
  have h_step_17229 : 0 < l := by linarith
  have hx0 : 0 ≤ l ^ 2 * T / l ^ 7 := by positivity
  have h_step_14262 : l ^ 2 * T / l ^ 7 ≤ T := by
    rw [div_le_iff₀ (by positivity)]
    have : l ^ 2 ≤ l ^ 7 := pow_le_pow_right₀ hl (by norm_num)
    have aux_sym_4786 : (0 : ℝ) ≤ T := by linarith
    nlinarith
  have hc := Nat.ceil_lt_add_one hx0
  have hc' := Nat.le_ceil (l ^ 2 * T / l ^ 7)
  unfold auxDef_4828
  push_cast
  refine ⟨by linarith, ?_⟩
  have e : l ^ 2 * T / l ^ 7 * l ^ 7 = l ^ 2 * T := div_mul_cancel₀ _ (by positivity)
  have h7 : 0 ≤ l ^ 7 := by positivity
  nlinarith

private lemma exp_le_lem_254 {p N T : ℕ} {l w : ℝ} (hl : 10 ^ 8 ≤ l) (hw : 0 < w)
    (hwl : w⁻¹ ≤ exp (l / 100)) (aux_sym_7039 : (p : ℝ) ≤ exp (l / 100)) (h_step_16365 : N ≤ p ^ 4)
    (hT : l ^ 15 ≤ T) : expDef_65 p N T l w ≤ exp (-(3 / 2 * (l ^ 2 * T))) := by
  obtain ⟨-, h_step_10141⟩ := aux_le_lem_6101 hl hT
  have aux_sym_9278 : (3 : ℝ) ≤ T := by nlinarith
  obtain ⟨hn3, hnl⟩ := aux_le_lem_1886 (by linarith : (1 : ℝ) ≤ l) aux_sym_9278
  have hM := exp_le_lem_123 hl hw hwl aux_sym_7039 h_step_16365 hT
  have aux_sym_7333 : 0 ≤ auxDef_8000 p N T l w := by unfold auxDef_8000; positivity
  have h_step_39840 : (T : ℝ) ≤ exp T := by linarith [Real.add_one_le_exp (T : ℝ)]
  have h_step_44961 : (1800 : ℝ) ≤ exp T := by linarith [Real.add_one_le_exp (T : ℝ)]
  have aux_sym_7560 : (610 : ℝ) ≤ l ^ 2 := by nlinarith
  have aux_sym_4786 : (0 : ℝ) ≤ T := by linarith
  have hpi : 3 * (2 * (l ^ 2 * T)) ≤ π * auxDef_4828 l T * l ^ 7 := by
    have := Real.pi_gt_three
    have h0 : 0 ≤ 2 * (l ^ 2 * T) := by positivity
    nlinarith
  have aux_sym_1930 : (0 : ℝ) ≤ auxDef_4828 l T := by positivity
  have t1 : 5 * ((2 * T : ℕ) : ℝ) * (60 * auxDef_4828 l T * exp (-(3 * l ^ 2 * T))) ≤
      exp (3 * T - 3 * (l ^ 2 * T)) := by
    push_cast
    calc 5 * (2 * (T : ℝ)) * (60 * auxDef_4828 l T * exp (-(3 * l ^ 2 * T)))
        ≤ 5 * (2 * T) * (60 * (3 * T) * exp (-(3 * l ^ 2 * T))) := by gcongr
      _ = 1800 * T * T * exp (-(3 * l ^ 2 * T)) := by ring
      _ ≤ exp T * exp T * exp T * exp (-(3 * l ^ 2 * T)) := by gcongr
      _ = exp (3 * T - 3 * (l ^ 2 * T)) := by simp only [← Real.exp_add]; ring_nf
  have t2 : 5 * ((2 * T : ℕ) : ℝ) * (30 * auxDef_8000 p N T l w *
      exp (-π * auxDef_4828 l T * l ^ 7)) ≤ exp (304 * T - 6 * (l ^ 2 * T)) := by
    push_cast
    have h_step_1006 : (300 : ℝ) ≤ exp T := by linarith
    have he : exp (-π * auxDef_4828 l T * l ^ 7) ≤ exp (-(6 * (l ^ 2 * T))) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc 5 * (2 * (T : ℝ)) * (30 * auxDef_8000 p N T l w * exp (-π * auxDef_4828 l T * l ^ 7))
        = 300 * T * auxDef_8000 p N T l w * exp (-π * auxDef_4828 l T * l ^ 7) := by ring
      _ ≤ exp T * exp T * exp (302 * T) * exp (-(6 * (l ^ 2 * T))) := by gcongr
      _ = exp (304 * T - 6 * (l ^ 2 * T)) := by simp only [← Real.exp_add]; ring_nf
  have aux_sym_9222 : 4 * auxDef_8000 p N T l w * exp (-l ^ 2) ^ (2 * T) ≤
      exp (303 * T - 2 * (l ^ 2 * T)) := by
    have h4 : (4 : ℝ) ≤ exp T := by linarith
    calc 4 * auxDef_8000 p N T l w * exp (-l ^ 2) ^ (2 * T)
        ≤ exp T * exp (302 * T) * exp (-l ^ 2) ^ (2 * T) := by gcongr
      _ = exp (303 * T - 2 * (l ^ 2 * T)) := by
        rw [← Real.exp_nat_mul]; simp only [← Real.exp_add]; push_cast; ring_nf
  have e1 : exp (3 * T - 3 * (l ^ 2 * T)) ≤ exp (304 * T - 2 * (l ^ 2 * T)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have e2 : exp (304 * T - 6 * (l ^ 2 * T)) ≤ exp (304 * T - 2 * (l ^ 2 * T)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have aux_sym_7858 : exp (303 * T - 2 * (l ^ 2 * T)) ≤ exp (304 * T - 2 * (l ^ 2 * T)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h3 : (3 : ℝ) ≤ exp T := by linarith
  unfold expDef_65
  calc 5 * ((2 * T : ℕ) : ℝ) * (60 * auxDef_4828 l T * exp (-(3 * l ^ 2 * T)) +
        30 * auxDef_8000 p N T l w * exp (-π * auxDef_4828 l T * l ^ 7)) +
        4 * auxDef_8000 p N T l w * exp (-l ^ 2) ^ (2 * T)
      ≤ 3 * exp (304 * T - 2 * (l ^ 2 * T)) := by rw [mul_add]; linarith
    _ ≤ exp T * exp (304 * T - 2 * (l ^ 2 * T)) := by gcongr
    _ = exp (305 * T - 2 * (l ^ 2 * T)) := by rw [← Real.exp_add]; ring_nf
    _ ≤ exp (-(3 / 2 * (l ^ 2 * T))) := Real.exp_le_exp.mpr (by nlinarith)

private theorem aux_lem_22177 : expDef_9 := by
  intro p N T l w hp hl hw hwl aux_sym_7039 h_step_10141 h_step_18917 h_step_16365
  obtain ⟨h_step_8487, h_step_54347⟩ := aux_le_lem_6101 hl h_step_10141
  have h_step_39840 := exp_le_lem_164 aux_sym_7039 h_step_18917
  have h_step_17229 : 0 < l := by linarith
  have aux_sym_9278 : (3 : ℝ) ≤ T := by nlinarith
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  obtain ⟨hn3, -⟩ := aux_le_lem_1886 (by linarith : (1 : ℝ) ≤ l) aux_sym_9278
  have aux_sym_4200 : 3 * exp (l / 50) ≤ exp (l ^ 2) := by
    have h3 : (3 : ℝ) ≤ exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    calc 3 * exp (l / 50) ≤ exp 2 * exp (l / 50) := by gcongr
      _ = exp (2 + l / 50) := (Real.exp_add _ _).symm
      _ ≤ exp (l ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
  refine ⟨?_, ?_, ?_⟩
  · have hn : (0 : ℝ) < auxDef_4828 l T := by unfold auxDef_4828; positivity
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hn (by linarith)
  · rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [Real.add_one_le_exp (l ^ 2)])
  · intro k hk
    have hE := exp_le_lem_254 hl hw hwl aux_sym_7039 h_step_16365 h_step_10141
    have h_step_4308 : 0 ≤ expDef_65 p N T l w := by
      unfold expDef_65 auxDef_8000; positivity
    have h_step_33949 : k ≤ T := hk.le
    have hfac : (k.factorial : ℝ) ≤ exp (T * (l / 50)) := by
      have h1 : k.factorial ≤ T ^ T := le_trans (Nat.factorial_le_pow k)
        (le_trans (Nat.pow_le_pow_left h_step_33949 k) (Nat.pow_le_pow_right (by omega) h_step_33949))
      calc (k.factorial : ℝ) ≤ (T : ℝ) ^ T := by exact_mod_cast h1
        _ ≤ exp (l / 50) ^ T := by gcongr
        _ = exp (T * (l / 50)) := by rw [← Real.exp_nat_mul]
    have h_step_32163 : (0 : ℝ) < 8 * l := by positivity
    have hσ : exp (-(T : ℝ)) ≤ ((8 * l) ^ (-(12 * l * l ^ 7))) ^ 2 := by
      rw [Real.rpow_def_of_pos h_step_32163, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have aux_sym_5417 : Real.log (8 * l) ≤ 8 * l := by
        linarith [Real.log_le_sub_one_of_pos h_step_32163]
      have h_step_21241 : 0 ≤ 12 * l * l ^ 7 := by positivity
      have hm : Real.log (8 * l) * (12 * l * l ^ 7) ≤ 8 * l * (12 * l * l ^ 7) := by gcongr
      have e : 8 * l * (12 * l * l ^ 7) = 96 * l ^ 9 := by ring
      push_cast
      nlinarith
    have hR : exp (-(l ^ 2 + l)) ≤ expDef_11 p T l := by
      unfold expDef_11
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
      rw [le_div_iff₀ (by positivity)]
      have h2 : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have aux_sym_9572 : (T : ℝ) + 1 ≤ exp 1 * exp (l / 50) := by
        nlinarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ l / 50)]
      calc exp (-(l ^ 2 + l)) * (p * (T + 1) * exp (l / 100))
          ≤ exp (-(l ^ 2 + l)) * (exp (l / 100) * (exp 1 * exp (l / 50)) * exp (l / 100)) := by
            gcongr
        _ = exp (-l ^ 2 + (1 + l / 25 - l)) := by simp only [← Real.exp_add]; ring_nf
        _ ≤ exp (-l ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
    have h_step_52766 : exp (-((l ^ 2 + l) * T)) ≤ expDef_11 p T l ^ k := by
      have aux_sym_1386 : exp (-(l ^ 2 + l)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      calc exp (-((l ^ 2 + l) * T)) = exp (-(l ^ 2 + l)) ^ T := by
            rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ exp (-(l ^ 2 + l)) ^ k := pow_le_pow_of_le_one (by positivity) aux_sym_1386 h_step_33949
        _ ≤ expDef_11 p T l ^ k := by gcongr
    have hpos : 0 < ((8 * l) ^ (-(12 * l * l ^ 7))) ^ 2 * expDef_11 p T l ^ k :=
      lt_of_lt_of_le (by positivity) (mul_le_mul hσ h_step_52766 (by positivity) (by positivity))
    rw [div_lt_iff₀ hpos]
    have key : T * (l / 50) - 3 / 2 * (l ^ 2 * T) < -(l ^ 2 * T / 10) - T - (l ^ 2 + l) * T := by
      have h : 0 < 2 / 5 * l ^ 2 - 51 / 50 * l - 1 := by nlinarith
      nlinarith [mul_pos h aux_sym_4786]
    calc (k.factorial : ℝ) * expDef_65 p N T l w
        ≤ exp (T * (l / 50)) * exp (-(3 / 2 * (l ^ 2 * T))) :=
          mul_le_mul hfac hE h_step_4308 (by positivity)
      _ = exp (T * (l / 50) - 3 / 2 * (l ^ 2 * T)) := by rw [← Real.exp_add]; ring_nf
      _ < exp (-(l ^ 2 * T / 10) - T - (l ^ 2 + l) * T) := Real.exp_lt_exp.mpr key
      _ = exp (-(l ^ 2 * T / 10)) * (exp (-(T : ℝ)) * exp (-((l ^ 2 + l) * T))) := by
          simp only [← Real.exp_add]; ring_nf
      _ ≤ exp (-(l ^ 2 * T / 10)) * (((8 * l) ^ (-(12 * l * l ^ 7))) ^ 2 * expDef_11 p T l ^ k) := by
          gcongr

end AuxNs2353

theorem aux_lem_2705 : AuxNs2353 :=
  aux_lem_16264 aux_lem_11457 aux_lem_27531
    aux_lem_1416 aux_lem_9398 aux_lem_10664 aux_lem_28624
    aux_lem_31223 aux_lem_13983 aux_lem_28710 aux_lem_11109
    AuxNs2353.aux_lem_22177 aux_lem_6840 aux_lem_7409

end AuxNs3019.AuxNs6114
