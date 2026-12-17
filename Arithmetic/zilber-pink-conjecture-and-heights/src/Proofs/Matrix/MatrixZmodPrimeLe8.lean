module

public import Proofs.Metric.ZmodDistLog13
public import Proofs.Matrix.MatrixDetLogNeZero2
public import Proofs.Matrix.MatrixZmodPrimeLe7
public import Proofs.Metric.ZmodPrimeDist32
public import Proofs.Measure.MeasureIntegralPrimeEq5
public import Proofs.Measure.MeasureDistExpLe6
public import Proofs.Metric.DistLogNnrealLe24
public import Proofs.Metric.ZmodPrimeDist31

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033
variable (w : AuxNs1686) {ω : AuxNs26} {n : ℕ} {T aux_sym_1872 lo hi h_step_47293 τ h_step_25573 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ℤ) (c : Fin k → ℤ) (D : aux_sym_10033.AuxStruct29 w.A.M k)

private theorem dist_le_lem_205 {T aux_sym_1872 lo : ℝ} (hT : 100 ≤ T) (aux_sym_4053 : 100 ≤ aux_sym_1872) (hlo : 1 ≤ lo)
    (h_step_32769 : lo ≤ aux_sym_1872) {Γ : Type} {Y : aux_sym_1797 → Γ} (hY : Loc Y) (hH : aux_sym_4249.aux_sym_1256.H Y ≤ 2 * T) :
    ∃ x' : w.A.M.F, w.A.AuxNs1526 x' ∧ AuxNs2652 x' (auxDef_4286 aux_sym_1872 T) ∧
      dist x' (lo.toNNReal • aux_sym_9505 w.A.toAuxStruct53 Y) ≤ 3 ∧ w.d.D x' ≤ 2000 * aux_sym_1872 * (2 * T + 1) ∧
      aux_sym_2804 x' ≤ aux_sym_1872 * √(2 * T) + 3 ∧ ∀ P, dist (w.A.auxDef_6224 P x') (lo.toNNReal • aux_sym_9505 (w.A.res P) Y) ≤ 3 := by
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have aux_sym_4074 : √(2 * T) ^ 2 = 2 * T := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ √(2 * T) := Real.sqrt_nonneg _
  have hσ : (1 : ℝ) ≤ √(2 * T) := by nlinarith
  have h_step_47210 : aux_sym_4249.aux_sym_1256.H Y ≤ √(2 * T) ^ 2 := by rw [aux_sym_4074]; exact hH
  have h_step_26673 : 0 < √(2 * T) * lo := by positivity
  have aux_sym_5417 : Real.log (√(2 * T) * lo) ≤ √(2 * T) * lo - 1 := Real.log_le_sub_one_of_pos h_step_26673
  have hceil : aux_sym_1872 ^ 2 * T ^ 2 ≤ (auxDef_4286 aux_sym_1872 T : ℝ) := Nat.le_ceil _
  have hR₀ : lo * 20 * √(2 * T) * (1 + Real.log (√(2 * T) * lo)) + 3 ≤ (auxDef_4286 aux_sym_1872 T : ℝ) := by
    have h1 : lo * 20 * √(2 * T) * (1 + Real.log (√(2 * T) * lo)) ≤ lo * 20 * √(2 * T) * (√(2 * T) * lo) := by
      apply mul_le_mul_of_nonneg_left (by linarith)
      positivity
    have h2 : lo * 20 * √(2 * T) * (√(2 * T) * lo) = 40 * lo ^ 2 * T := by nlinarith
    have h3 : lo ^ 2 ≤ aux_sym_1872 ^ 2 := by nlinarith
    have h4 : 40 * aux_sym_1872 ^ 2 * T + 3 ≤ aux_sym_1872 ^ 2 * T ^ 2 := by
      have h_step_23329 : 40 * T + 1 ≤ T ^ 2 := by nlinarith
      have aux_sym_4104 : 3 ≤ aux_sym_1872 ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left h_step_23329 (sq_nonneg aux_sym_1872)
      nlinarith
    nlinarith
  obtain ⟨y, hyf, hyI, h_step_27721, h_step_33282, h_step_49800⟩ :=
    dist_le_of_log_lem_2 (A := w.A) (d := w.d) w.aux_sym_8186 hY hσ h_step_47210 hlo hR₀
  have h_step_54627 : (lo.toNNReal : ℝ) = lo := Real.coe_toNNReal _ (by linarith)
  refine ⟨y, hyf, hyI, h_step_33282, ?_, ?_, h_step_49800⟩
  · have h_step_53037 : √(2 * T) + 1 ≤ 2 * T := by nlinarith
    have : lo * √(2 * T) + lo + 1 ≤ aux_sym_1872 * (2 * T + 1) := by nlinarith
    nlinarith
  · have hn : aux_sym_2804 (lo.toNNReal • aux_sym_9505 w.A.toAuxStruct53 Y) ≤ aux_sym_1872 * √(2 * T) := by
      rw [aux_sym_10020.aux_eq_lem_14871, h_step_54627]
      have hF : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 Y) ^ 2 = aux_sym_4249.aux_sym_1256.H Y := aux_eq_lem_12804 hY
      have hF0 : 0 ≤ aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 Y) := aux_sym_10020.aux_sym_6881 _
      have hFs : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 Y) ≤ √(2 * T) := by
        rw [← Real.sqrt_sq hF0]
        exact Real.sqrt_le_sqrt (by rw [hF]; exact hH)
      exact mul_le_mul h_step_32769 hFs hF0 (by linarith)
    have h_step_35581 := dist_triangle y (lo.toNNReal • aux_sym_9505 w.A.toAuxStruct53 Y) 0
    simp only [aux_sym_2804] at h_step_35581 hn ⊢
    linarith

private theorem aux_lem_32000 {m : ℕ} (aux_sym_9049 : aux_sym_10033.AuxStruct29 w.A.M m) (cs : Fin m → ℤ) (hg : ∀ v, aux_sym_9049.g v = aux_sym_3825 (cs v))
    (hfin : ∀ v, w.A.AuxNs1526 (aux_sym_9049.z v)) {T : ℝ} (aux_sym_5417 : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) :
    ∃ E : aux_sym_279.AuxNs3693 w.A m, E.toAuxStruct29 = aux_sym_9049 ∧ (∀ v, E.aux_sym_9587 v = !![1, -cs v; 0, 1]) ∧ 1 ≤ E.H ∧
      Real.log E.H ≤ T ^ 2 := by
  classical
  let aux_sym_9587 : Fin m → Matrix (Fin 2) (Fin 2) ℤ := fun v => !![1, -cs v; 0, 1]
  let aux_sym_5258 : ℕ := Finset.univ.sup (fun v => (cs v).natAbs) + 1
  refine ⟨aux_sym_279.AuxNs3693.mk aux_sym_9049 aux_sym_9587 ?_ ?_ hfin aux_sym_5258 ?_, rfl, fun v => rfl, ?_, ?_⟩
  · intro v
    rw [hg v]
    ext i l
    fin_cases i <;> fin_cases l <;> simp [aux_sym_9587, aux_sym_3825, aux_sym_9362]
  · intro v
    simp [aux_sym_9587, Matrix.det_fin_two]
  · intro v
    unfold aux_sym_109
    refine Finset.sup_le fun q _ => ?_
    obtain ⟨i, l⟩ := q
    have aux_sym_6589 : (cs v).natAbs ≤ Finset.univ.sup (fun v => (cs v).natAbs) :=
      Finset.le_sup (f := fun v => (cs v).natAbs) (Finset.mem_univ v)
    fin_cases i <;> fin_cases l <;> simp [aux_sym_9587] <;> omega
  · simp [aux_sym_5258]
  · show Real.log ((Finset.univ.sup (fun v => (cs v).natAbs) + 1 : ℕ) : ℝ) ≤ T ^ 2
    rcases (Finset.univ : Finset (Fin m)).eq_empty_or_nonempty with h0 | aux_sym_8036
    · rw [h0, Finset.sup_empty]
      simp only [bot_eq_zero', zero_add, Nat.cast_one, Real.log_one]
      positivity
    · obtain ⟨v, -, aux_sym_6589⟩ := Finset.exists_mem_eq_sup _ aux_sym_8036 (fun v => (cs v).natAbs)
      rw [aux_sym_6589]
      have h1 : ((((cs v).natAbs + 1 : ℕ)) : ℝ) = 1 + |(cs v : ℝ)| := by
        push_cast
        rw [Nat.cast_natAbs, Int.cast_abs]
        ring
      rw [h1]
      exact aux_sym_5417 v

private theorem le_of_log_lem_26 {m k : ℕ} (E : aux_sym_279.AuxNs3693 w.A m) (hm : m ≤ k + 1) {R B T : ℝ} {ω : AuxNs26}
    (hT : 100 ≤ T) (hR1 : 1 ≤ R) (h_step_37551 : ∀ v, (E.R v : ℝ) ≤ R) (h_step_38058 : ∀ v, w.d.D (E.z v) ≤ B + 2000 * R * (2 * T + 1))
    (hB : 0 ≤ B) (hH : 1 ≤ E.H) (h_step_39491 : Real.log E.H ≤ T ^ 2)
    (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ) : 2 * logSumDef_7 w.d E / ω.Λ ≤ 1 / 4 := by
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = R + B + T + 100 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((k : ℝ) + 2) * Y := ⟨_, rfl⟩
  rw [← hY, ← hX] at hΛ
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_step_2988 : 100 ≤ Y := by linarith
  have hYX : Y ≤ X := by rw [hX]; exact le_mul_of_one_le_left (by linarith) (by linarith)
  have h_step_21262 : 100 ≤ X := by linarith
  have h_step_24650 : 0 < X := by linarith
  have hm' : (m : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hm
  have h_step_723 : (k : ℝ) + 1 ≤ X := by
    calc (k : ℝ) + 1 ≤ (k : ℝ) + 2 := by linarith
      _ ≤ ((k : ℝ) + 2) * Y := le_mul_of_one_le_right (by linarith) (by linarith)
      _ = X := hX.symm
  have h_step_47087 : (0 : ℝ) ≤ E.aux_sym_5734 := Nat.cast_nonneg _
  have h_step_43252 : (E.aux_sym_5734 : ℝ) = ∑ v, (E.R v : ℝ) := by
    simp [aux_sym_10033.AuxStruct29.aux_sym_5734]
  have h_step_10213 : (E.aux_sym_5734 : ℝ) ≤ X := by
    calc (E.aux_sym_5734 : ℝ) = ∑ v, (E.R v : ℝ) := h_step_43252
      _ ≤ ∑ _v : Fin m, R := Finset.sum_le_sum fun v _ => h_step_37551 v
      _ = m * R := by simp
      _ ≤ ((k : ℝ) + 1) * Y := mul_le_mul hm' (by linarith) (by linarith) (by linarith)
      _ ≤ ((k : ℝ) + 2) * Y := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = X := hX.symm
  have hc0 : 0 ≤ B + 2000 * R * (2 * T + 1) := by positivity
  have h_step_44954 : B + 2000 * R * (2 * T + 1) ≤ Y ^ 4 := by
    have hTY : 2 * T + 1 ≤ 3 * Y := by linarith
    have h1 : 2000 * R * (2 * T + 1) ≤ 2000 * Y * (3 * Y) :=
      mul_le_mul (by linarith) hTY (by linarith) (by positivity)
    have h3 : (10000 : ℝ) ≤ Y ^ 2 := by
      calc (10000 : ℝ) = 100 ^ 2 := by norm_num
        _ ≤ Y ^ 2 := pow_le_pow_left₀ (by norm_num) h_step_2988 2
    have h_step_16517 : Y ≤ Y ^ 2 := by rw [_root_.sq]; exact le_mul_of_one_le_left (by linarith) (by linarith)
    have h5 : 10000 * Y ^ 2 ≤ Y ^ 4 := by
      have h2 : Y ^ 4 = Y ^ 2 * Y ^ 2 := by ring
      rw [h2]; exact mul_le_mul_of_nonneg_right h3 (by positivity)
    have aux_sym_10106 : 2000 * Y * (3 * Y) = 6000 * Y ^ 2 := by ring
    linarith
  have h_step_4946 : ∑ v, w.d.D (E.z v) ≤ X ^ 5 := by
    calc ∑ v, w.d.D (E.z v) ≤ ∑ _v : Fin m, (B + 2000 * R * (2 * T + 1)) :=
          Finset.sum_le_sum fun v _ => h_step_38058 v
      _ = m * (B + 2000 * R * (2 * T + 1)) := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ X * Y ^ 4 := mul_le_mul (hm'.trans h_step_723) h_step_44954 hc0 (by linarith)
      _ ≤ X * X ^ 4 := by gcongr
      _ = X ^ 5 := by ring
  have h_step_26865 : 100 * X ≤ X ^ 2 := by rw [_root_.sq]; exact mul_le_mul_of_nonneg_right h_step_21262 h_step_24650.le
  have h_step_37051 : 2000 * (E.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * E.H * E.aux_sym_5734) ≤ 2000 * (E.aux_sym_5734 : ℝ) ^ 2 * (2 * X ^ 2) := by
    rcases Nat.eq_zero_or_pos E.aux_sym_5734 with h0 | hpos
    · simp [h0]
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h1 : (1 : ℝ) ≤ E.aux_sym_5734 := by exact_mod_cast hpos
      have h_step_47210 : (1 : ℝ) ≤ E.H := by exact_mod_cast hH
      rw [Real.log_mul (ne_of_gt (by positivity)) (ne_of_gt (by linarith)),
        Real.log_mul (by norm_num) (ne_of_gt (by linarith))]
      have aux_sym_1247 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      have lR := Real.log_le_sub_one_of_pos (show (0 : ℝ) < E.aux_sym_5734 by linarith)
      have aux_sym_10464 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      linarith
  have hinner : ∑ v, w.d.D (E.z v) + 2000 * (E.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * E.H * E.aux_sym_5734) ≤ X ^ 6 := by
    have h_step_2260 : (E.aux_sym_5734 : ℝ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ h_step_47087 h_step_10213 2
    have h4 : 2000 * (E.aux_sym_5734 : ℝ) ^ 2 * (2 * X ^ 2) ≤ 4000 * X ^ 4 := by
      calc 2000 * (E.aux_sym_5734 : ℝ) ^ 2 * (2 * X ^ 2) = 4000 * ((E.aux_sym_5734 : ℝ) ^ 2 * X ^ 2) := by ring
        _ ≤ 4000 * (X ^ 2 * X ^ 2) := by gcongr
        _ = 4000 * X ^ 4 := by ring
    have aux_sym_10106 : X ^ 5 + 4000 * X ^ 4 ≤ X ^ 6 := by
      have h7 : X + 4000 ≤ X ^ 2 := by linarith
      calc X ^ 5 + 4000 * X ^ 4 = X ^ 4 * (X + 4000) := by ring
        _ ≤ X ^ 4 * X ^ 2 := mul_le_mul_of_nonneg_left h7 (by positivity)
        _ = X ^ 6 := by ring
    linarith
  have h_step_36500 : logSumDef_7 w.d E ≤ 2 * X ^ 7 := by
    unfold logSumDef_7
    calc 2 * (E.aux_sym_5734 : ℝ) * (∑ v, w.d.D (E.z v) + 2000 * (E.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * E.H * E.aux_sym_5734))
        ≤ 2 * (E.aux_sym_5734 : ℝ) * X ^ 6 := by gcongr
      _ ≤ 2 * X * X ^ 6 := by gcongr
      _ = 2 * X ^ 7 := by ring
  have h_step_16472 : 0 < X ^ 80 := by positivity
  have h_step_53572 : 0 < ω.Λ := lt_of_lt_of_le h_step_16472 hΛ
  rw [div_le_iff₀ h_step_53572]
  have h_step_8553 : 16 ≤ X ^ 73 := by
    calc (16 : ℝ) ≤ X := by linarith
      _ = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ 73 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_step_22240 : 0 ≤ X ^ 7 := by positivity
  have h_step_17156 : X ^ 7 * 16 ≤ X ^ 80 := by
    calc X ^ 7 * 16 ≤ X ^ 7 * X ^ 73 := mul_le_mul_of_nonneg_left h_step_8553 h_step_22240
      _ = X ^ 80 := by ring
  linarith

attribute [-instance] aux_sym_4249.AuxNs1028.instFactPrimeValNat_proofs aux_sym_4249.AuxNs1028.instNeZeroNatHPowValPrime_proofs

theorem dist_card_le_of_zmod_lem_5 (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, AuxNs5949 n (b α))
    (aux_sym_4053 : 100 ≤ aux_sym_1872) (aux_sym_6184 : ∀ α m μ, (b α m μ : ℝ) ≤ aux_sym_1872) (he₁ : e₁ ≤ aux_sym_1872)
    (aux_sym_1093 : aux_sym_1872 ^ 2 * T ^ 2 + 1 ≤ R) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < h_step_47293)
    (aux_sym_9839 : ∀ P ∈ ω.S, h_step_47293 ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (aux_sym_3898 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ aux_sym_1872) (hV : ∀ α, Loc (V α))
    (aux_sym_1020 : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs1163 τ E V)
    (hτ : 0 ≤ τ) (aux_sym_8195 : τ ≤ h_step_25573) (aux_sym_959 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * h_step_25573 ≤ 1 / 2)
    (hc : Function.Injective c) (aux_sym_5417 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (aux_sym_10702 : ω.AuxNs6603 ε fun P => Function.Injective fun v => (c v : ZMod P))
    (hg : ∀ v, D.g v = aux_sym_3825 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.AuxNs1526 (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (aux_sym_9320 : ∀ v, ω.AuxNs6603 ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs1163 τ E V →
      dist (w.A.auxDef_6224 P (D.z v)) (w.aux_decl_413 P n b (zmodDef_11 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ)
    {N : ℕ} [NeZero N] {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [Fintype h_step_39495] (X : aux_sym_1797 → ZMod N) (T₀ : aux_sym_1797 → h_step_41925) (T₁ : aux_sym_1797 → h_step_39495)
    (h_step_1663 : AuxNs2909 fun ω => (X ω, T₀ ω, T₁ ω)) (hN : (N : ℝ) ≤ Real.exp T)
    (h_step_44881 : (Fintype.card h_step_41925 : ℝ) ≤ Real.exp T) (h_step_49748 : (Fintype.card h_step_39495 : ℝ) ≤ Real.exp T) (h_step_39105 : V none = aux_sym_1850 X)
    (h_step_47763 : ∀ a, auxDef_10189 (V (some (.inl a))) T₀) (hV₁ : ∀ b', auxDef_10189 (V (some (.inr b'))) T₁) (v' : ℤ) (h_step_29539 : Real.log (1 + |(v' : ℝ)|) ≤ T ^ 2)
    (hv' : ω.AuxNs6603 ε fun P => ∀ v, (c v : ZMod P) ≠ (v' : ZMod P))
    (h_step_3873 : aux_sym_297 (fun ω => aux_sym_1850 (aux_sym_76 X (fun ω => v' * V (some (.inr j)) ω)) ω ≠ aux_sym_1850 X ω + v' * V (some (.inr j)) ω) ≤ h_step_25573) :
    ∃ x' : w.A.M.F, w.A.AuxNs1526 x' ∧ AuxNs2652 x' (auxDef_4286 aux_sym_1872 T) ∧
      dist x' (lo.toNNReal • aux_sym_9505 w.A.toAuxStruct53
        (fun ω => (aux_sym_76 X (fun ω => v' * V (some (.inr j)) ω) ω, T₀ ω))) ≤ 3 ∧
      aux_sym_2804 x' ^ 2 ≤ aux_sym_6032 aux_sym_1872 T h_step_25573 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ∧
      ∀ aux_sym_4569 : aux_sym_10033.AuxStruct29 w.A.M (k + 1), (∀ v : Fin k, aux_sym_4569.g v.castSucc = D.g v) →
        (∀ v : Fin k, aux_sym_4569.z v.castSucc = D.z v) → (∀ v : Fin k, aux_sym_4569.R v.castSucc = D.R v) →
        aux_sym_4569.g (Fin.last k) = aux_sym_3825 v' → aux_sym_4569.z (Fin.last k) = x' → aux_sym_4569.R (Fin.last k) = auxDef_4286 aux_sym_1872 T →
        2 * k * lo * (integralNnrealFinsetDef_3 n (b none) + nnrealSumDef_11 n (fun a : σ₀ => b (some (.inl a)))) -
            aux_sym_6032 aux_sym_1872 T h_step_25573 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤
          aux_sym_2804 (aux_sym_4569.aux_sym_228.aux_sym_347 (0, 1)) ^ 2 - aux_sym_2804 (D.aux_sym_228.aux_sym_347 (0, 1)) ^ 2 := by
  classical
  generalize h_step_6856 : ((k : ℝ) + 2) * (R + B + T + 100) = h_step_54834 at hΛ
  set Y : aux_sym_1797 → ZMod N × h_step_41925 := fun ω => (aux_sym_76 X (fun ω => v' * V (some (.inr j)) ω) ω, T₀ ω) with h_step_47949
  obtain ⟨h_step_36842, h_step_6141⟩ := ZmodPrimeNs9.le_of_zmod_exp_lem (by linarith only [hT]) X T₀ T₁ h_step_1663
    (fun ω => v' * V (some (.inr j)) ω) ((hV _).comp fun t => v' * t) hN h_step_44881
  obtain ⟨x', h_step_24562, h_step_34491, h_step_8333, h_step_20797, h_step_55498, h_step_17775⟩ :=
    dist_le_lem_205 w hT aux_sym_4053 hlo (hlh.trans hhi) h_step_36842 h_step_6141
  have h_step_45680 : (5 : ℝ) ≤ (k : ℝ) + 2 := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith only [this]
  have aux_sym_3785 : ε < 1 := by
    by_contra h
    rw [not_lt] at h
    have := mul_le_mul h_step_45680 h (by norm_num) (by linarith only [h_step_45680])
    linarith only [this, hε]
  have he₀ : 0 ≤ e₁ := by
    obtain ⟨P, hP, hQ⟩ := AuxNs26.AuxNs6603.exists ω (aux_sym_9320 ⟨0, by omega⟩) aux_sym_3785
    obtain ⟨E, hE⟩ := aux_sym_1020 P hP
    exact dist_nonneg.trans (hQ E hE)
  have h_step_14260 : aux_sym_2804 x' ^ 2 ≤ aux_sym_6032 aux_sym_1872 T h_step_25573 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    have h_step_53037 : √(2 * T) ≤ T := by
      rw [Real.sqrt_le_left (by linarith only [hT])]; nlinarith only [hT]
    have hA1 : 1 ≤ aux_sym_1872 * T := by nlinarith only [hT, aux_sym_4053]
    have h1 : aux_sym_2804 x' ≤ aux_sym_1872 * T + 3 := by
      have := mul_le_mul_of_nonneg_left h_step_53037 (by linarith only [aux_sym_4053] : (0 : ℝ) ≤ aux_sym_1872)
      linarith only [h_step_55498, this]
    have h2 : aux_sym_2804 x' ^ 2 ≤ (aux_sym_1872 * T + 3) ^ 2 := pow_le_pow_left₀ (aux_sym_6881 x') h1 2
    have hf : 0 ≤ aux_sym_2300 (8 * (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * h_step_25573) (3 * T ^ 2) := Real.sqrt_nonneg _
    have h_step_4333 : (9 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (3 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith only [this]
    have e1 : (aux_sym_1872 * T) ^ 2 ≤ cardDef_67 aux_sym_1872 T h_step_25573 (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
      unfold cardDef_67
      have aux_sym_10464 : (1 : ℝ) ≤ 10 ^ 4 * T ^ 2 := by nlinarith only [hT]
      have hkf : (1 : ℝ) ≤ 1 + (k : ℝ) ^ 2 * aux_sym_2300 (8 * (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * h_step_25573) (3 * T ^ 2) := by
        have := mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 2) hf
        linarith only [this]
      have h3 := one_le_mul_of_one_le_of_one_le aux_sym_10464 hkf
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ aux_sym_1872 ^ 2 * T ^ 2)
      have e : (aux_sym_1872 * T) ^ 2 = aux_sym_1872 ^ 2 * T ^ 2 * 1 := by ring
      rw [e]
      refine h4.trans (le_of_eq ?_)
      ring
    have e2 : 6 * (aux_sym_1872 * T) + 9 ≤ 100 * k ^ 2 * (e₁ + 3) * aux_sym_1872 * T := by
      have h5 := mul_le_mul h_step_4333 (by linarith only [he₀] : (3 : ℝ) ≤ e₁ + 3) (by norm_num) (by positivity)
      have aux_sym_10106 := mul_le_mul_of_nonneg_right h5 (by linarith only [hA1] : (0 : ℝ) ≤ aux_sym_1872 * T)
      have e : 100 * (k : ℝ) ^ 2 * (e₁ + 3) * aux_sym_1872 * T = 100 * ((k : ℝ) ^ 2 * (e₁ + 3) * (aux_sym_1872 * T)) := by ring
      rw [e]
      linarith only [aux_sym_10106, hA1]
    have h7 : 0 ≤ 10 * aux_sym_1872 ^ 2 * T := by positivity
    have aux_sym_7858 : (aux_sym_1872 * T + 3) ^ 2 = (aux_sym_1872 * T) ^ 2 + 6 * (aux_sym_1872 * T) + 9 := by ring
    unfold aux_sym_6032
    linarith only [h2, e1, e2, aux_sym_7858, h7]
  refine ⟨x', h_step_24562, h_step_34491, h_step_8333, h_step_14260, ?_⟩
  intro aux_sym_4569 h_step_13826 aux_sym_6080 h_step_37551 hgl h_step_8231 h_step_24145
  set aux_sym_6151 : Fin (k + 1) → ℤ := Fin.snoc (α := fun _ => ℤ) c v' with hcs'
  have h_step_27268 : ∀ v, aux_sym_4569.g v = aux_sym_3825 (aux_sym_6151 v) := fun v =>
    Fin.lastCases (by simp [hcs', hgl]) (fun v => by simp [hcs', h_step_13826, hg]) v
  have h_step_27853 : ∀ v, w.A.AuxNs1526 (aux_sym_4569.z v) := fun v =>
    Fin.lastCases (by simpa [h_step_8231] using h_step_24562) (fun v => by simpa [aux_sym_6080] using hfin v) v
  have h_step_9234 : ∀ v, Real.log (1 + |(aux_sym_6151 v : ℝ)|) ≤ T ^ 2 := fun v =>
    Fin.lastCases (by simpa [hcs'] using h_step_29539) (fun v => by simpa [hcs'] using aux_sym_5417 v) v
  have hB0 : 0 ≤ B := (AuxNs273.aux_sym_3481 w.d (hfin ⟨0, by omega⟩)).trans (hD _)
  have h_step_34827 : aux_sym_1872 ^ 2 ≤ aux_sym_1872 ^ 2 * T ^ 2 :=
    le_mul_of_one_le_right (by positivity) (by nlinarith)
  have h_step_11238 : aux_sym_1872 ≤ R := by nlinarith
  have hR1 : 1 ≤ R := by have : 0 ≤ aux_sym_1872 ^ 2 * T ^ 2 := by positivity
                         linarith
  have h_step_21695 : ∀ v, (aux_sym_4569.R v : ℝ) ≤ R := by
    intro v
    induction v using Fin.lastCases with
    | last =>
      rw [h_step_24145]
      have := Nat.ceil_lt_add_one (show 0 ≤ aux_sym_1872 ^ 2 * T ^ 2 by positivity)
      unfold auxDef_4286; linarith
    | cast v => rw [h_step_37551]; exact hR v
  have h_step_16664 : ∀ v, w.d.D (aux_sym_4569.z v) ≤ B + 2000 * R * (2 * T + 1) := by
    intro v
    induction v using Fin.lastCases with
    | last =>
      rw [h_step_8231]
      have : 2000 * aux_sym_1872 * (2 * T + 1) ≤ 2000 * R * (2 * T + 1) := by gcongr
      linarith
    | cast v =>
      rw [aux_sym_6080]
      have : 0 ≤ 2000 * R * (2 * T + 1) := by positivity
      linarith [hD v]
  obtain ⟨aux_sym_9184, h_step_54047, h_step_45404, h_step_34250, h_step_38060⟩ := aux_lem_32000 w aux_sym_4569 aux_sym_6151 h_step_27268 h_step_27853 h_step_9234
  obtain ⟨aux_sym_5432, h_step_4308, h_step_44349, -, -⟩ := aux_lem_32000 w D c hg hfin aux_sym_5417
  have h_step_36500 := le_of_log_lem_26 w aux_sym_9184 le_rfl hT hR1 (fun v => by rw [← h_step_54047] at h_step_21695; exact h_step_21695 v)
    (fun v => by rw [← h_step_54047] at h_step_16664; exact h_step_16664 v) hB0 h_step_34250 h_step_38060 (h_step_6856 ▸ hΛ)
  have hct := finset_ne_zero_lem_10 w.aux_sym_8186 ω aux_sym_9184
  have h_step_16753 := (finset_ne_zero_lem_10 w.aux_sym_8186 ω aux_sym_5432).1
  have M2 := AuxNs26.mem_of_finset_lem_74 ω Finset.univ (fun _ => ε) (fun v P => ∀ E : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs1163 τ E V →
      dist (w.A.auxDef_6224 P (D.z v)) (w.aux_decl_413 P n b (zmodDef_11 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n))))
        ≤ e₁) (fun v _ => aux_sym_9320 v)
  have h_step_23338 := AuxNs26.AuxNs6603.aux_decl_400 ω (AuxNs26.AuxNs6603.aux_decl_400 ω (AuxNs26.AuxNs6603.aux_decl_400 ω aux_sym_10702 M2) hv') hct.2
  obtain ⟨P, hP, ⟨⟨hPc, h_step_26430⟩, h_step_31703⟩, h_step_49600⟩ := AuxNs26.AuxNs6603.exists ω h_step_23338 (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hs : ε + (k : ℝ) * ε + ε = ((k : ℝ) + 2) * ε := by ring
    linarith only [h_step_36500, hε, hs])
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h_step_29464 : ∀ u : ℤ, ((u : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) = aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ) ((u : ZMod P) : OnePoint (ZMod P)) :=
    fun u => (ZmodPrimeNs6.zmod_eq_of_prime_lem P u).symm
  have h_step_50732 : Function.Injective (ZmodPrimeNs6.auxDef_5004 P c) := fun a a' h => by
    simp only [ZmodPrimeNs6.auxDef_5004, h_step_29464] at h
    exact hPc (OnePoint.coe_injective ((aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ)).injective h))
  have h_step_4395 : ∀ u, ZmodPrimeNs6.auxDef_5004 P c u ≠ ((v' : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) := fun u h => by
    simp only [ZmodPrimeNs6.auxDef_5004, h_step_29464] at h
    exact h_step_31703 u (OnePoint.coe_injective ((aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ)).injective h))
  have h_step_54139 : Function.Injective (ZmodPrimeNs9.auxDef_571 P c v') := by
    intro a a' h
    induction a using Fin.lastCases with
    | last =>
      induction a' using Fin.lastCases with
      | last => rfl
      | cast u' =>
        simp only [ZmodPrimeNs9.auxDef_571, Fin.lastCases_last, Fin.lastCases_castSucc] at h; exact absurd h.symm (h_step_4395 u')
    | cast u =>
      induction a' using Fin.lastCases with
      | last =>
        simp only [ZmodPrimeNs9.auxDef_571, Fin.lastCases_last, Fin.lastCases_castSucc] at h; exact absurd h (h_step_4395 u)
      | cast u' => simp only [ZmodPrimeNs9.auxDef_571, Fin.lastCases_castSucc] at h; rw [h_step_50732 h]
  have h_step_8161 : ∀ v, ZmodPrimeNs9.auxDef_571 P c v' v = ((aux_sym_6151 v : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) := by
    intro v
    induction v using Fin.lastCases with
    | last => simp [ZmodPrimeNs9.auxDef_571, hcs']
    | cast u => simp [ZmodPrimeNs9.auxDef_571, hcs', ZmodPrimeNs6.auxDef_5004]
  have h_step_33076 : ∀ v, aux_sym_4479 (aux_sym_9184.aux_sym_9587 v) (aux_sym_10033.aux_sym_283 (ZmodPrimeNs9.auxDef_571 P c v' v)) = 0 := by
    intro v
    rw [h_step_8161, h_step_45404]
    simp [aux_sym_4479, aux_sym_10033.aux_sym_283]
  have h_step_41655 : ∀ v, aux_sym_4479 (aux_sym_5432.aux_sym_9587 v) (aux_sym_10033.aux_sym_283 (ZmodPrimeNs6.auxDef_5004 P c v)) = 0 := by
    intro v
    rw [h_step_44349]
    simp [aux_sym_4479, aux_sym_10033.aux_sym_283, ZmodPrimeNs6.auxDef_5004]
  obtain ⟨E, hE⟩ := aux_sym_1020 P hP
  refine ZmodPrimeNs9.card_option_le_of_zmod_lem_5 w j b V c D P hP v' hT (hn P hP) hcard hb aux_sym_4053 aux_sym_6184 he₁ hsupp aux_sym_9839 hint hk
    aux_sym_3898 hlo hlh hhi hV ⟨E, hE⟩ hτ aux_sym_8195 aux_sym_959 he₀ hPc h_step_31703 (fun v => h_step_26430 v (Finset.mem_univ v)) X T₀ T₁ h_step_1663 hN
    h_step_44881 h_step_49748 h_step_39105 h_step_47763 hV₁ h_step_3873 x' (h_step_17775 P) aux_sym_4569 aux_sym_6080 h_step_8231 ?_ ?_
  · intro z hz
    have h := h_step_49600 (ZmodPrimeNs9.auxDef_571 P c v') h_step_54139 h_step_33076 z (fun v => by rw [hz v, ← h_step_54047]) OnePoint.infty (0, 1)
      (by simp)
    simpa only [aux_sym_10033.AuxStruct29.h, h_step_54047] using h
  · intro z hz
    have h := h_step_16753 P (ZmodPrimeNs6.auxDef_5004 P c) h_step_50732 h_step_41655 z (fun v => by rw [hz v, ← h_step_4308]) OnePoint.infty (0, 1)
      (by simp)
    simpa only [aux_sym_10033.AuxStruct29.h, h_step_4308] using h

end aux_sym_9833
