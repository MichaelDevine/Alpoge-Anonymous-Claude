module
public import Proofs.Metric.DistLogNnreal11
public import Proofs.ZMod.Zmod5
public import Proofs.Metric.DistSqrtNnrealLe2
public import Proofs.Metric.ZmodDistLog12
public import Proofs.Metric.DistNnrealFinsetEq7
public import Proofs.Metric.ZmodDistLog14
public import Proofs.Metric.ZmodDistLogLe22
public import Proofs.ZMod.ZmodLogNnrealLe4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020

theorem AuxNs1182.card_le_of_finset_lem_75 {Y : Type} [MetricSpace Y] [aux_sym_10020 Y] [AuxNs355 Y] {κ : Type} (s : Finset κ) (a v' M : Y)
    (u : κ → Y) {γ e : ℝ} (hu : ∀ k ∈ s, γ - e ≤ aux_sym_6129 a (u k)) (hM : aux_sym_4518 s u ⊞₂ v' = M) :
    s.card * (γ - e) ≤ (aux_sym_2804 a ^ 2 + aux_sym_2804 M ^ 2) / 2 - aux_sym_6129 a v' := by
  have h1 : ∑ k ∈ s, (γ - e) ≤ ∑ k ∈ s, aux_sym_6129 a (u k) := Finset.sum_le_sum hu
  have h2 := sum_lem_175 a s u
  have h3 := aux_lem_27896 a (aux_sym_4518 s u) v'
  rw [hM] at h3
  have h4 : aux_sym_6129 a M ≤ (aux_sym_2804 a ^ 2 + aux_sym_2804 M ^ 2) / 2 := by
    have := dist_lem a M
    nlinarith [sq_nonneg (dist a M)]
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  linarith

theorem AuxNs1182.of_nnreal_lem_475 {Y : Type} [MulAction ↥auxDef_4947 Y] [MetricSpace Y] [aux_sym_10020 Y] [AuxNs355 Y] [IsIsometricSMul ↥auxDef_4947 Y]
    [SMulCommClass ↥auxDef_4947 ℝ≥0 Y] {Γ : Type} {Z : aux_sym_1797 → Γ} {x y : Y} (hx : aux_sym_1256.aux_sym_34 Z x)
    (hy : aux_sym_1256.aux_sym_34 Z y) : aux_sym_1256.aux_sym_34 Z (x ⊞₂ y) := fun g hg => by rw [aux_sym_5795, hx g hg, hy g hg]

theorem AuxNs1182.of_nnreal_lem_273 {Y : Type} [MulAction ↥auxDef_4947 Y] [MetricSpace Y] [aux_sym_10020 Y] [AuxNs355 Y] [IsIsometricSMul ↥auxDef_4947 Y]
    [SMulCommClass ↥auxDef_4947 ℝ≥0 Y] {Γ : Type} {Z : aux_sym_1797 → Γ} {x : Y} (c : ℝ≥0) (hx : aux_sym_1256.aux_sym_34 Z x) :
    aux_sym_1256.aux_sym_34 Z (c • x) := fun g hg => by rw [smul_comm, hx g hg]

theorem AuxNs1182.of_nnreal_finset_lem_4 {Y : Type} [MulAction ↥auxDef_4947 Y] [MetricSpace Y] [aux_sym_10020 Y] [AuxNs355 Y] [IsIsometricSMul ↥auxDef_4947 Y]
    [SMulCommClass ↥auxDef_4947 ℝ≥0 Y] {Γ : Type} {Z : aux_sym_1797 → Γ} {ι : Type} (s : Finset ι) (u : ι → Y)
    (hu : ∀ i, aux_sym_1256.aux_sym_34 Z (u i)) : aux_sym_1256.aux_sym_34 Z (aux_sym_4518 s u) := fun g hg => by
  rw [eq_of_finset_lem_52]; congr 1; funext i; exact hu i g hg

theorem AuxNs1182.eq_zero_of_finset_lem_37 {K : Type} [Field K] (W : AuxStruct53 K) {ι : Type} (s : Finset ι) (u : ι → W.M.F)
    (hu : ∀ i, (u i).aux_sym_181 = 0) : (aux_sym_4518 s u).aux_sym_181 = 0 := by
  unfold aux_sym_4518
  induction s.toList with
  | nil => simp [aux_sym_6440.aux_sym_8397]
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, aux_sym_6440.aux_eq_lem_2289, ih, hu, add_zero]

theorem AuxNs1182.aux_lem_22673 {Γ Δ : Type} {Y : aux_sym_1797 → Δ} {Z : aux_sym_1797 → Γ} (f : Γ → Δ) (h : ∀ ω, Y ω = f (Z ω)) : auxDef_10189 Y Z :=
  fun ω ω' e => by rw [h, h, e]

theorem AuxNs1182.card_sum_le_lem_63 {σ : Type} [Fintype σ] (n : ℕ) (hn : 1 ≤ n) {T aux_sym_7822 σ₀ aux_sym_5027 κ₁ κ₂ A B G F aux_sym_6713 : ℝ}
    (Lv aux_sym_7370 h_step_52082 : σ → ℝ) (s : σ → ℝ) (hT : 1 / 4 ≤ T) (h_step_759 : 0 ≤ aux_sym_7822) (hLP : aux_sym_7822 ≤ T) 
    (h_step_55136 : ∀ α, Lv α ≤ T) (hs0 : ∀ α, 0 ≤ s α) (hκ₁ : 0 ≤ κ₁) (h_step_36334 : 0 ≤ σ₀)
    (h_step_1004 : 0 ≤ aux_sym_5027) (hS2 : ∀ α, aux_sym_7370 α ≤ 4 * T) (h_step_19489 : ∀ α, h_step_52082 α ≤ κ₂) (h_step_55401 : ∀ α, |h_step_52082 α| ≤ 2 * T)
    (hA : A ^ 2 = ∑ α, (aux_sym_7370 α + (n : ℝ) ^ 2 * Lv α + 2 * n * h_step_52082 α + n * aux_sym_7822))
    (hB : B ≤ √((Fintype.card σ : ℝ) * T))
    (h_step_7283 : (n : ℝ) * (G - (√(Fintype.card σ : ℝ) * (σ₀ + n * aux_sym_5027) * B + A * (√(Fintype.card σ : ℝ) * aux_sym_5027))) ≤
      (A ^ 2 + ∑ α, ((n : ℝ) * aux_sym_7822 + (n : ℝ) ^ 2 * Lv α)) / 2 - F)
    (hF : ∑ α, (1 - s α) * (((n : ℝ) - 2) * aux_sym_7822 + (n : ℝ) ^ 2 * Lv α - 2 * n * κ₁) ≤ F) (hg : aux_sym_6713 ≤ G) :
    aux_sym_6713 ≤ ∑ α, s α * (aux_sym_7822 + n * Lv α) +
      (Fintype.card σ : ℝ) * (κ₂ + 2 * κ₁ + 4 * T / n + 10 * n * T * (σ₀ + aux_sym_5027)) := by
  set C : ℝ := (Fintype.card σ : ℝ) with h_step_29206
  have aux_sym_9176 : 0 ≤ C := by positivity
  have aux_sym_4786 : 0 ≤ T := by linarith
  have aux_sym_1930 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsum : (A ^ 2 + ∑ α, ((n : ℝ) * aux_sym_7822 + (n : ℝ) ^ 2 * Lv α)) / 2 -
      ∑ α, (1 - s α) * (((n : ℝ) - 2) * aux_sym_7822 + (n : ℝ) ^ 2 * Lv α - 2 * n * κ₁) ≤
      n * ∑ α, s α * (aux_sym_7822 + n * Lv α) + C * (n * κ₂ + 2 * n * κ₁ + 4 * T) := by
    rw [hA, ← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
    have hCK : n * ∑ α, s α * (aux_sym_7822 + n * Lv α) + C * (n * κ₂ + 2 * n * κ₁ + 4 * T) =
        ∑ α, ((n : ℝ) * (s α * (aux_sym_7822 + n * Lv α)) + (n * κ₂ + 2 * n * κ₁ + 4 * T)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hCK]
    refine Finset.sum_le_sum fun α _ => ?_
    have aux_sym_8526 : ((n : ℝ) * (s α * (aux_sym_7822 + n * Lv α)) + (n * κ₂ + 2 * n * κ₁ + 4 * T)) -
        ((aux_sym_7370 α + (n : ℝ) ^ 2 * Lv α + 2 * n * h_step_52082 α + n * aux_sym_7822 + (n * aux_sym_7822 + (n : ℝ) ^ 2 * Lv α)) / 2 -
          (1 - s α) * (((n : ℝ) - 2) * aux_sym_7822 + (n : ℝ) ^ 2 * Lv α - 2 * n * κ₁)) =
        2 * (T - aux_sym_7822) + 2 * (s α * aux_sym_7822) + n * (κ₂ - h_step_52082 α) + 2 * (n * s α * κ₁) + (2 * T - aux_sym_7370 α / 2) := by ring
    have p1 : 0 ≤ s α * aux_sym_7822 := mul_nonneg (hs0 α) h_step_759
    have p2 : 0 ≤ (n : ℝ) * (κ₂ - h_step_52082 α) := mul_nonneg aux_sym_1930.le (sub_nonneg.mpr (h_step_19489 α))
    have aux_sym_838 : 0 ≤ (n : ℝ) * s α * κ₁ := mul_nonneg (mul_nonneg aux_sym_1930.le (hs0 α)) hκ₁
    linarith [hS2 α]
  have key : G - (√C * (σ₀ + n * aux_sym_5027) * B + A * (√C * aux_sym_5027)) ≤ ∑ α, s α * (aux_sym_7822 + n * Lv α) +
      C * (κ₂ + 2 * κ₁ + 4 * T / n) := by
    rw [← mul_le_mul_iff_of_pos_left aux_sym_1930]
    have h : (n : ℝ) * (∑ α, s α * (aux_sym_7822 + n * Lv α) + C * (κ₂ + 2 * κ₁ + 4 * T / n)) =
        n * ∑ α, s α * (aux_sym_7822 + n * Lv α) + C * (n * κ₂ + 2 * n * κ₁ + 4 * T) := by
      field_simp
    rw [h]; linarith
  have h_step_590 : A ≤ (n + 3) * (√C * √T) := by
    have hA2 : A ^ 2 ≤ ((n + 3) * (√C * √T)) ^ 2 := by
      rw [hA, mul_pow, mul_pow, Real.sq_sqrt aux_sym_9176, Real.sq_sqrt aux_sym_4786]
      have hCK : ((n : ℝ) + 3) ^ 2 * (C * T) = ∑ _α : σ, ((n : ℝ) + 3) ^ 2 * T := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      rw [hCK]
      refine Finset.sum_le_sum fun α _ => ?_
      have aux_sym_8526 : ((n : ℝ) + 3) ^ 2 * T - (aux_sym_7370 α + (n : ℝ) ^ 2 * Lv α + 2 * n * h_step_52082 α + n * aux_sym_7822) =
          (4 * T - aux_sym_7370 α) + (n : ℝ) ^ 2 * (T - Lv α) + 2 * n * (2 * T - h_step_52082 α) + n * (T - aux_sym_7822) + n * T + 5 * T := by
        ring
      have p1 : 0 ≤ (n : ℝ) ^ 2 * (T - Lv α) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (h_step_55136 α))
      have p2 : 0 ≤ 2 * (n : ℝ) * (2 * T - h_step_52082 α) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr (abs_le.mp (h_step_55401 α)).2)
      have aux_sym_838 : 0 ≤ (n : ℝ) * (T - aux_sym_7822) := mul_nonneg aux_sym_1930.le (sub_nonneg.mpr hLP)
      have aux_sym_2364 : 0 ≤ (n : ℝ) * T := mul_nonneg aux_sym_1930.le aux_sym_4786
      linarith [hS2 α]
    have hb : 0 ≤ (n + 3) * (√C * √T) := by positivity
    nlinarith
  have hr : √T ≤ 2 * T := by
    have h12 : 1 / 2 ≤ √T := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith [Real.sq_sqrt aux_sym_4786]
  have aux_sym_6035 : 0 ≤ √C * (σ₀ + n * aux_sym_5027) := by positivity
  have he : √C * (σ₀ + n * aux_sym_5027) * B + A * (√C * aux_sym_5027) ≤ C * (10 * n * T * (σ₀ + aux_sym_5027)) := by
    have h1 : √C * (σ₀ + n * aux_sym_5027) * B ≤ √C * (σ₀ + n * aux_sym_5027) * (√C * √T) := by
      rw [← Real.sqrt_mul aux_sym_9176]; exact mul_le_mul_of_nonneg_left hB aux_sym_6035
    have h2 : A * (√C * aux_sym_5027) ≤ (n + 3) * (√C * √T) * (√C * aux_sym_5027) :=
      mul_le_mul_of_nonneg_right h_step_590 (by positivity)
    calc √C * (σ₀ + n * aux_sym_5027) * B + A * (√C * aux_sym_5027)
        ≤ √C * (σ₀ + n * aux_sym_5027) * (√C * √T) + (n + 3) * (√C * √T) * (√C * aux_sym_5027) := add_le_add h1 h2
      _ = (√C * √C) * √T * (σ₀ + (2 * n + 3) * aux_sym_5027) := by ring
      _ = C * √T * (σ₀ + (2 * n + 3) * aux_sym_5027) := by rw [Real.mul_self_sqrt aux_sym_9176]
      _ ≤ C * (2 * T) * (σ₀ + (2 * n + 3) * aux_sym_5027) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr aux_sym_9176) (by positivity)
      _ ≤ C * (10 * n * T * (σ₀ + aux_sym_5027)) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ aux_sym_9176
        have aux_sym_1323 : 0 ≤ T * σ₀ * ((n : ℝ) - 1) := mul_nonneg (mul_nonneg aux_sym_4786 h_step_36334) (sub_nonneg.mpr hn1)
        have aux_sym_1492 : 0 ≤ T * aux_sym_5027 * ((n : ℝ) - 1) := mul_nonneg (mul_nonneg aux_sym_4786 h_step_1004) (sub_nonneg.mpr hn1)
        have aux_sym_4257 : 0 ≤ T * σ₀ := mul_nonneg aux_sym_4786 h_step_36334
        nlinarith
  have hsplit : C * (κ₂ + 2 * κ₁ + 4 * T / n + 10 * n * T * (σ₀ + aux_sym_5027)) =
      C * (κ₂ + 2 * κ₁ + 4 * T / n) + C * (10 * n * T * (σ₀ + aux_sym_5027)) := by ring
  rw [hsplit]
  linarith

variable (w : AuxNs1686)

theorem log_nnreal_le_of_zmod_lem_3 {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (v α)]
    (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (aux_sym_1797 → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α))
    (hS0 : ∀ α X, AuxNs2909 X → (S α X).aux_sym_181 = 0) {X : ∀ α, aux_sym_1797 → ZMod (q α)} (hX : AuxNs2909 fun ω α => X α ω)
    (P : Nat.Primes) (aux_sym_2891 : σ → ℝ≥0) (hsi : ∀ α, aux_sym_2891 α ≤ 1) (n : ℕ) (hn : 1 ≤ n) {T τ σ₀ κ₁ κ₂ : ℝ}
    (hT : ∀ α, Real.log ((P : ℕ) * q α) ≤ T) (hτ : ∀ α, (P : ℝ) / Ω α ≤ τ) (h_step_38468 : τ ≤ 1 / 4)
    (hnorm : ∀ α, aux_sym_2804 (S α (X α)) ≤ 2 * √T)
    (hshift : ∀ α (Δ : Type) [Fintype Δ] (Z : aux_sym_1797 → Δ) (κ : Δ → ℤ), Indep (X α) Z → Loc Z →
      H Z ≤ n * Real.log P → (∀ c, 0 ≤ κ c ∧ κ c < P) →
      dist (S α (aux_sym_76 (X α) (κ ∘ Z)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 Z) (S α (X α) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 Z) ≤ σ₀)
    (hpos : ∀ α (Δ : Type) (Z : aux_sym_1797 → Δ), Loc Z → H Z ≤ T → -κ₁ ≤ aux_sym_6129 (S α (X α)) (aux_sym_9505 w.A.toAuxStruct53 Z))
    (h_step_19489 : ∀ α, aux_sym_6129 (S α (X α)) (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_211 (Ω α) (v α) (X α))) ≤ κ₂) :
    aux_sym_6129 (w.A.auxDef_6224 P (aux_sym_4518 Finset.univ (fun α => S α (X α)) ⊞₂
          (n : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (fun ω α => zmodDef_211 (Ω α) (v α) (X α) ω)))
             (aux_sym_4518 Finset.univ fun α => aux_sym_2891 α • aux_sym_9505 (w.A.res P)
               (aux_sym_352 (aux_sym_4713 (P : ℕ) (aux_sym_1850 (X α))) (zmodDef_211 (Ω α) (v α) (X α)))) ≤
      ∑ α, (aux_sym_2891 α : ℝ) * (Real.log P + n * Real.log (v α)) +
        Fintype.card σ * (κ₂ + 2 * κ₁ + 4 * T / n + 10 * n * T * (σ₀ + 2 * aux_sym_2300 (2 * τ) T)) := by
  classical
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α₀⟩⟩
  · simp [aux_sym_4518, Finset.univ_eq_empty]
  have hPz : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  obtain ⟨h_step_45997, hXI⟩ := aux_iff_lem_1763.mp hX
  obtain ⟨aux_sym_7418, h_step_29740, h_step_50407⟩ := aux_lem_9289 (Fin n → σ → ZMod (P : ℕ)) hX.1
  have h_step_16836 : Indep (fun ω α => X α ω) aux_sym_7418 := h_step_50407.symm
  have h_step_18808 : AuxNs2909 (aux_sym_352 (fun ω α => X α ω) aux_sym_7418) := aux_sym_3104.mpr ⟨hX, h_step_29740, h_step_16836⟩
  have hK : ∃ a : aux_sym_7243 P, a ≠ 0 ∧ a ≠ 1 := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (aux_sym_7243 P))
    exact ⟨a, fun h => ha (by simp [h]), fun h => ha (by simp [h])⟩
  have hP2 : (2 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.two_le
  have aux_sym_1386 : ∀ α, (1 : ℝ) ≤ (q α : ℝ) := fun α => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q α))
  have hv1 : ∀ α, (1 : ℝ) ≤ (v α : ℝ) := fun α => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (v α))
  have h_step_508 : ∀ α, (v α : ℝ) ≤ q α := by
    intro α
    have h_step_54887 : 1 ≤ Ω α := by
      rcases Nat.eq_zero_or_pos (Ω α) with h | h
      · exact absurd (by rw [hq α, h, zero_mul]) (NeZero.ne (q α))
      · exact h
    have : v α ≤ q α := by rw [hq α]; exact Nat.le_mul_of_pos_left _ h_step_54887
    exact_mod_cast this
  have hLP : Real.log P ≤ T :=
    le_trans (Real.log_le_log (by linarith) (by nlinarith [aux_sym_1386 α₀])) (hT α₀)
  have h_step_55136 : ∀ α, Real.log (v α) ≤ T := fun α =>
    le_trans (Real.log_le_log (by linarith [hv1 α]) (by nlinarith [h_step_508 α, hv1 α])) (hT α)
  have h_step_759 : 0 ≤ Real.log P := Real.log_nonneg (by linarith)
  have h_step_21833 : ∀ α, 0 ≤ Real.log (v α) := fun α => Real.log_nonneg (hv1 α)
  have h_step_42261 : 1 / 4 ≤ T := by
    have h2 : Real.log 2 ≤ Real.log ((P : ℕ) * q α₀) :=
      Real.log_le_log (by norm_num) (by nlinarith [aux_sym_1386 α₀])
    linarith [Real.log_two_gt_d9, hT α₀]
  have aux_sym_4786 : 0 ≤ T := by linarith
  have hLc : Loc (fun _ : aux_sym_1797 => ()) := (h_step_45997 α₀).1.comp (fun _ => ())
  have hκ₁ : 0 ≤ κ₁ := by
    have h := hpos α₀ Unit (fun _ => ()) hLc (by
      have := log_card_le_lem_38 (Γ := Unit) hLc
      simp at this; linarith)
    rw [aux_eq_zero_lem_579, aux_eq_zero_lem_235] at h; linarith
  have h_step_44803 : ∀ α, Indep (X α) aux_sym_7418 := fun α => h_step_16836.mono (fun _ _ h => congrFun h α) (fun _ _ h => h)
  have h_step_36334 : 0 ≤ σ₀ := by
    have h := hshift α₀ Unit (fun _ => ()) (fun _ => 0) ((h_step_44803 α₀).mono (fun _ _ h => h) (fun _ _ _ => rfl))
      hLc (by
        have := log_card_le_lem_38 (Γ := Unit) hLc
        simp at this; nlinarith [h_step_759])
      (fun _ => ⟨le_refl _, by exact_mod_cast P.2.pos⟩)
    exact le_trans dist_nonneg h
  set aux_sym_1042 : aux_sym_1797 → ∀ α, ZMod (q α) := fun ω α => X α ω with h_step_3983
  set y := aux_sym_4518 Finset.univ (fun α => S α (X α)) ⊞₂
    (n : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (fun ω α => zmodDef_211 (Ω α) (v α) (X α) ω) with h_step_11123
  have h_step_22745 : Loc (fun ω α => zmodDef_211 (Ω α) (v α) (X α) ω) :=
    Loc.aux_decl_151 fun α => (h_step_45997 α).1.comp (fun x : ZMod (q α) => (((x.val / Ω α : ℕ)) : ZMod (v α)))
  have h_step_2463 : aux_sym_1256.aux_sym_34 aux_sym_1042 y := by
    refine AuxNs1182.of_nnreal_lem_475 (AuxNs1182.of_nnreal_finset_lem_4 _ _ fun α => ?_) (AuxNs1182.of_nnreal_lem_273 _ ?_)
    · exact ((hS α).aux_sym_35 (h_step_45997 α)).mono (AuxNs1182.aux_lem_22673 (fun x => x α) fun _ => rfl)
    · exact (aux_sym_9660 h_step_22745).mono (AuxNs1182.aux_lem_22673 (fun x α => (((x α).val / Ω α : ℕ) : ZMod (v α))) fun _ => rfl)
  have hy0 : y.aux_sym_181 = 0 := by
    have hV0 : (aux_sym_9505 w.A.toAuxStruct53 (fun ω α => zmodDef_211 (Ω α) (v α) (X α) ω)).aux_sym_181 = 0 :=
      (w.A.toAuxStruct53.aux_eq_zero_lem_665 (aux_lem_15041 h_step_22745)).1
    rw [aux_sym_6440.aux_eq_lem_2289, aux_sym_6440.aux_sym_1080, AuxNs1182.eq_zero_of_finset_lem_37 w.A.toAuxStruct53 _ _ fun α => hS0 α _ (h_step_45997 α), hV0]
    simp
  set aux_sym_7739 := AuxNs1182.zmodNnrealDef_30 w Ω v S X aux_sym_7418 with h_step_26231
  have hreg : y ⊞₂ aux_sym_9505 w.A.toAuxStruct53 aux_sym_7418 = aux_sym_4518 Finset.univ aux_sym_7739 := AuxNs1182.aux_sym_2044 w hq S hS hS0 h_step_18808
  set ω := aux_sym_4518 Finset.univ aux_sym_7739 with h_step_8456
  set v0 := aux_sym_4518 Finset.univ fun α => aux_sym_2891 α • aux_sym_9505 (w.A.res P) (aux_sym_352 (aux_sym_4713 (P : ℕ) (aux_sym_1850 (X α))) (zmodDef_211 (Ω α) (v α) (X α)))
    with h_step_54819
  set aux_sym_5027 := 2 * aux_sym_2300 (2 * τ) T with h_step_1004
  set C : ℝ := (Fintype.card σ : ℝ) with h_step_29206
  set δ := √C * (σ₀ + n * aux_sym_5027) with h_step_52427
  have hγ : aux_sym_6129 (w.A.auxDef_6224 P y) v0 ≤ aux_sym_6129 (w.A.auxDef_6224 P ω) v0 := by
    have hr := aux_eq_lem_13357 P h_step_2463 hy0 h_step_16836 h_step_29740.1 1
    rw [one_smul, one_smul, hreg] at hr
    rw [hr, aux_sym_876 (w.A.auxDef_6224 P y ⊞₂ _), aux_sym_876 (w.A.auxDef_6224 P y)]
    have h1 := aux_lem_27896 v0 (w.A.auxDef_6224 P y) (aux_sym_9505 (w.A.res P) aux_sym_7418)
    have h2 : 0 ≤ aux_sym_6129 v0 (aux_sym_9505 (w.A.res P) aux_sym_7418) := by
      rw [aux_sym_876]
      refine le_trans ?_ (sum_lem_175 (aux_sym_9505 (w.A.res P) aux_sym_7418) Finset.univ _)
      refine Finset.sum_nonneg fun α _ => ?_
      rw [eq_of_nnreal_lem_359, (aux_sym_9780 (Z' := aux_sym_352 (aux_sym_4713 (P : ℕ) (aux_sym_1850 (X α))) (zmodDef_211 (Ω α) (v α) (X α))) (h_step_16836.symm.mono (fun _ _ h => h) (AuxNs1182.aux_lem_22673
        (fun x => Prod.mk ((((x α).val : ℕ) : ℤ) : ZMod (P : ℕ)) (((x α).val / Ω α : ℕ) : ZMod (v α))) fun _ => rfl))).2]
      simp
    linarith
  choose g hg using fun k : Fin n => eq_of_zmod_lem_179 hX h_step_16836 k
  set u : Fin n → (w.A.res P).M.F := fun k => aux_sym_4518 Finset.univ fun α =>
    aux_sym_2891 α • aux_sym_9505 (w.A.res P) (aux_sym_352 (zmodDef_287 (P : ℕ) n Ω v X aux_sym_7418 (.inl (k, α))) (zmodDef_287 (P : ℕ) n Ω v X aux_sym_7418 (.inr α)))
    with h_step_37092
  have aux_sym_4717 : ∀ k, dist (g k • ω) ω ≤ δ := fun k =>
    AuxNs1182.dist_finset_le_of_zmod_lem_3 w hq S hS hS0 P h_step_18808 hT hτ h_step_38468 hshift k (g k) (hg k)
  have h_step_11759 : aux_sym_2804 v0 ≤ √(C * T) := AuxNs1182.finset_card_le_of_zmod_lem_9 (w.A.res P) hK hq hX P aux_sym_2891 hsi hT
  have h_step_35548 : ∀ k, dist (g k • v0) (u k) ≤ √C * aux_sym_5027 := fun k =>
    AuxNs1182.dist_finset_le_of_zmod_lem_4 (w.A.res P) hK hq P h_step_18808 aux_sym_2891 hsi hT hτ h_step_38468 k (g k) (hg k)
  have hgn : ∀ k, aux_sym_2804 (g k • v0) = aux_sym_2804 v0 := fun k => by
    have h := aux_sym_5245 (g k) v0 v0
    rw [aux_sym_2604, aux_sym_2604] at h
    exact (sq_eq_sq₀ (aux_sym_6881 _) (aux_sym_6881 _)).mp h
  have aux_sym_6035 : 0 ≤ δ := le_trans dist_nonneg (aux_sym_4717 ⟨0, hn⟩)
  have hu : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      aux_sym_6129 (w.A.auxDef_6224 P ω) v0 - (δ * aux_sym_2804 v0 + aux_sym_2804 ω * (√C * aux_sym_5027)) ≤ aux_sym_6129 (w.A.auxDef_6224 P ω) (u k) := by
    intro k _
    have e1 : aux_sym_6129 (w.A.auxDef_6224 P ω) v0 = aux_sym_6129 (w.A.auxDef_6224 P (g k • ω)) (g k • v0) := by
      rw [aux_eq_lem_8263, aux_sym_5245]
    have e2 := dist_le_lem_5 (g k • v0) (w.A.auxDef_6224 P (g k • ω)) (w.A.auxDef_6224 P ω)
    have aux_sym_7858 : dist (w.A.auxDef_6224 P (g k • ω)) (w.A.auxDef_6224 P ω) ≤ δ := le_trans (w.dist_le_lem_162 P _ _) (aux_sym_4717 k)
    have aux_sym_755 := dist_le_lem_5 (w.A.auxDef_6224 P ω) (g k • v0) (u k)
    rw [aux_sym_279.aux_eq_lem_7953] at aux_sym_755
    rw [aux_sym_876 (g k • v0), aux_sym_876 (g k • v0), hgn] at e2
    have h5 : aux_sym_2804 v0 * dist (w.A.auxDef_6224 P (g k • ω)) (w.A.auxDef_6224 P ω) ≤ δ * aux_sym_2804 v0 := by
      rw [mul_comm δ]; exact mul_le_mul_of_nonneg_left aux_sym_7858 (aux_sym_6881 _)
    have aux_sym_10106 : aux_sym_2804 ω * dist (g k • v0) (u k) ≤ aux_sym_2804 ω * (√C * aux_sym_5027) :=
      mul_le_mul_of_nonneg_left (h_step_35548 k) (aux_sym_6881 _)
    linarith
  have hM := AuxNs1182.nnreal_finset_of_zmod_lem (w.A.res P) hK hq h_step_18808 aux_sym_2891 hsi
  have h_step_28705 := AuxNs1182.log_nnreal_of_zmod_lem (w.A.res P) hK hq (X := X) (P := (P : ℕ)) h_step_18808
  have hv' := AuxNs1182.log_nnreal_le_of_zmod_lem_4 w hq S hS hS0 P hn h_step_18808 aux_sym_2891 hsi hκ₁ hT hpos
  have h_step_50565 := AuxNs1182.log_finset_eq_of_zmod_lem w hq S hS hS0 h_step_18808
  have h_step_7283 := AuxNs1182.card_le_of_finset_lem_75 Finset.univ (w.A.auxDef_6224 P ω) _ _ u hu hM
  rw [Finset.card_univ, Fintype.card_fin, aux_sym_279.aux_eq_lem_7953, h_step_28705] at h_step_7283
  have aux_sym_9176 : 0 ≤ C := by positivity
  have aux_sym_1930 : (0 : ℝ) < n := by exact_mod_cast hn
  have h_step_9869 : 0 ≤ aux_sym_5027 := by rw [h_step_1004, aux_sym_2300]; positivity
  have h_step_24428 : aux_sym_2804 ω ^ 2 = ∑ α, (aux_sym_2804 (S α (X α)) ^ 2 + (n : ℝ) ^ 2 * Real.log (v α) +
      2 * n * aux_sym_6129 (S α (X α)) (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_211 (Ω α) (v α) (X α))) + n * Real.log P) := h_step_50565
  have hS2 : ∀ α, aux_sym_2804 (S α (X α)) ^ 2 ≤ 4 * T := fun α => by
    have h := pow_le_pow_left₀ (aux_sym_6881 (S α (X α))) (hnorm α) 2
    rwa [mul_pow, Real.sq_sqrt aux_sym_4786, show (2 : ℝ) ^ 2 = 4 by norm_num] at h
  have h_step_41594 : ∀ α, aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_211 (Ω α) (v α) (X α))) ≤ √T := fun α => by
    have hL : Loc (zmodDef_211 (Ω α) (v α) (X α)) :=
      (h_step_45997 α).1.comp (fun x : ZMod (q α) => (((x.val / Ω α : ℕ)) : ZMod (v α)))
    rw [← Real.sqrt_sq (aux_sym_6881 _), aux_eq_lem_12804 hL]
    refine Real.sqrt_le_sqrt (le_trans (log_card_le_lem_38 hL) ?_)
    rw [ZMod.card]; exact h_step_55136 α
  have h_step_52900 : ∀ α, |aux_sym_6129 (S α (X α)) (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_211 (Ω α) (v α) (X α)))| ≤ 2 * T := fun α => by
    refine le_trans (aux_le_lem_2748 _ _) ?_
    calc aux_sym_2804 (S α (X α)) * aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_211 (Ω α) (v α) (X α)))
        ≤ (2 * √T) * √T := mul_le_mul (hnorm α) (h_step_41594 α) (aux_sym_6881 _) (by positivity)
      _ = 2 * T := by rw [mul_assoc, Real.mul_self_sqrt aux_sym_4786]
  exact AuxNs1182.card_sum_le_lem_63 n hn (Lv := fun α => Real.log (v α)) (aux_sym_7370 := fun α => aux_sym_2804 (S α (X α)) ^ 2)
    (h_step_52082 := fun α => aux_sym_6129 (S α (X α)) (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_211 (Ω α) (v α) (X α)))) (s := fun α => (aux_sym_2891 α : ℝ))
    h_step_42261 h_step_759 hLP h_step_55136 (fun α => (aux_sym_2891 α).2) hκ₁ h_step_36334 h_step_9869 hS2 h_step_19489 h_step_52900 h_step_24428 h_step_11759 h_step_7283 hv' hγ

end aux_sym_9833
