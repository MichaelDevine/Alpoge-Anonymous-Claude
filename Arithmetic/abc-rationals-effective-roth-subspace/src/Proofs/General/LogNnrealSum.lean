import Proofs.Metric.ZmodDistLog
import Proofs.Matrix.MatrixDistLog
import Proofs.Metric.ZmodDistExp3

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4781.AuxNs3552

open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4781.AuxNs6801

def nnrealSumDef : Prop :=
  ∀ {A : aux_sym_279} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → auxDef_3536} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : AuxNs6612 Z α γ y ρ k N H π') {d : AuxNs273 A} {n : ℕ}
        (S : AuxNs2854 d n) (b C : ℕ) (J t : ℝ) (a : σ × Fin n → ℝ≥0) (e p m : ℝ) (s : ℤ × ℤ),
    CardStruct S b J t → LogStruct7 n b C S.aux_sym_9884 J t → 0 < n → α ≠ γ → (∀ δ, Loc (Z δ))
        → A.AuxNs1526 y →
        AuxNs4748 S Z a y e p m →
    ∑ x, (a x : ℝ) ≤ t ^ 3 → aux_sym_437 (fun j => a (α, j)) (fun j => a (γ, j)) →
    0 < k ∧ (k : ℝ) ≤ t ^ 9 → (H : ℝ) ≤ t ^ 10 → (ρ : ℝ) ≤ t ^ (b + 16) →
    d.D y ≤ J ^ (5 / 4 : ℝ) → F.AuxNs331 s → ht s ≤ J ^ (3 / 2 : ℝ) →
    F.logDef_41 S ≤ J ^ (3 / 2 : ℝ) ∧ d.D (F.aux_decl_154 s) ≤ J ^ 2 ∧
        ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) ∧
      AuxNs4748 S (auxDef_9074 Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.aux_decl_154 s) (e + 1 + S.lam *
          √(n / k))
          (p - π') (m + J ^ 5)

private lemma aux_eq_lem_5406 {J : ℝ} (aux_sym_5952 : 0 ≤ J) (j : ℕ) :
    J ^ ((j : ℝ) / 20) = (J ^ (1 / 20 : ℝ)) ^ j := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_5952]
  ring_nf

private lemma aux_le_lem_8173 {k D c P L u : ℝ} (hu : 20 ≤ u) (aux_sym_6142 : 0 ≤ k) (hk : k ≤ u)
    (hD : D ≤ u ^ 25) (hc : c ≤ u) (hP0 : 0 ≤ P) (hP : P ≤ u ^ 2) (h_step_14704 : 0 ≤ L)
    (hL : L ≤ 2 * u * u ^ 2) : k * D + c * P ^ 2 * L ≤ u ^ 30 := by
  have h1 : k * D ≤ u ^ 26 := calc
    k * D ≤ k * u ^ 25 := by gcongr
    _ ≤ u * u ^ 25 := by gcongr
    _ = u ^ 26 := by ring
  have h2 : c * P ^ 2 * L ≤ 2 * u ^ 8 := calc
    c * P ^ 2 * L ≤ u * (u ^ 2) ^ 2 * (2 * u * u ^ 2) := by gcongr
    _ = 2 * u ^ 8 := by ring
  have h3 : 3 * u ^ 29 ≤ u ^ 30 := by rw [pow_succ' u 29]; gcongr; linarith
  have h4 : u ^ 26 ≤ u ^ 29 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h5 : u ^ 8 ≤ u ^ 29 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

private lemma aux_lem_11434 {T P h u : ℝ} (hu : 20 ≤ u) (hT : T ≤ u ^ 30) (hP0 : 0 ≤ P)
    (hP : P ≤ u ^ 2) (hh : h ≤ u ^ 30) : T + P ^ 2 * h ≤ u ^ 40 := by
  have h1 : P ^ 2 * h ≤ u ^ 34 := calc
    P ^ 2 * h ≤ P ^ 2 * u ^ 30 := by gcongr
    _ ≤ (u ^ 2) ^ 2 * u ^ 30 := by gcongr
    _ = u ^ 34 := by ring
  have h2 : 2 * u ^ 39 ≤ u ^ 40 := by rw [pow_succ' u 39]; gcongr; linarith
  have h3 : u ^ 30 ≤ u ^ 39 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h4 : u ^ 34 ≤ u ^ 39 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

private lemma aux_le_lem_9341 {k P T η u : ℝ} (hu : 20 ≤ u) (hk : k ≤ u) (hP0 : 0 ≤ P)
    (hP : P ≤ u ^ 2) (hT : T ≤ u ^ 30) (hη : η = (u ^ 40)⁻¹) :
    4 * P * T / η + 2 * (k + 1) * (2 * u ^ 30) ≤ u ^ 100 := by
  have hu0 : 0 ≤ u := by linarith
  have h1 : 4 * P * T / η ≤ 4 * u ^ 72 := by
    rw [hη, div_inv_eq_mul]
    calc 4 * P * T * u ^ 40 ≤ 4 * P * u ^ 30 * u ^ 40 := by gcongr
      _ ≤ 4 * u ^ 2 * u ^ 30 * u ^ 40 := by gcongr
      _ = 4 * u ^ 72 := by ring
  have h2 : 2 * (k + 1) * (2 * u ^ 30) ≤ 8 * u ^ 31 := calc
    2 * (k + 1) * (2 * u ^ 30) ≤ (4 * u) * (2 * u ^ 30) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 8 * u ^ 31 := by ring
  have h3 : 12 * u ^ 99 ≤ u ^ 100 := by rw [pow_succ' u 99]; gcongr; linarith
  have h4 : u ^ 72 ≤ u ^ 99 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h5 : u ^ 31 ≤ u ^ 99 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

private lemma aux_le_lem_2929 {k e r μ lam n : ℝ} (hk : 1 ≤ k) (hr : r ≤ 1) (aux_sym_6910 : 0 ≤ lam)
    (hμ : 2 * μ ≤ lam ^ 2 * n) : (k * e + √r) / k + √(2 * μ / k) ≤ e + 1 + lam * √(n / k) := by
  have aux_sym_6142 : 0 < k := by linarith
  have h1 : (k * e + √r) / k ≤ e + 1 := by
    rw [div_le_iff₀ aux_sym_6142]
    nlinarith [Real.sqrt_le_one.mpr hr]
  have h2 : √(2 * μ / k) ≤ lam * √(n / k) := calc
    √(2 * μ / k) ≤ √(lam ^ 2 * (n / k)) := by rw [← mul_div_assoc]; gcongr
    _ = lam * √(n / k) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq aux_sym_6910]
  linarith

theorem aux_lem_10329 : nnrealSumDef := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S b C J t a e p m s hN hB hn hαγ hL hy hR ha hI hk hH hρ
    hD hs aux_sym_1270
  obtain ⟨aux_sym_6142, aux_sym_7550⟩ := hk
  have h_step_35628 : (0 : ℝ) ≤ J := by linarith [hB.fld_979]
  have h_step_32704 : (20 : ℝ) ≤ t := by linarith [hB.fld_2889.2.1, (n.cast_nonneg : (0 : ℝ) ≤ n)]
  have aux_sym_799 : (1 : ℝ) ≤ t := by linarith
  set u : ℝ := J ^ (1 / 20 : ℝ)
  have hu0 : 0 ≤ u := Real.rpow_nonneg h_step_35628 _
  have aux_sym_5406 (j : ℕ) : J ^ ((j : ℝ) / 20) = u ^ j := aux_eq_lem_5406 h_step_35628 j
  have h_step_8379 : J = u ^ 20 := by rw [← aux_sym_5406]; norm_num
  have h_step_34892 : (t ^ (b + 30)) ^ 10 ≤ (u ^ 2) ^ 10 := by
    rw [← pow_mul, ← pow_mul, mul_comm, ← h_step_8379]; exact hB.fld_2533
  have aux_sym_8993 : t ^ (b + 30) ≤ u ^ 2 :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h_step_34892
  have htu : t ^ 25 ≤ u := by
    refine (pow_le_pow_iff_left₀ (by positivity) hu0 (by norm_num : (20 : ℕ) ≠ 0)).mp ?_
    calc (t ^ 25) ^ 20 ≤ (t ^ (b + 30)) ^ 10 := by
          rw [← pow_mul, ←
              pow_mul]; exact pow_le_pow_right₀ aux_sym_799 (by linarith [hB.fld_1177])
      _ ≤ (u ^ 2) ^ 10 := h_step_34892
      _ = u ^ 20 := by ring
  have h_step_36891 (j : ℕ) (hj : j ≤ 25) : t ^ j ≤ u := (pow_le_pow_right₀ aux_sym_799 hj).trans htu
  have h_step_45897 : (20 : ℝ) ≤ u := by linarith [h_step_36891 1 le_add_self, pow_one t]
  have aux_sym_5952 : u ≤ J := by rw [h_step_8379]; exact le_self_pow₀ (by linarith) (by norm_num)
  have hku : (k : ℝ) ≤ u := aux_sym_7550.trans (h_step_36891 9 (by norm_num))
  have h_step_43642 : (H : ℝ) ≤ u := hH.trans (h_step_36891 10 (by norm_num))
  have h_step_34656 : (k : ℝ) * ρ ≤ u ^ 2 := calc
    (k : ℝ) * ρ ≤ t ^ 9 * t ^ (b + 16) := by gcongr
    _ ≤ t ^ (b + 30) := by rw [← pow_add]; exact pow_le_pow_right₀ aux_sym_799 (by omega)
    _ ≤ u ^ 2 := aux_sym_8993
  have h32 : J ^ (3 / 2 : ℝ) = u ^ 30 := by rw [← aux_sym_5406]; norm_num
  have hts' : ht s ≤ u ^ 30 := h32 ▸ aux_sym_1270
  have h_step_25190 : F.logDef_41 S ≤ u ^ 30 := by
    refine aux_le_lem_8173 h_step_45897 (by positivity) hku ?_ (hN.aux_sym_9884.trans (h_step_36891 2 (by norm_num)))
      (by positivity) h_step_34656 (by exact_mod_cast Real.log_natCast_nonneg (2 * H * (k * ρ))) ?_
    · exact hD.trans (by rw [← aux_sym_5406]; norm_num)
    · exact (Real.log_le_self (by positivity)).trans (by gcongr)
  refine ⟨h32 ▸ h_step_25190, ?_, ?_, ?_⟩
  ·
    rw [show J ^ 2 = u ^ 40 by rw [h_step_8379]; ring]
    exact (aux_lem_3292 F S s hy hs).2.2.2.trans (aux_lem_11434 h_step_45897 h_step_25190 (by positivity) h_step_34656 hts')
  · rw [show J ^ (1 / 10 : ℝ) = u ^ 2 by rw [← aux_sym_5406]; norm_num]
    exact_mod_cast h_step_34656
  have h_step_15087 : u ^ 200 ≤ S.fld_1468 :=
      by rw [show u ^ 200 = J ^ 10 by rw [h_step_8379]; ring]; exact hN.fld_1468
  have h_step_31074 : 20 * u ≤ u ^ 200 := calc
    20 * u ≤ u * u := by gcongr
    _ = u ^ 2 := (sq u).symm
    _ ≤ u ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hp : 2 * k + 8 ≤ S.fld_1468 ∧ 2 * H < S.fld_1468 := by
    constructor
    · exact_mod_cast (show ((2 * k + 8 : ℕ) : ℝ) ≤ S.fld_1468 by push_cast; linarith)
    · exact_mod_cast (show ((2 * H : ℕ) : ℝ) < S.fld_1468 by push_cast; linarith)
  have hT : ht s + Real.log (H + 1) ≤ 2 * u ^ 30 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < H + 1 by positivity)
    have : u ≤ u ^ 30 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hη : S.η = (u ^ 40)⁻¹ := by rw [hN.η, h_step_8379, inv_pow, ← pow_mul]
  refine aux_lem_9148 S _ _ _ _ _ _ _ _ _
    (aux_lem_23504 F S s a e p m _ hn hαγ hL hy hR hI aux_sym_6142 hp hs hT).1 ?_ le_rfl ?_
  ·
    refine aux_le_lem_2929 (Nat.one_le_cast.mpr aux_sym_6142) ?_ S.lam.coe_nonneg ?_
    · rw [hη, ← div_eq_mul_inv, div_le_one (by positivity)]
      have : 4 * u ^ 2 ≤ u ^ 3 := by rw [pow_succ' u 2]; gcongr; linarith
      have : u ^ 3 ≤ u ^ 40 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    · have hcb := (hN.aux_sym_3088 k _ (hku.trans aux_sym_5952) (by positivity)
        (ha.trans ((h_step_36891 3 (by norm_num)).trans aux_sym_5952))).2
      have h_step_42243 := (aux_lem_29910 n S.κ _ _ S.fld_2906 hI).2
      obtain ⟨-, hκκ', -, hκ'⟩ := hN.aux_sym_406
      have aux_sym_1930 : (0 : ℝ) ≤ n := n.cast_nonneg
      have : (n : ℝ) * (S.lam : ℝ) ^ 2 / (2 * t ^ 2) ≤ n * (S.lam : ℝ) ^ 2 / 800 := by
        gcongr; nlinarith
      have : (n : ℝ) * S.κ ≤ n * (2 / 5 * (S.lam : ℝ) ^ 2) := by gcongr; linarith
      linarith [mul_nonneg aux_sym_1930 (sq_nonneg (S.lam : ℝ))]
  ·
    rw [show J ^ 5 = u ^ 100 by rw [h_step_8379]; ring]
    linarith [aux_le_lem_9341 h_step_45897 hku (by positivity) h_step_34656 h_step_25190 hη]

end aux_sym_4781.AuxNs3552
