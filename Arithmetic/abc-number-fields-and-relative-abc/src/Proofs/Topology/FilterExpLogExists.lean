import Proofs.Topology.ZmodPrimeFilter15

section

open Filter
open scoped NNReal
noncomputable section
namespace aux_sym_5167.E.AuxNs6720
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020
open aux_sym_5167.aux_sym_2357 (AuxNs34 aux_decl_268 aux_sym_5656)
open aux_sym_5167.E.AuxNs6906 (auxDef_12567 AuxNs331 AuxStruct127 auxDef_161)

namespace AuxNs2281

variable [K : AuxNs34] {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n : ℕ} {s : Sc} [aux_sym_2357.aux_sym_5701 (n : ℝ)]
  [aux_sym_2357.aux_sym_5701 ((10 : ℕ) : ℝ)] [aux_sym_2357.aux_sym_5701 C]

theorem aux_lem_303 (num : AuxNs6906.auxDef_11911) (zero : AuxNs6906.auxDef_3008) (succ : AuxNs6906.auxDef_12816)
    (small : AuxNs6906.auxDef_9060) (𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n 10 s) (hA : d.aux_decl_646 C)
    (adm : AuxNs331 n 6 s)
    (h_step_2388 : ∀ p, auxDef_12567 (𝒮 p)) {j : ℕ} (hj : j ≤ n) (V : aux_sym_1797 → ℤ) (hV : AuxNs2627 s n 10 V)
    (sz : ∀ ω, |(V ω : ℝ)| ≤ s.aux_decl_53 n 10 (ex n j)) :
    ∃ y, IsRat d y (aux_decl_268 s + 1) (s.lam ^ 256) ∧
        aux_sym_5167.aux_sym_2357.AuxNs1031 𝒮 (aux_sym_5656 s 6) (aux_sym_5656 s 6) y (fun p => (𝒮 p).T.G j) V := by
  have pos := aux_sym_5167.aux_sym_2357.eventually_iff_lem_15.1 aux_sym_5167.aux_sym_2357.eventually_lem_13 s adm.ok
  have e : ((s.aux_sym_9989 : ℝ≥0) : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith [pos.1, pos.2.1])
  have low : ∀ p, ∃ (D : AuxNs413 (𝒮 p).W) (L : AuxNs896 D (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.aux_sym_9989), ∀ j, (𝒮 p).T.G j =
      (L.G j).up n :=
    fun p => by rw [e]; exact h_step_2388 p
  choose D L link using low
  let T : AuxStruct127 6 𝒮 := ⟨D, L, fun p => (aux_lem_16527 (num adm p).2.2.1).some, link⟩
  have all : ∀ k j, k ≤ j → j ≤ n → auxDef_161 d T k j := fun k => by
    induction k with
    | zero => exact fun j _ hj => zero T hA adm j hj
    | succ k ih =>
      rintro (_ | j) hk hj
      · omega
      · exact succ T hA adm k j (by omega) hj (ih _ (by omega) hj) (ih _ (by omega) (by omega))
  exact small T hA adm j hj (all j j le_rfl hj) V hV sz

end AuxNs2281

theorem aux_lem_12289 : AuxNs2281 := by
  intro num zero succ small K A d C n s _ _ _ 𝒮 hA adm h_step_2388 j hj z hz hz'
  have facts := aux_sym_5167.aux_sym_2357.eventually_iff_lem_15.1 ((aux_sym_5167.aux_sym_2357.aux_sym_166 (n := n) hA (le_refl 10)).and
    ((aux_sym_5167.aux_sym_2357.eventually_le_lem_62 n (C₀ := 10) (by omega)).and
        ((aux_sym_5167.aux_sym_2357.eventually_le_lem_39 n (C₀ := 10) (by omega)).and
    ((aux_sym_5167.aux_sym_2357.eventually_le_lem_48 1 6 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))
        (by have := adm.exponent; omega)).and
    (aux_sym_5167.aux_sym_2357.eventually_lt_lem_7.and (aux_sym_5167.aux_sym_2357.eventually_le_lem_14 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))))))))
        s adm.ok
  obtain ⟨aux_sym_6778, aux_sym_1480, ⟨hΔ, -, hbase⟩, hti, ⟨pos, -⟩, aux_sym_5952⟩ := facts
  have hL := aux_lem_12322 (J := s.J) (z := z) (by linarith) (by linarith) 0
  have one : (1 : ℝ) ≤ s.aux_sym_363 n 10 := le_trans (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [one_le_pow₀ (n := 10) aux_sym_5952])) (one_le_pow₀ aux_sym_5952)) hbase
  have size : Real.exp z ≤ s.aux_decl_53 n 10 (ex n j) :=
    calc Real.exp z ≤ Real.exp ((30 : ℕ) * s.AuxNs4597 n 10) := Real.exp_le_exp.2 (by exact_mod_cast hz')
      _ = (s.aux_sym_363 n 10 : ℝ) ^ 30 := by rw [Real.exp_nat_mul, Sc.AuxNs4597, Real.exp_log (by linarith)]
      _ ≤ (s.aux_sym_363 n 10 : ℝ) ^ ex n j := pow_le_pow_right₀ one (by unfold ex; omega)
      _ ≤ _ := by exact_mod_cast Nat.le_add_right _ 2
  obtain ⟨y, hy, hl⟩ := AuxNs2281.aux_lem_303 num zero succ small 𝒮 hA adm h_step_2388 hj _ (aux_sym_1480 z _ hz hL)
    fun ω => (aux_lem_20220 (by linarith) 0 ω).trans size
  exact aux_sym_6778 𝒮 _ y _ z _ _ _ _ (fun p => ⟨((𝒮 p).T.aux_sym_10068 j hj).eqv, (𝒮 p).T.aux_sym_5971 j hj⟩) hz hL hy hl
    (by linarith [pos 6]) (by linarith)

end aux_sym_5167.E.AuxNs6720

end

end

noncomputable section
namespace aux_sym_5167.E.AuxNs6720
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020
open aux_sym_5167.aux_sym_2357 (AuxNs34 aux_decl_268 aux_sym_5656 AuxNs336)

private theorem aux_sym_6813 {R x u e r : ℝ} (hx : 1 ≤ x) (hu : 0 ≤ u) (he : e ≤ u) (hr : r ≤ R - 1) :
    e + r * ((5 * x - 4) * u + 4 * u) ≤ (5 * (R * x) - 4) * u := by
  have h₁ : r * (5 * x * u) ≤ (R - 1) * (5 * x * u) :=
    mul_le_mul_of_nonneg_right hr (mul_nonneg (by linarith) hu)
  nlinarith [mul_nonneg (sub_nonneg.2 hx) hu]

private theorem aux_sym_33 {R x L r : ℝ} (hx : 1 ≤ x) (hL : 0 ≤ L) (hr : r ≤ R - 1) :
    L + r * ((2 * x - 1) * L + L) ≤ (2 * (R * x) - 1) * L := by
  have h₁ : r * (2 * x * L) ≤ (R - 1) * (2 * x * L) :=
    mul_le_mul_of_nonneg_right hr (mul_nonneg (by linarith) hL)
  nlinarith [mul_nonneg (sub_nonneg.2 hx) hL]

private theorem log_le_lem_147 {J Δ : ℝ} (aux_sym_5952 : 1 ≤ J) (hΔ : 1 ≤ 30 * Δ) :
    2 * J ≤ 30 * Δ * (5 / 3) ^ ⌊2 * Real.log J + 3⌋₊ := by
  have aux_sym_5417 : 0 ≤ Real.log J := Real.log_nonneg aux_sym_5952
  have hN : 2 * Real.log J + 2 ≤ ⌊2 * Real.log J + 3⌋₊ := by
    linarith [Nat.lt_floor_add_one (2 * Real.log J + 3)]
  have aux_sym_8482 : Real.exp (1 / 2) ≤ 5 / 3 := by
    refine (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).1 ?_
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  have aux_sym_5406 : (1 : ℝ) ≤ (5 / 3) ^ ⌊2 * Real.log J + 3⌋₊ := one_le_pow₀ (by norm_num)
  calc 2 * J ≤ Real.exp 1 * J := by gcongr; linarith [Real.exp_one_gt_d9]
    _ = Real.exp (Real.log J + 1) := by rw [Real.exp_add, Real.exp_log (by linarith)]; ring
    _ ≤ Real.exp (⌊2 * Real.log J + 3⌋₊ * (1 / 2)) := by gcongr; linarith
    _ ≤ (5 / 3) ^ ⌊2 * Real.log J + 3⌋₊ := by rw [Real.exp_nat_mul]; gcongr
    _ ≤ 30 * Δ * (5 / 3) ^ ⌊2 * Real.log J + 3⌋₊ := le_mul_of_one_le_left (by positivity) hΔ

private theorem aux_lem_14300 [K : AuxNs34] {n : ℕ} [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)]
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 ((10 : ℕ) : ℝ)]
    {s : Sc} (hs : AuxNs34.AuxNs149 s) : 16 ≤ aux_decl_268 s ∧ aux_decl_268 s ≤ s.lam ∧ 20 ≤ s.AuxNs4597 n 10 ∧ 0 ≤ AuxNs336 s ∧
      AuxNs336 s ≤ s.lam ∧ s.lam ^ 219 + AuxNs336 s * (n * (s.AuxNs4597 n 10 + 1)) ≤ s.lam ^ 256 ∧
          (n : ℝ) ≤ s.lam ∧
      s.lam ^ 530 ≤ s.J := by
  have ht := aux_sym_5167.aux_sym_2357.eventually_iff_lem_15.1
      (aux_sym_5167.aux_sym_2357.aux_lem_1510 16 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))) s hs
  obtain ⟨aux_sym_4050, aux_sym_3877, -⟩ := aux_sym_5167.aux_sym_2357.eventually_iff_lem_15.1 aux_sym_5167.aux_sym_2357.eventually_lem_13 s hs
  obtain ⟨hΔ, h_step_16715, -⟩ := aux_sym_5167.aux_sym_2357.eventually_iff_lem_15.1
      (aux_sym_5167.aux_sym_2357.eventually_le_lem_39 n (C₀ := 10) (by norm_num)) s hs
  obtain ⟨σ₀, σ⟩ := aux_sym_5167.aux_sym_2357.eventually_iff_lem_15.1 aux_sym_5167.aux_sym_2357.eventually_le_lem_43 s hs
  change 0 ≤ AuxNs336 s at σ₀
  change AuxNs336 s ≤ s.lam at σ
  have hn := aux_sym_5167.aux_sym_2357.eventually_iff_lem_15.1 (aux_sym_5167.aux_sym_2357.aux_lem_28924 _ 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_315 n 10)
    (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))) s hs
  have hT := aux_sym_5167.aux_sym_2357.aux_le_lem_10615 n
  have hl : 2 ≤ s.lam := by linarith
  have h_step_43259 : (n : ℝ) * (s.AuxNs4597 n 10 + 1) ≤ s.lam := by
    refine le_trans ?_ hn
    push_cast at h_step_16715 ⊢
    rw [pow_one]
    have h₀ : (0 : ℝ) ≤ n := n.cast_nonneg
    nlinarith [mul_le_mul_of_nonneg_left h_step_16715 h₀]
  have h₂ : s.lam ^ 2 ≤ s.lam ^ 219 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h₃ : 2 * s.lam ^ 219 ≤ s.lam ^ 256 := by
    calc 2 * s.lam ^ 219 ≤ s.lam * s.lam ^ 219 := by gcongr
      _ = s.lam ^ 220 := by ring
      _ ≤ s.lam ^ 256 := pow_le_pow_right₀ (by linarith) (by norm_num)
  refine ⟨ht, aux_sym_3877, hΔ, σ₀, σ, ?_, by linarith [hs.1], hs.aux_sym_501 K.fld_299⟩
  have := mul_le_mul σ h_step_43259 (by positivity) (by linarith)
  nlinarith [sq s.lam]

private theorem aux_le_lem_1835 {J lam σ n i w h : ℝ} (hl : 2 ≤ lam) (aux_sym_5952 : lam ^ 530 ≤ J)
    (hσ : σ ≤ lam) (hn : n ≤ lam) (hi₀ : 0 ≤ i) (hi : i ≤ n) (hw₀ : 0 ≤ w) (hw : w ≤ 2 * J)
    (hh : h ≤ lam ^ 257) : σ * i * w + h ≤ J ^ 2 / 2 := by
  have aux_sym_6910 : 4 * lam ^ 258 ≤ J := by
    calc 4 * lam ^ 258 ≤ lam ^ 272 * lam ^ 258 := by
          gcongr
          calc (4 : ℝ) = 2 ^ 2 := by norm_num
            _ ≤ lam ^ 2 := by gcongr
            _ ≤ lam ^ 272 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = lam ^ 530 := by ring
      _ ≤ J := aux_sym_5952
  have h₁ : σ * i * w ≤ lam * lam * (2 * J) := by
    gcongr
    linarith
  have h₂ : 2 * lam ^ 2 ≤ lam ^ 258 := by
    calc 2 * lam ^ 2 ≤ lam ^ 256 * lam ^ 2 := by
          gcongr
          exact (show (2 : ℝ) ≤ lam ^ 1 by simpa using hl).trans
              (pow_le_pow_right₀ (by linarith) (by norm_num))
      _ = lam ^ 258 := by ring
  have h₃ : lam ^ 257 ≤ lam ^ 258 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h₄ : 0 ≤ lam ^ 258 := by positivity
  have hJ1 : 1 ≤ J := le_trans (by nlinarith) aux_sym_6910
  nlinarith [mul_le_mul_of_nonneg_left aux_sym_6910 (show 0 ≤ J by linarith)]

theorem aux_lem_30451 : auxDef_11754 := by
  intro least aux_sym_3228 K A d C n s _ _ _ 𝒮 hA adm hF hR
  have hs := adm.ok
  obtain ⟨ht, aux_sym_3877, hΔ, σ₀, σ, hσ, hnl, h_step_3082⟩ := aux_lem_14300 (n := n) hs
  have wide : aux_sym_4585 n s := ⟨adm.order, by have := adm.exponent; omega, hs⟩
  have hl : 2 ≤ s.lam := by linarith
  have aux_sym_5952 : 1 ≤ s.J := le_trans (one_le_pow₀ (by linarith)) h_step_3082
  set L := s.lam ^ 256 with hL
  have h_step_39855 : 0 ≤ L := by positivity
  set R := 2 * Real.log s.J + 4
  have hR1 : 1 ≤ R := by linarith [Real.log_nonneg aux_sym_5952]
  set N := ⌊2 * Real.log s.J + 3⌋₊
  have h_step_42370 : (N : ℝ) ≤ R - 1 := by
    have := Nat.floor_le (show 0 ≤ 2 * Real.log s.J + 3 by linarith [Real.log_nonneg aux_sym_5952])
    linarith
  set u := auxDef_5248 (aux_decl_268 s) with hu
  set v := √(aux_decl_268 s) with aux_sym_6589
  have h_step_4784 : 4 ≤ v := Real.le_sqrt_of_sq_le (by linarith)
  have h_step_51869 : v * v = aux_decl_268 s := Real.mul_self_sqrt (by linarith)
  have aux_sym_10642 : 0 < v := by linarith
  have h_step_22970 : 0 ≤ u := by
    rw [hu, auxDef_5248, ← aux_sym_6589]
    exact div_nonneg (pow_nonneg (inv_nonneg.2 (by linarith)) _) aux_sym_10642.le
  have h_step_39956 : aux_sym_5656 s 5 = v * u := by
    rw [hu, auxDef_5248, aux_sym_5656, ← aux_sym_6589]
    field_simp
  have h_step_25921 : 2 * aux_sym_5656 s 6 ≤ u := by
    have aux_sym_10106 : aux_sym_5656 s 6 = aux_sym_5656 s 5 * (v⁻¹ * v⁻¹) := by
      rw [aux_sym_5656, aux_sym_5656, ← h_step_51869]
      ring
    have h5 : u = aux_sym_5656 s 5 * v⁻¹ := by rw [h_step_39956]; field_simp
    have hb : v⁻¹ ≤ 1 / 4 := by rw [← one_div]; gcongr
    have hb₀ : 0 ≤ v⁻¹ := by positivity
    have he₀ : 0 ≤ aux_sym_5656 s 5 := by rw [aux_sym_5656]; positivity
    rw [aux_sym_10106, h5]
    nlinarith [mul_nonneg (mul_nonneg he₀ hb₀) (show 0 ≤ 1 - 2 * v⁻¹ by linarith)]
  have h_step_14145 : 0 ≤ aux_sym_5656 s 6 := by rw [aux_sym_5656]; positivity
  have aux_sym_5406 : ∀ i ≤ n, 5 * R ^ i * u ≤ aux_sym_5656 s 5 := fun i hi => by
    rw [h_step_39956]
    have h₁ : R ^ i ≤ R ^ n := pow_le_pow_right₀ hR1 hi
    have h₂ : 5 * R ^ n ≤ v := hR
    nlinarith [mul_le_mul_of_nonneg_right h₁ h_step_22970]
  have h_step_13691 : ∀ i ≤ n, 2 * R ^ i * L ≤ s.lam ^ 257 := fun i hi => by
    have h₁ : R ^ i ≤ R ^ n := pow_le_pow_right₀ hR1 hi
    have h₂ : 5 * R ^ n ≤ v := hR
    have h₃ : v ≤ aux_decl_268 s := by nlinarith
    have : 2 * R ^ i ≤ s.lam := by linarith
    calc 2 * R ^ i * L ≤ s.lam * L := by gcongr
      _ = s.lam ^ 257 := by rw [hL]; ring
  have aux_sym_8482 : ∀ (i w h : ℝ), 0 ≤ i → i ≤ n → 0 ≤ w → w ≤ 2 * s.J → h ≤ s.lam ^ 257 →
      AuxNs336 s * i * w + h ≤ s.J ^ 2 / 2 := fun i w h hi₀ hi hw₀ hw hh =>
    aux_le_lem_1835 hl h_step_3082 σ hnl hi₀ hi hw₀ hw hh
  have main : ∀ j ≤ n, ∀ z : ℝ, 10 * s.AuxNs4597 n 10 ≤ z → z ≤ 2 * s.J →
      aux_sym_5167.aux_sym_2357.zmodDef_297 d 𝒮 (fun p => (𝒮 p).T.G j) z ((5 * R ^ j - 4) * u)
          (AuxNs336 s * j * z + (2 * R ^ j - 1) * L) := by
    intro j
    induction j with
    | zero =>
      intro _ z hz₁ hz₂
      have h0 := aux_sym_5167.aux_sym_2357.eventually_iff_lem_15.1
          (aux_sym_5167.aux_sym_2357.aux_lem_15166 (n := n) hA le_rfl 2 6) s hs 𝒮 z hz₁ hz₂
      refine aux_sym_5167.aux_sym_2357.aux_lem_20571 h0 (by simp; linarith) ?_
      simp only [pow_zero, Nat.cast_zero, mul_zero, zero_mul, zero_add]
      linarith [one_le_pow₀ (M₀ := ℝ) (n := 256) (by linarith : (1 : ℝ) ≤ s.lam)]
    | succ j ih =>
      intro hj z hz₁ hz₂
      have hx : 1 ≤ R ^ j := one_le_pow₀ hR1
      have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
      let P : ℕ → ℝ → ℝ → Prop := fun r _ w => aux_sym_5167.aux_sym_2357.zmodDef_297 d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) w
        (2 * aux_sym_5656 s 6 + r * ((5 * R ^ j - 4) * u + 4 * u))
        (AuxNs336 s * ((j : ℝ) + 1) * w + L + r * ((2 * R ^ j - 1) * L + L))
      have hE : ∀ r : ℕ, r ≤ N → 2 * aux_sym_5656 s 6 + r * ((5 * R ^ j - 4) * u + 4 * u) ≤
          (5 * R ^ (j + 1) - 4) * u :=
        fun r hr => by
          rw [pow_succ, mul_comm _ R]
          exact aux_sym_6813 hx h_step_22970 (by linarith) ((Nat.cast_le.2 hr).trans h_step_42370)
      have hH : ∀ r : ℕ, r ≤ N → L + r * ((2 * R ^ j - 1) * L + L) ≤ (2 * R ^ (j + 1) - 1) * L :=
        fun r hr => by
          rw [pow_succ, mul_comm _ R]
          exact aux_sym_33 hx h_step_39855 ((Nat.cast_le.2 hr).trans h_step_42370)
      have base : ∀ (r : ℕ) (w : ℝ), 10 * s.AuxNs4597 n 10 ≤ w → w ≤ 30 * s.AuxNs4597 n 10 → P r 1 w :=
          fun r w h₁ h₂ => by
        refine aux_sym_5167.aux_sym_2357.aux_lem_20571 (least 𝒮 hA adm hF (j + 1) hj w (by linarith) h₂) ?_ ?_
        · have : 0 ≤ (r : ℝ) * ((5 * R ^ j - 4) * u + 4 * u) :=
            mul_nonneg r.cast_nonneg (by nlinarith)
          linarith
        · have : 0 ≤ (r : ℝ) * ((2 * R ^ j - 1) * L + L) := mul_nonneg r.cast_nonneg (by nlinarith)
          have : 0 ≤ AuxNs336 s * ((j : ℝ) + 1) * w := mul_nonneg (by positivity) (by linarith)
          linarith
      have step : ∀ r < N, ∀ (α w : ℝ), 30 * s.AuxNs4597 n 10 ≤ w → w ≤ 2 * s.J → 1 - r * 0 ≤ α → α ≤ 1 →
          P r α (w / 2 + s.AuxNs4597 n 10) → P (r + 1) (α - 0) w := fun r hr α w h₁ h₂ _ _ H => by
        obtain ⟨-, q₁, q₂⟩ := AuxNs284.log_le_lem_347 (show 0 ≤ w by linarith)
        have hr' : (r : ℝ) ≤ R - 1 := (Nat.cast_le.2 hr.le).trans h_step_42370
        have H₂ := ih (by omega) (w - Real.log (expDef_26 w)) (by linarith) (by linarith)
        have e₁ := hE r hr.le
        have d₁ := hH r hr.le
        have p₁ := aux_sym_5406 (j + 1) hj
        have p₀ := aux_sym_5406 j (by omega)
        have g₁ := h_step_13691 (j + 1) hj
        have g₀ := h_step_13691 j (by omega)
        have i₀ : (5 * R ^ j - 4) * u = 5 * R ^ j * u - 4 * u := by ring
        have i₁ : (5 * R ^ (j + 1) - 4) * u = 5 * R ^ (j + 1) * u - 4 * u := by ring
        have i₂ : (2 * R ^ j - 1) * L = 2 * R ^ j * L - L := by ring
        have i₃ : (2 * R ^ (j + 1) - 1) * L = 2 * R ^ (j + 1) * L - L := by ring
        have hε₂ : (5 * R ^ j - 4) * u ≤ aux_sym_5656 s 5 := by linarith
        have h_step_41229 : AuxNs336 s * ((j : ℝ) + 1) * (w / 2 + s.AuxNs4597 n 10) + L + r *
            ((2 * R ^ j - 1) * L + L) ≤
            s.J ^ 2 / 2 := by
          have := aux_sym_8482 ((j : ℝ) + 1) (w / 2 + s.AuxNs4597 n 10) (L + r * ((2 * R ^ j - 1) * L + L))
              (by positivity) hj'
            (by linarith) (by linarith) (by linarith)
          linarith
        have h_step_1551 := aux_sym_8482 j (w - Real.log (expDef_26 w)) ((2 * R ^ j - 1) * L) j.cast_nonneg (by linarith)
            (by linarith)
          (by linarith) (by linarith)
        have D := aux_sym_3228 (j := j) 𝒮 w (2 * aux_sym_5656 s 6 + r * ((5 * R ^ j - 4) * u + 4 * u))
            ((5 * R ^ j - 4) * u)
          (AuxNs336 s * ((j : ℝ) + 1) * (w / 2 + s.AuxNs4597 n 10) + L + r * ((2 * R ^ j - 1) * L + L))
          (AuxNs336 s * j * (w - Real.log (expDef_26 w)) + (2 * R ^ j - 1) * L) hA wide hF (by omega) h₁ h₂
          (by linarith) hε₂ h_step_41229 h_step_1551 H H₂
        refine aux_sym_5167.aux_sym_2357.aux_lem_20571 D (le_of_eq (by push_cast; ring)) ?_
        have aux_sym_9897 := mul_le_mul_of_nonneg_left (AuxNs284.aux_le_lem_7313 (Δ := s.AuxNs4597 n 10) j.cast_nonneg hj'
          (by linarith) q₁ q₂) σ₀
        push_cast
        linear_combination aux_sym_9897 + hσ
      obtain ⟨α, -, -, HP⟩ := AuxNs284.aux_le_lem_3107 (P := P) (Z := 2 * s.J) (h := 0) (N := N)
          (by linarith) le_rfl
        base step N le_rfl z hz₁ hz₂ (hz₂.trans (log_le_lem_147 aux_sym_5952 (by linarith)))
      refine aux_sym_5167.aux_sym_2357.aux_lem_20571 HP (hE N le_rfl) ?_
      push_cast
      linarith [hH N le_rfl]
  exact main

end aux_sym_5167.E.AuxNs6720

end
