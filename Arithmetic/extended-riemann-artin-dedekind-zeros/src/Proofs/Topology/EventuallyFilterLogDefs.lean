module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Proofs.Topology.FilterSqrtLe
public import Proofs.Topology.FilterLogProdLe

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs214.AuxNs3179

structure AuxNs4519 (A a aQ c₀ : ℝ) (c aux_sym_5078 aux_sym_2291 : ℕ) (B C aux_sym_995 : ℝ) (d D g : ℕ) (x : ℝ) : Prop where
  two : 2 ≤ x
  aux_sym_3664 : 100 ≤ x ^ c₀
  card : ∀ n K : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) → 1 ≤ K → (K : ℝ) ≤ x ^ aQ →
    ((K * (50 * n + 1) * 2 ^ g * d : ℕ) : ℝ) * 2 ^ (g + 1) ≤ x ^ c₀
  aux_sym_3946 : (2 : ℝ) ^ g ≤ (x ^ c₀) ^ ((1 : ℝ) / 4)
  fld_2904 : x ^ (-(2 * A + 8)) ≤ 1 / (2 : ℝ) ^ g
  fld_2581 : x ^ (-(2 * A + 8)) ≤ 1 / 50
  fld_152 : x ^ aQ ≤ (x ^ c₀) ^ 7
  sqrt_fld : Real.sqrt (x ^ aQ) ≤ x ^ (100 * c₀)
  aux_sym_1480 : (D : ℝ) * x ^ 3 ≤ x ^ c₀
  log_fld_43 : Real.log x ≤ x ^ c₀
  AuxStruct232 : C ≤ x
  fld_1027 : 50 * x ^ (0.9 : ℝ) + 1 ≤ x
  aux_sym_2084 : x ^ a + 1 ≤ x ^ c
  aux_sym_9616 : x ^ 3 ≤ x ^ c
  mod : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) → ∀ lq : ℝ, lq ≤ 2 * x ^ 2 →
    lq + (2 * (g : ℝ) * Real.log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) +
        2 * Real.log (⌈max aux_sym_995 4 ^ (50 * n) * (x ^ c₀) ^ 30⌉₊ : ℝ)) ≤ x ^ 3 ∧
      2 * (g : ℝ) * Real.log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) +
          2 * Real.log (⌈max aux_sym_995 4 ^ (50 * n) * (x ^ c₀) ^ 30⌉₊ : ℝ) ≤
        (100 * Real.log (max aux_sym_995 4) + 1) * n + Real.log x ^ 3
  aux_sym_7269 : ∀ h_step_18226 : ℝ, h_step_18226 ≤ B * Real.log x → ∀ k : ℕ, (k : ℝ) ≤ x + 1 →
    k * h_step_18226 + 80 * c₀ * Real.log x ≤ x ^ 2
  log_fld_56 : ∀ aux_sym_2211 : ℝ, aux_sym_2211 ≤ B * Real.log x → 2 * aux_sym_2211 + 100 * c₀ * Real.log x ≤ x ^ c₀
  aux_sym_5969 : ∀ h_step_18226 aux_sym_2211 h_step_48776 : ℝ, h_step_18226 ≤ B * Real.log x → aux_sym_2211 ≤ B * Real.log x → h_step_48776 ≤ B * Real.log x →
    ∀ k : ℕ, (k : ℝ) ≤ x + 1 → k * h_step_18226 + aux_sym_2291 * (aux_sym_2211 + (aux_sym_5078 + 1) * h_step_48776) ≤ x ^ 2

theorem aux_sym_9480 (A a aQ h_step_24672 C aux_sym_995 : ℝ) (d D : ℕ) (hA : 0 ≤ A) (h_step_8071 : 0 ≤ aux_sym_995) :
    ∃ c₀ : ℝ, h_step_24672 ≤ c₀ ∧ 0 < c₀ ∧ ∀ aux_sym_5078 aux_sym_2291 : ℕ, ∃ c : ℕ, aux_sym_5078 ≤ c ∧ (aux_sym_5078 + 1) * aux_sym_2291 ≤ c ∧
      20 * (aux_sym_5078 + 2) ≤ c ∧ 50 * c₀ ≤ c ∧ 1000 * (⌈100 * c₀⌉₊ + 2) ≤ c ∧
      ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
        AuxNs4519 A a aQ c₀ c aux_sym_5078 aux_sym_2291 B C aux_sym_995 d D (⌈(2 * A + 7) * Real.logb 2 x⌉₊ + 10) x := by
  open Filter Real aux_sym_10207.AuxNs214.AuxNs3179.EventuallyFilterNs3 aux_sym_10207.AuxNs214.AuxNs3179.FilterSqrtNs
    aux_sym_10207.AuxNs214.AuxNs3179.FilterLogNs3 in
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = max h_step_24672 0 + 8 * A + 40 + |aQ| := ⟨_, rfl⟩
  have hm := le_max_right h_step_24672 0
  have hm' := le_max_left h_step_24672 0
  have h_step_26397 := abs_nonneg aQ
  have h_step_28601 := le_abs_self aQ
  have h_step_7795 : 8 * A + 40 ≤ c₀ := by linarith
  have h_step_36346 : |aQ| + 40 ≤ c₀ := by linarith
  have hc0 : 0 < c₀ := by linarith
  refine ⟨c₀, by linarith, hc0, fun aux_sym_5078 aux_sym_2291 => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = aux_sym_5078 + (aux_sym_5078 + 1) * aux_sym_2291 + 20 * (aux_sym_5078 + 2) + ⌈50 * c₀⌉₊ +
      1000 * (⌈100 * c₀⌉₊ + 2) + ⌈|a|⌉₊ + 3 := ⟨_, rfl⟩
  have h_step_28278 : 50 * c₀ ≤ (c : ℝ) := by
    have h1 := Nat.le_ceil (50 * c₀)
    have h2 : ((⌈50 * c₀⌉₊ : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : ⌈50 * c₀⌉₊ ≤ c)
    linarith
  have aux_sym_8664 : |a| + 3 ≤ (c : ℝ) := by
    have h1 := Nat.le_ceil |a|
    have h2 : ((⌈|a|⌉₊ + 3 : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : ⌈|a|⌉₊ + 3 ≤ c)
    push_cast at h2
    linarith
  refine ⟨c, by omega, by omega, by omega, h_step_28278, by omega, fun B => ?_⟩
  have aux_sym_398 : ∀ᶠ x : ℝ in atTop,
      AuxNs4519 A a aQ c₀ c aux_sym_5078 aux_sym_2291 B C aux_sym_995 d D (⌈(2 * A + 7) * Real.logb 2 x⌉₊ + 10) x := by
    filter_upwards [eventually_ge_atTop (2 ^ 11 : ℝ), eventually_ge_atTop C,
      eventually_ge_atTop (100 * Real.log (max aux_sym_995 4) + 4),
      eventually_filter_le_lem_63 100 c₀ hc0, eventually_filter_le_lem_63 (D : ℝ) (c₀ - 3) (by linarith),
      eventually_filter_le_lem_63 (2 ^ 23 * 51 * d : ℝ) (c₀ - (aQ + 0.9 + (2 * A + 7) + (2 * A + 7)))
        (by norm_num; linarith),
      eventually_filter_le_lem_63 51 0.1 (by norm_num),
      eventually_filter_le_lem_74 1 c₀ hc0,
      eventually_filter_le_lem_74 (2 * |B| + 100 * c₀) c₀ hc0,
      eventually_filter_le_lem_74 (4 * |B|) 1 one_pos,
      eventually_filter_le_lem_74 (160 * c₀) 1 one_pos,
      eventually_filter_le_lem_74 (2 * ((aux_sym_2291 : ℝ) * ((aux_sym_5078 : ℝ) + 2)) * |B|) 1 one_pos,
      eventually_filter_le_lem_119 (40 * ((2 * A + 7) / Real.log 2) * c₀)
        (2 * ((2 * A + 7) / Real.log 2) * Real.log 2 + 500 * c₀) (24 * Real.log 2),
      eventually_filter_le_lem_99 1 3] with x hx hxC h_step_42628 h_step_40367 hD hcard h_step_50676 aux_sym_5417 h_step_46111 aux_sym_5852 h_step_49413 aux_sym_5952 h_step_30468 aux_sym_7299
    have hx1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx
    have hx2 : (2 : ℝ) ≤ x := le_trans (by norm_num) hx
    rw [rpow_one] at aux_sym_5852 h_step_49413 aux_sym_5952
    exact {
      two := hx2
      aux_sym_3664 := h_step_40367
      card := fun n K hn1 hn _ hK => aux_lem_451 A aQ c₀ x d n K hA hx1 hn1 hn hK hcard
      aux_sym_3946 := aux_le_lem_2109 A c₀ x hA h_step_7795 hx
      fld_2904 := aux_le_lem_6508 A x hA hx
      fld_2581 := aux_le_lem_2624 A x hA hx
      fld_152 := aux_le_lem_4346 aQ c₀ x h_step_36346 hx1
      sqrt_fld := sqrt_le_lem_80 aQ c₀ x h_step_36346 hx1
      aux_sym_1480 := aux_le_lem_5901 c₀ x D hx1 hD
      log_fld_43 := by linarith
      AuxStruct232 := hxC
      fld_1027 := aux_le_lem_6369 x hx1 h_step_50676
      aux_sym_2084 := aux_le_lem_7907 a x c hx2 aux_sym_8664
      aux_sym_9616 := pow_le_pow_right₀ hx1 (by omega)
      mod := fun n hn1 hn lq hlq => log_le_lem_4 A c₀ aux_sym_995 x lq n hA hc0.le hx1 hn1 hn hlq h_step_30468 aux_sym_7299 h_step_42628
      aux_sym_7269 := fun h_step_18226 h_step_22339 k hk => aux_lem_12693 B c₀ x h_step_18226 k hx2 h_step_22339 hk aux_sym_5852 h_step_49413
      log_fld_56 := fun aux_sym_2211 hlh => log_le_lem_38 B c₀ x aux_sym_2211 hx1 hlh h_step_46111
      aux_sym_5969 := fun h_step_18226 aux_sym_2211 h_step_48776 h_step_22339 hlh h_step_10141 k hk =>
        le_of_log_lem_48 B x h_step_18226 aux_sym_2211 h_step_48776 aux_sym_5078 aux_sym_2291 k hx2 h_step_22339 hlh h_step_10141 hk aux_sym_5852 aux_sym_5952 }
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp aux_sym_398
  exact ⟨x₁, hx₁⟩

end aux_sym_10207.AuxNs214.AuxNs3179
