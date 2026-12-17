module

public import Proofs.Measure.MeasureEventuallyFilterLe50
public import Proofs.Measure.MeasureFilterDist34
public import Proofs.Matrix.MatrixDetFinsetEq7
public import Proofs.General.LogSum5
public import Proofs.General.LogLe63

@[expose] public section

noncomputable section
namespace aux_sym_9833.AuxNs263
open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_10020

variable {A : aux_sym_279} (d : AuxNs273 A)

theorem aux_lem_12733 {y : A.M.F} {R N : ℕ} (hN : 0 < N) (h : aux_sym_10033.AuxNs2652 y R) : AuxNs3783 y (N : ℝ)⁻¹ R := by
  obtain ⟨h1, h2, h3⟩ := h
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨fun a => ?_, h2, fun a ha => ?_⟩
  · have e : a / (N : ℝ)⁻¹ = a * N := by rw [div_inv_eq_mul]
    rw [e]
    have c1 : a * N ≤ (⌈a * N⌉ : ℝ) := Int.le_ceil _
    have c2 : ⌈a * (N : ℝ)⌉ ≤ ⌈a⌉ * (N : ℤ) := Int.ceil_le.mpr (by
      push_cast; exact mul_le_mul_of_nonneg_right (Int.le_ceil a) hN'.le)
    have h_step_50428 : (⌈a * (N : ℝ)⌉ : ℝ) ≤ (⌈a⌉ : ℝ) * N := by exact_mod_cast c2
    have hab : a ≤ (N : ℝ)⁻¹ * ⌈a * N⌉ := by
      calc a = (N : ℝ)⁻¹ * (a * N) := by field_simp
        _ ≤ (N : ℝ)⁻¹ * ⌈a * N⌉ := mul_le_mul_of_nonneg_left c1 (inv_nonneg.mpr hN'.le)
    have hb : (N : ℝ)⁻¹ * ⌈a * N⌉ ≤ (⌈a⌉ : ℝ) := by
      calc (N : ℝ)⁻¹ * ⌈a * N⌉ ≤ (N : ℝ)⁻¹ * ((⌈a⌉ : ℝ) * N) :=
            mul_le_mul_of_nonneg_left h_step_50428 (inv_nonneg.mpr hN'.le)
        _ = ⌈a⌉ := by field_simp
    have hc : ⌈(N : ℝ)⁻¹ * ⌈a * N⌉⌉ = ⌈a⌉ :=
      le_antisymm (Int.ceil_le.mpr hb) (Int.ceil_mono hab)
    rw [h1 a, h1 ((N : ℝ)⁻¹ * ⌈a * N⌉), hc]
  · rw [h1 a]
    have hlt : (R : ℤ) < ⌈a⌉ := Int.lt_ceil.mpr (by exact_mod_cast ha)
    have hle : ((R : ℝ) + 1) ≤ (⌈a⌉ : ℝ) := by
      have : (R : ℤ) + 1 ≤ ⌈a⌉ := hlt
      exact_mod_cast this
    apply le_antisymm _ bot_le
    calc y.step (⌈a⌉ : ℝ) ≤ y.step ((R : ℝ) + 1) := y.anti hle
      _ = ⊥ := h3

theorem log_le_of_finset_lem_4 {B : ℕ} [NeZero B] {I : Fin B → Finset aux_sym_247}
    (hI : Pairwise fun i j => Disjoint (I i) (I j)) (ν : AuxNs3 A) (c : Nat.Primes → Fin B) {a : ℝ}
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ aux_sym_472 (aux_sym_3124 (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
    (size_le : ∀ i, AuxNs549.size ν c i ≤ a) {C : ℝ} (hC : 18 * 96 + 33 ≤ C)
    {y : A.M.F} {R : ℕ} (aux_sym_10730 : A.AuxNs1526 y) (h_step_6298 : ∀ N : ℕ, 0 < N → AuxNs3783 y (N : ℝ)⁻¹ R)
    (h_step_46732 : aux_sym_2804 y.aux_sym_2728 ≤ R) :
    -d.aux_sym_7532 ν y ≤ 5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * aux_sym_2804 y.aux_sym_2728 +
      C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a) := by
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast NeZero.pos B
  obtain ⟨h_step_6493, h_step_47855, h_step_10953, h_step_47962, h_step_6508⟩ := aux_le_lem_8301 hB1
  have ha0 : 0 ≤ a := le_trans (AuxNs549.aux_sym_1094 ν c ⟨0, NeZero.pos B⟩) (size_le _)
  have aux_sym_1930 : 0 ≤ aux_sym_2804 y.aux_sym_2728 := dist_nonneg
  have h_step_12408 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have h_step_11388 : Real.log 2 ≤ Real.log (2 + R * B * a) :=
    Real.log_le_log (by norm_num) (by have h0 : 0 ≤ (R : ℝ) * B * a := (by positivity); linarith)
  have aux_sym_7560 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hℓ : (1 / 2 : ℝ) ≤ Real.log (2 + R * B * a) := le_trans aux_sym_7560 h_step_11388
  have h_step_41736 : -d.aux_sym_7532 ν y ≤ B * a * aux_sym_2804 y.aux_sym_2728 := by
    have := AuxNs549.le_of_finset_lem_72 d ν c size_le Finset.univ aux_sym_10730
    rwa [AuxNs549.aux_eq_lem_5131] at this
  have aux_sym_9572 : 0 ≤ 5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * aux_sym_2804 y.aux_sym_2728 := by positivity
  have aux_sym_9176 : (0 : ℝ) ≤ C := by linarith
  by_cases h_step_49023 : a ≤ 1 ∨ R = 0
  · have h1 : (B : ℝ) * a * aux_sym_2804 y.aux_sym_2728 ≤ B * R := by
      rcases h_step_49023 with h | h
      · have : a * aux_sym_2804 y.aux_sym_2728 ≤ 1 * R := mul_le_mul h h_step_46732 aux_sym_1930 (by norm_num)
        have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg B : (0 : ℝ) ≤ B)
        linarith
      · have : aux_sym_2804 y.aux_sym_2728 ≤ 0 := by rw [h] at h_step_46732; simpa using h_step_46732
        have : aux_sym_2804 y.aux_sym_2728 = 0 := le_antisymm this aux_sym_1930
        rw [this, h]; simp
    have h2 : (B : ℝ) * R ≤ (B : ℝ) ^ (3 / 2 : ℝ) * R := mul_le_mul_of_nonneg_right h_step_6508 h_step_12408
    have h3 : (B : ℝ) ^ (3 / 2 : ℝ) * R ≤ C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a) := by
      have hp : 0 ≤ (B : ℝ) ^ (3 / 2 : ℝ) * R := by positivity
      have : (1 : ℝ) ≤ C * Real.log (2 + R * B * a) := by
        have := mul_le_mul (show (1761 : ℝ) ≤ C by linarith) hℓ (by norm_num) aux_sym_9176
        linarith
      have := mul_le_mul_of_nonneg_left this hp
      linarith
    linarith
  · push_neg at h_step_49023
    obtain ⟨aux_sym_4153, h_step_52994⟩ := h_step_49023
    have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h_step_52994
    have ha : 0 < a := by linarith
    set β := (B : ℝ) ^ (3 / 4 : ℝ) with h_step_28129
    set N := ⌈2 * (B : ℝ) * a ^ 2⌉₊ with h_step_50861
    have h_step_41006 : 2 * (B : ℝ) * a ^ 2 ≤ N := Nat.le_ceil _
    have hN : 0 < N := Nat.ceil_pos.mpr (by positivity)
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    set δ := (N : ℝ)⁻¹ with h_step_52427
    have hδ : 0 < δ := inv_pos.mpr hN'
    have h_step_11070 : ((R * N : ℕ) : ℝ) * δ = R := by rw [h_step_52427]; push_cast; field_simp
    have hr1 : (1 : ℝ) ≤ ((R * N : ℕ) : ℝ) := by
      have : 1 ≤ R * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero h_step_52994 hN.ne')
      exact_mod_cast this
    have hr : δ ≤ ((R * N : ℕ) : ℝ) * δ := le_mul_of_one_le_left hδ.le hr1
    set ϱ := aux_sym_2804 y.aux_sym_2728 + 1 / a with h_step_23086
    have h_step_2350 : 0 < ϱ := by positivity
    have h_step_50258 : 1 ≤ a * ϱ := by
      rw [h_step_23086, mul_add, mul_one_div_cancel ha.ne']
      have := mul_nonneg ha.le aux_sym_1930
      linarith
    set Λ := 2 * β * a / ϱ with h_step_35466
    have hΛ : 0 < Λ := by positivity
    set ε := 96 * (((R * N : ℕ) : ℝ) * δ) * Real.log (2 * (((R * N : ℕ) : ℝ) * δ) / δ) / 2 +
      3 / 2 * Λ * (((R * N : ℕ) : ℝ) * δ) * δ with h_step_14735
    have h_step_23593 : 0 ≤ Real.log (2 * (((R * N : ℕ) : ℝ) * δ) / δ) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hδ]; linarith
    have hε : 0 < ε := by
      have : 0 < 3 / 2 * Λ * (((R * N : ℕ) : ℝ) * δ) * δ := by positivity
      have : 0 ≤ 96 * (((R * N : ℕ) : ℝ) * δ) * Real.log (2 * (((R * N : ℕ) : ℝ) * δ) / δ) / 2 := by
        positivity
      linarith
    have hz : y ∈ AuxNs549.aux_sym_6503 A δ (((R * N : ℕ) : ℝ) * δ) := ⟨aux_sym_10730, by rw [h_step_11070]; exact h_step_6298 N hN⟩
    obtain ⟨t, ht, aux_sym_7917⟩ := AuxNs549.aux_sym_385 d ν c hI fixed size_le (aux_lem_27938 d le_rfl) hδ hΛ hε hr
      le_rfl hz
    have h_step_28631 : β ^ 2 = (B : ℝ) * √(B : ℝ) := by rw [h_step_6493, h_step_47855]
    have hch := aux_le_lem_8719 h_step_10953 h_step_28631 (Nat.cast_nonneg B) ha h_step_2350 hε.le rfl ht
    have h_step_51781 : aux_sym_2804 y.aux_sym_2728 ^ 2 ≤ ϱ ^ 2 := by
      have : aux_sym_2804 y.aux_sym_2728 ≤ ϱ := by
        have h0 : 0 < 1 / a := (by positivity)
        rw [h_step_23086]; linarith
      exact pow_le_pow_left₀ aux_sym_1930 this 2
    have h_step_28088 : Λ / 2 * aux_sym_2804 y.aux_sym_2728 ^ 2 ≤ Λ / 2 * ϱ ^ 2 := mul_le_mul_of_nonneg_left h_step_51781 (by positivity)
    have aux_sym_3785 : ε ≤ 192 * R * Real.log (2 + R * B * a) + 3 / 2 * R := by
      have e1 : 2 * (R : ℝ) / δ = 2 * R * N := by
        rw [h_step_52427, div_inv_eq_mul]
      have hm := log_le_lem_621 hR1 hB1 aux_sym_4153.le
      have h_step_560 : Λ * δ ≤ 1 := by
        rw [h_step_35466, h_step_52427, div_mul_eq_mul_div, div_le_one (by positivity)]
        have h1 : 2 * β * a ≤ 2 * B * a := by
          have := mul_le_mul_of_nonneg_right h_step_47962 ha.le
          linarith
        have h2 : 2 * (B : ℝ) * a ≤ 2 * B * a ^ 2 * ϱ := by
          have : 2 * (B : ℝ) * a * 1 ≤ 2 * B * a * (a * ϱ) := mul_le_mul_of_nonneg_left h_step_50258 (by positivity)
          linarith
        have h3 : 2 * (B : ℝ) * a ^ 2 * ϱ ≤ N * ϱ := mul_le_mul_of_nonneg_right h_step_41006 h_step_2350.le
        calc 2 * β * a * (N : ℝ)⁻¹ ≤ (N * ϱ) * (N : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hN'.le)
          _ = ϱ := by field_simp
      rw [h_step_14735, h_step_11070, e1]
      have : 3 / 2 * Λ * R * δ ≤ 3 / 2 * R := by
        have := mul_le_mul_of_nonneg_left h_step_560 (by positivity : (0 : ℝ) ≤ 3 / 2 * R)
        linarith
      have : 96 * (R : ℝ) * Real.log (2 * R * N) / 2 ≤ 192 * R * Real.log (2 + R * B * a) := by
        have := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ 48 * R)
        linarith
      linarith
    have hsum : -d.aux_sym_7532 ν y ≤ 3 * β * a * ϱ + 9 * β ^ 2 * ε := by linarith
    have h_step_11919 : 3 * β * a * ϱ = 3 * β * a * aux_sym_2804 y.aux_sym_2728 + 3 * β := by
      rw [h_step_23086]; field_simp
    have h_step_37646 : 3 * β ≤ 3 * β ^ 2 * R := by
      have e1 : β * 1 ≤ β * β := mul_le_mul_of_nonneg_left h_step_10953 (by linarith)
      have e2 : β ^ 2 * 1 ≤ β ^ 2 * R := mul_le_mul_of_nonneg_left hR1 (sq_nonneg _)
      have aux_sym_7858 : β ^ 2 = β * β := sq β
      linarith [e1, e2, aux_sym_7858]
    have h_step_45916 : 0 ≤ β ^ 2 := sq_nonneg β
    have h_step_256 : 9 * β ^ 2 * ε ≤ 9 * β ^ 2 * (192 * R * Real.log (2 + R * B * a) + 3 / 2 * R) :=
      mul_le_mul_of_nonneg_left aux_sym_3785 (by positivity)
    have hfin : -d.aux_sym_7532 ν y ≤ 3 * β * a * aux_sym_2804 y.aux_sym_2728 + 1761 * β ^ 2 * R * Real.log (2 + R * B * a) := by
      have : 33 / 2 * β ^ 2 * R ≤ 33 * β ^ 2 * R * Real.log (2 + R * B * a) := by
        have hp : 0 ≤ β ^ 2 * R := by positivity
        have := mul_le_mul_of_nonneg_left hℓ hp
        linarith
      linarith
    rw [h_step_6493] at hfin
    have hp : 0 ≤ (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a) := by
      have : 0 ≤ Real.log (2 + R * B * a) := by linarith
      positivity
    have h5 : 3 * β * a * aux_sym_2804 y.aux_sym_2728 ≤ 5 * β * a * aux_sym_2804 y.aux_sym_2728 := by
      have : 0 ≤ β * a * aux_sym_2804 y.aux_sym_2728 := by positivity
      linarith
    have aux_sym_10106 : 1761 * ((B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a)) ≤
        C * ((B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a)) := mul_le_mul_of_nonneg_right (by linarith) hp
    linarith

theorem aux_lem_6689 {C : ℝ} (hC : 18 * 96 + 33 ≤ C) : d.distLogFinsetDef_2 C := by
  intro B I g ν c a hI hfix hsize y R aux_sym_10730 hy
  haveI : NeZero B := ⟨by rintro rfl; exact (c ⟨2, Nat.prime_two⟩).elim0⟩
  have h_step_43676 : ∀ ℓ ∈ (AuxNs549.move ν g⁻¹).supp, ∀ h ∈ aux_sym_472 (aux_sym_3124 (I (c ℓ))),
      h • (AuxNs549.move ν g⁻¹).n ℓ = (AuxNs549.move ν g⁻¹).n ℓ := by
    intro ℓ hℓ h hh
    show h • (g⁻¹ • ν.n ℓ) = g⁻¹ • ν.n ℓ
    have := hfix ℓ hℓ h hh
    calc h • (g⁻¹ • ν.n ℓ) = g⁻¹ • ((g * h * g⁻¹) • ν.n ℓ) := by
          rw [smul_smul, smul_smul]; congr 1; group
      _ = g⁻¹ • ν.n ℓ := by rw [this]
  have hsize' : ∀ i, AuxNs549.size (AuxNs549.move ν g⁻¹) c i ≤ a := fun i => by
    rw [AuxNs549.aux_eq_lem_6145]; exact hsize i
  have key := log_le_of_finset_lem_4 d hI (AuxNs549.move ν g⁻¹) c h_step_43676 hsize' hC
    (y := A.toAuxStruct53.aux_sym_192 g⁻¹ y) (aux_sym_10730.aux_sym_192 g⁻¹)
    (fun N hN => AuxNs549.aux_lem_4672 g⁻¹ (aux_lem_12733 hN hy))
    (by rw [AuxNs549.aux_eq_lem_4066]; exact AuxNs4796.aux_le_lem_2853 hy)
  rw [AuxNs549.aux_eq_lem_11089 d ν g⁻¹ aux_sym_10730, AuxNs549.aux_eq_lem_4066] at key
  exact key

end aux_sym_9833.AuxNs263
