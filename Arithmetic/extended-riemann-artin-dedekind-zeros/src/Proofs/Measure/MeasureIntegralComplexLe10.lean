module

public import Proofs.Measure.MeasureIntegralComplexLe11
public import Proofs.Measure.MeasureComplexExp2
public import Proofs.Measure.MeasureFinset
public import Proofs.Measure.MeasurableMeasureIntegralLe33
public import Proofs.Finset.ExpLogFinsetLe22
public import Proofs.Measure.MeasureIntegralExpLe

@[expose] public section

namespace aux_sym_10207.AuxNs1330

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

theorem card_le_of_finset_lem_66 {sh : G → ℕ → ℝ} {K0 : ℕ} {φ : G → ℕ → ℕ → ℕ → ℝ} {η β ε T Δ c1 γ : ℝ} {ψ : G → ℂ} {m R : ℕ}
    (hm : 4 ≤ m) (hΔ : Δ = 1 / (m : ℝ)) (hη : 0 < η) (h_step_18742 : η ≤ β) (h_step_6429 : β ≤ 1 / (4 * m))
    (hRT : (R : ℝ) * Δ ≤ T) {C1 δ : ℝ}
    (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) (hε : 0 < ε) (h_step_12429 : ε < 1 / 8) (hc1 : 0 < c1) (hδ : 0 < δ)
    (hu0 : 1 ≤ 2 * ε * T) (h_step_36546 : 4 * Real.log (1 / ε + 1) ≤ T)
    (h_step_17733 : ∀ (τ : G) (b n k : ℕ), 0 ≤ φ τ b n k ∧ φ τ b n k ≤ n)
    (h_step_47166 : ∀ (τ : G) (b n k : ℕ), β < ((k : ℝ) + 1) * η → φ τ b n k = 0)
    (h_step_32964 : ∀ (τ : G) (b n : ℕ), Real.exp (ε * T) ≤ n → (n : ℝ) ≤ Real.exp (9 / 10 * T) →
      c1 * n ≤ η * ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1), φ τ b n k)
    (hQ : ∀ (ι : Type) [Fintype ι] (aux_sym_5829 : ι → G) (num start : ι → ℕ),
      (∀ i, Real.exp (ε * T) ≤ num i ∧ (num i : ℝ) ≤ Real.exp (9 / 10 * T)) →
      (∀ i, (start i : ℝ) * η + β ≤ T) →
      (∀ i j, i ≠ j → aux_sym_5829 i = aux_sym_5829 j →
        (start i : ℝ) * η + β < start j * η ∨ (start j : ℝ) * η + β < start i * η) →
      integralPrimeLogDef_2 sh K0 T (aux_decl_779 η φ aux_sym_5829 num start) ≤
        integralSumDef_3 T (aux_decl_779 η φ aux_sym_5829 num start) * aux_sym_127 T (aux_decl_779 η φ aux_sym_5829 num start) /
            Fintype.card G +
          ∑ i, (num i : ℝ) ^ 2 * Real.exp (-((start i : ℝ) * η)) * (C1 * Real.log (num i) + δ * T) +
          Real.exp (ε * T) * (1 + integralSumDef_3 T (aux_decl_779 η φ aux_sym_5829 num start)))
    (h_step_41131 : ∀ τ u, 0 ≤ complexFinsetSumDef φ η β ε T Δ γ ψ R τ u ∧ complexFinsetSumDef φ η β ε T Δ γ ψ R τ u ≤ 16) :
    integralPrimeLogDef_2 sh K0 T (expDef_29 (complexFinsetSumDef φ η β ε T Δ γ ψ R)) ≤
      integralSumDef_3 T (expDef_29 (complexFinsetSumDef φ η β ε T Δ γ ψ R)) * aux_sym_127 T (expDef_29 (complexFinsetSumDef φ η β ε T Δ γ ψ R)) / Fintype.card G +
        7000 * ((Fintype.card G : ℝ) + 1) * (1 / c1 ^ 2 + 1 / c1) * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) := by
  classical
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have h_step_12318 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have h_step_36501 : 0 < Δ := by rw [hΔ]; positivity
  have h_step_16249 : Δ ≤ 1 / 4 := by rw [hΔ, div_le_div_iff₀ hm0 (by norm_num)]; linarith
  have h_step_31844 : 4 * β ≤ Δ := by
    rw [hΔ]
    have : β ≤ 1 / (4 * m) := h_step_6429
    rw [le_div_iff₀ (by positivity)] at this
    rw [le_div_iff₀ hm0]
    linarith
  have h_step_44357 : β ≤ 1 / 16 := by linarith
  have aux_sym_4786 : 0 < T := by nlinarith
  have h_step_32069 : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
  have aux_sym_6804 : 0 < expDef_69 ε T Δ c1 := by unfold expDef_69; positivity
  have hrR : ∀ r : Fin R, ((r : ℕ) : ℝ) * Δ + Δ ≤ T := by
    intro r
    have h1 : ((r : ℕ) : ℝ) + 1 ≤ R := by exact_mod_cast r.2
    nlinarith
  have hfl : ∀ r : ℕ, ∀ s ∈ finsetDef_172 η β ((r : ℝ) * Δ) Δ, ⌊(s : ℝ) * η⌋₊ = ⌊(r : ℝ) * Δ⌋₊ := by
    intro r s hs
    unfold finsetDef_172 at hs
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hs
    rw [hΔ] at h1 h2 ⊢
    refine aux_eq_lem_10441 (by omega) h1 ?_
    have : (0 : ℝ) ≤ β := by linarith
    nlinarith
  have hcell := fun (τ : G) (r : Fin R) => exp_log_le_of_complex_lem (C1 := C1) (δ := δ) (γ := γ) hψ hη h_step_18742 h_step_44357 h_step_31844 h_step_16249 hε h_step_12429
    hc1 hδ.le hu0 h_step_36546 h_step_17733 h_step_47166 h_step_32964 (hrR r) τ (hfl r)
  have hsS : ∀ (r : ℕ), ∀ s ∈ finsetDef_172 η β ((r : ℝ) * Δ) Δ,
      (r : ℝ) * Δ ≤ (s : ℝ) * η ∧ (s : ℝ) * η + β + η ≤ (r : ℝ) * Δ + Δ := by
    intro r s hs
    unfold finsetDef_172 at hs
    exact (Finset.mem_filter.1 hs).2
  have h_step_41999 := card_sum_le_of_finset_lem_9 sh K0 T η φ (fun i : G × Fin R => i.1) (fun i : G × Fin R => expDef_58 ε T Δ i.2) (fun i : G × Fin R => finsetDef_172 η β ((i.2 : ℕ) * Δ) Δ) (fun (i : G × Fin R) (s : ℕ) => integralComplexDef_4 φ η β ε T Δ γ ψ i.1 i.2 * expDef_69 ε T Δ c1 * Real.exp ((s : ℝ) * η / 2))
    (fun i => ((i.2 : ℕ) : ℝ) * Δ)
    (fun i s => (expDef_58 ε T Δ i.2 : ℝ) ^ 2 * Real.exp (-((s : ℝ) * η)) *
      (C1 * Real.log (expDef_58 ε T Δ i.2) + δ * T)) (Real.exp (ε * T))
    (fun i s => (hcell i.1 i.2).1 s) (fun i => (hcell i.1 i.2).2.1) (fun τ b n k => (h_step_17733 τ b n k).1)
    (by
      intro i s hs u hu
      rw [hfl i.2 s hs] at hu
      have h_step_43690 : ∀ k, 0 ≤ auxDef_11451 φ ε T Δ i.1 i.2 k := fun k => (h_step_17733 _ _ _ _).1
      have h_step_5275 : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → auxDef_11451 φ ε T Δ i.1 i.2 k = 0 :=
        fun k hk => h_step_47166 _ _ _ _ hk
      obtain ⟨hsup, -⟩ := integral_exp_ne_zero_lem hη (by positivity) h_step_43690 h_step_5275 hs (T := T) (hrR i.2)
      have h := hsup u hu
      have h2 := hsS i.2 s hs
      constructor <;> linarith)
    (by
      intro J st hst
      let e := J.equivFin.symm
      have hcs := aux_lem_16635 e η φ (fun i : J => (i : G × Fin R).1)
        (fun i : J => expDef_58 ε T Δ (i : G × Fin R).2) (fun i : J => st i)
      have hmem : ∀ k, st (e k) ∈ finsetDef_172 η β ((((e k : G × Fin R).2 : ℕ) : ℝ) * Δ) Δ :=
        fun k => hst _ (e k).2
      have h_step_38694 := hQ (Fin J.card) (fun k => (e k : G × Fin R).1)
        (fun k => expDef_58 ε T Δ (e k : G × Fin R).2) (fun k => st (e k))
        (fun k => by
          obtain ⟨-, -, h1, h2, -⟩ := exp_log_le_of_finset_lem (φ := φ) (c1 := c1) (r := ((e k : G × Fin R).2 : ℕ)) hη h_step_18742 h_step_44357 hε h_step_12429 hc1 h_step_36501
            hu0 h_step_36546 h_step_17733 h_step_32964 (by linarith [hrR (e k : G × Fin R).2, h_step_36501]) (e k : G × Fin R).1
          exact ⟨h1, h2⟩)
        (fun k => by
          have := hsS _ _ (hmem k)
          have := hrR (e k : G × Fin R).2
          linarith [hη])
        (by
          intro k k' hkk' aux_sym_9320
          have aux_sym_8036 : (e k : G × Fin R) ≠ (e k' : G × Fin R) := by
            intro h
            exact hkk' (e.injective (Subtype.ext h))
          have hr : (e k : G × Fin R).2 ≠ (e k' : G × Fin R).2 := by
            intro h
            exact aux_sym_8036 (Prod.ext aux_sym_9320 h)
          have h1 := hsS _ _ (hmem k)
          have h2 := hsS _ _ (hmem k')
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hr) with h | h
          · left
            have h3 : (((e k : G × Fin R).2 : ℕ) : ℝ) + 1 ≤ (((e k' : G × Fin R).2 : ℕ) : ℝ) := by
              exact_mod_cast h
            nlinarith
          · right
            have h3 : (((e k' : G × Fin R).2 : ℕ) : ℝ) + 1 ≤ (((e k : G × Fin R).2 : ℕ) : ℝ) := by
              exact_mod_cast h
            nlinarith)
      rw [hcs] at h_step_38694
      have hsum : ∑ k : Fin J.card, (expDef_58 ε T Δ (e k : G × Fin R).2 : ℝ) ^ 2 *
            Real.exp (-((st (e k) : ℝ) * η)) *
              (C1 * Real.log (expDef_58 ε T Δ (e k : G × Fin R).2) + δ * T) =
          ∑ i ∈ J, (expDef_58 ε T Δ i.2 : ℝ) ^ 2 * Real.exp (-((st i : ℝ) * η)) *
              (C1 * Real.log (expDef_58 ε T Δ i.2) + δ * T) := by
        rw [← Finset.sum_coe_sort J]
        exact Equiv.sum_comp e (fun i : J => (expDef_58 ε T Δ (i : G × Fin R).2 : ℝ) ^ 2 *
          Real.exp (-((st i : ℝ) * η)) * (C1 * Real.log (expDef_58 ε T Δ (i : G × Fin R).2) + δ * T))
      rw [hsum] at h_step_38694
      exact h_step_38694)
  rw [exp_of_complex_lem_5 hm hΔ hη h_step_18742 h_step_6429 hRT, aux_eq_lem_4843, aux_eq_lem_4385,
    aux_eq_lem_3022] at h_step_41999
  set N := expDef_69 ε T Δ c1 with h_step_50861
  clear_value N
  have h_step_7688 : N ^ 2 * integralPrimeLogDef_2 sh K0 T (expDef_29 (complexFinsetSumDef φ η β ε T Δ γ ψ R)) ≤
      N * integralSumDef_3 T (expDef_29 (complexFinsetSumDef φ η β ε T Δ γ ψ R)) * (N * aux_sym_127 T (expDef_29 (complexFinsetSumDef φ η β ε T Δ γ ψ R))) / Fintype.card G +
        ∑ i : G × Fin R, N ^ 2 * (730 * Δ ^ 2 / c1 ^ 2 * ((2 * ε * T / (2 * ε * T + (((i.2 : ℕ)) : ℝ) * Δ)) ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((((i.2 : ℕ)) : ℝ) * Δ / 2))) * (|C1| * ((2 * ε * T + (((i.2 : ℕ)) : ℝ) * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1)) +
        Real.exp (ε * T) * (1 + N * integralSumDef_3 T (expDef_29 (complexFinsetSumDef φ η β ε T Δ γ ψ R))) := by
    refine h_step_41999.trans ?_
    gcongr with i
    exact (hcell i.1 i.2).2.2
  have hB := exp_log_le_lem_63 (R := R) (C1 := C1) h_step_36501 h_step_16249 hε h_step_12429 hu0 hc1 hδ.le hRT
  have h_step_28057 : ∑ i : G × Fin R, N ^ 2 * (730 * Δ ^ 2 / c1 ^ 2 * ((2 * ε * T / (2 * ε * T + (((i.2 : ℕ)) : ℝ) * Δ)) ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((((i.2 : ℕ)) : ℝ) * Δ / 2))) * (|C1| * ((2 * ε * T + (((i.2 : ℕ)) : ℝ) * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1)) =
      Fintype.card G * (N ^ 2 * ∑ r ∈ Finset.range R, (730 * Δ ^ 2 / c1 ^ 2 * ((2 * ε * T / (2 * ε * T + (r : ℝ) * Δ)) ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) * (|C1| * ((2 * ε * T + (r : ℝ) * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1))) := by
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    congr 2
    exact Fin.sum_univ_eq_sum_range (fun r : ℕ => (730 * Δ ^ 2 / c1 ^ 2 * ((2 * ε * T / (2 * ε * T + (r : ℝ) * Δ)) ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) * (|C1| * ((2 * ε * T + (r : ℝ) * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1))) R
  rw [h_step_28057] at h_step_7688
  have h_step_29685 : integralSumDef_3 T (expDef_29 (complexFinsetSumDef φ η β ε T Δ γ ψ R)) ≤ 16 * T * Fintype.card G := by
    unfold integralSumDef_3
    calc _ ≤ ∑ τ : G, 16 * T := by
          refine Finset.sum_le_sum fun τ _ => ?_
          refine (le_abs_self _).trans ?_
          rw [← Real.norm_eq_abs]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 16) ?_).trans ?_
          · intro u hu
            rw [Set.uIoc_of_le aux_sym_4786.le] at hu
            unfold expDef_29
            rw [Real.norm_eq_abs, abs_of_nonneg (by
              have := (h_step_41131 τ u).1
              positivity)]
            have h1 : Real.exp (u / 2) * Real.exp (-u) ≤ 1 := by
              rw [← Real.exp_add]
              exact Real.exp_le_one_iff.2 (by linarith [hu.1])
            have h2 := h_step_41131 τ u
            have h3 : 0 ≤ Real.exp (u / 2) * Real.exp (-u) := by positivity
            calc Real.exp (u / 2) * complexFinsetSumDef φ η β ε T Δ γ ψ R τ u * Real.exp (-u)
                = (Real.exp (u / 2) * Real.exp (-u)) * complexFinsetSumDef φ η β ε T Δ γ ψ R τ u := by ring
              _ ≤ 1 * 16 := mul_le_mul h1 h2.2 h2.1 zero_le_one
              _ = 16 := one_mul _
          · rw [sub_zero, abs_of_pos aux_sym_4786]
      _ = 16 * T * Fintype.card G := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  clear h_step_41999 hcell
  have h_step_44425 : 0 ≤ Real.log (1 + 1 / (2 * ε)) := Real.log_nonneg (by
    have : 0 < 1 / (2 * ε) := by positivity
    linarith)
  have h_step_37252 : 0 ≤ (2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) := by
    positivity
  have h_step_18853 : 2 * ε * T ≤ ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) := by
    have h2 : 2 * ε * T ≤ (1 + |C1|) * (2 * ε * T) :=
      le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (abs_nonneg C1))
    linarith
  have aux_sym_1266 : 1 ≤ ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) := le_trans hu0 h_step_18853
  have h_step_55568 : Real.exp (ε * T) = N * (40 * Δ * ε) / c1 := by
    rw [h_step_50861]; unfold expDef_69; field_simp
  have he1 : 1 ≤ Real.exp (ε * T) := Real.one_le_exp (by positivity)
  have aux_sym_6640 : Real.exp (ε * T) ≤ N ^ 2 * (2 / c1 ^ 2) := by
    have h0 : 0 ≤ 40 * Δ * ε := by positivity
    have h_step_37546 : 40 * Δ * ε ≤ 5 / 4 := by
      calc 40 * Δ * ε ≤ 40 * (1 / 4) * (1 / 8) := by gcongr
        _ = 5 / 4 := by norm_num
    have h_step_31637 : (40 * Δ * ε) ^ 2 ≤ 2 := by
      calc (40 * Δ * ε) ^ 2 = (40 * Δ * ε) * (40 * Δ * ε) := sq _
        _ ≤ (5 / 4) * (5 / 4) := mul_le_mul h_step_37546 h_step_37546 h0 (by norm_num)
        _ ≤ 2 := by norm_num
    have hN2 : N ^ 2 * (2 / c1 ^ 2) = 2 * Real.exp (ε * T) ^ 2 / (40 * Δ * ε) ^ 2 := by
      rw [h_step_50861]; unfold expDef_69; field_simp
    rw [hN2, le_div_iff₀ (by positivity)]
    calc Real.exp (ε * T) * (40 * Δ * ε) ^ 2 ≤ Real.exp (ε * T) * 2 :=
          mul_le_mul_of_nonneg_left h_step_31637 (Real.exp_pos _).le
      _ ≤ 2 * Real.exp (ε * T) ^ 2 := by
          have := le_self_pow₀ he1 (show (2 : ℕ) ≠ 0 by norm_num)
          linarith
  have aux_sym_969 : Real.exp (ε * T) * (N * integralSumDef_3 T (expDef_29 (complexFinsetSumDef φ η β ε T Δ γ ψ R))) ≤
      N ^ 2 * (80 * Fintype.card G / c1) * (2 * ε * T) := by
    calc Real.exp (ε * T) * (N * integralSumDef_3 T (expDef_29 (complexFinsetSumDef φ η β ε T Δ γ ψ R)))
        ≤ Real.exp (ε * T) * (N * (16 * T * Fintype.card G)) := by gcongr
      _ = N ^ 2 * (640 * Δ * ε * T * Fintype.card G / c1) := by rw [h_step_55568]; ring
      _ ≤ N ^ 2 * (80 * Fintype.card G / c1 * (2 * ε * T)) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg N)
          rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hc1]
          have hX : 0 ≤ ε * T * (Fintype.card G : ℝ) := by positivity
          have := mul_le_mul_of_nonneg_right h_step_16249 hX
          linarith
      _ = _ := by ring
  have h_step_12079 : Real.exp (ε * T) ≤ N ^ 2 * (2 / c1 ^ 2) * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) :=
    le_trans aux_sym_6640 (le_mul_of_one_le_right (by positivity) aux_sym_1266)
  have h_step_22335 : Real.exp (ε * T) * (N * integralSumDef_3 T (expDef_29 (complexFinsetSumDef φ η β ε T Δ γ ψ R))) ≤
      N ^ 2 * (80 * Fintype.card G / c1) * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) :=
    aux_sym_969.trans (mul_le_mul_of_nonneg_left h_step_18853 (by positivity))
  have hB' := mul_le_mul_of_nonneg_left hB (show 0 ≤ (Fintype.card G : ℝ) * N ^ 2 by positivity)
  have hc : (Fintype.card G : ℝ) * (6570 / c1 ^ 2) + 2 / c1 ^ 2 + 80 * Fintype.card G / c1 ≤
      7000 * ((Fintype.card G : ℝ) + 1) * (1 / c1 ^ 2 + 1 / c1) := by
    have h1 : 0 < 1 / c1 ^ 2 := by positivity
    have h2 : 0 < 1 / c1 := by positivity
    have e1 : (Fintype.card G : ℝ) * (6570 / c1 ^ 2) = 6570 * Fintype.card G * (1 / c1 ^ 2) := by ring
    have e2 : (2 : ℝ) / c1 ^ 2 = 2 * (1 / c1 ^ 2) := by ring
    have aux_sym_7858 : 80 * (Fintype.card G : ℝ) / c1 = 80 * Fintype.card G * (1 / c1) := by ring
    rw [e1, e2, aux_sym_7858]
    have h3 : 0 ≤ (Fintype.card G : ℝ) * (1 / c1 ^ 2) := by positivity
    have h4 : 0 ≤ (Fintype.card G : ℝ) * (1 / c1) := by positivity
    have aux_sym_755 : 7000 * ((Fintype.card G : ℝ) + 1) * (1 / c1 ^ 2 + 1 / c1) =
        7000 * ((Fintype.card G : ℝ) * (1 / c1 ^ 2)) + 7000 * ((Fintype.card G : ℝ) * (1 / c1)) +
          7000 * (1 / c1 ^ 2) + 7000 * (1 / c1) := by ring
    rw [aux_sym_755]
    linarith
  have hA : (Fintype.card G : ℝ) * N ^ 2 * (6570 / c1 ^ 2 * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T))) +
      N ^ 2 * (2 / c1 ^ 2) * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) + N ^ 2 * (80 * Fintype.card G / c1) * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) ≤
      N ^ 2 * (7000 * ((Fintype.card G : ℝ) + 1) * (1 / c1 ^ 2 + 1 / c1) * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T))) := by
    have h_step_1054 : 0 ≤ ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) := by linarith
    have := mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg N) h_step_1054)
    calc _ = ((Fintype.card G : ℝ) * (6570 / c1 ^ 2) + 2 / c1 ^ 2 + 80 * Fintype.card G / c1) *
          (N ^ 2 * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T))) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have hsplit : N * integralSumDef_3 T (expDef_29 (complexFinsetSumDef φ η β ε T Δ γ ψ R)) * (N * aux_sym_127 T (expDef_29 (complexFinsetSumDef φ η β ε T Δ γ ψ R))) / Fintype.card G =
      N ^ 2 * (integralSumDef_3 T (expDef_29 (complexFinsetSumDef φ η β ε T Δ γ ψ R)) * aux_sym_127 T (expDef_29 (complexFinsetSumDef φ η β ε T Δ γ ψ R)) / Fintype.card G) := by ring
  have aux_sym_4200 : Real.exp (ε * T) * (1 + N * integralSumDef_3 T (expDef_29 (complexFinsetSumDef φ η β ε T Δ γ ψ R))) =
      Real.exp (ε * T) + Real.exp (ε * T) * (N * integralSumDef_3 T (expDef_29 (complexFinsetSumDef φ η β ε T Δ γ ψ R))) := by ring
  have hmul : (Fintype.card G : ℝ) * (N ^ 2 * ∑ r ∈ Finset.range R, (730 * Δ ^ 2 / c1 ^ 2 * ((2 * ε * T / (2 * ε * T + (r : ℝ) * Δ)) ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) * (|C1| * ((2 * ε * T + (r : ℝ) * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1))) =
      (Fintype.card G : ℝ) * N ^ 2 * ∑ r ∈ Finset.range R, (730 * Δ ^ 2 / c1 ^ 2 * ((2 * ε * T / (2 * ε * T + (r : ℝ) * Δ)) ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) * (|C1| * ((2 * ε * T + (r : ℝ) * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1)) := by ring
  rw [hsplit, aux_sym_4200, hmul] at h_step_7688
  have h_step_2030 : N ^ 2 * integralPrimeLogDef_2 sh K0 T (expDef_29 (complexFinsetSumDef φ η β ε T Δ γ ψ R)) ≤ N ^ 2 * (integralSumDef_3 T (expDef_29 (complexFinsetSumDef φ η β ε T Δ γ ψ R)) * aux_sym_127 T (expDef_29 (complexFinsetSumDef φ η β ε T Δ γ ψ R)) /
      Fintype.card G + 7000 * ((Fintype.card G : ℝ) + 1) * (1 / c1 ^ 2 + 1 / c1) * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T))) := by
    rw [mul_add]
    linarith
  exact le_of_mul_le_mul_left h_step_2030 (by positivity)

end aux_sym_10207.AuxNs1330
