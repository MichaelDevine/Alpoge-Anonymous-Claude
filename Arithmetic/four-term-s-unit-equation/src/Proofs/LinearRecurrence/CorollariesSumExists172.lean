module
public import Proofs.AbelianHeights.CorollariesAbelianHeights406
public import Proofs.AbelianHeights.CorollariesCoreArithmetic444
public import Proofs.AbelianHeights.CorollariesAbelianHeightsLePart16
public import Proofs.CombinatoricsGraph.CorollariesCombinatoricsGraph598
public import Proofs.LinearRecurrence.CorollariesAbsLeCoeff
public import Proofs.AbelianHeights.CorollariesAbelianHeightsNePart6

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement

def sum_exists_lem_172 (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (combinatoricsGraphDef_294 s.1, IsCombinatoricsGraphLePred46 s.1 s.2.1, s.1 * (s.2.2 + 1))

def separableAbsAbsDef : ℕ → ℕ × ℕ × ℕ → ℕ
  | 0, s => abelianHeightsDef_298 s.1 s.2.1 s.2.2
  | k + 1, s => max (abelianHeightsDef_298 s.1 s.2.1 s.2.2) (separableAbsAbsDef k (sum_exists_lem_172 s))

def IsSeparableAbsEqZeroPred : ℕ → ℕ × ℕ × ℕ → ℕ
  | 0, s => abelianHeightsDef_632 s.1 s.2.1 s.2.2
  | k + 1, s => max (abelianHeightsDef_632 s.1 s.2.1 s.2.2)
      (IsSeparableAbsEqZeroPred k (sum_exists_lem_172 s) + IsAbelianHeightsLePred74 (combinatoricsGraphDef_294 s.1) (IsCombinatoricsGraphLePred46 s.1 s.2.1) +
        coreArithmeticDef_444 (combinatoricsGraphDef_294 s.1) (IsCombinatoricsGraphLePred46 s.1 s.2.1 + s.2.1))

private theorem linear_recurrence_prop_of_separable_lem_10 {f : ℚ[X]} (hf : f.Separable) (h0 : IsNcardAbsEqZeroPred2 f = 0)
    {s : ℕ × ℕ × ℕ} (hs : AbelianHeightsNs242 f s.1 s.2.1) (D : ℕ) (hD : abelianHeightsDef_298 s.1 s.2.1 s.2.2 ≤ D)
    (F : Type) [Field F] [NumberField F] (B : ℝ) (hB : IsAbelianHeightsNeZeroPred62 F (1 / ((D : ℝ) + 1)) B) :
    IsNatDegNeZeroPred4 F f (1 / ((s.2.2 : ℝ) + 1)) (B + abelianHeightsDef_632 s.1 s.2.1 s.2.2) := by
  obtain ⟨c, l, hc, rfl, hle, hl⟩ := poly_card_exists_of_separable_lem hf h0 hs
  refine poly_prod_mem_of_card_lem hc hle hl hs s.2.2 F B (abelian_heights_prop_lem_346 (by positivity) ?_ hB)
  have : (abelianHeightsDef_298 s.1 s.2.1 s.2.2 : ℝ) ≤ D := by exact_mod_cast hD
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem linear_recurrence_prop_of_separable_lem_16 (k : ℕ) (s : ℕ × ℕ × ℕ) (f : ℚ[X]) (hf : f.Separable)
    (hk : IsNcardAbsEqZeroPred2 f ≤ k) (hs : AbelianHeightsNs242 f s.1 s.2.1) (F : Type) [Field F] [NumberField F] (B : ℝ)
    (hB : IsAbelianHeightsNeZeroPred62 F (1 / ((separableAbsAbsDef k s : ℝ) + 1)) B) :
    IsNatDegNeZeroPred4 F f (1 / ((s.2.2 : ℝ) + 1)) (B + IsSeparableAbsEqZeroPred k s) := by
  induction k generalizing s f with
  | zero => exact linear_recurrence_prop_of_separable_lem_10 hf (Nat.le_zero.mp hk) hs _ le_rfl F B hB
  | succ k ih =>
    obtain ⟨e, H, n⟩ := s
    simp only at hs hB ⊢
    have h_le_hyp_7496 : abelianHeightsDef_632 e H n ≤ IsSeparableAbsEqZeroPred (k + 1) (e, H, n) := le_max_left _ _
    have h_step_hyp_31192 : IsSeparableAbsEqZeroPred k (sum_exists_lem_172 (e, H, n)) + IsAbelianHeightsLePred74 (combinatoricsGraphDef_294 e) (IsCombinatoricsGraphLePred46 e H) +
        coreArithmeticDef_444 (combinatoricsGraphDef_294 e) (IsCombinatoricsGraphLePred46 e H + H) ≤ IsSeparableAbsEqZeroPred (k + 1) (e, H, n) := le_max_right _ _
    have h_le_hyp_6750 : abelianHeightsDef_298 e H n ≤ separableAbsAbsDef (k + 1) (e, H, n) := le_max_left _ _
    have h_step_hyp_15442 : separableAbsAbsDef k (sum_exists_lem_172 (e, H, n)) ≤ separableAbsAbsDef (k + 1) (e, H, n) := le_max_right _ _
    rcases Nat.eq_zero_or_pos (IsNcardAbsEqZeroPred2 f) with h0 | hpos
    · refine abelian_heights_prop_lem_616 ?_ (linear_recurrence_prop_of_separable_lem_10 (s := (e, H, n)) hf h0 hs _ h_le_hyp_6750 F B hB)
      have : (abelianHeightsDef_632 e H n : ℝ) ≤ IsSeparableAbsEqZeroPred (k + 1) (e, H, n) := by exact_mod_cast h_le_hyp_7496
      simp only at this ⊢
      linarith
    obtain ⟨p, g, G, hp1, hpf, hg, hlt, hcomp, h_ne_zero_hyp_1506, hN, hfG, hps, hgs, h_le_hyp_6126⟩ := deriv_separable_nat_deg_exists_lem hf hpos hs
    have hH : 1 ≤ H := by obtain ⟨m, hm0, h_log_height_le_hyp_20, -⟩ := hs; omega
    have h_le_hyp_1782 : 1 ≤ IsCombinatoricsGraphLePred46 e H := hH.trans (combinatorics_graph_le_lem_220 e H)
    have hfe : f.natDegree ≤ e := by
      obtain ⟨m, hm0, -, h_norm_le_hyp_160, -⟩ := hs
      rwa [natDegree_C_mul (by exact_mod_cast hm0.ne')] at h_norm_le_hyp_160
    have hd : p.natDegree ≤ e := (natDegree_le_of_dvd hpf hf.ne_zero).trans hfe
    have hBg : IsAbelianHeightsNeZeroPred62 F (1 / ((separableAbsAbsDef k (sum_exists_lem_172 (e, H, n)) : ℝ) + 1)) B := by
      refine abelian_heights_prop_lem_346 (by positivity) (one_div_le_one_div_of_le (by positivity) ?_) hB
      have : (separableAbsAbsDef k (sum_exists_lem_172 (e, H, n)) : ℝ) ≤ separableAbsAbsDef (k + 1) (e, H, n) := by
        exact_mod_cast h_step_hyp_15442
      linarith
    have hlg := ih (sum_exists_lem_172 (e, H, n)) g hg (by omega) (hgs.coeff_nat_deg_abs_le_lem_18 h_le_hyp_1782) hBg
    have hε : 1 / (((sum_exists_lem_172 (e, H, n)).2.2 : ℝ) + 1) ≤ (1 / ((n : ℝ) + 1)) / p.natDegree := by
      have hd' : (p.natDegree : ℝ) ≤ e := by exact_mod_cast hd
      have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ p.natDegree := by exact_mod_cast hp1
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
      simp only [sum_exists_lem_172]
      push_cast
      nlinarith
    have prop_fld_734 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h_le_hyp_14444 : -log 2 ≤ B := abelian_heights_ne_zero_lem_96 F _ B (by positivity) hB
    have h_eq_hyp_7112 := abelian_heights_prop_of_deriv_nat_deg_lem hp1 hcomp h_ne_zero_hyp_1506 hN hps hgs h_le_hyp_6126 (by positivity) (Nat.cast_nonneg _) F B h_le_hyp_14444
      (abelian_heights_prop_lem_598 hε hlg)
    have h_card_hyp_48 : AbelianHeightsNs242 G (combinatoricsGraphDef_294 e) (IsCombinatoricsGraphLePred46 e H + H) := (h_le_hyp_6126.coeff_nat_deg_abs_le_lem_18 h_le_hyp_1782).mono le_rfl (by omega)
    have hfq : AbelianHeightsNs242 f (combinatoricsGraphDef_294 e) (IsCombinatoricsGraphLePred46 e H + H) := hs.mono (combinatorics_graph_le_lem_2456 e) (by omega)
    have artin_galois_eq_lem_5610 := abelian_heights_prop_lem_204 h_ne_zero_hyp_1506 hfG h_card_hyp_48 hfq (by positivity) prop_fld_734 F _
      (by have : (0 : ℝ) ≤ (IsSeparableAbsEqZeroPred k (sum_exists_lem_172 (e, H, n)) : ℝ) + IsAbelianHeightsLePred74 (combinatoricsGraphDef_294 e) (IsCombinatoricsGraphLePred46 e H) :=
            by positivity
          linarith) h_eq_hyp_7112
    refine abelian_heights_prop_lem_616 ?_ artin_galois_eq_lem_5610
    have : ((IsSeparableAbsEqZeroPred k (sum_exists_lem_172 (e, H, n)) + IsAbelianHeightsLePred74 (combinatoricsGraphDef_294 e) (IsCombinatoricsGraphLePred46 e H) +
        coreArithmeticDef_444 (combinatoricsGraphDef_294 e) (IsCombinatoricsGraphLePred46 e H + H) : ℕ) : ℝ) ≤ IsSeparableAbsEqZeroPred (k + 1) (e, H, n) := by
      exact_mod_cast h_step_hyp_31192
    push_cast at this
    linarith

end Corollaries
