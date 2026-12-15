module
public import Proofs.CombinatoricsGraph.CurveReductionCoeffNormLe
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticNs3446Part2
public import Proofs.WittSubspace.CurveReductionWittSubspace912
public import Proofs.ArtinGalois.CurveReductionCoreArithmeticCard

@[expose] public section

noncomputable section

open Arithmetic2.V.EffectiveForm

namespace Arithmetic2.CurveReduction

variable {G : ℕ → ℕ} {i b : ℕ} {s : ArtinGaloisNs502}

private theorem card_le_lem_828 (hG : CoreArithmeticNs3170 G) (h : s.CoreArithmeticNs3446 (G^[i] b)) :
    2 ^ (s.σ.coreArithmeticDef_362 * s.β.d) * ((s.β.r + 2) ^ s.β.r) ^
      (s.σ.coreArithmeticDef_362 * s.β.d + Fintype.card (CoreArithmeticStruct444 s.σ.g) * s.coreArithmeticDef_822) ≤ G^[i + 15] b := by
  have hn : s.σ.coreArithmeticDef_362 * s.β.d ≤ G^[i + 4] b :=
    hG.tensor_liouville_le_lem_8 (h.model.core_arithmetic_le_lem_2126 hG) (hG.up h.branch.degree (by omega))
  have norm_le_lem_480 : s.β.r + 2 ≤ G^[i + 2] b := hG.combinatorics_graph_le_lem_26 (hG.combinatorics_graph_le_lem_26 h.branch.values)
  have deriv_coeff_nat_deg_le_lem_6 : (s.β.r + 2) ^ s.β.r ≤ G^[i + 3] b := hG.artin_galois_le_of_nat_deg_lem norm_le_lem_480 (hG.up h.branch.values (by omega))
  have hF : Fintype.card (CoreArithmeticStruct444 s.σ.g) ≤ G^[i + 11] b := by
    rw [← Nat.card_eq_fintype_card]; exact card_le_lem_760 hG h.model.genus
  have hE : s.σ.coreArithmeticDef_362 * s.β.d + Fintype.card (CoreArithmeticStruct444 s.σ.g) * s.coreArithmeticDef_822 ≤ G^[i + 13] b :=
    hG.log_le_lem_14 (hG.up hn (by omega)) (hG.tensor_liouville_le_lem_8 hF (hG.up (h.deg_le_lem_70 hG) (by omega)))
  exact hG.tensor_liouville_le_lem_8 (hG.up (hG.core_arithmetic_le_lem_770 hn) (by omega)) (hG.artin_galois_le_of_nat_deg_lem (hG.up deriv_coeff_nat_deg_le_lem_6 (by omega)) hE)

theorem ArtinGaloisNs502.CoreArithmeticNs3446.core_arithmetic_le_lem_4852 (hG : CoreArithmeticNs3170 G) (h : s.CoreArithmeticNs3446 (G^[i] b)) :
    s.cardDef_106 ≤ (G^[i + 40] b : ℕ) := by
  have hC : IsCoeffNormSumLePred s.logSumDef_4 ≤ (G^[i + 30] b : ℕ) := by
    have := combinatorics_graph_le_lem_152 hG (h.card_le_lem_1214 hG)
    rwa [show i + 20 + 10 = i + 30 by omega] at this
  have hM := hG.combinatorics_graph_le_lem_20 (i := i + 30) (hG.up (card_le_lem_828 hG h) (by omega))
  have hR : ((s.β.r + 2 : ℕ) : ℝ) ≤ (G^[i + 31] b : ℕ) :=
    hG.combinatorics_graph_le_lem_20 (hG.up (hG.combinatorics_graph_le_lem_26 (hG.combinatorics_graph_le_lem_26 h.branch.values)) (by omega))
  have heq : s.cardDef_106 = IsCoeffNormSumLePred s.logSumDef_4 * ((2 ^ (s.σ.coreArithmeticDef_362 * s.β.d) * ((s.β.r + 2) ^ s.β.r) ^
      (s.σ.coreArithmeticDef_362 * s.β.d + Fintype.card (CoreArithmeticStruct444 s.σ.g) * s.coreArithmeticDef_822) : ℕ) : ℝ) + ((s.β.r + 2 : ℕ) : ℝ) := by
    rw [ArtinGaloisNs502.cardDef_106]; push_cast; ring
  rw [heq]
  exact hG.combinatorics_graph_le_lem_2032 (hG.combinatorics_graph_le_lem_586 (hG.combinatorics_graph_le_lem_1360 hC hM (Nat.cast_nonneg _)) hR) (by omega)

private theorem core_arithmetic_le_lem_1110 (hG : CoreArithmeticNs3170 G) (h : s.CoreArithmeticNs3446 (G^[i] b)) :
    (s.σ.coreArithmeticDef_362 * s.β.d) ^ 2 * 2 ^ (s.σ.coreArithmeticDef_362 * s.β.d) * ((s.σ.coreArithmeticDef_362 * s.β.d * (4 * s.wittSubspaceDef_754) + 1) *
      (2 * (coreArithmeticDef_1262 s.σ.g 4 + 1)) ^ (s.σ.coreArithmeticDef_362 * s.β.d - 1)) ≤ G^[i + 17] b := by
  have hn : s.σ.coreArithmeticDef_362 * s.β.d ≤ G^[i + 4] b :=
    hG.tensor_liouville_le_lem_8 (h.model.core_arithmetic_le_lem_2126 hG) (hG.up h.branch.degree (by omega))
  have hA : (s.σ.coreArithmeticDef_362 * s.β.d) ^ 2 * 2 ^ (s.σ.coreArithmeticDef_362 * s.β.d) ≤ G^[i + 6] b :=
    hG.tensor_liouville_le_lem_8 (hG.artin_galois_le_of_nat_deg_lem hn (hG.combinatorics_graph_le_lem_30 (i := i + 2) (by norm_num))) (hG.core_arithmetic_le_lem_770 hn)
  have hP : 4 * s.wittSubspaceDef_754 ≤ G^[i + 13] b := hG.tensor_liouville_le_lem_8 (hG.combinatorics_graph_le_lem_30 (i := i + 10) (by norm_num)) (h.core_arithmetic_le_lem_3072 hG)
  have hB : s.σ.coreArithmeticDef_362 * s.β.d * (4 * s.wittSubspaceDef_754) + 1 ≤ G^[i + 15] b :=
    hG.combinatorics_graph_le_lem_26 (hG.tensor_liouville_le_lem_8 (hG.up hn (by omega)) hP)
  have hS : coreArithmeticDef_1262 s.σ.g 4 ≤ G^[i + 6] b :=
    core_arithmetic_le_lem_6530 hG (i := i + 2) (hG.up h.model.genus (by omega)) (hG.combinatorics_graph_le_lem_30 (i := i) (by norm_num))
  have hS2 : 2 * (coreArithmeticDef_1262 s.σ.g 4 + 1) ≤ G^[i + 8] b :=
    hG.tensor_liouville_le_lem_8 (hG.combinatorics_graph_le_lem_30 (i := i + 5) (by norm_num)) (hG.combinatorics_graph_le_lem_26 hS)
  have val_fld_3972 : (2 * (coreArithmeticDef_1262 s.σ.g 4 + 1)) ^ (s.σ.coreArithmeticDef_362 * s.β.d - 1) ≤ G^[i + 9] b :=
    hG.artin_galois_le_of_nat_deg_lem hS2 (hG.up (hG.combinatorics_graph_le_lem_32 hn) (by omega))
  exact hG.tensor_liouville_le_lem_8 (hG.up hA (by omega)) (hG.tensor_liouville_le_lem_8 (hG.up hB (by omega)) (hG.up val_fld_3972 (by omega)))

theorem ArtinGaloisNs502.CoreArithmeticNs3446.exp_le_lem_134 (hG : CoreArithmeticNs3170 G) (h : s.CoreArithmeticNs3446 (G^[i] b)) {c Q x : ℝ} (hc : c ≤ (G^[i] b : ℕ))
    (hQ : 0 ≤ Q) (hx : 1 ≤ x) (hQx : Q ≤ Real.exp (c * x)) :
    s.core_arithmetic_prop_of_card_lem_40 Q ≤ Real.exp ((G^[i + 40] b : ℕ) * x) := by
  have hx0 : 0 ≤ x := by linarith
  obtain ⟨n, hn⟩ : ∃ n, n = s.σ.coreArithmeticDef_362 * s.β.d := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = n ^ 2 * 2 ^ n * ((n * (4 * s.wittSubspaceDef_754) + 1) *
      (2 * (coreArithmeticDef_1262 s.σ.g 4 + 1)) ^ (n - 1)) := ⟨_, rfl⟩
  have h_le_hyp_2772 : (K : ℝ) ≤ (G^[i + 18] b : ℕ) := hG.combinatorics_graph_le_lem_20 (hG.up (by rw [hK, hn]; exact core_arithmetic_le_lem_1110 hG h) (by omega))
  have heq : s.core_arithmetic_prop_of_card_lem_40 Q = (K : ℝ) * Q ^ (n - 1 + 1) := by
    rw [ArtinGaloisNs502.core_arithmetic_prop_of_card_lem_40, ← hn, mul_pow, hK]
    push_cast
    ring
  have hm : n - 1 + 1 ≤ G^[i + 5] b := by
    have : n ≤ G^[i + 4] b := hn ▸ hG.tensor_liouville_le_lem_8 (h.model.core_arithmetic_le_lem_2126 hG) (hG.up h.branch.degree (by omega))
    exact hG.combinatorics_graph_le_lem_26 (hG.combinatorics_graph_le_lem_32 this)
  have hc' : max c 0 ≤ (G^[i + 17] b : ℕ) := hG.combinatorics_graph_le_lem_2032 (max_le hc (Nat.cast_nonneg _)) (by omega)
  have abs_eq_lem_1044 : max c 0 * ((n - 1 + 1 : ℕ) : ℝ) ≤ (G^[i + 18] b : ℕ) :=
    hG.combinatorics_graph_le_lem_1360 hc' (hG.combinatorics_graph_le_lem_20 (hG.up hm (by omega))) (Nat.cast_nonneg _)
  have hL : (K : ℝ) + max c 0 * ((n - 1 + 1 : ℕ) : ℝ) ≤ (G^[i + 40] b : ℕ) :=
    hG.combinatorics_graph_le_lem_2032 (hG.combinatorics_graph_le_lem_586 h_le_hyp_2772 abs_eq_lem_1044) (by omega)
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

end Arithmetic2.CurveReduction
