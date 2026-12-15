module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618FinrankCardEq
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CombinatoricsGraphNs232
public import Proofs.ArtinGalois.AnalyticZeroFreeArtinGaloisEq
public import Proofs.ArtinGalois.FieldIdealZmod
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618LogExpPrime

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs192
open AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem log_prime_sum_le_lem_14 {c m vr Z : ℝ} {sh : ℕ → ℝ} (hc : 0 < c) (hm : 1 ≤ m) (h_step_hyp_868 : 0 < vr)
    (h_coeff_eq_hyp_48 : ∀ p, 0 ≤ sh p ∧ sh p ≤ 1) :
    ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, sh p * Real.log p *
        (integralDef_44 (m ^ 2 / p) / m ^ 2 - integralDef_44 (vr * m ^ 2 / p) / (vr * m ^ 2)) ≤
      ∑ P ∈ (Finset.Icc ⌈8 * c * m⌉₊ ⌊Z⌋₊).subtype Nat.Prime, sh (P : ℕ) * Real.log ((P : ℕ) : ℝ) *
        (integralDef_44 (m ^ 2 / ((P : ℕ) : ℝ)) / m ^ 2 -
          integralDef_44 (vr * m ^ 2 / ((P : ℕ) : ℝ)) / (vr * m ^ 2)) +
        16 * c * (4 + 2 * Real.log m) / m := by
  set κ := integralDef_44 with h_step_hyp_31482
  set N := ⌈8 * c * m⌉₊ with hN
  have matrix_linear_eq_zero_lem_508 : 0 < m ^ 2 := by positivity
  rw [Finset.sum_subtype_eq_sum_filter (f := fun p : ℕ => sh p * Real.log (p : ℝ) *
    (κ (m ^ 2 / (p : ℝ)) / m ^ 2 - κ (vr * m ^ 2 / (p : ℝ)) / (vr * m ^ 2)))]
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime) (fun p => N ≤ p)]
  have e1 : ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime).filter (fun p => N ≤ p) =
      (Finset.Icc N ⌊Z⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Iic]
    tauto
  rw [e1]
  have h_step_hyp_47216 := AnalyticZeroFree.prime_sum_le_lem_26 (κ := κ)
    (fun y hy => ⟨convex_measure_le_lem_1222 hy.le, abs_le_lem_2258 hy⟩) hc hm
  have hsub : ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime).filter (fun p => ¬ N ≤ p) ⊆
      (Finset.Ioo 0 N).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Iic, not_le] at hp ⊢
    exact ⟨⟨hp.1.2.pos, hp.2⟩, hp.1.2⟩
  have h2 : ∑ p ∈ ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime).filter (fun p => ¬ N ≤ p),
      sh p * Real.log (p : ℝ) * (κ (m ^ 2 / (p : ℝ)) / m ^ 2 - κ (vr * m ^ 2 / (p : ℝ)) / (vr * m ^ 2)) ≤
      ∑ p ∈ (Finset.Ioo 0 N).filter Nat.Prime, Real.log (p : ℝ) * (κ (m ^ 2 / (p : ℝ)) / m ^ 2) := by
    refine le_trans (Finset.sum_le_sum fun p _ => ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
    · have schemes_curves_mem_lem_272 : 0 ≤ κ (m ^ 2 / (p : ℝ)) / m ^ 2 :=
        div_nonneg (convex_measure_le_lem_1222 (by positivity)) matrix_linear_eq_zero_lem_508.le
      have core_arithmetic_eq_lem_1694 : 0 ≤ κ (vr * m ^ 2 / (p : ℝ)) / (vr * m ^ 2) :=
        div_nonneg (convex_measure_le_lem_1222 (by positivity)) (by positivity)
      have hl := Real.log_natCast_nonneg p
      have hs := h_coeff_eq_hyp_48 p
      nlinarith [mul_nonneg (mul_nonneg hs.1 hl) core_arithmetic_eq_lem_1694, mul_nonneg (sub_nonneg.2 hs.2) (mul_nonneg hl schemes_curves_mem_lem_272)]
    · intro p _ _
      exact mul_nonneg (Real.log_natCast_nonneg p)
        (div_nonneg (convex_measure_le_lem_1222 (by positivity)) matrix_linear_eq_zero_lem_508.le)
  linarith

theorem artin_galois_le_lem_44 (σ : L ≃ₐ[ℚ] L) (p : ℕ) : 0 ≤ idealDiscrPrimeDef L σ p ∧ idealDiscrPrimeDef L σ p ≤ 1 := by
  obtain ⟨h_ne_zero_hyp_1144, h_step_hyp_27450, -⟩ := discr_prime_lt_lem L
  exact ⟨h_ne_zero_hyp_1144 σ p, (Finset.single_le_sum (fun c _ => h_ne_zero_hyp_1144 c p) (Finset.mem_univ σ)).trans (h_step_hyp_27450 p)⟩

theorem artin_galois_eq_of_prime_lem_116 {q : Nat.Primes} (hq : (q : ℕ) ∈ primeAbsDef_8 L) : ∃ p : CoreArithmeticNs226 L, p.1.P = q := by
  have h_step_hyp_58940 : CoreArithmeticNs3170 L q := by
    obtain ⟨-, h1⟩ := hq
    unfold idealDiscrPrimeDef at h1
    split_ifs at h1 with h
    · exact h.2
    · exact absurd h1 (by norm_num)
  haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
  have hc := finrank_card_eq_of_discr_lem (L := L) (q : ℕ) h_step_hyp_58940
  have hpos : 0 < Nat.card (𝓞 L →+* AlgebraicClosure (ZMod (q : ℕ))) := by
    rw [hc]; exact Module.finrank_pos
  obtain ⟨ι⟩ := (Nat.card_pos_iff.1 hpos).1
  exact ⟨⟨⟨q, ι⟩, h_step_hyp_58940⟩, rfl⟩

theorem log_sum_mem_of_prime_lem (w : CombinatoricsGraphNs232 L) (σ : L ≃ₐ[ℚ] L) (S : Finset Nat.Primes) (f : Nat.Primes → ℝ) :
    ∑ p ∈ combinatorics_graph_eq_lem_5732 σ S, w.galoisLogCardDef p * f p.1.P = ∑ P ∈ S, idealDiscrPrimeDef L σ (P : ℕ) * Real.log (P : ℕ) * f P := by
  rw [← finrank_log_mem_of_prime_lem σ S f]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hd : (Fintype.card w.D : ℝ) = Module.finrank ℚ L := by
    exact_mod_cast (Module.finrank_eq_card_basis w.b).symm
  simp only [Ext.galoisLogCardDef, hd]

theorem artin_galois_le_lem_2076 {c m M a r hi top Q : ℝ} (hc1 : 1 ≤ c) (hm0 : 0 < m) (hmM : m * M = a) (ha0 : 0 < a)
    (hr : r ≤ 2) (hhi : M / c ≤ hi) (htop : r * a = top) (hQ : 32 * c * m ≤ Q) : 16 * top ≤ Q * hi := by
  have hc0 : (0 : ℝ) < c := by linarith
  have prop_fld_1538 : 0 ≤ M := by
    by_contra h
    push_neg at h
    nlinarith
  have e1 : 32 * c * m * (M / c) = 32 * a := by rw [← hmM]; field_simp
  have e2 : 32 * c * m * (M / c) ≤ Q * hi :=
    mul_le_mul hQ hhi (div_nonneg prop_fld_1538 hc0.le) (le_trans (mul_nonneg (by linarith) hm0.le) hQ)
  have matrix_linear_eq_lem_9940 : r * a ≤ 2 * a := mul_le_mul_of_nonneg_right hr ha0.le
  rw [← htop]; linarith

theorem artin_galois_le_lem_1348 {inf_place_fld_8 j₀ m : ℝ} {c : ℕ} (hc : 1 ≤ c) (hm : 2 ≤ m) (hj : 0 < j₀) (hκ : inf_place_fld_8 ≤ m) :
    inf_place_fld_8 * j₀ / (j₀ * m ^ c) ≤ 1 := by
  rw [div_le_one (by positivity)]
  have e1 : m ≤ m ^ c := le_self_pow₀ (by linarith) (by omega)
  have matrix_linear_eq_lem_9940 := mul_le_mul_of_nonneg_right (hκ.trans e1) hj.le
  linarith

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs192
