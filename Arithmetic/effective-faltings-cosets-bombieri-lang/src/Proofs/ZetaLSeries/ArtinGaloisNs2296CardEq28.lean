module
public import Proofs.LinearRecurrence.ArtinGaloisNs2296SeparableLePred6

public section

noncomputable section

namespace Corollaries.ArtinGaloisNs2296

open Polynomial Finset Real Filter Topology

private lemma card_eq_lem_28 {q : ℕ} (hq : 0 < q) : absDef_74 X q = 1 := by
  unfold absDef_74
  rw [Finset.card_eq_one]
  refine ⟨0, ?_⟩
  ext m
  simp only [eval_X, mem_filter, mem_range, mem_singleton, Int.natCast_dvd_natCast]
  constructor
  · rintro ⟨hm, hd⟩
    exact Nat.eq_zero_of_dvd_of_lt hd hm
  · rintro rfl
    exact ⟨hq, dvd_zero q⟩

private def tendstoProdDef (n : ℕ) : ℝ :=
  ∏ p ∈ Nat.primesBelow n, (1 - ((p : ℝ) ^ 2)⁻¹)

private lemma tendsto_prop_lem_4 :
    Tendsto tendstoProdDef atTop (𝓝 (6 / π ^ 2)) := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  have hz := (riemannZeta_eulerProduct hs).inv₀ (by
    rw [riemannZeta_two]
    exact div_ne_zero (pow_ne_zero _ (by exact_mod_cast pi_ne_zero)) (by norm_num))
  rw [riemannZeta_two] at hz
  have core_arithmetic_eq_of_has_deriv_lem_2 := (Complex.continuous_re.tendsto _).comp hz
  have key : ∀ n : ℕ, ((∏ p ∈ Nat.primesBelow n, (1 - (p : ℂ) ^ (-(2 : ℂ)))⁻¹)⁻¹) =
      ((tendstoProdDef n : ℝ) : ℂ) := by
    intro n
    rw [← Finset.prod_inv_distrib]
    simp only [inv_inv, tendstoProdDef, Complex.ofReal_prod, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast,
      Complex.cpow_neg, Complex.cpow_ofNat]
  have zmodDef_48 : ((((π : ℂ) ^ 2 / 6)⁻¹).re) = 6 / π ^ 2 := by
    rw [inv_div, show (6 : ℂ) / (π : ℂ) ^ 2 = ((6 / π ^ 2 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_re _
  rw [zmodDef_48] at core_arithmetic_eq_of_has_deriv_lem_2
  refine core_arithmetic_eq_of_has_deriv_lem_2.congr (fun n => ?_)
  simp only [Function.comp_apply, key, Complex.ofReal_re]

private lemma zeta_lseries_le_lem_6 (p : ℕ) :
    0 ≤ 1 - ((p : ℝ) ^ 2)⁻¹ ∧ 1 - ((p : ℝ) ^ 2)⁻¹ ≤ 1 := by
  refine ⟨?_, by simp [inv_nonneg]⟩
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · have h1 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hp)
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ h1)

private lemma zeta_lseries_subset_lem : Antitone tendstoProdDef := by
  intro m n hmn
  unfold tendstoProdDef
  have hsub : Nat.primesBelow m ⊆ Nat.primesBelow n := by
    intro p hp
    simp only [Nat.primesBelow, mem_filter, mem_range] at hp ⊢
    exact ⟨lt_of_lt_of_le hp.1 hmn, hp.2⟩
  rw [← Finset.prod_sdiff hsub]
  refine mul_le_of_le_one_left (prod_nonneg fun p _ => (zeta_lseries_le_lem_6 p).1) ?_
  exact Finset.prod_le_one₀ (fun p _ => (zeta_lseries_le_lem_6 p).1)
    (fun p _ => (zeta_lseries_le_lem_6 p).2)

theorem prime_prod_mem_lem_2 : IsPolyEqPred2 := by
  unfold IsPolyEqPred2 primeProdDef_2
  have hfac : ∀ z : ℕ, (∏ p ∈ (range (z + 1)).filter Nat.Prime,
      (1 - (absDef_74 X (p ^ 2) : ℝ) / (p : ℝ) ^ 2)) =
        tendstoProdDef (z + 1) := by
    intro z
    unfold tendstoProdDef Nat.primesBelow
    refine prod_congr rfl fun p hp => ?_
    have hp0 : 0 < p ^ 2 := pow_pos (mem_filter.mp hp).2.pos 2
    rw [card_eq_lem_28 hp0, Nat.cast_one, one_div]
  simp only [hfac]
  have hanti : Antitone fun z : ℕ => tendstoProdDef (z + 1) :=
    fun a b hab => zeta_lseries_subset_lem (Nat.add_le_add_right hab 1)
  have hbdd : BddBelow (Set.range fun z : ℕ => tendstoProdDef (z + 1)) :=
    ⟨0, by rintro _ ⟨z, rfl⟩; exact prod_nonneg fun p _ => (zeta_lseries_le_lem_6 p).1⟩
  exact tendsto_nhds_unique (tendsto_atTop_ciInf hanti hbdd)
    (tendsto_prop_lem_4.comp (tendsto_add_atTop_nat 1))

end Corollaries.ArtinGaloisNs2296
