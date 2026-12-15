import Proofs.CoreArithmetic.GenusMatrixLinearLe
import Proofs.CoreArithmetic.CoreArithmeticNs1042ConvexMeasureStruct48

noncomputable section

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs1042

open Genus.ArtinGaloisNs2220
open Genus.ArtinGaloisNs2220 Set Cone Genus
open scoped LaurentSeries

namespace CoreArithmeticNs2048

theorem core_arithmetic_iff_lem_630 {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {γ : Γ} (h0 : 0 < γ)
    (h1 : γ < 1) (m n : ℤ) : γ ^ m ≤ γ ^ n ↔ n ≤ m :=
  zpow_le_zpow_iff_right_of_lt_one₀ h0 h1

theorem matrix_linear_prop_of_matrix_lem {Γ ι κ : Type*} [LinearOrderedCommGroupWithZero Γ] [Fintype ι] [Nonempty ι] {γ : Γ}
    (h0 : 0 < γ) (h1 : γ < 1) (P : Finset κ) (wt : κ → ℤ) (W : ℕ)
    (hw : ∀ p ∈ P, 0 < wt p ∧ wt p ∣ (W : ℤ))
    (c : ι → κ → Γ) (coeff_ne_zero_of_val_lem : ∀ a, ∃ p ∈ P, c a p ≠ 0)
    (deriv_coeff_nat_deg_le_lem_6 : ∀ a p, c a p ≠ 0 → ∃ n : ℤ, c a p = (γ ^ n) ^ W) : ∃ e : ℤ,
    (∀ j : ℤ, (∀ a, ∃ p ∈ P, γ ^ (j * wt p) ≤ c a p) ↔ -e ≤ j) ∧
    (∃ a, ∀ p ∈ P, γ ^ (e * wt p) * c a p ≤ 1) ∧ ∀ a, ∃ p ∈ P, 1 ≤ γ ^ (e * wt p) * c a p := by
  have h_exists_hyp_204 : ∀ a p, ∃ n : ℤ, c a p ≠ 0 → c a p = (γ ^ n) ^ W := by
    intro a p
    by_cases h : c a p = 0
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨n, hn⟩ := deriv_coeff_nat_deg_le_lem_6 a p h
      exact ⟨n, fun _ => hn⟩
  choose n hn using h_exists_hyp_204
  set t : ι → κ → ℤ := fun a p => n a p * ((W : ℤ) / wt p) with ht
  have key : ∀ a, ∀ p ∈ P, c a p ≠ 0 → c a p = γ ^ (t a p * wt p) := by
    intro a p hp hc
    rw [hn a p hc, ← zpow_natCast, ← zpow_mul]
    congr 1
    obtain ⟨hpos, hdvd⟩ := hw p hp
    rw [ht]
    simp only
    rw [mul_assoc, Int.ediv_mul_cancel hdvd]
  have artin_galois_exists_of_submodule_matrix_lem : ∀ a, ∃ q ∈ P.filter (fun p => c a p ≠ 0), ∀ p ∈ P.filter (fun p => c a p ≠ 0),
      t a q ≤ t a p := by
    intro a
    obtain ⟨p, hp, hc⟩ := coeff_ne_zero_of_val_lem a
    exact Finset.exists_min_image _ (t a) ⟨p, Finset.mem_filter.2 ⟨hp, hc⟩⟩
  choose q hq h_step_hyp_18190 using artin_galois_exists_of_submodule_matrix_lem
  obtain ⟨a₀, -, ha₀⟩ :=
    Finset.exists_max_image Finset.univ (fun a => t a (q a)) Finset.univ_nonempty
  refine ⟨-t a₀ (q a₀), ?_, ?_, ?_⟩
  · intro j
    rw [neg_neg]
    constructor
    · intro h
      obtain ⟨p, hp, hle⟩ := h a₀
      have hc : c a₀ p ≠ 0 := by
        intro hc
        rw [hc] at hle
        exact (zpow_pos h0 _).ne' (le_antisymm hle zero_le)
      rw [key a₀ p hp hc, core_arithmetic_iff_lem_630 h0 h1] at hle
      have hpos := (hw p hp).1
      have := h_step_hyp_18190 a₀ p (Finset.mem_filter.2 ⟨hp, hc⟩)
      have : t a₀ p ≤ j := le_of_mul_le_mul_right hle hpos
      omega
    · intro hj a
      obtain ⟨h_ideal_hyp_104, hqc⟩ := Finset.mem_filter.1 (hq a)
      refine ⟨q a, h_ideal_hyp_104, ?_⟩
      rw [key a (q a) h_ideal_hyp_104 hqc, core_arithmetic_iff_lem_630 h0 h1]
      have hpos := (hw (q a) h_ideal_hyp_104).1
      have := ha₀ a (Finset.mem_univ _)
      exact mul_le_mul_of_nonneg_right (by omega) hpos.le
  · refine ⟨a₀, fun p hp => ?_⟩
    by_cases hc : c a₀ p = 0
    · rw [hc, mul_zero]
      exact zero_le
    · rw [key a₀ p hp hc, ← zpow_add₀ h0.ne', ← zpow_zero γ, core_arithmetic_iff_lem_630 h0 h1]
      have hpos := (hw p hp).1
      have := h_step_hyp_18190 a₀ p (Finset.mem_filter.2 ⟨hp, hc⟩)
      rw [← add_mul]
      exact mul_nonneg (by omega) hpos.le
  · intro a
    obtain ⟨h_ideal_hyp_104, hqc⟩ := Finset.mem_filter.1 (hq a)
    refine ⟨q a, h_ideal_hyp_104, ?_⟩
    rw [key a (q a) h_ideal_hyp_104 hqc, ← zpow_add₀ h0.ne', ← zpow_zero γ, core_arithmetic_iff_lem_630 h0 h1]
    have hpos := (hw (q a) h_ideal_hyp_104).1
    have := ha₀ a (Finset.mem_univ _)
    rw [← add_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (by omega) hpos.le

theorem core_arithmetic_dvd_lem_132 (g : ℕ) (k : ℕ) (h1 : 0 < k) (h2 : k ≤ (4 * g + 2) ^ 4) :
    (k : ℤ) ∣ ((small g : ℕ) : ℤ) := by
  rw [Int.natCast_dvd_natCast, small]
  exact Nat.dvd_factorial h1 h2

theorem abs_lt_lem_268 {g n : ℕ} (hg : 0 < g) : matrixLinearDef_1268 g n ⊆ matrixLinearDef_1230 g n := by
  intro q hq
  rcases q with q | q
  · simp only [matrixLinearDef_1268, matrixLinearDef_1230, Finset.inl_mem_disjSum, Genus.matrixLinearDef_1268, Genus.matrixLinearDef_1230,
      Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hq ⊢
    omega
  · simp only [matrixLinearDef_1268, matrixLinearDef_1230, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_univ, true_and] at hq ⊢
    omega

theorem core_arithmetic_lt_lem_432 {g n : ℕ} (hg : 0 < g) :
    ∀ q ∈ matrixLinearDef_1268 g n, 0 < q.mvpolyPolyIdealDef ∧ q.mvpolyPolyIdealDef ∣ ((small g : ℕ) : ℤ) := by
  intro q hq
  rcases q with q | q
  · simp only [matrixLinearDef_1268, Finset.inl_mem_disjSum, Genus.matrixLinearDef_1268, Finset.mem_product,
      Finset.mem_Icc] at hq
    obtain ⟨-, h1, h2⟩ := hq
    have hw : WittSubspaceNs16.mvpolyPolyIdealDef (Sum.inl q : WittSubspaceNs16 n) = q.2 := rfl
    rw [hw]
    refine ⟨by omega, ?_⟩
    have hq : q.2 = ((q.2.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
    rw [hq]
    apply core_arithmetic_dvd_lem_132 g _ (by omega)
    have : q.2.toNat ≤ (4 * g + 2) ^ 2 := by
      have h3 : ((q.2.toNat : ℕ) : ℤ) ≤ (((4 * g + 2) ^ 2 : ℕ) : ℤ) := by push_cast; omega
      exact_mod_cast h3
    exact this.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  · simp only [matrixLinearDef_1268, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_univ, true_and] at hq
    have hw : WittSubspaceNs16.mvpolyPolyIdealDef (Sum.inr q : WittSubspaceNs16 n) = (q.2 : ℤ) := rfl
    rw [hw]
    refine ⟨by omega, core_arithmetic_dvd_lem_132 g _ (by omega) ?_⟩
    have : 4 * g + 2 ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
    omega

theorem val_eq_lem_226 {K : Type} [Field K] (O : ValuationSubring K) (s : Kˣ) (j w : ℤ) :
    O.valuation (((s ^ j : Kˣ) : K) ^ w) = O.valuation (s : K) ^ (j * w) := by
  rw [map_zpow₀, Units.val_zpow_eq_zpow_val, map_zpow₀, zpow_mul]

end CoreArithmeticNs2048

theorem CoreArithmeticNs2048 : IsCoreArithmeticEqPred778 := by
  intro _ h_eq_hyp_862 g n S₀ Q co cell hg hD K _ _ r M M' sumDef_264 matrix_linear_exists_lem_288 polynomial_rings_eq_lem_5442 O s hs hyp
  obtain ⟨-, hr, hrange, hnz⟩ := h_eq_hyp_862 g n S₀ Q co cell hg hD K r M M' sumDef_264 matrix_linear_exists_lem_288 polynomial_rings_eq_lem_5442
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have h0 : 0 < O.valuation (s : K) := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).2 s.ne_zero
  obtain ⟨e, h1, h2, h3⟩ := CoreArithmeticNs2048.matrix_linear_prop_of_matrix_lem h0 hs (matrixLinearDef_1268 g n) WittSubspaceNs16.mvpolyPolyIdealDef (small g)
    (CoreArithmeticNs2048.core_arithmetic_lt_lem_432 hg)
    (fun a p => O.valuation ((M' a).wittSubspaceDef_20 p))
    (fun a => by
      obtain ⟨p, hp, hc⟩ := hnz a
      exact ⟨p, hp, (Valuation.ne_zero_iff _).2 hc⟩)
    (fun a p hc => by
      obtain ⟨l, hl⟩ := hyp a p ((Valuation.ne_zero_iff _).1 hc)
      refine ⟨l, ?_⟩
      simp only [hl, Units.val_zpow_eq_zpow_val, map_zpow₀])
  refine ⟨e, fun j => ?_, ?_, fun a => ?_⟩
  · rw [← h1 j]
    constructor
    · intro hB a
      have hmem : (M' a).wittSubspaceDef_20 ∘ co ∈ Prod.snd '' Q.forms (M.wittSubspaceDef_20 ∘ co) := hrange ▸ ⟨a, rfl⟩
      obtain ⟨z, hz, hz2⟩ := hmem
      obtain ⟨p, hp, hle⟩ := hB z hz
      refine ⟨co p, (hD.box.2.2 p).1 hp, ?_⟩
      rw [CoreArithmeticNs2048.val_eq_lem_226, hD.box.2.1 p, hz2] at hle
      exact hle
    · intro hA z hz
      have hmem : z.2 ∈ Set.range (fun a => (M' a).wittSubspaceDef_20 ∘ co) := hrange ▸ ⟨z, hz, rfl⟩
      obtain ⟨a, ha⟩ := hmem
      obtain ⟨q, hq, hle⟩ := hA a
      have hq' : q ∈ Set.range co := by
        rw [hD.box.1]
        exact CoreArithmeticNs2048.abs_lt_lem_268 hg hq
      obtain ⟨p, rfl⟩ := hq'
      refine ⟨p, (hD.box.2.2 p).2 hq, ?_⟩
      rw [CoreArithmeticNs2048.val_eq_lem_226, hD.box.2.1 p, ← ha]
      exact hle
  · obtain ⟨a, ha⟩ := h2
    refine ⟨a, fun p hp => ?_⟩
    rw [← ValuationSubring.valuation_le_one_iff, map_mul, CoreArithmeticNs2048.val_eq_lem_226]
    exact ha p hp
  · obtain ⟨p, hp, h⟩ := h3 a
    exact ⟨p, hp, by rw [map_mul, CoreArithmeticNs2048.val_eq_lem_226]; exact h⟩

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs1042
