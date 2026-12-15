import Proofs.WittSubspace.WittSubspaceWeightsNs4CoreArithmeticEchelon

noncomputable section

open NumberField
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.WittSubspaceWeightsNs4
open Genus Genus.PolynomialRingsNs50

theorem matrix_linear_eq_lem_3620 : IsWittSubspaceEqPred652 := by
  intro h_step_hyp_21922 h_step_hyp_13586 F E _ _ _ _ g m A v w ι μ η hg hm h_step_hyp_30238 core_arithmetic_eq_lem_15176 hdisc matrix_linear_eq_lem_8968 hint
  obtain ⟨Ψ, J, y, z, h_step_hyp_62866, hchain, zmodDef_48, h_step_hyp_18170⟩ := h_step_hyp_21922 F E g A w.1 ι μ hg h_step_hyp_30238 hdisc
  obtain ⟨B, O, hB, h_eq_hyp_8564, hnorm, diff_deriv_eq_lem_12, diff_on_diff_exists_lem_8⟩ := h_step_hyp_13586 E w
  obtain ⟨-, -, -, -, h_step_hyp_4652, h_le_hyp_14420, hint'⟩ := h_step_hyp_18170
  have h_mem_hyp_1420 : y ∈ B := (hB y).2 ⟨1, h_step_hyp_4652⟩
  have h_step_hyp_35344 : z ∈ B := (hB z).2 ⟨1, h_le_hyp_14420⟩
  have tensor_liouville_le_lem_80 : Algebra.adjoin E {y} ≤ B := Algebra.adjoin_le (by simpa using h_mem_hyp_1420)
  have h_step_hyp_1194 : Algebra.adjoin E {y, z} ≤ B := Algebra.adjoin_le (by
    intro x hx
    rcases hx with rfl | rfl
    · exact h_mem_hyp_1420
    · exact h_step_hyp_35344)
  have h_step_hyp_42332 : ∀ a : A, ι a ∈ B := by
    intro a
    obtain ⟨hi, c, hc, hc0, hca⟩ := hint' (ι a) (Algebra.subset_adjoin ⟨a, rfl⟩)
    refine hnorm (ι a) ?_ ⟨c, tensor_liouville_le_lem_80 hc, hc0, h_step_hyp_1194 hca⟩
    exact IsIntegral.map_of_comp_eq (Subalgebra.inclusion tensor_liouville_le_lem_80).toRingHom (RingHom.id _) rfl hi
  have h_step_hyp_50958 : ∀ a : F, Ψ (algebraMap F F⸨X⸩ a) = HahnSeries.C (algebraMap F E a) := by
    intro a
    have h1 := h_step_hyp_62866 ⟨algebraMap F F⸨X⸩ a, A.algebraMap_mem a⟩
    have h2 : (⟨algebraMap F F⸨X⸩ a, A.algebraMap_mem a⟩ : A) = algebraMap F A a := rfl
    rw [h2, AlgHom.commutes] at h1
    refine h1.trans ?_
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
  have h_step_hyp_11480 : ∀ (e : E) (n : ℤ), (HahnSeries.C e : E⸨X⸩).coeff n = if n = 0 then e else 0 := by
    intro e n
    rw [HahnSeries.C_apply, HahnSeries.coeff_single]
    split_ifs <;> rfl
  have h_eq_hyp_4800 : ∀ a, algebraMap F F⸨X⸩ a ∈ O.comap Ψ ↔ v a ≤ 1 := by
    intro a
    rw [ValuationSubring.mem_comap, h_step_hyp_50958, ← core_arithmetic_eq_lem_15176 a]
    have hCB : (HahnSeries.C (algebraMap F E a) : E⸨X⸩) ∈ B := by
      refine (hB _).2 ⟨w (algebraMap F E a), fun n => ?_⟩
      simp only [Set.mem_ofPred_eq, h_step_hyp_11480]
      split_ifs
      · exact le_rfl
      · simp
    rw [h_eq_hyp_8564 _ hCB]
    constructor
    · intro h
      simpa [h_step_hyp_11480] using h 0
    · intro h n
      simp only [Set.mem_ofPred_eq, h_step_hyp_11480]
      split_ifs
      · exact h
      · simp
  obtain ⟨u, hu, hle⟩ := hint (O.comap Ψ) h_eq_hyp_4800
  have h_mem_hyp_1140 : ∀ f ∈ Subfield.closure (A : Set F⸨X⸩), Ψ f ∈ Subfield.closure (B : Set E⸨X⸩) := by
    intro f hf
    have hsub : Subfield.closure (A : Set F⸨X⸩) ≤ (Subfield.closure (B : Set E⸨X⸩)).comap Ψ := by
      rw [Subfield.closure_le]
      intro a ha
      show Ψ a ∈ Subfield.closure (B : Set E⸨X⸩)
      rw [show a = ((⟨a, ha⟩ : A) : F⸨X⸩) from rfl, h_step_hyp_62866]
      exact Subfield.subset_closure (h_step_hyp_42332 _)
    exact hsub hf
  set q := LaurentSeries.derivative F u / u with hq
  have h_poly_hyp_98 : Ψ q * J ∈ O := by
    have h := diff_on_diff_exists_lem_8 (Ψ u) (h_mem_hyp_1140 u hu)
    rw [hchain] at h
    convert h using 1
    rw [hq, map_div₀]
    ring
  have h_step_hyp_20000 : ∀ x ∈ Submodule.span A (Set.range fun a : Fin m → A => ∏ i, LaurentSeries.derivative F (a i).1),
      Ψ x * J ^ m ∈ B := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      rw [map_prod, ← Fin.prod_const, ← Finset.prod_mul_distrib]
      refine Subalgebra.prod_mem B fun i _ => ?_
      rw [← hchain, h_step_hyp_62866]
      exact diff_deriv_eq_lem_12 _ (h_step_hyp_42332 _)
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, add_mul]
      exact B.add_mem hx hy
    | smul a x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul, mul_assoc, h_step_hyp_62866]
      exact B.mul_mem (h_step_hyp_42332 a) hx
  have h_le_hyp_15198 : Ψ η * J ^ m ∈ B := h_step_hyp_20000 η matrix_linear_eq_lem_8968.2
  have h_eq_hyp_4406 : Ψ η * J ^ m ∈ O := by
    by_cases polynomial_rings_eq_lem_1442 : q = 0
    · have h0 : (O.comap Ψ).valuation η = 0 := by
        apply le_antisymm _ zero_le
        simpa [polynomial_rings_eq_lem_1442, zero_pow hm.ne'] using hle
      rw [Valuation.zero_iff] at h0
      simp [h0]
    · have h_le_hyp_120 : (O.comap Ψ).valuation q ^ m ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 polynomial_rings_eq_lem_1442)
      have log_height_le_lem_26 : η / q ^ m ∈ O.comap Ψ := by
        rw [← ValuationSubring.valuation_le_one_iff, map_div₀, map_pow]
        exact (div_le_one₀ (zero_lt_iff.2 h_le_hyp_120)).2 hle
      rw [ValuationSubring.mem_comap] at log_height_le_lem_26
      have h_step_hyp_9446 : Ψ q ≠ 0 := (map_ne_zero Ψ).2 polynomial_rings_eq_lem_1442
      have heq : Ψ η * J ^ m = Ψ (η / q ^ m) * (Ψ q * J) ^ m := by
        rw [map_div₀, map_pow, mul_pow]
        field_simp
      rw [heq]
      exact mul_mem log_height_le_lem_26 (pow_mem h_poly_hyp_98 m)
  have hW := (h_eq_hyp_8564 _ h_le_hyp_15198).1 h_eq_hyp_4406 0
  rw [(zmodDef_48 m η matrix_linear_eq_lem_8968.1).2] at hW
  exact hW

end Arithmetic2.MilnorWood.WittSubspaceWeightsNs4
