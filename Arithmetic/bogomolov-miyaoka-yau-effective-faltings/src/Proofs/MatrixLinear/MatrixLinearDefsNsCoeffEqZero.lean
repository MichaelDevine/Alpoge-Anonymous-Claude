import Proofs.WittSubspace.MatrixLinearDefsNsWittSubspaceStruct270

noncomputable section

open NumberField
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.MatrixLinearDefsNs
open Genus Genus.PolynomialRingsNs50 WittSubspaceWeightsNs4

private theorem coeff_eq_zero_lem_154 {E : Type} [Field E] (e : E) (k : ℤ) :
    (algebraMap E E⸨X⸩ e).coeff k = if k = 0 then e else 0 := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    Algebra.algebraMap_self_apply, HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs <;> rfl

theorem matrix_linear_eq_lem_9682 : IsWittSubspaceEqPred412 := by
  intro h_step_hyp_21922 h_step_hyp_13586 hInv val_fld_5316 F E _ _ _ _ g n m A χ v w ι μ η hg hm h_step_hyp_30238 core_arithmetic_eq_lem_15176 hdisc matrix_linear_eq_lem_8968 hint
  obtain ⟨h_le_hyp_5180, y, a, N, h_step_hyp_16046, h_step_hyp_4652, h_step_hyp_27878, h_step_hyp_50840⟩ := val_fld_5316 F E g n m A χ w.1 ι μ η hdisc matrix_linear_eq_lem_8968
  obtain ⟨Ψ, J, y₀, z₀, h_step_hyp_62866, hchain, zmodDef_48, h_step_hyp_18170⟩ := h_step_hyp_21922 F E g A w.1 ι μ hg h_step_hyp_30238 h_le_hyp_5180
  obtain ⟨B, O, hB, h_eq_hyp_8564, hnorm, diff_deriv_eq_lem_12, diff_on_diff_exists_lem_8⟩ := h_step_hyp_13586 E w
  obtain ⟨-, -, -, -, h_step_hyp_17048, h_step_hyp_39386, hint'⟩ := h_step_hyp_18170
  have h_mem_hyp_1420 : y₀ ∈ B := (hB y₀).2 ⟨1, h_step_hyp_17048⟩
  have h_step_hyp_35344 : z₀ ∈ B := (hB z₀).2 ⟨1, h_step_hyp_39386⟩
  have tensor_liouville_le_lem_80 : Algebra.adjoin E {y₀} ≤ B := Algebra.adjoin_le (by simpa using h_mem_hyp_1420)
  have h_step_hyp_1194 : Algebra.adjoin E {y₀, z₀} ≤ B := Algebra.adjoin_le (by
    intro x hx
    rcases hx with rfl | rfl
    · exact h_mem_hyp_1420
    · exact h_step_hyp_35344)
  have h_step_hyp_42332 : ∀ b : A, ι b ∈ B := by
    intro b
    obtain ⟨hi, c, hc, hc0, hca⟩ := hint' (ι b) (Algebra.subset_adjoin ⟨b, rfl⟩)
    refine hnorm (ι b) ?_ ⟨c, tensor_liouville_le_lem_80 hc, hc0, h_step_hyp_1194 hca⟩
    exact IsIntegral.map_of_comp_eq (Subalgebra.inclusion tensor_liouville_le_lem_80).toRingHom (RingHom.id _) rfl hi
  have hadj : Algebra.adjoin E (Set.range ι) ≤ B := Algebra.adjoin_le (by
    rintro _ ⟨b, rfl⟩
    exact h_step_hyp_42332 b)
  let S : Subring E :=
    { carrier := {b | w b ≤ 1}
      mul_mem' := fun {x z} hx hz => by
        show w (x * z) ≤ 1
        rw [map_mul]
        exact (mul_le_mul hx hz (by positivity) zero_le_one).trans_eq (one_mul 1)
      one_mem' := by simp
      add_mem' := fun {x z} hx hz => (w.add_le x z).trans (max_le hx hz)
      zero_mem' := by simp
      neg_mem' := fun {x} hx => by simpa using hx }
  have hfac : ∀ i, CoreArithmeticEchelonNs2 (2 * g) (y - algebraMap E E⸨X⸩ (a i)) ∧ ConvexMeasureNs78 S (y - algebraMap E E⸨X⸩ (a i)) := by
    intro i
    refine ⟨⟨?_, fun k hk => ?_⟩, fun k => ?_⟩
    · have hk : (-((2 * g : ℕ) : ℤ)) ≠ 0 := by omega
      rw [HahnSeries.coeff_sub, coeff_eq_zero_lem_154,        h_step_hyp_16046.1]
      simp only [hk, ite_false, sub_zero]
    · have hk' : k ≠ 0 := by omega
      rw [HahnSeries.coeff_sub, coeff_eq_zero_lem_154, h_step_hyp_16046.2 k hk]
      simp only [hk', ite_false, sub_zero]
    · rw [HahnSeries.coeff_sub, coeff_eq_zero_lem_154]
      refine S.sub_mem (h_step_hyp_4652 k) ?_
      split_ifs
      · exact h_step_hyp_27878 i
      · exact S.zero_mem
  set P := ∏ i, (y - algebraMap E E⸨X⸩ (a i)) with hP
  have hP0 : P ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun i _ h => ?_
    have h1 := (hfac i).1.1
    rw [h, HahnSeries.coeff_zero] at h1
    exact zero_ne_one h1
  have h_step_hyp_28026 : P⁻¹ ∈ B := by
    rw [hP, ← Finset.prod_inv_distrib]
    refine Subalgebra.prod_mem B fun i _ => (hB _).2 ⟨1, ?_⟩
    exact hInv E S (2 * g) _ (hfac i).1 (hfac i).2
  have h_step_hyp_20000 : ∀ x ∈ Submodule.span (Algebra.adjoin E (Set.range ι))
      (Set.range fun b : Fin m → A => ∏ i, Ψ (LaurentSeries.derivative F (b i).1)), x * J ^ m ∈ B := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      rw [← Fin.prod_const, ← Finset.prod_mul_distrib]
      refine Subalgebra.prod_mem B fun i _ => ?_
      rw [← hchain, h_step_hyp_62866]
      exact diff_deriv_eq_lem_12 _ (h_step_hyp_42332 _)
    | zero => simp
    | add x z _ _ hx hz =>
      rw [add_mul]
      exact B.add_mem hx hz
    | smul c x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc]
      exact B.mul_mem (hadj c.2) hx
  have h_le_hyp_15198 : Ψ η * J ^ m ∈ B := by
    have h := h_step_hyp_20000 _ (h_step_hyp_50840 Ψ h_step_hyp_62866)
    have heq : Ψ η * J ^ m = P⁻¹ ^ N * (P ^ N * Ψ η * J ^ m) := by
      rw [inv_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero N hP0), one_mul]
    rw [heq]
    exact B.mul_mem (B.pow_mem h_step_hyp_28026 N) h
  have h_step_hyp_50958 : ∀ c : F, Ψ (algebraMap F F⸨X⸩ c) = HahnSeries.C (algebraMap F E c) := by
    intro c
    have h1 := h_step_hyp_62866 ⟨algebraMap F F⸨X⸩ c, A.algebraMap_mem c⟩
    have h2 : (⟨algebraMap F F⸨X⸩ c, A.algebraMap_mem c⟩ : A) = algebraMap F A c := rfl
    rw [h2, AlgHom.commutes] at h1
    refine h1.trans ?_
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
  have h_step_hyp_11480 : ∀ (e : E) (k : ℤ), (HahnSeries.C e : E⸨X⸩).coeff k = if k = 0 then e else 0 := by
    intro e k
    rw [HahnSeries.C_apply, HahnSeries.coeff_single]
    split_ifs <;> rfl
  have h_eq_hyp_4800 : ∀ c, algebraMap F F⸨X⸩ c ∈ O.comap Ψ ↔ v c ≤ 1 := by
    intro c
    rw [ValuationSubring.mem_comap, h_step_hyp_50958, ← core_arithmetic_eq_lem_15176 c]
    have hCB : (HahnSeries.C (algebraMap F E c) : E⸨X⸩) ∈ B := by
      refine (hB _).2 ⟨w (algebraMap F E c), fun k => ?_⟩
      simp only [Set.mem_ofPred_eq, h_step_hyp_11480]
      split_ifs
      · exact le_rfl
      · simp
    rw [h_eq_hyp_8564 _ hCB]
    constructor
    · intro h
      simpa [h_step_hyp_11480] using h 0
    · intro h k
      simp only [Set.mem_ofPred_eq, h_step_hyp_11480]
      split_ifs
      · exact h
      · simp
  obtain ⟨u, hu, hle⟩ := hint (O.comap Ψ) h_eq_hyp_4800
  have h_mem_hyp_1140 : ∀ f ∈ Subfield.closure (A : Set F⸨X⸩), Ψ f ∈ Subfield.closure (B : Set E⸨X⸩) := by
    intro f hf
    have hsub : Subfield.closure (A : Set F⸨X⸩) ≤ (Subfield.closure (B : Set E⸨X⸩)).comap Ψ := by
      rw [Subfield.closure_le]
      intro b hb
      show Ψ b ∈ Subfield.closure (B : Set E⸨X⸩)
      rw [show b = ((⟨b, hb⟩ : A) : F⸨X⸩) from rfl, h_step_hyp_62866]
      exact Subfield.subset_closure (h_step_hyp_42332 _)
    exact hsub hf
  set q := LaurentSeries.derivative F u / u with hq
  have h_poly_hyp_98 : Ψ q * J ∈ O := by
    have h := diff_on_diff_exists_lem_8 (Ψ u) (h_mem_hyp_1140 u hu)
    rw [hchain] at h
    convert h using 1
    rw [hq, map_div₀]
    ring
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

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.MatrixLinearDefsNs
