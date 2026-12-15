import Proofs.ArtinGalois.UniformBoundsCoeffStruct6
import Proofs.CombinatoricsGraph.MatrixLinearNs1374CombinatoricsGraphNs888

set_option autoImplicit false
noncomputable section
namespace UniformBounds.MatrixLinearNs1374
open MvPowerSeries Set

section
variable {k F K σ : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] {τ : F →ₐ[k] MvPowerSeries σ F}

theorem artin_galois_mem_lem_730 {ι : Type} [Fintype ι] {U : Set K} (u : ι → K) (c : ι → F) (h : ∀ i, u i ∈ U) : coeffSumDef_2 τ u c ∈ CoreArithmeticStepNs2 τ U := by
  refine ⟨Fintype.card ι, u ∘ (Fintype.equivFin ι).symm, c ∘ (Fintype.equivFin ι).symm, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact h _
  · exact ((Fintype.equivFin ι).symm.sum_comp fun i => C (u i) * map (algebraMap F K) (τ (c i))).symm

theorem artin_galois_mem_lem_518 {U U' : Submodule k K} {s s' : MvPowerSeries σ K} (h : s ∈ CoreArithmeticStepNs2 τ (U : Set K)) (h' : s' ∈ CoreArithmeticStepNs2 τ (U' : Set K)) :
    s * s' ∈ CoreArithmeticStepNs2 τ ((U * U' :) : Set K) := by
  obtain ⟨n, u, c, hu, rfl⟩ := h
  obtain ⟨n', u', c', hu', rfl⟩ := h'
  have e : coeffSumDef_2 τ u c * coeffSumDef_2 τ u' c' = coeffSumDef_2 τ (fun p : Fin n × Fin n' => u p.1 * u' p.2) fun p => c p.1 * c' p.2 := by
    simp only [coeffSumDef_2, Finset.sum_mul_sum, Fintype.sum_prod_type, map_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e]
  exact artin_galois_mem_lem_730 _ _ fun p => Submodule.mul_mem_mul (hu ⟨_, rfl⟩) (hu' ⟨_, rfl⟩)

theorem artin_galois_mem_lem_40 : (1 : MvPowerSeries σ K) ∈ CoreArithmeticStepNs2 τ ((1 : Submodule k K) : Set K) := by
  have e : (1 : MvPowerSeries σ K) = coeffSumDef_2 τ (fun _ : Unit => (1 : K)) fun _ => 1 := by simp [coeffSumDef_2]
  rw [e]
  exact artin_galois_mem_lem_730 _ _ fun _ => Submodule.one_le.1 le_rfl

theorem sum_prod_eq_lem_54 {ι : Type} (T : Finset ι) {U : Submodule k K} {s : ι → MvPowerSeries σ K} (h : ∀ i, s i ∈ CoreArithmeticStepNs2 τ (U : Set K)) :
    ∏ i ∈ T, s i ∈ CoreArithmeticStepNs2 τ ((U ^ T.card :) : Set K) := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.card_empty, pow_zero]; exact artin_galois_mem_lem_40
  | insert a T ha ih => rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']; exact artin_galois_mem_lem_518 (h a) ih

theorem coeff_eq_lem_178 [Fintype σ] [DecidableEq σ] {t : σ → F} {D : σ → Derivation k F F} (T : CoeffStruct6 t D τ) {ι : Type} [Fintype ι] (u : ι → K) (c : ι → F) (i : σ) (α : σ →₀ ℕ) :
    coeff α (coeffSumDef_2 τ u fun j => D i (c j)) = (α i + 1) * coeff (α + Finsupp.single i 1) (coeffSumDef_2 τ u c) := by
  simp only [coeffSumDef_2, map_sum, coeff_C_mul, coeff_map, T.deriv_sum_eq_of_coeff_lem, Finset.mul_sum, map_mul, map_add, map_natCast, map_one]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring
end

theorem coeff_nat_deg_le_of_poly_lem {K ι : Type} [Field K] {q : ℕ} (T : Finset ι) {s : ι → MvPowerSeries (Fin q) K} {γ : ι → Fin q →₀ ℕ} (h : ∀ i, CombinatoricsGraphNs888 (s i) (γ i)) :
    CombinatoricsGraphNs888 (∏ i ∈ T, s i) (∑ i ∈ T, γ i) := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact mvpoly_poly_le_lem_306
  | insert a T ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha]; exact (h a).mul ih

theorem matrix_linear_eq_lem_13264 : UniformBounds.ArtinDedekindLSeries := by
  intro k F K _ _ _ _ _ _ _ _ _ _ q t D τ U T _
  haveI := submoduleDef_248 k K
  have low : IsLowerSet (IsCoeffAbsExistsPred τ (U : Set K)) := by
    refine sum_le_lem_4 ?_
    rintro γ i ⟨_, ⟨n, u, c, hu, rfl⟩, h⟩
    exact ⟨_, ⟨n, u, fun j => D i (c j), hu, rfl⟩, CombinatoricsGraphNs888.deriv_sum_eq_of_coeff_lem h (coeff_eq_lem_178 T u c i)⟩
  refine ⟨low, fun s hs h0 => ?_, fun B N hB hN => ?_⟩
  · obtain ⟨γ, h⟩ := coeff_abs_exists_lem h0
    exact ⟨γ, ⟨s, hs, h⟩, h.order⟩
  have matrixDef_332 : ∀ i, ∃ s ∈ CoreArithmeticStepNs2 τ (U : Set K), CombinatoricsGraphNs888 s (Finsupp.single i N) := by
    intro i
    obtain ⟨γ, hγ, l⟩ := convexMeasureDef_898 hB hN i
    exact low (Finsupp.single_le_iff.2 l) hγ
  choose s hs hl using matrixDef_332
  have L := coeff_nat_deg_le_of_poly_lem Finset.univ hl
  have S := sum_prod_eq_lem_54 Finset.univ hs
  rw [Finset.card_univ, Fintype.card_fin] at S
  obtain ⟨ω, hω, hw⟩ := combinatorics_graph_lt_lem_656 (∑ i : Fin q, Finsupp.single i N)
  refine ⟨Fin q, inferInstance, inferInstance, t, D, τ, ω, _, T, fun i => ⟨hω i, ?_⟩, _, S, L.1, fun γ' coeff_ne_zero_of_val_lem h => hw γ' ?_⟩
  · simp [Finsupp.finset_sum_apply, Finsupp.single_apply]
  · exact lt_of_le_of_ne (L.2 γ' h) fun e => coeff_ne_zero_of_val_lem (toDegLex.injective e).symm

end UniformBounds.MatrixLinearNs1374
