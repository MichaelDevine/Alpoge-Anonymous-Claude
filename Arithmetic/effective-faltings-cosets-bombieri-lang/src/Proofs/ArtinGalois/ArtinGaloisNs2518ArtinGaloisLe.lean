module
public import Proofs.PolynomialRings.LogCotangentLeMvpolyPoly

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs2518
open MvPolynomial
open scoped WithZero

theorem artin_galois_le_of_mvpoly_poly_lem_82 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (hρ : Homogeneous2 ρ) (ω : PolynomialRingsNs1216 ρ) {K : Type} [Field K] [Algebra k K] (w : Valuation K ℤᵐ⁰)
    (hk : ∀ c : k, w (algebraMap k K c) ≤ 1) (δ : Derivation k K K) (h_mem_hyp_2402 : ∀ x, w x ≤ 1 → w (δ x) ≤ 1)
    (h_ne_zero_hyp_1980 : ∀ x, w x ≤ 1 → x ≠ 0 → w (δ x / x) ≤ 1) {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}
    (ho : ω.IsAbelianHeightsEqZeroPred8 o ξ) (a : Fin ω.g) : w (ω.value_2 a o ξ δ) ≤ 1 := by
  obtain ⟨b, hb⟩ := Finite.exists_max fun l => w (ξ l)
  have polynomial_rings_eq_lem_496 : ξ b ≠ 0 := fun h => by
    have := hb o
    rw [ho.2.1, h, map_one, map_zero] at this
    exact one_ne_zero (le_antisymm this zero_le')
  have hint : Interior ω.Λ ξ := ⟨o, ho.1, by rw [ho.2.1]; exact one_ne_zero⟩
  have hx : ∀ l, w (ξ l / ξ b) ≤ 1 := fun l => by
    rw [map_div₀]
    exact (div_le_one₀ (by simpa [pos_iff_ne_zero] using polynomial_rings_eq_lem_496)).mpr (hb l)
  rw [PolynomialRingsNs1216.sum_mem_lem_1618 hρ ho polynomial_rings_eq_lem_496 a δ]
  refine w.map_sum_le fun l _ => ?_
  rw [map_mul]
  refine mul_le_one' (PolynomialRingsNs430.val_le_of_mvpoly_poly_lem_2 w hk _ hx _) ?_
  split_ifs with hl
  · exact h_ne_zero_hyp_1980 _ (hx l) (div_ne_zero (ω.unit K ξ ho.2.2 hint b polynomial_rings_eq_lem_496 l hl) polynomial_rings_eq_lem_496)
  · exact h_mem_hyp_2402 _ (hx l)

theorem artin_galois_prop_of_mvpoly_poly_lem_348 {k : Type} [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (hρ : Homogeneous2 ρ) (ω : PolynomialRingsNs1216 ρ) {E L : Type} [Field E] [Field L]
    [Algebra k E] [Algebra E L] [Algebra k L] [IsScalarTower k E L] {n : ℕ} (o : Fin n → Fin (r + 1))
    (x : Fin n → Fin (r + 1) → L) (hx : ∀ j, ω.IsAbelianHeightsEqZeroPred8 (o j) (x j)) (s : L) (μ : Fin n → Fin ω.g → E)
    (hs : ∀ v : Derivation E L L, v s = ∑ j, ∑ a, μ j a • ω.value_2 a (o j) (x j) v) (v : Derivation E L L) :
    v s = 0 := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  by_cases halg : IsAlgebraic E s
  · exact MatrixLinearNs1930.schemes_curves_eq_zero_lem_154 (C := L) v halg
  exfalso
  let g : Option (Fin n × Fin (r + 1)) → L := fun t => t.elim s fun p => x p.1 p.2
  let K := IntermediateField.adjoin E (Set.range g)
  haveI : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let convexMeasureDef_680 : Option (Fin n × Fin (r + 1)) → K := fun t => ⟨g t, IntermediateField.subset_adjoin E _ ⟨t, rfl⟩⟩
  have hgen : IntermediateField.adjoin E (Set.range convexMeasureDef_680) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  let submoduleMatrixSubmoduleDef : K := convexMeasureDef_680 none
  let schemesCurvesDef_372 : Fin n → Fin (r + 1) → K := fun j l => convexMeasureDef_680 (some (j, l))
  have hxK : ∀ j, x j = algebraMap K L ∘ schemesCurvesDef_372 j := fun j => rfl
  have hsK : Transcendental E submoduleMatrixSubmoduleDef := fun h => halg (h.algebraMap (A := L))
  have h_step_hyp_4142 : ∀ j, ω.IsAbelianHeightsEqZeroPred8 (o j) (schemesCurvesDef_372 j) := fun j => by
    refine ⟨(hx j).1, (algebraMap K L).injective ?_, fun i => (algebraMap K L).injective ?_⟩
    · rw [map_one]; exact (hx j).2.1
    · rw [map_zero, ← aeval_algebraMap_apply, ← hxK]; exact (hx j).2.2 i
  obtain ⟨E', w, π, D, c, hπ, h_exp_le_hyp_114, hws, hres, hD, hc, h_step_hyp_3686⟩ :=
    PolynomialRingsNs430.poly_exists_lem_18 hgen hsK
  have : CharZero E' := charZero_of_injective_algebraMap (algebraMap E E').injective
  obtain ⟨δ, h_mem_hyp_2402, h_ne_zero_hyp_1980, h_mem_hyp_26⟩ := PolynomialRingsNs430.core_arithmetic_ne_zero_of_poly_lem_6 w hπ h_exp_le_hyp_114 hres hD hc h_step_hyp_3686
  let h_step_hyp_15922 : Derivation E K K := δ.restrictScalars E
  obtain ⟨abelianHeightsDef_396, h_discr_eq_hyp_4⟩ := MatrixLinearNs1930.matrix_linear_eq_lem_13060 (K := L) h_step_hyp_15922
  have h_step_hyp_60436 : ∀ e : E, w (algebraMap E K e) ≤ 1 := fun e => h_exp_le_hyp_114 (algebraMap E E' e)
  have hk : ∀ a : k, w (algebraMap k K a) ≤ 1 := fun a => by
    rw [IsScalarTower.algebraMap_apply k E K]
    exact h_step_hyp_60436 _
  have matrix_linear_mem_lem_1702 : ∀ j a, ω.value_2 a (o j) (x j) abelianHeightsDef_396 = algebraMap K L (ω.value_2 a (o j) (schemesCurvesDef_372 j) h_step_hyp_15922) := fun j a => by
    simp only [PolynomialRingsNs1216.value_2, map_sum, map_mul, hxK, Function.comp_apply, h_discr_eq_hyp_4, aeval_algebraMap_apply]
  have hsum : h_step_hyp_15922 submoduleMatrixSubmoduleDef = ∑ j, ∑ a, μ j a • ω.value_2 a (o j) (schemesCurvesDef_372 j) h_step_hyp_15922 := by
    apply (algebraMap K L).injective
    have h1 : abelianHeightsDef_396 (algebraMap K L submoduleMatrixSubmoduleDef) = ∑ j, ∑ a, μ j a • ω.value_2 a (o j) (x j) abelianHeightsDef_396 := hs abelianHeightsDef_396
    rw [h_discr_eq_hyp_4] at h1
    rw [h1]
    simp only [matrix_linear_mem_lem_1702, map_sum, ← IsScalarTower.coe_toAlgHom' E K L, map_smul]
  let h_step_hyp_10260 : Derivation k K K := h_step_hyp_15922.restrictScalars k
  have zmodDef_48 : ∀ j a, w (ω.value_2 a (o j) (schemesCurvesDef_372 j) h_step_hyp_15922) ≤ 1 := fun j a =>
    artin_galois_le_of_mvpoly_poly_lem_82 hρ ω w hk h_step_hyp_10260 h_mem_hyp_2402 h_ne_zero_hyp_1980 (h_step_hyp_4142 j) a
  have hle : w (h_step_hyp_15922 submoduleMatrixSubmoduleDef) ≤ 1 := by
    rw [hsum]
    refine w.map_sum_le fun j _ => w.map_sum_le fun a _ => ?_
    rw [Algebra.smul_def, map_mul]
    exact mul_le_one' (h_step_hyp_60436 _) (zmodDef_48 j a)
  exact (h_mem_hyp_26 submoduleMatrixSubmoduleDef hws).not_ge hle

end Corollaries.LogCotangent.ArtinGaloisNs2518
