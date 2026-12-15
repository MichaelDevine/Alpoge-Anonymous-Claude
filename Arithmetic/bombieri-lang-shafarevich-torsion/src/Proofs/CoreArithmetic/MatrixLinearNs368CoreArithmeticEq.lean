import Proofs.ArtinGalois.ArtinGaloisNs412ThreeSiteGhz
set_option autoImplicit false

namespace ProjectiveVarieties.D.MatrixLinearNs368
open Matrix SmoothHypersurfaces.ArtinGaloisNs412 Polynomial
variable {n : ℕ} {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem core_arithmetic_eq_lem_154 [IsAlgClosed Ω] (O : ValuationSubring Ω) : IsAlgClosed (IsLocalRing.ResidueField O) := by
  refine IsAlgClosed.of_exists_root _ fun P m i => ?_
  obtain ⟨Q, rfl, d, q⟩ := lifts_and_natDegree_eq_and_monic ((mem_lifts P).2 (map_surjective _ IsLocalRing.residue_surjective P)) m
  obtain ⟨x, e⟩ := IsAlgClosed.exists_aeval_eq_zero Ω Q (natDegree_pos_iff_degree_pos.1 (i.natDegree_pos.trans_eq d.symm)).ne'
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := Ω)).1 ⟨Q, q, e⟩
  rw [aeval_algebraMap_apply_eq_algebraMap_eval, map_eq_zero_iff _ (IsFractionRing.injective O Ω)] at e
  exact ⟨IsLocalRing.residue O y, by rw [eval_map_apply, e, map_zero]⟩

theorem matrix_linear_le_lem_2338 (x : GL (Fin n) Ω) {l : Ω} (convexMeasureDef_642 : l ≠ 0) : ∃ h : GL (Fin n) Ω, h.val = l • x.val ∧ (h⁻¹).val = l⁻¹ • (x⁻¹).val :=
  ⟨⟨l • x.val, l⁻¹ • (x⁻¹).val, by rw [smul_mul_smul_comm, mul_inv_cancel₀ convexMeasureDef_642, Units.mul_inv, one_smul], by rw [smul_mul_smul_comm, inv_mul_cancel₀ convexMeasureDef_642, Units.inv_mul, one_smul]⟩, rfl, rfl⟩

theorem matrix_linear_prop_of_matrix_lem {O : ValuationSubring Ω} {e D : ℕ} (core_arithmetic_eq_lem_17954 : ∀ (A : Matrix (Fin n) (Fin n) Ω) (c : Ω), O.valuation c = 1 → A ^ e = c • (1 : Matrix _ _ Ω) →
      (∀ i j, O.valuation ((A - 1) i j) < 1) → ∃ ζ : Ω, A = ζ • (1 : Matrix _ _ Ω)) {σ : Ω ≃ₐ[K] Ω} (s : ∀ x ∈ O, O.valuation (σ x - x) < 1) {g p p' h : GL (Fin n) Ω} {l : Ω} {c : K}
    (convexMeasureDef_642 : l ≠ 0) (CoreArithmeticNs646 : D ≠ 0) (discrLogAbsDef_6 : l ^ D = algebraMap K Ω c) (sp : witt_subspace_eq_lem_6 σ p = p) (h_exists_hyp_290 : witt_subspace_eq_lem_6 σ p' = p') (h1 : h.val = l • (p⁻¹ * g * p').val) (h2 : (h⁻¹).val = l⁻¹ • ((p⁻¹ * g * p')⁻¹).val)
    (m : ∀ i j, h.val i j ∈ O ∧ (h⁻¹).val i j ∈ O) (o : (g.val.map σ * (g⁻¹).val) ^ e = 1) : ∃ ζ : Ω, g.val.map σ = ζ • g.val := by
  obtain ⟨B, eB⟩ : ∃ B, B = witt_subspace_eq_lem_6 σ g * g⁻¹ := ⟨_, rfl⟩
  have b : B ^ e = 1 := Units.ext (by rw [eB, Units.val_pow_eq_pow_val]; exact o)
  have a : h.val.map σ * (h⁻¹).val = (σ l * l⁻¹) • (p⁻¹ * B * p⁻¹⁻¹).val := by
    rw [h2, show h.val.map σ = σ l • (witt_subspace_eq_lem_6 σ (p⁻¹ * g * p')).val from Matrix.ext fun i j => (congrArg σ (congrFun₂ h1 i j)).trans (map_mul σ _ _), smul_mul_smul_comm, ← Units.val_mul,
      map_mul, map_mul, map_inv, sp, h_exists_hyp_290, eB]
    congr 2
    group
  have v : O.valuation (σ l * l⁻¹) = 1 := (pow_eq_one_iff_of_nonneg zero_le CoreArithmeticNs646).1 (by
    rw [← map_pow, mul_pow, ← map_pow, inv_pow, discrLogAbsDef_6, σ.commutes, ← discrLogAbsDef_6, mul_inv_cancel₀ (pow_ne_zero _ convexMeasureDef_642), map_one])
  obtain ⟨ζ, z⟩ := core_arithmetic_eq_lem_17954 (h.val.map σ * (h⁻¹).val) ((σ l * l⁻¹) ^ e) (by rw [map_pow, v, one_pow])
    (by rw [a, _root_.smul_pow, ← Units.val_pow_eq_pow_val, conj_pow, b, mul_one, mul_inv_cancel, Units.val_one]) fun i j => by
      rw [← h.mul_inv, ← sub_mul, Matrix.mul_apply]
      exact O.valuation.map_sum_lt one_ne_zero fun k _ => (map_mul _ _ _).trans_lt ((mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (m k j).2)).trans_lt (s _ (m i k).1))
  rw [a, ← eq_inv_smul_iff₀ (mul_ne_zero ((map_ne_zero σ).2 convexMeasureDef_642) (inv_ne_zero convexMeasureDef_642)), smul_smul] at z
  refine ⟨(σ l * l⁻¹)⁻¹ * ζ, (congrArg Units.val (show witt_subspace_eq_lem_6 σ g = p * (p⁻¹ * B * p⁻¹⁻¹) * (p⁻¹ * g) by rw [eB]; group)).trans ?_⟩
  rw [Units.val_mul, Units.val_mul p, z, mul_smul_comm, smul_mul_assoc, mul_one, ← Units.val_mul, mul_inv_cancel_left]
end ProjectiveVarieties.D.MatrixLinearNs368
