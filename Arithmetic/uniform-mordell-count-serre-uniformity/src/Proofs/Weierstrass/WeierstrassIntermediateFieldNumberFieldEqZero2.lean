module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField10
import Proofs.NumberField.NumberFieldPlacePolyEq2

public section

namespace AuxNs3019.AuxNs6114.AuxNs791

open aux_sym_4157 Module Matrix Polynomial

private lemma eq_zero_of_weierstrass_lem_13 {W : WeierstrassCurve aux_sym_335} {u v : aux_sym_335}
    (hT : W.toAffine.Nonsingular u v) (h2 : 2 • (.some u v hT : W.toAffine.Point) = 0) :
    2 * v + W.a₁ * u + W.a₃ = 0 := by
  rw [two_smul, add_eq_zero_iff_eq_neg, WeierstrassCurve.Affine.Point.neg_some] at h2
  have hy := (WeierstrassCurve.Affine.Point.some.inj h2).2
  simp only [WeierstrassCurve.Affine.negY] at hy
  linear_combination hy

private lemma of_weierstrass_lem_60 {W : WeierstrassCurve aux_sym_335} {u v : aux_sym_335}
    (hT : W.toAffine.Nonsingular u v) (h2 : 2 • (.some u v hT : W.toAffine.Point) = 0) :
    W.twoTorsionPolynomial.toPoly.IsRoot u :=
  WeierstrassCurve.Affine.Point.isRoot_twoTorsionPolynomial_of_add_self hT
    (by rwa [two_smul] at h2)

theorem aux_lem_27616 : auxDef_2237 := by
  intro hU h_step_18817 h_step_13343 h_step_11312 h_step_8714 h_step_27905 F _ _ W p _ hΔ h_step_35176 hp aux_sym_9862
  have : IsAlgClosed aux_sym_335 := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨ι⟩ : Nonempty (F →+* aux_sym_335) := inferInstance
  set h_step_55606 := W.map ι with h_step_42474
  have h_step_41964 : h_step_55606.Δ ≠ 0 := by rw [h_step_42474, WeierstrassCurve.map_Δ]; exact (map_ne_zero ι).2 hΔ
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq h_step_55606.Δ (n := 12) (by norm_num)
  have aux_sym_6035 : δ ≠ 0 := by rintro rfl; exact h_step_41964 (by rw [← hδ]; ring)
  have aux_sym_6653 : (δ : ℂ) ≠ 0 := (map_ne_zero (algebraMap aux_sym_335 ℂ)).2 aux_sym_6035
  set aux_sym_5576 := h_step_55606.map (algebraMap aux_sym_335 ℂ) with h_step_28534
  have h_step_1000 : aux_sym_5576.Δ = (δ : ℂ) ^ 12 := by rw [h_step_28534, WeierstrassCurve.map_Δ, ← hδ, map_pow]; rfl
  have aux_sym_8179 : aux_sym_5576.c₄ = ((h_step_55606.c₄ : aux_sym_335) : ℂ) := by rw [h_step_28534, WeierstrassCurve.map_c₄]; rfl
  have h_step_17493 : aux_sym_5576.c₆ = ((h_step_55606.c₆ : aux_sym_335) : ℂ) := by rw [h_step_28534, WeierstrassCurve.map_c₆]; rfl
  have hrel : 1728 * (δ : ℂ) ^ 12 = (h_step_55606.c₄ : ℂ) ^ 3 - (h_step_55606.c₆ : ℂ) ^ 2 := by
    rw [← h_step_1000, ← aux_sym_8179, ← h_step_17493]; exact aux_sym_5576.c_relation
  obtain ⟨L₀, h_step_39855⟩ := hU aux_sym_5576 (by rw [h_step_1000]; exact pow_ne_zero _ aux_sym_6653)
  set c : ℂ := (δ : ℂ) / 6 with hc
  have hc0 : c ≠ 0 := div_ne_zero aux_sym_6653 (by norm_num)
  obtain ⟨Λ₁, -, -, -, -, -, h_step_48862, h_step_38257⟩ := h_step_18817 L₀ c hc0
  obtain ⟨Λ, h_step_23599, -, -, -, hg₂, hg₃⟩ := h_step_13343 Λ₁
  obtain ⟨L₀', hω₁, hω₂, h_step_25680, hP', hD', h_step_51300, h_step_44208⟩ := h_step_18817 Λ c⁻¹ (inv_ne_zero hc0)
  have h_step_1434 : Λ.g₂ = c⁻¹ ^ 4 * ((h_step_55606.c₄ : ℂ) / 12) := by rw [hg₂, h_step_48862, h_step_39855.1, aux_sym_8179]
  have h_step_38239 : Λ.g₃ = c⁻¹ ^ 6 * ((h_step_55606.c₆ : ℂ) / 216) := by rw [hg₃, h_step_38257, h_step_39855.2, h_step_17493]
  have hper : weierstrassComplexDef_10 aux_sym_5576 L₀' := by
    refine ⟨?_, ?_⟩
    · rw [h_step_51300, h_step_1434, aux_sym_8179]; field_simp
    · rw [h_step_44208, h_step_38239, h_step_17493]; field_simp
  obtain ⟨e, x, y, he, hcov, hxy, h_step_43967⟩ := h_step_27905 h_step_55606 L₀' p h_step_41964 (by omega) hper
  obtain ⟨K, A, h_step_3498, h_step_30404, h_step_43807, hA, h_step_41372⟩ := h_step_11312 F ι W p e hp he hcov aux_sym_9862
  have hf : h_step_55606.twoTorsionPolynomial.toPoly = W.twoTorsionPolynomial.toPoly.map ι := by
    simp [h_step_42474, WeierstrassCurve.twoTorsionPolynomial, Cubic.toPoly, map_ofNat]
  have h4 : h_step_55606.twoTorsionPolynomial.a ≠ 0 := by simp [WeierstrassCurve.twoTorsionPolynomial]
  have hcast : ∀ n : ℕ, ((n : aux_sym_335) : ℂ) = n := fun n => map_natCast (algebraMap aux_sym_335 ℂ) n
  have h_step_44582 : δ ^ 12 ∈ K := by rw [hδ, h_step_42474, WeierstrassCurve.map_Δ]; exact h_step_3498 _
  obtain ⟨L, hKL, h_step_53480, h_step_45688, h_step_10737, hroots⟩ := h_step_8714 K δ h_step_55606.twoTorsionPolynomial.toPoly h_step_30404 h_step_44582
    (Cubic.ne_zero_of_a_ne_zero h4) (Cubic.natDegree_of_a_ne_zero h4).le
    (fun i => by rw [hf, Polynomial.coeff_map]; exact h_step_3498 _)
  have h_step_50412 : ∀ t, ι t ∈ L := fun t => hKL (h_step_3498 t)
  have : FiniteDimensional ℚ L := h_step_53480
  have hNF : NumberField L := ⟨⟩
  have h_step_14658 : 6 / δ ∈ L := div_mem (ofNat_mem L 6) h_step_10737
  have h_step_40914 : h_step_55606.c₄ ∈ L := by rw [h_step_42474, WeierstrassCurve.map_c₄]; exact h_step_50412 _
  have h_step_36555 : h_step_55606.c₆ ∈ L := by rw [h_step_42474, WeierstrassCurve.map_c₆]; exact h_step_50412 _
  have hj : ι (aux_sym_4971 W) = h_step_55606.c₄ ^ 3 / δ ^ 12 := by
    rw [hδ, h_step_42474, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]; simp only [aux_sym_4971, map_div₀, map_pow]
  refine ⟨L, hNF, ⟨ι (aux_sym_4971 W), h_step_50412 _⟩, Λ, A, by omega, ?_, h_step_23599, ?_, hA, ?_⟩
  · let _ : Algebra F L := (ι.codRestrict L h_step_50412).toAlgebra
    exact AuxNs3019.alg_hom_eq_of_number_field_lem_2 (L := L) (aux_sym_4971 W)
  · intro α hα
    refine h_step_35176 ((algebraMap aux_sym_335 ℂ).comp ι) L₀' (by rw [← WeierstrassCurve.map_map]; exact hper)
      α fun ω hω => ?_
    rw [h_step_25680] at hω ⊢
    rw [mul_left_comm]
    exact hα _ hω
  refine ⟨?_, ?_, ⟨⟨(6 / δ) ^ 4 * h_step_55606.c₄ / 12, div_mem (mul_mem (pow_mem h_step_14658 4) h_step_40914) (ofNat_mem L 12)⟩,
    ⟨(6 / δ) ^ 6 * h_step_55606.c₆ / 216, div_mem (mul_mem (pow_mem h_step_14658 6) h_step_36555) (ofNat_mem L 216)⟩, ?_, ?_⟩,
    fun h a => (6 / δ) ^ 2 * x h a, fun h a => (6 / δ) ^ 3 * y h a, ?_, ?_⟩
  · rw [h_step_1434, h_step_38239]
    calc _ = (6 / (δ : ℂ)) ^ 12 * (((h_step_55606.c₄ : ℂ) ^ 3 - (h_step_55606.c₆ : ℂ) ^ 2) / 1728) := by rw [hc]; ring
      _ = 6 ^ 12 := by rw [← hrel]; field_simp
  · show ((ι (aux_sym_4971 W) : aux_sym_335) : ℂ) * 108 ^ 3 = Λ.g₂ ^ 3
    rw [hj, h_step_1434, hc]
    push_cast
    field_simp
    ring
  · show (((6 / δ) ^ 4 * h_step_55606.c₄ / 12 : aux_sym_335) : ℂ) = Λ.g₂
    rw [h_step_1434, hc]; push_cast; rw [show ((6 : aux_sym_335) : ℂ) = 6 from hcast 6,
      show ((12 : aux_sym_335) : ℂ) = 12 from hcast 12]; field_simp
  · show (((6 / δ) ^ 6 * h_step_55606.c₆ / 216 : aux_sym_335) : ℂ) = Λ.g₃
    rw [h_step_38239, hc]; push_cast; rw [show ((6 : aux_sym_335) : ℂ) = 6 from hcast 6,
      show ((216 : aux_sym_335) : ℂ) = 216 from hcast 216]; field_simp
  · intro h a
    have aux_sym_4142 : aux_sym_8280 L₀' h a = c⁻¹ * aux_sym_8280 Λ h a := by
      simp only [aux_sym_8280, aux_sym_728, hω₁, hω₂]; ring
    have hcc : c⁻¹⁻¹ * (c⁻¹ * aux_sym_8280 Λ h a) = aux_sym_8280 Λ h a := by field_simp
    obtain ⟨hx, hy⟩ := hxy h a
    rw [aux_sym_4142, hP', hcc] at hx
    rw [aux_sym_4142, hD', hcc] at hy
    constructor
    · push_cast; rw [hx, hc, show ((6 : aux_sym_335) : ℂ) = 6 from hcast 6]; field_simp
    · push_cast; rw [hy, hc, show ((6 : aux_sym_335) : ℂ) = 6 from hcast 6]; field_simp
  · intro σ hσ
    have hfσ : ∀ z ∈ L, σ z = z := (IntermediateField.mem_fixingSubgroup_iff L σ).1 hσ
    obtain ⟨g, hgA, hgU, hsend⟩ := h_step_41372 σ (IntermediateField.fixingSubgroup_antitone hKL hσ)
    have h_step_25684 : h_step_55606.map (σ : aux_sym_335 →+* aux_sym_335) = h_step_55606 := by
      rw [h_step_42474, WeierstrassCurve.map_map]
      congr 1
      exact RingHom.ext fun t => hfσ _ (h_step_50412 t)
    have h2 : ∀ (u v : aux_sym_335) (hT : h_step_55606.toAffine.Nonsingular u v),
        2 • (.some u v hT : h_step_55606.toAffine.Point) = 0 → σ u = u ∧ σ v = v := by
      intro u v hT aux_sym_10464
      have h_step_35218 : u ∈ L := hroots u (of_weierstrass_lem_60 hT aux_sym_10464)
      have aux_sym_6589 : v = -(h_step_55606.a₁ * u + h_step_55606.a₃) / 2 := by
        rw [eq_div_iff two_ne_zero]; linear_combination eq_zero_of_weierstrass_lem_13 hT aux_sym_10464
      have ha₁ : h_step_55606.a₁ ∈ L := by rw [h_step_42474, WeierstrassCurve.map_a₁]; exact h_step_50412 _
      have ha₃ : h_step_55606.a₃ ∈ L := by rw [h_step_42474, WeierstrassCurve.map_a₃]; exact h_step_50412 _
      refine ⟨hfσ u h_step_35218, hfσ v ?_⟩
      rw [aux_sym_6589]
      exact div_mem (neg_mem (add_mem (mul_mem ha₁ h_step_35218) ha₃)) (ofNat_mem L 2)
    refine ⟨g, hgA, hgU, fun h a => ?_⟩
    obtain ⟨hx, hy⟩ := h_step_43967 σ g h_step_25684 h2 hsend h a
    exact ⟨by rw [map_mul, hfσ _ (pow_mem h_step_14658 2), hx], by rw [map_mul, hfσ _ (pow_mem h_step_14658 3), hy]⟩

end AuxNs3019.AuxNs6114.AuxNs791
