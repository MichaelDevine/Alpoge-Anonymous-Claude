import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticStruct36

noncomputable section

namespace Arithmetic2.SmoothCurve.AbelianHeightsStateNs



theorem schemes_curves_prop_of_scheme_lem_282 {X : AlgebraicGeometry.Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {z : X} {a b : X.functionField} (ha : IsUnitAt z a) (hb : IsUnitAt z b) :
    IsUnitAt z (a / b) := by
  refine ⟨div_ne_zero ha.1 hb.1, ?_, ?_⟩
  · rw [div_eq_mul_inv]
    exact mul_mem ha.2.1 hb.2.2
  · rw [inv_div, div_eq_mul_inv]
    exact mul_mem hb.2.1 ha.2.2

theorem schemes_curves_eq_lem_3408 : IsCoreArithmeticEqPred2236 := by
  intro hG hU Φ y
  obtain ⟨U, e, hyU, ⟨V, hle, g, h_step_hyp_40784, polynomial_rings_le_lem_1622, δ, -, -, hδ⟩, hu⟩ := Φ.artin_galois_eq_lem_7100 y
  have h_step_hyp_43492 : IsUnitAt y (e / Φ.c y) := hu y hyU
  have h_mem_hyp_4048 : Φ.c y ≠ 0 := fun h => h_step_hyp_43492.1 (by rw [h, div_zero])
  have he : e ≠ 0 := fun h => h_step_hyp_43492.1 (by rw [h, zero_div])
  have hO : IsOpen ((U : Set Φ.X) ∩ {z | IsUnitAt z (e / Φ.c y)}) :=
    U.isOpen.inter ((hU Φ.X).1 (e / Φ.c y)).2.1
  have h_mem_hyp_2612 : y ∈ (U : Set Φ.X) ∩ {z | IsUnitAt z (e / Φ.c y)} := ⟨hyU, h_step_hyp_43492⟩
  have key : ∀ z ∈ (U : Set Φ.X) ∩ {z | IsUnitAt z (e / Φ.c y)},
      IsUnitAt z (Φ.c y / Φ.c z) := by
    rintro z ⟨h_mem_hyp_1992, hz⟩
    have h_norm_hyp_18 : IsUnitAt z (e / Φ.c z) := hu z h_mem_hyp_1992
    have hcz : Φ.c z ≠ 0 := fun h => h_norm_hyp_18.1 (by rw [h, div_zero])
    have hq : Φ.c y / Φ.c z = e / Φ.c z / (e / Φ.c y) := by
      field_simp
    rw [hq]
    exact schemes_curves_prop_of_scheme_lem_282 h_norm_hyp_18 hz
  refine ⟨h_mem_hyp_4048, Filter.mem_of_superset (hO.mem_nhds h_mem_hyp_2612) key,
    fun z hz => key z (hz.mem_open hO h_mem_hyp_2612), ?_⟩
  intro f hf
  obtain ⟨-, -, hS⟩ := hG.sections' ℚ Φ.X (CategoryTheory.CategoryStruct.comp Φ.π Φ.b) U g
  obtain ⟨s, ⟨subsetLogPrice, S, hsS⟩, hs0, h_mem_hyp_2552, ⟨cont_mem_lem_4, A, hA⟩⟩ := (hS h_step_hyp_40784).1 y hyU f hf
  have hA' : (Φ.X.presheaf.germ U _ g A : Φ.K) = s * f := hA
  have h_eq_hyp_452 : (Φ.X.presheaf.germ U _ g S : Φ.K) = s := hsS
  have h_le_hyp_14552 : (Φ.X.presheaf.germ U _ g (δ A) : Φ.K) ∈ localRing y :=
    ((hU Φ.X).2.2 U g (δ A) y hyU).1
  have h_le_hyp_5492 : (Φ.X.presheaf.germ U _ g (δ S) : Φ.K) ∈ localRing y :=
    ((hU Φ.X).2.2 U g (δ S) y hyU).1
  have hDA := hδ A
  have h_mem_hyp_3828 := hδ S
  rw [hA'] at hDA
  rw [h_eq_hyp_452] at h_mem_hyp_3828
  refine ⟨s⁻¹ * ((Φ.X.presheaf.germ U _ g (δ A) : Φ.K) -
    f * Φ.X.presheaf.germ U _ g (δ S)) * (e / Φ.c y),
    mul_mem (mul_mem h_mem_hyp_2552 (sub_mem h_le_hyp_14552 (mul_mem hf h_le_hyp_5492))) h_step_hyp_43492.2.1, ?_⟩
  have hl := (KaehlerDifferential.D (Base Φ.π) Φ.K).leibniz s f
  rw [hDA, h_mem_hyp_3828] at hl
  unfold SchemesCurvesNs914.WittSubspaceWeightsNs
  rw [mul_assoc _ (e / Φ.c y), div_mul_cancel₀ _ h_mem_hyp_4048]
  calc KaehlerDifferential.D (Base Φ.π) Φ.K f
      = s⁻¹ • (s • KaehlerDifferential.D (Base Φ.π) Φ.K f) :=
        (inv_smul_smul₀ hs0 _).symm
    _ = s⁻¹ • ((Φ.X.presheaf.germ U _ g (δ A) : Φ.K) • e • Φ.θ -
          f • (Φ.X.presheaf.germ U _ g (δ S) : Φ.K) • e • Φ.θ) := by
        rw [hl, add_sub_cancel_right]
    _ = _ := by
        simp only [smul_smul, ← sub_smul]
        congr 1
        ring

end Arithmetic2.SmoothCurve.AbelianHeightsStateNs
