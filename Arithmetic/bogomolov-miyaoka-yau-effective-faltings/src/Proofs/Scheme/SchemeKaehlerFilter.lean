import Proofs.General.AuxDefs37

noncomputable section

namespace aux_sym_5167.AuxNs2369.AuxNs409



theorem of_scheme_lem_161 {X : AlgebraicGeometry.Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {z : X} {a b : X.functionField} (ha : AuxNs5534 z a) (hb : AuxNs5534 z b) :
    AuxNs5534 z (a / b) := by
  refine ⟨div_ne_zero ha.1 hb.1, ?_, ?_⟩
  · rw [div_eq_mul_inv]
    exact mul_mem ha.2.1 hb.2.2
  · rw [inv_div, div_eq_mul_inv]
    exact mul_mem hb.2.1 ha.2.2

theorem aux_lem_28217 : auxDef_10589 := by
  intro hG hU Φ y
  obtain ⟨U, e, hyU, ⟨V, hle, g, h_step_36029, aux_sym_9141, δ, -, -, hδ⟩, hu⟩ := Φ.aux_sym_7565 y
  have h_step_38403 : AuxNs5534 y (e / Φ.c y) := hu y hyU
  have h_step_52055 : Φ.c y ≠ 0 := fun h => h_step_38403.1 (by rw [h, div_zero])
  have he : e ≠ 0 := fun h => h_step_38403.1 (by rw [h, zero_div])
  have hO : IsOpen ((U : Set Φ.X) ∩ {z | AuxNs5534 z (e / Φ.c y)}) :=
    U.isOpen.inter ((hU Φ.X).1 (e / Φ.c y)).2.1
  have h_step_33697 : y ∈ (U : Set Φ.X) ∩ {z | AuxNs5534 z (e / Φ.c y)} := ⟨hyU, h_step_38403⟩
  have key : ∀ z ∈ (U : Set Φ.X) ∩ {z | AuxNs5534 z (e / Φ.c y)},
      AuxNs5534 z (Φ.c y / Φ.c z) := by
    rintro z ⟨h_step_25586, hz⟩
    have h_step_7548 : AuxNs5534 z (e / Φ.c z) := hu z h_step_25586
    have hcz : Φ.c z ≠ 0 := fun h => h_step_7548.1 (by rw [h, div_zero])
    have hq : Φ.c y / Φ.c z = e / Φ.c z / (e / Φ.c y) := by
      field_simp
    rw [hq]
    exact of_scheme_lem_161 h_step_7548 hz
  refine ⟨h_step_52055, Filter.mem_of_superset (hO.mem_nhds h_step_33697) key,
    fun z hz => key z (hz.mem_open hO h_step_33697), ?_⟩
  intro f hf
  obtain ⟨-, -, hS⟩ := hG.sections' ℚ Φ.X (CategoryTheory.CategoryStruct.comp Φ.π Φ.b) U g
  obtain ⟨s, ⟨aux_sym_7356, S, hsS⟩, hs0, h_step_32981, ⟨aux_sym_1756, A, hA⟩⟩ := (hS h_step_36029).1 y hyU f hf
  have hA' : (Φ.X.presheaf.germ U _ g A : Φ.K) = s * f := hA
  have h_step_2892 : (Φ.X.presheaf.germ U _ g S : Φ.K) = s := hsS
  have h_step_52638 : (Φ.X.presheaf.germ U _ g (δ A) : Φ.K) ∈ aux_sym_5398 y :=
    ((hU Φ.X).2.2 U g (δ A) y hyU).1
  have h_step_19773 : (Φ.X.presheaf.germ U _ g (δ S) : Φ.K) ∈ aux_sym_5398 y :=
    ((hU Φ.X).2.2 U g (δ S) y hyU).1
  have hDA := hδ A
  have h_step_48966 := hδ S
  rw [hA'] at hDA
  rw [h_step_2892] at h_step_48966
  refine ⟨s⁻¹ * ((Φ.X.presheaf.germ U _ g (δ A) : Φ.K) -
    f * Φ.X.presheaf.germ U _ g (δ S)) * (e / Φ.c y),
    mul_mem (mul_mem h_step_32981 (sub_mem h_step_52638 (mul_mem hf h_step_19773))) h_step_38403.2.1, ?_⟩
  have hl := (KaehlerDifferential.D (Base Φ.π) Φ.K).leibniz s f
  rw [hDA, h_step_48966] at hl
  unfold AuxStruct314.AuxNs215
  rw [mul_assoc _ (e / Φ.c y), div_mul_cancel₀ _ h_step_52055]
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

end aux_sym_5167.AuxNs2369.AuxNs409
