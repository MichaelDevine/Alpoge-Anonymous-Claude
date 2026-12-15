import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

theorem schemes_curves_eq_lem_708 : IsArtinGaloisEqPred956 := by
  intro h_step_hyp_9082 formHeight h_step_hyp_11906 h_step_hyp_11368 h_step_hyp_12012 h_step_hyp_24732 M Γ g g' hg hg'
  obtain ⟨c, hc, h_mem_hyp_452, z, hz, -⟩ := Γ.generic
  have hsep : IsDerivCoeffExistsPred2 M.F c.2 := (h_step_hyp_11906 M c hc).2.1
  have hbij : Function.Bijective fun s : M.K => s • KaehlerDifferential.D M.F M.K c.2 :=
    (h_step_hyp_9082 M.F M.K M.function.1).2.2 c.2 hsep
  obtain ⟨-, h_step_hyp_21130⟩ := ((formHeight M.F M.K).1 g).mp hg
  have h_eq_hyp_4376 : FiniteDimensional M.F (core_arithmetic_eq_lem_2900 M.F M.K) := ((formHeight M.F M.K).2 M.function).1
  obtain ⟨h_step_hyp_51636, h_ideal_mem_hyp_64⟩ := ((formHeight M.PolynomialRingsStruct14 Γ.L).1 g').mp hg'
  have h_finite_hyp_94 : FiniteDimensional M.PolynomialRingsStruct14 (core_arithmetic_eq_lem_2900 M.PolynomialRingsStruct14 Γ.L) := ((formHeight M.PolynomialRingsStruct14 Γ.L).2 h_step_hyp_51636).1
  obtain ⟨-, -, -, -, hD, -⟩ := h_step_hyp_12012 M Γ z c hc h_mem_hyp_452 hz
  let φ : M.K →ₗ[M.F] Ω[M.K⁄M.F] :=
    { toFun := fun s => s • KaehlerDifferential.D M.F M.K c.2
      map_add' := fun a b => add_smul a b _
      map_smul' := fun a s => by simp [smul_assoc] }
  let e : M.K ≃ₗ[M.F] Ω[M.K⁄M.F] := LinearEquiv.ofBijective φ hbij
  let E : Submodule M.F M.K := (core_arithmetic_eq_lem_2900 M.F M.K).comap e.toLinearMap
  have mvpoly_poly_coeff_eq_lem_106 : E.map e.toLinearMap = core_arithmetic_eq_lem_2900 M.F M.K :=
    Submodule.map_comap_eq_of_surjective e.surjective _
  let coreArithmeticDef_222 : E ≃ₗ[M.F] core_arithmetic_eq_lem_2900 M.F M.K :=
    (e.submoduleMap E).trans (LinearEquiv.ofEq _ _ mvpoly_poly_coeff_eq_lem_106)
  have h_step_hyp_42578 : FiniteDimensional M.F E := LinearEquiv.finiteDimensional coreArithmeticDef_222.symm
  obtain ⟨E', h_exp_le_hyp_114, hrk⟩ := h_step_hyp_11368 M Γ E h_step_hyp_42578
  let polynomial_rings_eq_lem_1186 : E' →ₗ[M.PolynomialRingsStruct14] Ω[Γ.L⁄M.PolynomialRingsStruct14] :=
    { toFun := fun s => s.1 • KaehlerDifferential.D M.PolynomialRingsStruct14 Γ.L (Γ.ρ z)
      map_add' := fun a b => by simp [add_smul]
      map_smul' := fun a s => by simp [smul_assoc] }
  have hψ : ∀ s, polynomial_rings_eq_lem_1186 s ∈ core_arithmetic_eq_lem_2900 M.PolynomialRingsStruct14 Γ.L := by
    intro s
    have hs : s.1 ∈ (E' : Set Γ.L) := s.2
    rw [h_exp_le_hyp_114] at hs
    obtain ⟨f, hf, matrix_eq_lem_1888⟩ := hs
    have hfE : f.1 • KaehlerDifferential.D M.F M.K z.1 ∈ core_arithmetic_eq_lem_2900 M.F M.K := by
      rw [hz]; exact hf
    have := h_step_hyp_24732 M Γ f z hfE
    show s.1 • KaehlerDifferential.D M.PolynomialRingsStruct14 Γ.L (Γ.ρ z) ∈ core_arithmetic_eq_lem_2900 M.PolynomialRingsStruct14 Γ.L
    rw [← matrix_eq_lem_1888]; exact this
  let ψ : E' →ₗ[M.PolynomialRingsStruct14] core_arithmetic_eq_lem_2900 M.PolynomialRingsStruct14 Γ.L := LinearMap.codRestrict _ polynomial_rings_eq_lem_1186 hψ
  have hinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro s hs
    have h0 : s.1 • KaehlerDifferential.D M.PolynomialRingsStruct14 Γ.L (Γ.ρ z) = 0 := congrArg Subtype.val hs
    rcases smul_eq_zero.mp h0 with h | h
    · exact Subtype.ext h
    · exact absurd h hD
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [← h_step_hyp_21130, ← h_ideal_mem_hyp_64, ← coreArithmeticDef_222.finrank_eq, ← hrk]
  exact hle

end Arithmetic2.SmoothCurve
