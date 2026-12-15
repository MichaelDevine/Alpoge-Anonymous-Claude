import Proofs.TensorLiouville.CoreArithmeticNs3214Det6
import Proofs.TensorLiouville.PolynomialRingsNs1678ArtinGaloisEq
set_option autoImplicit false
noncomputable section
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214 UniformSpace
namespace ProjectiveVarieties.CoreArithmeticNs3214
theorem core_arithmetic_eq_lem_6268 : TensorLiouvilleStruct12 → IsTensorLiouvilleExistsPred42 := by
  intro o n N d a J
  have om := o.IsMvpolyPolyIdealExistsPred44
  have polynomial_rings_eq_lem_4466 := o.ConvexMeasureNs388
  obtain ⟨m, ⟨𝒢⟩⟩ := o.CoreArithmeticNs3954 n
  have h1 : ∀ G : J → MatrixLinearNs2040 N, ∃ (Z Y : MatrixLinearNs2890 n) (ε : Z.M → CoreArithmeticNs1920 N) (Γ : Z.M → ℂ) (π : Y.M → Z.M) (Ω : Y.M → ℂ),
      (∃ (Z' : MatrixLinearNs2890 n) (ε' : Z'.M → CoreArithmeticNs1920 N) (Γ' : Z'.M → ℂ), MatrixLinearNs80 d G Z' ε' ∧ IsTensorLiouvilleExistsPred8 a Z' Γ') → MatrixLinearNs80 d G Z ε ∧ AbelianHeightsNs8 a Z Γ Y π Ω := fun G => by
    by_cases h : ∃ (Z' : MatrixLinearNs2890 n) (ε' : Z'.M → CoreArithmeticNs1920 N) (Γ' : Z'.M → ℂ), MatrixLinearNs80 d G Z' ε' ∧ IsTensorLiouvilleExistsPred8 a Z' Γ'
    · obtain ⟨Z, ε, Γ, p, q⟩ := h
      obtain ⟨Y, π, Ω, r⟩ := o.CoreArithmeticNs1616 n a Z Γ q
      exact ⟨Z, Y, ε, Γ, π, Ω, fun _ => ⟨p, r⟩⟩
    · have Z : MatrixLinearNs2890 n := @MatrixLinearNs2890.mk n Empty _ _ _ (ChartedSpace.empty _ _) (fun x => x.elim) (fun x => x.elim) (fun x => x.elim) fun x => x.elim
      exact ⟨Z, Z, fun _ => 0, fun _ => 0, id, fun _ => 0, fun q => (h q).elim⟩
  choose Z Y ε Γ π Ω IsConvexMeasureExistsPred82 using h1
  have K := fun G => (om n _ 𝒢 (Y G)).1.some
  choose b hb using fun G => ((om n _ 𝒢 (Y G)).2 (K G)).2
  have ι := fun r => (PolynomialRingsNs1678.prime_spectrum_ideal_norm_ideal_le_lem_2 (Fin r × Fin r)).some
  have h2 : ∀ G, ∃ θ : (J → MatrixLinearNs2040 N) →ₗ[ℂ] ComplexAnalyticStruct16, MatrixLinearNs80 d G (Z G) (ε G) ∧ AbelianHeightsNs8 a (Z G) (Γ G) (Y G) (π G) (Ω G) → ∀ ξ μ, IsTensorLiouvilleExistsPred34 d G ξ (ε G) μ →
      θ ξ = ((√((K G).artinGaloisDef_56 : ℝ) : ℝ) : ℂ)⁻¹ • ι _ (suppCoeffDef (matrixLinearDef_1188 (b G) ((K G).sumDef_80 (μ ∘ π G)))) := fun G => by
    by_cases h : MatrixLinearNs80 d G (Z G) (ε G) ∧ AbelianHeightsNs8 a (Z G) (Γ G) (Y G) (π G) (Ω G)
    swap
    · exact ⟨0, fun q => (h q).elim⟩
    have v := fun ξ => (o.MatrixLinearNs2568.1 n N d J G ξ _ _ h.1).2
    have c := (o.CoreArithmeticNs3740 n a _ _ _ _ _ h.2).2.2.2.2.1
    have f := fun ξ μ val_fld_48 μ' p q => polynomial_rings_eq_lem_4466 n _ 𝒢 _ (K G) _ _ (hb G) (μ ∘ π G) (μ' ∘ π G) ((c _).1 ((v ξ).2 μ p).1) ((c _).1 ((v val_fld_48).2 μ' q).1)
    refine (PolynomialRingsNs1678.artin_galois_eq_lem_10342 (fun ξ μ => IsTensorLiouvilleExistsPred34 d G ξ (ε G) μ) _ (v 0).1 (fun t ξ μ val_fld_48 μ' p q => ⟨_, ((v ξ).2 μ p).2.2 t val_fld_48 μ' q, ?_⟩)
      fun μ μ' p q => ?_).imp fun _ h _ => h
    · rw [show (t • μ + μ') ∘ π G = t • (μ ∘ π G) + μ' ∘ π G from rfl, ((f _ _ _ _ p q).1 t).2, map_add, map_add, map_add, map_smul, map_smul,
        map_smul, smul_add, smul_comm]
    · have e := (c (μ - μ')).2.1 (((v 0).2 μ p).2.1 μ' q)
      rw [show (μ - μ') ∘ π G = μ ∘ π G - μ' ∘ π G from rfl] at e
      rw [(f _ _ _ _ p q).2.1 e]
  choose θ hθ using h2
  refine ⟨θ, m, 𝒢, Z, Y, ε, Γ, π, Ω, K, fun G h => ⟨(IsConvexMeasureExistsPred82 G h).1, (IsConvexMeasureExistsPred82 G h).2, ?_⟩⟩
  rintro _ rfl
  exact ⟨b G, ι _, hb G, hθ G (IsConvexMeasureExistsPred82 G h)⟩
end ProjectiveVarieties.CoreArithmeticNs3214
