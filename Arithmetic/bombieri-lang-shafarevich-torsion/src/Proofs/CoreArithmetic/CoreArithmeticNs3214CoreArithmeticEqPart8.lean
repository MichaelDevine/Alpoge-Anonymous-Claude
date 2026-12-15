import Proofs.TensorLiouville.CoreArithmeticNs3214TensorLiouville126
import Proofs.TensorLiouville.PolynomialRingsNs1678ArtinGaloisEq
set_option autoImplicit false
noncomputable section
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214 UniformSpace
namespace ProjectiveVarieties.CoreArithmeticNs3214

theorem core_arithmetic_eq_lem_9546 : IsConvexMeasureExistsPred104 → IsConvexMeasureExistsPred136 → IsNormLePred → IsTensorLiouvilleExistsPred46 → IsTensorLiouvilleExistsPred62 := by
  intro ge om polynomial_rings_eq_lem_4466 polynomial_rings_eq_lem_1228 n N d J
  obtain ⟨m, ⟨Γ⟩⟩ := ge n
  have h1 : ∀ G : J → MatrixLinearNs2040 N, ∃ (Z : MatrixLinearNs2890 n) (ε : Z.M → CoreArithmeticNs1920 N), (∃ (Z' : MatrixLinearNs2890 n) (ε' : Z'.M → CoreArithmeticNs1920 N), MatrixLinearNs80 d G Z' ε') →
      MatrixLinearNs80 d G Z ε := fun G => by
    by_cases h : ∃ (Z' : MatrixLinearNs2890 n) (ε' : Z'.M → CoreArithmeticNs1920 N), MatrixLinearNs80 d G Z' ε'
    · exact h.imp fun _ h => h.imp fun _ h _ => h
    · exact ⟨@MatrixLinearNs2890.mk n Empty _ _ _ (ChartedSpace.empty _ _) (fun x => x.elim) (fun x => x.elim) (fun x => x.elim) fun x => x.elim,
        fun _ => 0, fun q => (h q).elim⟩
  choose Z ε IsConvexMeasureExistsPred82 using h1
  have K := fun G => (om n _ Γ (Z G)).1.some
  choose b hb using fun G => ((om n _ Γ (Z G)).2 (K G)).2
  have ι := fun r => (PolynomialRingsNs1678.prime_spectrum_ideal_norm_ideal_le_lem_2 (Fin r × Fin r)).some
  have h2 : ∀ G, ∃ θ : (J → MatrixLinearNs2040 N) →ₗ[ℂ] ComplexAnalyticStruct16, MatrixLinearNs80 d G (Z G) (ε G) → ∀ ξ μ, IsTensorLiouvilleExistsPred34 d G ξ (ε G) μ →
      θ ξ = ((√((K G).artinGaloisDef_56 : ℝ) : ℝ) : ℂ)⁻¹ • ι _ (suppCoeffDef (matrixLinearDef_1188 (b G) ((K G).sumDef_80 μ))) := fun G => by
    by_cases h : MatrixLinearNs80 d G (Z G) (ε G)
    swap
    · exact ⟨0, fun q => (h q).elim⟩
    have v := fun ξ => (polynomial_rings_eq_lem_1228.1 n N d J G ξ _ _ h).2
    have f := fun ξ μ val_fld_48 μ' p q => polynomial_rings_eq_lem_4466 n _ Γ _ (K G) _ _ (hb G) μ μ' ((v ξ).2 μ p).1 ((v val_fld_48).2 μ' q).1
    refine (PolynomialRingsNs1678.artin_galois_eq_lem_10342 (fun ξ μ => IsTensorLiouvilleExistsPred34 d G ξ (ε G) μ) _ (v 0).1 (fun a ξ μ val_fld_48 μ' p q => ⟨_, ((v ξ).2 μ p).2.2 a val_fld_48 μ' q, ?_⟩)
      fun μ μ' p q => ?_).imp fun _ h _ => h
    · rw [((f _ _ _ _ p q).1 a).2, map_add, map_add, map_add, map_smul, map_smul, map_smul, smul_add, smul_comm]
    · rw [(f _ _ _ _ p q).2.1 (((v 0).2 μ p).2.1 μ' q)]
  choose θ hθ using h2
  refine ⟨θ, m, Γ, Z, ε, K, fun G h => ⟨IsConvexMeasureExistsPred82 G h, ?_⟩⟩
  rintro _ rfl
  exact ⟨b G, ι _, hb G, hθ G (IsConvexMeasureExistsPred82 G h)⟩

end ProjectiveVarieties.CoreArithmeticNs3214
