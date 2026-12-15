import Proofs.SchemesCurves.CoreArithmeticNs1734CoprimeEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open IntermediateField

theorem coeff_exists_lem_34 (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] :
    ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ a ∈ K, σ a = a := by
  obtain ⟨z, hz⟩ := Field.exists_primitive_element ℚ K
  refine ⟨z, (Algebra.IsAlgebraic.isAlgebraic z).algHom K.val, fun σ h a ha => ?_⟩
  exact DFunLike.congr_fun (algHom_ext_of_eq_adjoin ℚ hz.symm (φ₁ := (σ.toRingHom.toRatAlgHom.comp K.val).comp (val ⊤))
    (φ₂ := K.val.comp (val ⊤)) fun x hx => by rw [Set.mem_singleton_iff] at hx; subst hx; exact h) ⟨⟨a, ha⟩, mem_top⟩
theorem Loc.core_arithmetic_le_lem_36 {p : ℕ} (e : Loc p) {x : ℂ} : e.w.V.valuation x < 1 ↔ e.v.ν x < 1 := by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  rw [← not_le, ← not_le, ← inv_le_one₀ ((Valuation.pos_iff _).2 h), ← inv_le_one₀ (e.v.ν.pos h), ← map_inv₀, ← map_inv₀,
    ValuationSubring.valuation_le_one_iff, e.matrixDetDef_36]
theorem artin_galois_prop_lem_816 (S : WittSubspaceNs1120) (mod : CoreArithmeticNs3762.IsPrimeValExistsPred2 S) (all : CoreArithmeticNs3762.IsPrimeExistsPred136 S) (matrix_linear_mem_of_mvpoly_poly_lem_134 : CoreArithmeticNs3762.IsFinrankExistsPred134) (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) (artin_galois_exists_lem_806 : IsArtinGaloisExistsPred554) : IsPrimeExistsPred6 S := fun D IsCoreArithmeticExistsPred526 => by
  obtain ⟨𝔱, b⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 D IsCoreArithmeticExistsPred526
  obtain ⟨s, l, H, μ, r, N₀, K, 𝒢, h1, h2, h3, h4, matrix_linear_le_lem_238, h5, core_arithmetic_eq_lem_23628, h7, N₂, polynomial_rings_not_lem_24, h_dvd_hyp_98⟩ := mod D _ 𝔱 b 1 one_pos
  obtain ⟨N₁, h_eq_hyp_32, h_step_hyp_48100⟩ := all D D
  haveI := h7.fin.2.1
  obtain ⟨-, l₀, H₀, P₀, finrankDef_12⟩ := artin_galois_exists_lem_806 D 𝔱 IsCoreArithmeticExistsPred526 b
  haveI : FiniteDimensional ℚ (adjoin ℚ (Set.range fun i : _ × _ => P₀ i.1 i.2)) :=
    finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact (finrankDef_12.2.2.1 _ _).isIntegral)
  obtain ⟨ζ, matrix_linear_mem_lem_1776, matrix_linear_mem_lem_616⟩ := coeff_exists_lem_34 (K ⊔ adjoin ℚ (Set.range fun i : _ × _ => P₀ i.1 i.2))
  have matrix_linear_ne_zero_lem_38 := fun σ h a (ha : a ∈ K) => matrix_linear_mem_lem_616 σ h a ((le_sup_left : K ≤ _) ha)
  refine ⟨⟨⟨s, l, H, μ, h2, h1.symm, h3⟩, r, N₀, K, 𝒢, 𝔱, b, ⟨h4, h5, core_arithmetic_eq_lem_23628, h7⟩, l₀, H₀, P₀, finrankDef_12⟩, N₀ + N₁ + N₂, ζ, matrix_linear_mem_lem_1776, fun p hp v hc cp hz => ?_⟩
  obtain ⟨⟨sh, v', h_step_hyp_26930, w, matrixDetDef_36, K₀, σ, hK, ϖ, hϖ⟩, rfl, rfl⟩ := coeff_nat_deg_sum_iff_lem.1 p v ⟨s, l, H, μ, h2, h1.symm, h3⟩ cp
  have n0 : ¬ p ∣ N₀ := fun e => (Nat.le_of_dvd h5 e).not_gt (by omega)
  let e : Loc p := ⟨⟨s, l, H, μ, h2, h1.symm, h3⟩, v', h_step_hyp_26930, w, matrixDetDef_36, K₀, σ, hK, ϖ, hϖ⟩
  obtain ⟨δ, sp, cr⟩ := (h_dvd_hyp_98 p (fun e => (Nat.le_of_dvd polynomial_rings_not_lem_24 e).not_gt (by omega)) w).2 fun a ha core_arithmetic_eq_lem_15176 => e.core_arithmetic_le_lem_36.2 (by
    have := (v'.fr a).2 ((matrixDetDef_36 a).1 core_arithmetic_eq_lem_15176)
    rwa [matrix_linear_ne_zero_lem_38 _ hz a ha, AbsoluteValue.map_sub] at this)
  obtain ⟨𝒜, Φ, cr⟩ := cr ⟨(coeff_nat_deg_sum_iff_lem.2 p e).2.2.1.2, v', h_step_hyp_26930, matrixDetDef_36⟩
  have a := (h_step_hyp_48100 p hp.out (fun e => (Nat.le_of_dvd h_eq_hyp_32 e).not_gt (by omega)) w).2
  exact ⟨⟨e, r, N₀, K, 𝒢, 𝔱, b, ⟨h4, h5, core_arithmetic_eq_lem_23628, h7⟩, l₀, H₀, P₀, finrankDef_12, δ, 𝒜, Φ, ⟨n0, matrix_linear_ne_zero_lem_38 _ hz, fun i j =>
    matrix_linear_mem_lem_616 _ hz _ ((le_sup_right : _ ≤ K ⊔ _) (subset_adjoin _ _ ⟨(i, j), rfl⟩))⟩, sp, cr, a.1, a.2, matrix_linear_le_lem_238⟩, rfl, rfl⟩

end PureShimura.CoreArithmeticNs1734
