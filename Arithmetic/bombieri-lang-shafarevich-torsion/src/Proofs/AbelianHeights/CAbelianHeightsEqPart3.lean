import Proofs.MatrixLinear.MatrixLinearNs1458CoreArithmeticEq
import Proofs.ArtinGalois.BLinIndepExists
set_option autoImplicit false

namespace ProjectiveVarieties.C
open MvPolynomial hiding funext
open NumberField IsDedekindDomain SmoothHypersurfaces Module ProjectiveVarieties.B
open ArtinGaloisNs812 in
theorem abelian_heights_eq_lem_808 : PolynomialRingsStruct340 → IsPrimeSpectrumIdealNormIdealExistsPred24 := by
  classical
  intro o
  have k := o.toCoreArithmeticNs14.toCoreArithmeticStruct302.toCoreArithmeticStruct364
  obtain ⟨CoreArithmeticNs2824, cont_deriv_norm_eq_lem_4, matrix_linear_exists_lem_470⟩ := o.val_fld_4270
  obtain ⟨cf, c₁, g1⟩ := o.val_fld_5580
  have ad := fun f g a b => ((o.val_fld_2690 f g).2 a b).1
  have cp := ad _ _ c₁ (ad _ _ cont_deriv_norm_eq_lem_4 ((o.val_fld_2690 _ _).2 (Computable.const 2) ((o.val_fld_2690 _ _).2 (ad _ _ cont_deriv_norm_eq_lem_4 (Computable.const 1)) Computable.id).2.2.1).2.1)
  obtain ⟨C, mvpoly_poly_coeff_le_lem_92, hC⟩ : ∃ C : ℕ → ℕ, Computable C ∧ ∀ σ, cf σ + (CoreArithmeticNs2824 σ + 2 * (CoreArithmeticNs2824 σ + 1) ^ σ) = C σ := ⟨_, cp, fun _ => rfl⟩
  refine ⟨C, mvpoly_poly_coeff_le_lem_92, fun σ N n d K _ _ S I hσ hI => ?_⟩
  obtain ⟨matrix_linear_le_lem_2338, cut, gt, red⟩ := hI
  obtain ⟨core_arithmetic_lt_lem_528, matrix_linear_exists_lem_470⟩ := matrix_linear_exists_lem_470 σ
  replace g1 := g1 σ N (le_self_add.trans hσ) K
  replace hC := hC σ
  generalize CoreArithmeticNs2824 σ = D at core_arithmetic_lt_lem_528 matrix_linear_exists_lem_470 hC
  generalize cf σ = c at g1 hC
  generalize C σ = c' at hC ⊢
  have tensorPower := Nat.pow_le_pow_right D.succ_pos (le_self_add.trans hσ)
  obtain ⟨-, D1, -⟩ := AbelianHeightsNs516.norm_integral_eq_of_measurable_lem S
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := o.val_fld_6310.2 K
  have m₀ : IsModel n d 0 0 I := ⟨cut, matrix_linear_le_lem_2338.integral, 0, fun _ _ => 1, fun _ _ => by simpa using isHomogeneous_one _ _, fun k _ φ x a b =>
    (matrix_linear_le_lem_2338.smooth k φ x a b).elim fun w h => ⟨w, 1, h.1, h.2, one_ne_zero, fun _ _ => by simp⟩⟩
  have m₁ := ((o.witt_subspace_eq_of_mvpoly_poly_lem_350 N n K I).1 d 0 0 m₀).2.2 D ((le_add_self.trans hσ).trans core_arithmetic_lt_lem_528)
  obtain ⟨q, F, hF⟩ := lin_indep_exists_lem I D
  have a := fun j => (hF _).1 (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨T, hT⟩ := mvpoly_poly_ideal_mem_lem_2 k a (prime_eq_lem_14 k o.schemes_curves_ne_zero_lem_170 m₁ a fun f p => artin_galois_le_of_submodule_sum_lem ((hF f).2 p)).2.1
  obtain ⟨S₀, h₀⟩ := AbelianHeightsNs516.IsTensorLiouvilleLtPred T
  have ch : ∀ v : HeightOneSpectrum (𝓞 K), ∃ g : GL (Fin N) K, (v ∉ S₀ → g = 1) ∧ (v ∉ S → P (N - (n + 1)) D (v.valuation K).valuationSubring (move g I)) := fun v => by
    by_cases m : v ∈ S₀ ∧ v ∉ S
    · obtain ⟨g, h⟩ := red v m.2
      have : IsDiscreteValuationRing (v.valuation K).valuationSubring := inferInstance
      obtain ⟨q, G, e⟩ := lin_indep_exists_lem ((move g I).comap (map (v.valuation K).valuationSubring.subtype)) D
      exact ⟨g, fun h => (h m.1).elim, fun _ => ⟨q, G, fun j => (e _).1 (Submodule.subset_span ⟨j, rfl⟩),
        (matrix_linear_exists_lem_470 N n d 0 0 K _ _ hσ ((k.val_fld_2112 N n 0 0 K I g).2 d m₀) h q G this e).1⟩⟩
    · exact ⟨1, fun _ => rfl, fun h => by rw [(k.move N K I 1).1]; exact hT _ (h₀ v fun s => m ⟨s, h⟩)⟩
  choose g matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 using ch
  obtain ⟨γ, t, t0, IsMatrixLinearExistsPred212, ht⟩ := g1 S₀ g matrix_linear_le_lem_2040
  obtain ⟨G, hG⟩ := MatrixLinearNs1458.MatrixLinearStruct10 (D := D) (c := c') ((Nat.mul_le_mul_left 2 tensorPower).trans (le_add_self.trans (le_add_self.trans hC.le))) (move γ I)
  have submoduleDef_184 := ValuationSubring.mem_top (K := K)
  obtain ⟨G₀, rfl, e₀⟩ := hG ⊤
  have m₂ := (k.val_fld_2112 N n 0 0 K I γ).2 D m₁
  obtain ⟨e, -, f, pr⟩ := prime_eq_lem_14 k o.schemes_curves_ne_zero_lem_170 m₂ (G := complexAnalyticDef_134 (⊤ : ValuationSubring K).subtype G₀)
    (fun j => ((e₀ _).1 (Submodule.subset_span ⟨j, rfl⟩)).imp id fun h => h.map _) fun f h => by
      obtain ⟨f, rfl⟩ := map_surjective (⊤ : ValuationSubring K).subtype (fun x => ⟨⟨x, submoduleDef_184 x⟩, rfl⟩) f
      rw [((k.gen N _ _ G₀).2.2.2 K _).1]
      exact Ideal.mem_map_of_mem _ (artin_galois_le_of_submodule_sum_lem ((e₀ f).2 ⟨h.1, h.2.of_map (ValuationSubring.subtype_injective _)⟩))
  obtain ⟨R, _, _, x, polynomial_rings_eq_lem_4404, mvpolyPolyIdealDef_142, ge⟩ := o.val_fld_1260 N n D K _ _ f (pr _)
  refine ⟨D, le_self_add.trans (le_add_self.trans hC.le), γ, t, _, t0, IsMatrixLinearExistsPred212.trans ((o.val_fld_5762 c c' _ _ 0 _ _ finrank_pos D1).2.2.1 (le_self_add.trans hC.le) le_rfl le_rfl), e, m₂,
    ⟨f, R, _, _, x, polynomial_rings_eq_lem_4404, mvpolyPolyIdealDef_142, ge, gt R _ (artin_galois_prop_of_ideal_lem_22 k e polynomial_rings_eq_lem_4404)⟩, fun O u => ?_⟩
  obtain ⟨p1, core_arithmetic_ne_zero_lem_70⟩ := AbelianHeightsNs516.computable_abs_exists_lem _ u
  obtain ⟨G₁, b, e₁⟩ := hG O
  refine ⟨G₁, b, P.inj_exists_of_matrix_lem k (D := D) (I := move γ I) ?_ fun f h => artin_galois_le_of_submodule_sum_lem ((e₁ f).2 h)⟩
  obtain rfl | ⟨v, rfl⟩ := core_arithmetic_le_lem_4728 O
  · exact (hT _ fun x _ => submoduleDef_184 x).matrix_linear_eq_lem_120 k fun _ _ => ⟨submoduleDef_184 _, submoduleDef_184 _⟩
  have mm := fun x => (Valuation.mem_valuationSubring_iff (v.valuation K) x).2
  rw [← mul_inv_cancel_left (g v) γ, ← (k.move N K I (g v)).2.2.1]
  refine (polynomial_rings_le_lem_1078 v fun m => core_arithmetic_le_lem_2850 S v m core_arithmetic_ne_zero_lem_70).matrix_linear_eq_lem_120 k fun i j => ⟨mm _ (ht v i j).1, ?_⟩
  rw [mul_inv_rev, inv_inv]
  exact AbelianHeightsNs516.matrix_linear_eq_lem_3186 _ p1 (mm _ (ht v i j).2)
end ProjectiveVarieties.C
